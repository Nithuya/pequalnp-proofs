import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171473

theorem exp_beats (a D : ℕ) : ∃ K : ℕ, ∀ k : ℕ, K ≤ k → a * k ^ D ≤ 2 ^ k := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt D (r := (2 : ℝ)) one_lt_two
  have ev := h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / ((a : ℝ) + 1) by positivity))
  rw [Filter.eventually_atTop] at ev
  obtain ⟨K, hK⟩ := ev
  refine ⟨K, fun k hk => ?_⟩
  have h1 := hK k hk
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  rw [div_lt_div_iff₀ h2 (by positivity)] at h1
  have h3 : ((a * k ^ D : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
    push_cast
    nlinarith [pow_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) D]
  exact_mod_cast h3

theorem poly_le (p : Polynomial ℕ) (n : ℕ) (hn : 1 ≤ n) : p.eval n ≤ p.eval 1 * n ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [one_pow, mul_one]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))

theorem adj_cast (A : (k : ℕ) → Fin (2 ^ k) → Fin (2 ^ k) → Bool) (k : ℕ) (y : Fin (k + k) → Bool)
    (m : ℕ) (hm : m = k) (x : List Bool) (hx : x = List.ofFn y) :
    PEqualNP.Represents.adjFun (k := m) (l := m) (A m) (fun i => x.getD i false) =
      PEqualNP.Represents.adjFun (A k) y := by
  subst hm
  subst hx
  congr 1
  funext i
  simp [List.getD_eq_getElem?_getD]

end PEqualNP.Outside.L_meta_171473

theorem PEqualNP.Outside.L_meta_171473 : (∀ (k l s : ℕ) (A : Fin (2 ^ k) → Fin (2 ^ l) → Bool), PEqualNP.MetaComplexity.HasCircuitSize (k + l) (PEqualNP.Represents.adjFun A) s → PEqualNP.Represents.RepSizeAtMost A (2 * s + 2 * 2 ^ k + k * 2 ^ ((k + 1) / 2) + 2 * 2 ^ l + l * 2 ^ ((l + 1) / 2))) →
  ∀ (A : (k : ℕ) → Fin (2 ^ k) → Fin (2 ^ k) → Bool) (d : ℕ), 0 < d →
  (∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ¬ PEqualNP.Represents.RepSizeAtMost (A k) (4 * 2 ^ k + 2 ^ k / d)) →
  {x : List Bool | Even x.length ∧ PEqualNP.Represents.adjFun (k := x.length / 2) (l := x.length / 2) (A (x.length / 2)) (fun i => x.getD i false) = true} ∈ PEqualNP.Library.NP →
  ¬ PEqualNP.Library.NP ⊆ PEqualNP.CircuitLowerBounds.PPoly := by
  intro conv A d hd hinf hNP hsub
  obtain ⟨p, hp⟩ := hsub hNP
  obtain ⟨K1, hK1⟩ := PEqualNP.Outside.L_meta_171473.exp_beats (4 * d * p.eval 1 * 2 ^ p.natDegree) p.natDegree
  obtain ⟨K2, hK2⟩ := PEqualNP.Outside.L_meta_171473.exp_beats (24 * d) 1
  obtain ⟨k, hk, hno⟩ := hinf (K1 + 2 * K2 + 2)
  apply hno
  obtain ⟨C, hC1, hC2, hC3⟩ := hp (k + k)
  have hcs : PEqualNP.MetaComplexity.HasCircuitSize (k + k) (PEqualNP.Represents.adjFun (A k)) (p.eval (k + k)) := by
    refine ⟨C, hC1, hC2, fun y => ?_⟩
    have hdec := hC3 (List.ofFn y) (by simp)
    have hm : (List.ofFn y).length / 2 = k := by
      rw [List.length_ofFn]
      omega
    have ha := PEqualNP.Outside.L_meta_171473.adj_cast A k y _ hm (List.ofFn y) rfl
    have hdec' : C.eval (List.ofFn y) = true ↔
        (Even (List.ofFn y).length ∧ PEqualNP.Represents.adjFun (A k) y = true) := by
      rw [← ha]
      exact hdec
    have hev : Even (List.ofFn y).length := by
      rw [List.length_ofFn]
      exact ⟨k, rfl⟩
    cases h1 : C.eval (List.ofFn y) <;> cases h2 : PEqualNP.Represents.adjFun (A k) y <;> simp_all
  obtain ⟨C', hm, hs, hr⟩ := conv k k _ (A k) hcs
  refine ⟨C', hm, le_trans hs ?_, hr⟩
  have e1 := hK1 k (by omega)
  have e2 := hK2 (k / 2) (by omega)
  have pl := PEqualNP.Outside.L_meta_171473.poly_le p (k + k) (by omega)
  have hkj : k ≤ 3 * (k / 2) := by omega
  have p1 : 2 ^ ((k + 1) / 2) ≤ 2 * 2 ^ (k / 2) := by
    calc 2 ^ ((k + 1) / 2) ≤ 2 ^ (k / 2 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 2 * 2 ^ (k / 2) := by ring
  have p2 : 2 ^ (k / 2) * 2 ^ (k / 2) ≤ 2 ^ k := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have Y : 2 * (d * (2 * (k * 2 ^ ((k + 1) / 2)))) ≤ 2 ^ k := by
    calc 2 * (d * (2 * (k * 2 ^ ((k + 1) / 2)))) ≤ 2 * (d * (2 * ((3 * (k / 2)) * (2 * 2 ^ (k / 2))))) := by gcongr
      _ = (24 * d * (k / 2) ^ 1) * 2 ^ (k / 2) := by ring
      _ ≤ 2 ^ (k / 2) * 2 ^ (k / 2) := Nat.mul_le_mul_right _ e2
      _ ≤ 2 ^ k := p2
  have X : 2 * (d * (2 * p.eval (k + k))) ≤ 2 ^ k := by
    calc 2 * (d * (2 * p.eval (k + k))) ≤ 2 * (d * (2 * (p.eval 1 * (k + k) ^ p.natDegree))) := by gcongr
      _ = 4 * d * p.eval 1 * 2 ^ p.natDegree * k ^ p.natDegree := by
        rw [show k + k = 2 * k by ring, mul_pow]
        ring
      _ ≤ 2 ^ k := e1
  have fin : 2 * p.eval (k + k) + 2 * (k * 2 ^ ((k + 1) / 2)) ≤ 2 ^ k / d := by
    rw [Nat.le_div_iff_mul_le hd]
    have e : (2 * p.eval (k + k) + 2 * (k * 2 ^ ((k + 1) / 2))) * d =
        d * (2 * p.eval (k + k)) + d * (2 * (k * 2 ^ ((k + 1) / 2))) := by ring
    rw [e]
    omega
  linarith
