import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132574

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 5]⟩,
    ⟨GateOp.and, [0, 3]⟩,
    ⟨GateOp.or, [4, 7]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.and, [4, 7]⟩,
    ⟨GateOp.and, [2, 9]⟩,
    ⟨GateOp.and, [10, 12]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.or, [11, 14]⟩,
    ⟨GateOp.or, [13, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_132574

open PEqualNP.Outside.L_meta_132574 in
theorem PEqualNP.Outside.L_meta_132574 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249862320201617391 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay witness (by decide +kernel)
