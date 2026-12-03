import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132481

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [2, 3]⟩,
    ⟨GateOp.or, [1, 5]⟩,
    ⟨GateOp.or, [0, 4]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.and, [4, 6]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.and, [7, 11]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.and, [0, 12]⟩,
    ⟨GateOp.or, [9, 14]⟩,
    ⟨GateOp.and, [13, 15]⟩,
    ⟨GateOp.or, [10, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132481

open PEqualNP.Outside.L_meta_132481 in
theorem PEqualNP.Outside.L_meta_132481 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17917673359064718556 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay witness (by decide +kernel)
