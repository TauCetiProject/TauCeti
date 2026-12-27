/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Finite restrictions of a family and its `ℓᵖ` norm

For `1 ≤ p < ∞` and a family `c` over an arbitrary index type, the extended `ℓᵖ` norm
`(∑' i, ‖c i‖ₑ ^ p) ^ (1 / p)` is the supremum of the `Lᵖ` norms of the restrictions of `c` to
finite sets of indices (`PiLp.iSup_eNorm_toLp_restrict`). The family need not belong to `ℓᵖ`, so
estimates uniform over finite subfamilies pass to the whole family, including the case of an
infinite norm.
-/

public section

open scoped ENNReal

namespace PiLp

/-- For `1 ≤ p < ∞`, the supremum of the extended `Lᵖ` norms of the finite restrictions of a
family `c` is its extended `ℓᵖ` norm `(∑' i, ‖c i‖ₑ ^ p) ^ (1 / p)`. No summability is assumed;
both sides may be infinite. -/
theorem iSup_eNorm_toLp_restrict {ι : Type*} {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (c : ∀ i, E i) :
    ⨆ s : Finset ι, ‖WithLp.toLp p (fun i : s ↦ c i)‖ₑ =
      (∑' i, ‖c i‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
  have hp0 : 0 < p.toReal := p.toReal_pos_iff_ne_top.2 hp
  rw [tsum_eq_iSup_sum, ENNReal.iSup_rpow_of_pos (one_div_pos.2 hp0)]
  refine iSup_congr fun s ↦ ?_
  rw [eNorm_eq_nnNorm, nnNorm_eq_sum hp, ← Finset.sum_coe_sort s,
    ENNReal.coe_rpow_of_nonneg _ (one_div_pos.2 hp0).le]
  simp [ENNReal.coe_rpow_of_nonneg _ hp0.le, eNorm_eq_nnNorm]

end PiLp
