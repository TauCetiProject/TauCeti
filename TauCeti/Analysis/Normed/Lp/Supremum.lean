/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Group.ENorm
import TauCeti.Analysis.Normed.Lp.Coefficients

/-!
# Coordinatewise suprema in `ℓᵖ` for finite `p`

Let `x k`, `k ∈ κ`, be a family of coefficient sequences `x k i ∈ E i`, for instance of elements of
`ℓᵖ(E)`. The coordinatewise supremum of the norms, `i ↦ ⨆ k, ‖x k i‖`, is a real sequence. For
`1 ≤ p < ∞` it belongs to `ℓᵖ` as soon as `∑ᵢ (⨆ k, ‖x k i‖ₑ) ^ p` is finite, where the suprema
are taken in `[0, ∞]`. In that case the element `lp.ofCoeffs p fun i ↦ ⨆ k, ‖x k i‖` of `ℓᵖ` has
norm the `p`-th root of the sum, and if `κ` is nonempty, then each of its coordinates is the least
upper bound of the norms in that coordinate. For empty `κ` all coordinates are zero.

If the sum is infinite, there are two default values. The real supremum `⨆ k, ‖x k i‖` is zero at
the coordinates `i` where the norms are unbounded, and only there does it differ from the supremum
in `[0, ∞]`. The resulting real sequence may still lie in `ℓᵖ`; if it does not, then `lp.ofCoeffs`
is the zero vector. In every case the norm of `lp.ofCoeffs p fun i ↦ ⨆ k, ‖x k i‖` is at most the
`p`-th root of the sum.

## Main results

* `TauCeti.memℓp_iSup_norm`: the coordinatewise supremum lies in `ℓᵖ` if the sum is finite.
* `lp.isLUB_ofCoeffs_iSup_norm`: the coordinates of the coordinatewise supremum of a nonempty
  family are least upper bounds if the sum is finite.
* `lp.eNorm_ofCoeffs_iSup_norm` and `lp.eNorm_ofCoeffs_iSup_norm_le`: the norm of the
  coordinatewise supremum.
-/

public section

open Set
open scoped ENNReal

variable {ι κ : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] {p : ℝ≥0∞}
  {x : κ → ∀ i, E i}

namespace TauCeti

/-- If `∑ᵢ (⨆ k, ‖x k i‖ₑ) ^ p` is finite, then the norms `‖x k i‖` are bounded in each
coordinate. -/
private theorem bddAbove_range_norm_of_tsum_ne_top (hp : 0 < p.toReal)
    (hx : ∑' i, (⨆ k, ‖x k i‖ₑ) ^ p.toReal ≠ ∞) (i : ι) : BddAbove (range fun k ↦ ‖x k i‖) := by
  have hfin : ⨆ k, ‖x k i‖ₑ < ∞ :=
    (ENNReal.rpow_lt_top_iff_of_pos hp).1 (ENNReal.lt_top_of_tsum_ne_top hx i)
  simpa only [eNorm_eq_nnNorm, ENNReal.iSup_coe_lt_top, ← NNReal.bddAbove_coe, ← range_comp',
    coe_nnNorm] using hfin

/-- For `0 < p < ∞`, the coordinatewise supremum of the norms of a family belongs to `ℓᵖ` if the
sum of the `p`-th powers of the suprema, taken in `[0, ∞]`, is finite. -/
theorem memℓp_iSup_norm (hp : 0 < p.toReal) (hx : ∑' i, (⨆ k, ‖x k i‖ₑ) ^ p.toReal ≠ ∞) :
    Memℓp (fun i ↦ ⨆ k, ‖x k i‖) p := by
  rw [memℓp_iff_tsum_eNorm_rpow_ne_top hp]
  simpa only [eNorm_iSup_norm (bddAbove_range_norm_of_tsum_ne_top hp hx _)] using hx

end TauCeti

namespace lp

open TauCeti

/-- **Coordinates of a coordinatewise supremum.** Let `0 < p < ∞`, let the family be nonempty and
let `∑ᵢ (⨆ k, ‖x k i‖ₑ) ^ p` be finite. Then the `i`-th coordinate of
`lp.ofCoeffs p fun i ↦ ⨆ k, ‖x k i‖` is the least upper bound of the norms `‖x k i‖`. -/
theorem isLUB_ofCoeffs_iSup_norm [Nonempty κ] (hp : 0 < p.toReal)
    (hx : ∑' i, (⨆ k, ‖x k i‖ₑ) ^ p.toReal ≠ ∞) (i : ι) :
    IsLUB (range fun k ↦ ‖x k i‖) (ofCoeffs (E := fun _ ↦ ℝ) p (fun i ↦ ⨆ k, ‖x k i‖) i) := by
  rw [ofCoeffs_apply (memℓp_iSup_norm hp hx)]
  exact isLUB_ciSup (bddAbove_range_norm_of_tsum_ne_top hp hx i)

variable [Fact (1 ≤ p)]

/-- For `1 ≤ p < ∞`, if `∑ᵢ (⨆ k, ‖x k i‖ₑ) ^ p` is finite, then its `p`-th root is the extended
norm of the coordinatewise supremum of the norms. -/
theorem eNorm_ofCoeffs_iSup_norm (hp : 0 < p.toReal)
    (hx : ∑' i, (⨆ k, ‖x k i‖ₑ) ^ p.toReal ≠ ∞) :
    ‖ofCoeffs (E := fun _ ↦ ℝ) p fun i ↦ ⨆ k, ‖x k i‖‖ₑ =
      (∑' i, (⨆ k, ‖x k i‖ₑ) ^ p.toReal) ^ p.toReal⁻¹ := by
  rw [eNorm_ofCoeffs hp (memℓp_iSup_norm hp hx)]
  simp only [eNorm_iSup_norm (bddAbove_range_norm_of_tsum_ne_top hp hx _)]

/-- For `1 ≤ p < ∞` and any family, the extended norm of `lp.ofCoeffs p fun i ↦ ⨆ k, ‖x k i‖` is at
most the `p`-th root of `∑ᵢ (⨆ k, ‖x k i‖ₑ) ^ p`. By `lp.eNorm_ofCoeffs_iSup_norm` they are equal
when the sum is finite. If it is infinite, then `lp.ofCoeffs` may take its default value, the zero
vector. -/
theorem eNorm_ofCoeffs_iSup_norm_le (hp : 0 < p.toReal) (x : κ → ∀ i, E i) :
    ‖ofCoeffs (E := fun _ ↦ ℝ) p fun i ↦ ⨆ k, ‖x k i‖‖ₑ ≤
      (∑' i, (⨆ k, ‖x k i‖ₑ) ^ p.toReal) ^ p.toReal⁻¹ := by
  by_cases hx : ∑' i, (⨆ k, ‖x k i‖ₑ) ^ p.toReal = ∞
  · rw [hx, ENNReal.top_rpow_of_pos (inv_pos.2 hp)]
    exact le_top
  · exact (eNorm_ofCoeffs_iSup_norm hp hx).le

end lp
