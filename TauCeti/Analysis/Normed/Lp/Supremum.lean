/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Basic.ENNReal.Real
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Coordinatewise suprema in `ℓᵖ` for finite `p`

Let `x k` be a family of coefficient sequences `x k i ∈ E i`, for instance of elements of `ℓᵖ(E)`.
The coordinatewise supremum of the norms, `i ↦ ⨆ k, ‖x k i‖`, is a real sequence. For
`1 ≤ p < ∞` it belongs to `ℓᵖ` as soon as `∑ᵢ (⨆ k, ‖x k i‖ₑ) ^ p` is finite, where the suprema
are taken in `[0, ∞]`. In that case every coordinate of the element
`lp.ofCoeffs p fun i ↦ ⨆ k, ‖x k i‖` of `ℓᵖ` is a least upper bound of the norms in that
coordinate, and its norm is the `p`-th root of the sum.

If the sum is infinite, some coordinate may be unbounded, or the sequence of suprema may fail to
lie in `ℓᵖ`; the real supremum and `lp.ofCoeffs` then take the value zero. The norm of
`lp.ofCoeffs p fun i ↦ ⨆ k, ‖x k i‖` is therefore at most the `p`-th root of the sum for every
family.

## Main results

* `memℓp_iff_tsum_eNorm_rpow_ne_top`: membership in `ℓᵖ` as finiteness of a sum in `[0, ∞]`.
* `lp.eNorm_ofCoeffs`: the extended norm of an element of `ℓᵖ` given by its coefficients.
* `lp.isLUB_ofCoeffs_iSup_norm`: the coordinates of the coordinatewise supremum are least upper
  bounds.
* `lp.eNorm_ofCoeffs_iSup_norm` and `lp.eNorm_ofCoeffs_iSup_norm_le`: the norm of the
  coordinatewise supremum.
-/

public section

open Set
open scoped ENNReal

variable {ι κ : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] {p : ℝ≥0∞}

/-- For `0 < p < ∞`, a family of coefficients belongs to `ℓᵖ` if and only if the sum of the `p`-th
powers of its extended norms is finite. -/
theorem memℓp_iff_tsum_eNorm_rpow_ne_top (hp : 0 < p.toReal) {a : ∀ i, E i} :
    Memℓp a p ↔ ∑' i, ‖a i‖ₑ ^ p.toReal ≠ ∞ := by
  rw [memℓp_gen_iff hp, ← ENNReal.tsum_ofReal_ne_top_iff fun i ↦ by positivity]
  simp only [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

namespace lp

/-- For `1 ≤ p < ∞`, the extended norm of the element of `ℓᵖ` with coefficients `a` is the `p`-th
root of the sum of the `p`-th powers of the extended norms of the coefficients. -/
theorem eNorm_ofCoeffs [Fact (1 ≤ p)] (hp : 0 < p.toReal) {a : ∀ i, E i} (ha : Memℓp a p) :
    ‖ofCoeffs p a‖ₑ = (∑' i, ‖a i‖ₑ ^ p.toReal) ^ p.toReal⁻¹ := by
  rw [← ENNReal.rpow_rpow_inv hp.ne' ‖ofCoeffs p a‖ₑ, enorm_rpow_eq_tsum hp]
  simp only [ofCoeffs_apply ha]

variable {x : κ → ∀ i, E i}

/-- If `∑ᵢ (⨆ k, ‖x k i‖ₑ) ^ p` is finite, then the norms `‖x k i‖` are bounded in each
coordinate. -/
private theorem bddAbove_range_norm_of_tsum_ne_top (hp : 0 < p.toReal)
    (hx : ∑' i, (⨆ k, ‖x k i‖ₑ) ^ p.toReal ≠ ∞) (i : ι) : BddAbove (range fun k ↦ ‖x k i‖) := by
  have hfin : ⨆ k, ‖x k i‖ₑ ≠ ∞ := fun h ↦
    ne_top_of_tsum_ne_top hx i (by rw [h, ENNReal.top_rpow_of_pos hp])
  refine ⟨(⨆ k, ‖x k i‖ₑ).toReal, ?_⟩
  rintro _ ⟨k, rfl⟩
  simpa only [toReal_eNorm] using
    ENNReal.toReal_mono hfin (le_iSup (fun k ↦ ‖x k i‖ₑ) k)

/-- The extended norm of the supremum of a bounded family of norms is the supremum of the extended
norms. -/
private theorem eNorm_iSup_norm {i : ι} (h : BddAbove (range fun k ↦ ‖x k i‖)) :
    ‖⨆ k, ‖x k i‖‖ₑ = ⨆ k, ‖x k i‖ₑ := by
  rw [Real.eNorm_of_nonneg (Real.iSup_nonneg fun _ ↦ norm_nonneg _), ENNReal.ofReal_iSup h]
  simp only [ofReal_norm]

/-- For `0 < p < ∞`, the coordinatewise supremum of the norms of a family belongs to `ℓᵖ` if the
sum of the `p`-th powers of the suprema, taken in `[0, ∞]`, is finite. -/
theorem memℓp_iSup_norm (hp : 0 < p.toReal) (hx : ∑' i, (⨆ k, ‖x k i‖ₑ) ^ p.toReal ≠ ∞) :
    Memℓp (fun i ↦ ⨆ k, ‖x k i‖) p := by
  rw [memℓp_iff_tsum_eNorm_rpow_ne_top hp]
  simpa only [eNorm_iSup_norm (bddAbove_range_norm_of_tsum_ne_top hp hx _)] using hx

/-- **Coordinates of a coordinatewise supremum.** Let `0 < p < ∞` and let
`∑ᵢ (⨆ k, ‖x k i‖ₑ) ^ p` be finite. Then the `i`-th coordinate of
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

/-- For `1 ≤ p < ∞`, the extended norm of the coordinatewise supremum of the norms of any family is
at most the `p`-th root of `∑ᵢ (⨆ k, ‖x k i‖ₑ) ^ p`. By `lp.eNorm_ofCoeffs_iSup_norm` they are
equal when the sum is finite. -/
theorem eNorm_ofCoeffs_iSup_norm_le (hp : 0 < p.toReal) (x : κ → ∀ i, E i) :
    ‖ofCoeffs (E := fun _ ↦ ℝ) p fun i ↦ ⨆ k, ‖x k i‖‖ₑ ≤
      (∑' i, (⨆ k, ‖x k i‖ₑ) ^ p.toReal) ^ p.toReal⁻¹ := by
  by_cases hx : ∑' i, (⨆ k, ‖x k i‖ₑ) ^ p.toReal = ∞
  · rw [hx, ENNReal.top_rpow_of_pos (inv_pos.2 hp)]
    exact le_top
  · exact (eNorm_ofCoeffs_iSup_norm hp hx).le

end lp
