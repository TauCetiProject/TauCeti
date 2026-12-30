/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Length
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Basic
import TauCeti.Analysis.Matrix.DeterminantBound.Cramer

/-!
# Coefficients of a combination of the moved Bessel frame

Let `y` be an isometry of the split form of `T` over `𝕜 = ℝ` or `ℂ`, and let `y⁻¹ f_l` be the
moved frame vectors, the columns of `y⁻¹` at the frame `f = (e₀, …, e_{ϱ-1}, z)`. If some element
`u` of the Bessel subgroup `S` makes `u y` small, the coefficients of a combination of the moved
frame are bounded by its length. The frame rows of `u y y⁻¹ f = u f` form the frame block of `u`,
which is unitriangular (`TauCeti.blockUnitriangular_submatrix_besselFrame_of_mem_besselS`), so
`Matrix.norm_apply_le_of_det_submatrix_mul_eq_one` applies with `M = u y` and `V = y⁻¹ f`. The
right coset length of `y` for `S` gives such a `u` with `‖u y‖` below it.

## Main results

* `TauCeti.norm_apply_le_mul_norm_mulVec_of_mem_besselS`: if `u y` has operator norm at most `L`
  and the moved frame vectors have norm at most `R`, every coefficient of `v = ∑ x_l y⁻¹ f_l` has
  norm at most `(ϱ + 1)! (L R) ^ ϱ L ‖v‖`. It applies to the unipotent Bessel group, which
  lies in `S` (`TauCeti.besselU_le_partialUnitriangularSubgroup`).
* `TauCeti.norm_apply_le_mul_norm_mulVec_of_rightCosetLength_le`: the same bound with `L = ℓ` when
  the right coset length of `y` for `S` is at most `ℓ`.

## References

Adapted from `New.Filling.norm_coeff_le_norm_sum_frameVector` and `New.Filling.norm_adjugate_le`
in `src/New/Spanning/RemainingTerms/FrameCount.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), which descends from https://github.com/lsernau/grh-lean. There the
bounds are powers of the size parameter `b` of filling data and `u y` is small by a bound on the
Bessel length of `y`; here `L`, `R` and the constant are explicit.
-/

public section

open Matrix WithLp
open scoped Matrix.Norms.L2Operator

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) 𝕜}

/- `⌜g⌝` is the matrix of an element `g` of `GL (BesselIndex ϱ κ) 𝕜`. -/
local notation "⌜" g "⌝" =>
  ((g : GL (BesselIndex ϱ κ) 𝕜) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝕜)

/-- **Coefficients of a combination of the moved frame.** Let `u` lie in the Bessel subgroup
`S`, let `u y` have operator norm at most `L`, and let the moved frame vectors `y⁻¹ f_l` have
norm at most `R`. Then every coefficient of a combination `v = ∑ x_l y⁻¹ f_l` has norm at most
`(ϱ + 1)! (L R) ^ ϱ L ‖v‖`. -/
theorem norm_apply_le_mul_norm_mulVec_of_mem_besselS {u y : unitaryGroupOf (splitGram ϱ T)}
    (hu : u ∈ besselS ϱ T) {L R : ℝ}
    (hL : ∀ w : BesselIndex ϱ κ → 𝕜, ‖toLp 2 ((⌜u⌝ * ⌜y⌝) *ᵥ w)‖ ≤ L * ‖toLp 2 w‖)
    (hR : ∀ l, ‖toLp 2 (⌜y⁻¹⌝.col (besselFrame l))‖ ≤ R) (x : Fin (ϱ + 1) → 𝕜)
    (a : Fin (ϱ + 1)) :
    ‖x a‖ ≤ (ϱ + 1).factorial *
      ((L * R) ^ ϱ * (L * ‖toLp 2 (⌜y⁻¹⌝.submatrix id besselFrame *ᵥ x)‖)) := by
  -- `u y` carries the moved frame vectors to the frame columns of `u`.
  have hUYV : ⌜u⌝ * ⌜y⌝ * ⌜y⁻¹⌝.submatrix id besselFrame = ⌜u⌝.submatrix id besselFrame := by
    have hy : ⌜y⌝ * ⌜y⁻¹⌝ = 1 := by simp
    rw [← submatrix_id_id (⌜u⌝ * ⌜y⌝), ← submatrix_mul _ _ id id besselFrame Function.bijective_id,
      Matrix.mul_assoc, hy, Matrix.mul_one]
  -- Their frame rows form the frame block of `u`, which is unitriangular.
  have hdet : ((⌜u⌝ * ⌜y⌝ * ⌜y⁻¹⌝.submatrix id besselFrame).submatrix besselFrame id).det = 1 := by
    rw [hUYV, submatrix_submatrix, Function.id_comp, Function.comp_id]
    exact (blockUnitriangular_submatrix_besselFrame_of_mem_besselS hu).det_eq_one
  have hR' (l : Fin (ϱ + 1)) : ‖toLp 2 ((⌜y⁻¹⌝.submatrix id besselFrame).col l)‖ ≤ R := by
    rw [col_submatrix, submatrix_id_id]
    exact hR l
  simpa only [Fintype.card_fin, add_tsub_cancel_right] using
    norm_apply_le_of_det_submatrix_mul_eq_one hL hR' hdet x a

/-- **Coefficients of a combination of the moved frame, by the Bessel length.** Let the right
coset length of `y` for the Bessel subgroup `S` be at most `ℓ`, and let the moved frame vectors
`y⁻¹ f_l` have norm at most `R`. Then every coefficient of a combination `v = ∑ x_l y⁻¹ f_l` has
norm at most `(ϱ + 1)! (ℓ R) ^ ϱ ℓ ‖v‖`. -/
theorem norm_apply_le_mul_norm_mulVec_of_rightCosetLength_le
    {y : unitaryGroupOf (splitGram ϱ T)} {ℓ R : ℝ}
    (hy : (besselS ϱ T).rightCosetLength y ≤ ℓ)
    (hR : ∀ l, ‖toLp 2 (⌜y⁻¹⌝.col (besselFrame l))‖ ≤ R) (x : Fin (ϱ + 1) → 𝕜)
    (a : Fin (ϱ + 1)) :
    ‖x a‖ ≤ (ϱ + 1).factorial *
      ((ℓ * R) ^ ϱ * (ℓ * ‖toLp 2 (⌜y⁻¹⌝.submatrix id besselFrame *ᵥ x)‖)) := by
  -- Some `s y` with `s ∈ S` has operator norm below `ℓ`.
  have hlt : (besselS ϱ T).rightCosetOpNorm y < ℓ := by
    rw [Subgroup.rightCosetLength_def] at hy
    linarith
  rw [Subgroup.rightCosetOpNorm_def] at hlt
  obtain ⟨s, hs⟩ := exists_lt_of_ciInf_lt hlt
  refine norm_apply_le_mul_norm_mulVec_of_mem_besselS s.property (fun w ↦ ?_) hR x a
  have h := l2_opNorm_mulVec ⌜s.val * y⌝ w
  rw [Units.val_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right hs.le (norm_nonneg _))

end TauCeti
