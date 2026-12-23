/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Length
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Basic
import TauCeti.Analysis.Matrix.DeterminantBound

/-!
# Coefficients of a combination of the moved Bessel frame

Let `y` be an isometry of the split form of `T` over `𝕜 = ℝ` or `ℂ`, and let `y⁻¹ f_l` be the
moved frame vectors, the columns of `y⁻¹` at the frame `f = (e₀, …, e_{ϱ-1}, z)`. If some element
`u` of the Bessel subgroup `S` makes `u y` small, the coefficients of a combination of the moved
frame are bounded by its length: the frame block of `u` is unitriangular
(`TauCeti.det_submatrix_besselFrame_of_mem_besselS`), it carries the coefficients to the frame
coordinates of `u y v`, and Cramer's rule inverts it with bounded entries.

## Main results

* `TauCeti.norm_apply_le_mul_norm_mulVec_of_mem_besselS`: if `u y` has operator norm at most `L`
  and the moved frame vectors have norm at most `R`, every coefficient of `v = ∑ x_l y⁻¹ f_l` has
  norm at most `(ϱ + 1) ϱ! (L R) ^ ϱ L ‖v‖`. It applies to the unipotent Bessel group, which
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
`(ϱ + 1) ϱ! (L R) ^ ϱ L ‖v‖`: the frame block of `u` is unitriangular, and it carries `x` to the
frame coordinates of `u y v`. -/
theorem norm_apply_le_mul_norm_mulVec_of_mem_besselS {u y : unitaryGroupOf (splitGram ϱ T)}
    (hu : u ∈ besselS ϱ T) {L R : ℝ}
    (hL : ∀ w : BesselIndex ϱ κ → 𝕜, ‖toLp 2 ((⌜u⌝ * ⌜y⌝) *ᵥ w)‖ ≤ L * ‖toLp 2 w‖)
    (hR : ∀ l, ‖toLp 2 (⌜y⁻¹⌝.col (besselFrame l))‖ ≤ R) (x : Fin (ϱ + 1) → 𝕜)
    (a : Fin (ϱ + 1)) :
    ‖x a‖ ≤ (ϱ + 1) * (ϱ.factorial * (L * R) ^ ϱ) *
      (L * ‖toLp 2 (⌜y⁻¹⌝.submatrix id besselFrame *ᵥ x)‖) := by
  set F := ⌜u⌝.submatrix besselFrame besselFrame
  set V := ⌜y⁻¹⌝.submatrix id (besselFrame (ϱ := ϱ) (κ := κ))
  -- `y` carries `V` to the frame columns of `1`, and `u` then gives the frame block `F`.
  have hUYV : ⌜u⌝ * ⌜y⌝ * V = ⌜u⌝.submatrix id besselFrame := by
    have hV : V = ⌜y⁻¹⌝ * (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝕜).submatrix
        (Equiv.refl _) besselFrame := by
      exact (mul_submatrix_one (Equiv.refl _) besselFrame _).symm
    have hy : ⌜y⌝ * ⌜y⁻¹⌝ = 1 := by simp
    rw [hV, ← Matrix.mul_assoc, Matrix.mul_assoc ⌜u⌝, hy, Matrix.mul_one]
    simpa using mul_submatrix_one (Equiv.refl _) besselFrame ⌜u⌝
  have h_image (x : Fin (ϱ + 1) → 𝕜) (i : Fin (ϱ + 1)) :
      ‖(F *ᵥ x) i‖ ≤ L * ‖toLp 2 (V *ᵥ x)‖ := by
    have h := (PiLp.norm_apply_le (toLp 2 ((⌜u⌝ * ⌜y⌝) *ᵥ (V *ᵥ x))) (besselFrame i)).trans
      (hL (V *ᵥ x))
    rwa [PiLp.toLp_apply, mulVec_mulVec, hUYV] at h
  have hL0 : 0 ≤ L := by
    have h := hL (Pi.single (M := fun _ ↦ 𝕜) (besselFrame 0) 1)
    have h1 : ‖toLp 2 (Pi.single (M := fun _ ↦ 𝕜) (besselFrame (ϱ := ϱ) (κ := κ) 0) 1)‖ = 1 := by
      rw [PiLp.toLp_single, PiLp.norm_single, norm_one]
    rw [h1, mul_one] at h
    exact (norm_nonneg _).trans h
  have h_entry (i k : Fin (ϱ + 1)) : ‖F i k‖ ≤ L * R := by
    have h := h_image (Pi.single k 1) i
    rw [mulVec_single_one, mulVec_single_one, col_apply] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hR k) hL0)
  have h_cramer : x = F.adjugate *ᵥ (F *ᵥ x) := by
    rw [mulVec_mulVec, adjugate_mul, det_submatrix_besselFrame_of_mem_besselS hu, one_smul,
      one_mulVec]
  calc ‖x a‖ = ‖∑ i, F.adjugate a i * (F *ᵥ x) i‖ := by
        conv_lhs => rw [h_cramer]
        simp only [mulVec, dotProduct]
    _ ≤ ∑ i, ‖F.adjugate a i‖ * ‖(F *ᵥ x) i‖ := norm_sum_le_of_le _ fun i _ ↦ norm_mul_le _ _
    _ ≤ ∑ _ : Fin (ϱ + 1), ϱ.factorial * (L * R) ^ ϱ * (L * ‖toLp 2 (V *ᵥ x)‖) := by
        have hLR : 0 ≤ L * R := (norm_nonneg _).trans (h_entry 0 0)
        exact Finset.sum_le_sum fun i _ ↦ mul_le_mul (norm_adjugate_apply_le h_entry a i)
          (h_image x i) (norm_nonneg _) (by positivity)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- **Coefficients of a combination of the moved frame, by the Bessel length.** Let the right
coset length of `y` for the Bessel subgroup `S` be at most `ℓ`, and let the moved frame vectors
`y⁻¹ f_l` have norm at most `R`. Then every coefficient of a combination `v = ∑ x_l y⁻¹ f_l` has
norm at most `(ϱ + 1) ϱ! (ℓ R) ^ ϱ ℓ ‖v‖`: some `s y` with `s ∈ S` has operator norm below `ℓ`. -/
theorem norm_apply_le_mul_norm_mulVec_of_rightCosetLength_le
    {y : unitaryGroupOf (splitGram ϱ T)} {ℓ R : ℝ}
    (hy : (besselS ϱ T).rightCosetLength y ≤ ℓ)
    (hR : ∀ l, ‖toLp 2 (⌜y⁻¹⌝.col (besselFrame l))‖ ≤ R) (x : Fin (ϱ + 1) → 𝕜)
    (a : Fin (ϱ + 1)) :
    ‖x a‖ ≤ (ϱ + 1) * (ϱ.factorial * (ℓ * R) ^ ϱ) *
      (ℓ * ‖toLp 2 (⌜y⁻¹⌝.submatrix id besselFrame *ᵥ x)‖) := by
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
