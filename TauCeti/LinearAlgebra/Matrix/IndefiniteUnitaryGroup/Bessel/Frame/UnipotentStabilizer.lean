/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic

/-!
# Unipotent Bessel elements with a fixed frame translate

Let `U` be the unipotent Bessel group of the split form `J` of `T`, let `f = (e₀, …, e_{ϱ-1}, z)`
be the standard frame and let `δ` be a matrix whose frame Gram matrix `Z = (J δ)(f, f)` is
invertible. An element `w ∈ U` that fixes the columns `δ f` is `1`
(`TauCeti.eq_one_of_mul_frameColumns_eq_of_isUnit_det_frameGram`); in particular `w = 1` when
`w δ = δ p` for a matrix `p` fixing the frame
(`TauCeti.eq_one_of_mul_eq_mul_of_isUnit_det_frameGram`). Both rest on the rigidity of `U`: an
element of `U` fixing vectors whose coordinates along `e*₀, …, e*_{ϱ-1}` form the identity matrix
is `1` (`TauCeti.eq_one_of_mem_besselU_of_mul_eq`).

Over a field with involution, for `T = middleGram N = diag(1_κ, -N)` with `star N = N` and
`diag(1_κ, N)` anisotropic, an isometry `γ` with nonzero frame discriminant has invertible frame
Gram matrix (`TauCeti.besselFrameDiscriminant_eq_zero_of_det_eq_zero`), and the frame Gram matrix
of `γ⁻¹` is the conjugate transpose of that of `γ`
(`Matrix.frameGram_eq_conjTranspose_of_mul_eq_one`), so the theorems apply to `δ = γ⁻¹`.

## References

* `New.Filling.eq_one_of_mem_besselU_of_fix` (`src/Lib/Adelic/Witt/WittTheorem.lean`) and
  `New.Filling.eq_one_of_mul_eq_mul_of_termDisc_ne_zero`
  (`src/New/Spanning/RemainingTerms/Size.lean`) of leanprover-community/riemann-hypothesis at
  `bc0e48a9c6` (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, Copyright
  2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean).
-/

public section

open Matrix

namespace TauCeti

variable {R : Type*} {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

section Ring

variable [Ring R]

/-- The matrices on the Bessel index. -/
local notation "MB" => Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R

/-- If `y B = B` and the rows of `B` at the `e*_c` form the identity matrix, then a row of `y` that
agrees with that of `1` outside the columns `e*_c` agrees with it everywhere. -/
private theorem apply_eq_one_apply_of_mul_eq {y : MB} {B : Matrix (BesselIndex ϱ κ) (Fin ϱ) R}
    (hfix : y * B = B) (hB : ∀ a b, B (.inr (.inr a)) b = (1 : Matrix (Fin ϱ) (Fin ϱ) R) a b)
    {i : BesselIndex ϱ κ} (hl : ∀ c, y i (.inl c) = (1 : MB) i (.inl c))
    (hm : ∀ m, y i (.inr (.inl m)) = (1 : MB) i (.inr (.inl m))) (j : BesselIndex ϱ κ) :
    y i j = (1 : MB) i j := by
  rcases j with c | m | b
  · exact hl c
  · exact hm m
  have h0 : ((y - 1 : MB) * B) i b = 0 := by
    rw [Matrix.sub_mul, hfix, Matrix.one_mul, sub_self, Matrix.zero_apply]
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.sub_apply, hl, hm, sub_self,
    zero_mul, Finset.sum_const_zero, zero_add, hB, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h0
  exact sub_eq_zero.1 h0

end Ring

variable [CommRing R] [StarRing R] {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R}

/-- The matrices on the Bessel index. -/
local notation "MB" => Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R

/-- The matrix of the standard frame columns `f = (e₀, …, e_{ϱ-1}, z)`. -/
local notation "E" => Matrix.submatrix (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
  (Equiv.refl _) (besselFrame (ϱ := ϱ) (κ := κ))

/-- **Rigidity of the unipotent Bessel group.** An element `y` of `U` that fixes the columns of
`B`, whose rows at `e*_0, …, e*_{ϱ-1}` form the identity matrix, is `1`. -/
theorem eq_one_of_mem_besselU_of_mul_eq {y : unitaryGroupOf (splitGram ϱ T)}
    (hy : y ∈ besselU ϱ T) {B : Matrix (BesselIndex ϱ κ) (Fin ϱ) R}
    (hfix : ((y : GL (BesselIndex ϱ κ) R) : MB) * B = B)
    (hB : ∀ a b, B (.inr (.inr a)) b = (1 : Matrix (Fin ϱ) (Fin ϱ) R) a b) : y = 1 := by
  have hU := (mem_besselU_iff_forall_le ϱ T).1 hy
  -- The rows `inr r` agree with those of `1` outside the columns `e*_c`, as `U` is unitriangular.
  have h_inr (r : (κ ⊕ Unit) ⊕ Fin ϱ) (j : BesselIndex ϱ κ) :
      ((y : GL (BesselIndex ϱ κ) R) : MB) (.inr r) j = (1 : MB) (.inr r) j :=
    apply_eq_one_apply_of_mul_eq hfix hB
      (fun c ↦ hU _ _ (by rcases r with m | a <;> simp; omega))
      (fun m ↦ hU _ _ (by rcases r with m' | a <;> simp; omega)) j
  -- The rows `e_a` follow from the isometry equation at the row `e*_a`.
  have h_inl (a : Fin ϱ) (j : BesselIndex ϱ κ) :
      ((y : GL (BesselIndex ϱ κ) R) : MB) (.inl a) j = (1 : MB) (.inl a) j := by
    have h_off (l : BesselIndex ϱ κ) (hl : ∀ b, l ≠ .inr (.inr b)) :
        ((y : GL (BesselIndex ϱ κ) R) : MB) (.inl a) l = (1 : MB) (.inl a) l := by
      have h_iso := congrFun₂ (mem_unitaryGroupOf_iff.1 y.property) (.inr (.inr a)) l
      rw [Matrix.mul_assoc, splitGram_apply_eStar] at h_iso
      have hl' : ∀ c : Fin ϱ, (Sum.inr (Sum.inr c) : BesselIndex ϱ κ) ≠ l := fun c h ↦ hl c h.symm
      rw [← h_iso, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [Matrix.star_apply, h_inr, splitGram_mul_apply_inl, splitGram_mul_apply_eStar]
      simp [Matrix.one_apply, hl']
    exact apply_eq_one_apply_of_mul_eq hfix hB (fun c ↦ h_off _ (by simp))
      (fun m ↦ h_off _ (by simp)) j
  refine Subtype.ext (Units.ext ?_)
  ext (a | r) j
  · exact h_inl a j
  · exact h_inr r j

/-- Let `w ∈ U` fix the columns `δ f` of the image of the standard frame under a matrix `δ` whose
frame Gram matrix is invertible. Then `w = 1`. -/
theorem eq_one_of_mul_frameColumns_eq_of_isUnit_det_frameGram {w : unitaryGroupOf (splitGram ϱ T)}
    (hw : w ∈ besselU ϱ T) {δ : MB} (hfix : ((w : GL (BesselIndex ϱ κ) R) : MB) * (δ * E) = δ * E)
    (hdet : IsUnit (frameGram T δ).det) : w = 1 := by
  -- `w` also fixes the first `ϱ` columns of `δ f Z⁻¹`, whose rows at the `e*_a` form the identity
  -- matrix, as the rows of `δ f` at the `e*_a` are the first `ϱ` rows of `Z`.
  have hZ (a : Fin ϱ) (c : Fin (ϱ + 1)) :
      (δ * E) (.inr (.inr a)) c = frameGram T δ a.castSucc c := by
    rw [Matrix.mul_submatrix_one, frameGram_apply_castSucc]
    simp
  refine eq_one_of_mem_besselU_of_mul_eq hw
    (B := δ * E * (frameGram T δ)⁻¹.submatrix id Fin.castSucc) ?_ fun a b ↦ ?_
  · rw [← Matrix.mul_assoc, hfix]
  · simp only [Matrix.mul_apply, submatrix_apply, id, hZ]
    rw [← Matrix.mul_apply, mul_nonsing_inv _ hdet, Matrix.one_apply, Matrix.one_apply]
    simp only [Fin.castSucc_inj]

/-- Let `w ∈ U`, let `p` be a matrix fixing the standard frame, and let `δ` be a matrix with
invertible frame Gram matrix. If `w δ = δ p`, then `w = 1`. -/
theorem eq_one_of_mul_eq_mul_of_isUnit_det_frameGram {w : unitaryGroupOf (splitGram ϱ T)}
    (hw : w ∈ besselU ϱ T) {p δ : MB} (hp : p * E = E)
    (h_conj : ((w : GL (BesselIndex ϱ κ) R) : MB) * δ = δ * p)
    (hdet : IsUnit (frameGram T δ).det) : w = 1 :=
  eq_one_of_mul_frameColumns_eq_of_isUnit_det_frameGram hw
    (by rw [← Matrix.mul_assoc, h_conj, Matrix.mul_assoc, hp]) hdet

end TauCeti
