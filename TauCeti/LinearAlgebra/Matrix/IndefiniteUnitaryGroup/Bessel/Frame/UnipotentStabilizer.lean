/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic

/-!
# Unipotent Bessel elements with a fixed frame translate

Let `U` be the unipotent Bessel group of the split form `J` of `T`, and let `δ` be a matrix whose
frame Gram matrix `Z = (J δ)(f, f)` is invertible, `f = (e₀, …, e_{ϱ-1}, z)` the standard frame. If
`w ∈ U` and an isometry `p` fixing the frame satisfy `w δ = δ p`, then `w = 1`
(`TauCeti.eq_one_of_mul_eq_mul_of_isUnit_det_frameGram`). The reason is that `w` fixes the columns
of `δ f Z⁻¹` at `e₀, …, e_{ϱ-1}`, whose coordinates along `e*₀, …, e*_{ϱ-1}` form the identity
matrix, and an element of `U` fixing such vectors is `1`
(`TauCeti.eq_one_of_mem_besselU_of_mul_eq`).

For an isometry `γ` of a hermitian `J` the frame Gram matrix of `γ⁻¹` is the conjugate transpose of
that of `γ` (`Matrix.frameGram_eq_conjTranspose_of_mul_eq_one`). With the vanishing of the frame
discriminant on singular frame Gram matrices
(`TauCeti.besselFrameDiscriminant_eq_zero_of_det_eq_zero`) this gives the case `δ = γ⁻¹` of an
isometry `γ` with nonzero frame discriminant.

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

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R}

/-- The matrices on the Bessel index. -/
local notation "MB" => Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R

omit [StarRing R] in
/-- If `y B = B` and the rows of `B` at the `e*_c` form the identity matrix, then a row of `y` that
agrees with that of `1` outside the columns `e*_c` agrees with it everywhere. -/
theorem apply_eq_one_apply_of_mul_eq {y : MB} {B : Matrix (BesselIndex ϱ κ) (Fin ϱ) R}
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

/-- Let `w ∈ U` and `p` fix the frame, with `w δ = δ p`, and let the frame Gram matrix `Z` of `δ` be
invertible. Then `w = 1`: `w` fixes the vectors `δ f Z⁻¹` (restricted to the first `ϱ` columns),
whose coordinates along the `e*_a` form the identity matrix (source
`eq_one_of_mul_eq_mul_of_termDisc_ne_zero`, matrix part). -/
theorem eq_one_of_mul_eq_mul_of_isUnit_det_frameGram {p w : unitaryGroupOf (splitGram ϱ T)}
    (hp : p ∈ frameFixingSubgroup ϱ T) (hw : w ∈ besselU ϱ T) {δ : MB}
    (h_conj : ((w : GL (BesselIndex ϱ κ) R) : MB) * δ = δ * ((p : GL (BesselIndex ϱ κ) R) : MB))
    (hdet : IsUnit (frameGram T δ).det) : w = 1 := by
  set F : Matrix (BesselIndex ϱ κ) (Fin (ϱ + 1)) R :=
    δ * (1 : MB).submatrix (Equiv.refl _) besselFrame with hF_def
  have hF : ((w : GL (BesselIndex ϱ κ) R) : MB) * F = F := by
    rw [hF_def, ← Matrix.mul_assoc, h_conj, Matrix.mul_assoc,
      mem_frameFixingSubgroup_iff_mul_frameColumns.1 hp]
  have hZ (a : Fin ϱ) (c : Fin (ϱ + 1)) : F (.inr (.inr a)) c = frameGram T δ a.castSucc c := by
    rw [hF_def, Matrix.mul_submatrix_one, frameGram_apply, besselFrame_castSucc,
      splitGram_mul_apply_inl]
    rfl
  refine eq_one_of_mem_besselU_of_mul_eq hw
    (B := F * (frameGram T δ)⁻¹.submatrix id Fin.castSucc) ?_ fun a b ↦ ?_
  · rw [← Matrix.mul_assoc, hF]
  · simp only [Matrix.mul_apply, submatrix_apply, id, hZ]
    rw [← Matrix.mul_apply, mul_nonsing_inv _ hdet, Matrix.one_apply, Matrix.one_apply]
    simp only [Fin.castSucc_inj]

end TauCeti

namespace Matrix

open TauCeti

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R}

/-- The matrices on the Bessel index. -/
local notation "MB" => Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R

/-- If `γ` preserves the hermitian split form and `γ δ = 1`, then the frame Gram matrix of `δ` is
the conjugate transpose of that of `γ`. -/
theorem frameGram_eq_conjTranspose_of_mul_eq_one (hT : (splitGram ϱ T).IsHermitian) {γ δ : MB}
    (hγ : γᴴ * splitGram ϱ T * γ = splitGram ϱ T) (hδ : γ * δ = 1) :
    frameGram T δ = (frameGram T γ)ᴴ := by
  have h : splitGram ϱ T * δ = (splitGram ϱ T * γ)ᴴ := by
    rw [conjTranspose_mul, hT.eq]
    nth_rw 1 [← hγ]
    rw [Matrix.mul_assoc, hδ, Matrix.mul_one]
  ext a b
  rw [frameGram_apply, h, conjTranspose_apply, conjTranspose_apply, frameGram_apply]

end Matrix
