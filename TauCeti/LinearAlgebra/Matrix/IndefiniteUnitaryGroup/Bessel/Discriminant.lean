/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel
public import Mathlib.Analysis.Complex.Basic
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

/-!
# Nonnegativity of the Bessel frame discriminant

For the cross Gram matrix of a Bessel frame and its isometric image, the squared absolute
value of the determinant dominates the squared absolute value of the penultimate principal
minor times the square of the negative line's weight when that weight is nonnegative.
The difference is the weight times a sum of squares in the positive middle block. The adjugate
supplies the coordinates for this identity even when the cross Gram matrix or its minor is singular.

The discriminant and its sum-of-squares interpretation follow `New.Filling.map_termDisc_eq_norm`
in `New/Spanning/Unfolding/Terms.lean` of lsernau/grh-lean at `72fead1`.
-/

public section

open TauCeti

namespace Matrix

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ}

/-- The discriminant of a Bessel cross Gram `Z`: the Hermitian square of its determinant minus
`N²` times the Hermitian square of its penultimate principal minor. -/
def frameDiscr (Z : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) R) (N : R) : R :=
  let D := (Z.submatrix Fin.castSucc Fin.castSucc).det
  Z.det * star Z.det - N ^ 2 * (D * star D)

/-- Expand the frame discriminant in terms of its two determinant factors. -/
theorem frameDiscr_def (Z : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) R) (N : R) :
    Z.frameDiscr N = Z.det * star Z.det - N ^ 2 *
      ((Z.submatrix Fin.castSucc Fin.castSucc).det *
        star (Z.submatrix Fin.castSucc Fin.castSucc).det) := (rfl)

/-- A complex specialization preserving star reads the two Hermitian squares in the frame
discriminant as squared norms. The weight is read as a real number. -/
theorem map_frameDiscr_eq_ofReal (Z : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) R)
    {N : R} (hN : star N = N) (σ : R →+* ℂ) (hσ : ∀ x, σ (star x) = star (σ x)) :
    σ (Z.frameDiscr N) = ((‖σ Z.det‖ ^ 2 - (σ N).re ^ 2 *
      ‖σ (Z.submatrix Fin.castSucc Fin.castSucc).det‖ ^ 2 : ℝ) : ℂ) := by
  have hn : ((σ N).re : ℂ) = σ N := Complex.conj_eq_iff_re.mp (by
    simpa only [hN, Complex.star_def] using (hσ N).symm)
  simp only [frameDiscr_def, map_sub, map_mul, map_pow, hσ, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, hn]

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The split form on a vector with zero dual hyperbolic coordinates is the sum of its
middle coordinate squares with the negative line weighted by `-N`. -/
theorem star_dotProduct_splitGram_middleGram_mulVec_of_dual_eq_zero (N : R)
    (v : BesselIndex ϱ κ → R) (hv : ∀ a : Fin ϱ, v (.inr (.inr a)) = 0) :
    star v ⬝ᵥ (splitGram ϱ (middleGram N) *ᵥ v) =
      (∑ i : κ, star (v (.inr (.inl (.inl i)))) * v (.inr (.inl (.inl i)))) -
        N * (star (v (BesselIndex.z ϱ κ)) * v (BesselIndex.z ϱ κ)) := by
  classical
  have h (i : BesselIndex ϱ κ) : (splitGram ϱ (middleGram N) *ᵥ v) i =
      match i with
      | .inl a => v (.inr (.inr a))
      | .inr (.inl (.inl i)) => v (.inr (.inl (.inl i)))
      | .inr (.inl (.inr _)) => -N * v (BesselIndex.z ϱ κ)
      | .inr (.inr a) => v (.inl a) := by
    rcases i with a | ((i | ⟨⟩) | a) <;>
      simp [mulVec, dotProduct, Fintype.sum_sum_type, BesselIndex.z, Matrix.one_apply]
  simp [dotProduct, Fintype.sum_sum_type, h, hv, BesselIndex.z, sub_eq_add_neg]
  ring

/-- The discriminant of a Bessel frame and its isometric image is `N` times a sum of
Hermitian squares of the positive coordinates selected by the last column of the adjugate.
This identity also holds for singular cross Grams and for a zero negative-line weight. -/
theorem frameDiscr_frameGram_eq_sum (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
    {N : R} (hN : star N = N)
    (hγ : γᴴ * splitGram ϱ (middleGram N) * γ = splitGram ϱ (middleGram N)) :
    let Z := frameGram (middleGram N) γ
    let v := γ.submatrix id besselFrame *ᵥ Z.adjugate.col (Fin.last ϱ)
    Z.frameDiscr N = N * ∑ i : κ, star (v (.inr (.inl (.inl i)))) * v (.inr (.inl (.inl i))) := by
  classical
  intro Z v
  rw [frameDiscr_def]
  let D := (Z.submatrix Fin.castSucc Fin.castSucc).det
  let J := splitGram ϱ (middleGram (κ := κ) N)
  let F := γ.submatrix id (besselFrame (ϱ := ϱ) (κ := κ))
  let c := Z.adjugate.col (Fin.last ϱ)
  have hF : Fᴴ * J * F = frameGram (middleGram N) (1 : Matrix (BesselIndex ϱ κ) _ R) := by
    simp only [F, conjTranspose_submatrix]
    have hγ' : γᴴ * J * γ = J := hγ
    rw [← submatrix_id_id J, ← submatrix_mul _ _ _ _ _ Function.bijective_id,
      ← submatrix_mul _ _ _ _ _ Function.bijective_id, hγ']
    ext i j
    simp [J]
  -- Pairing the cofactor vector with the frame kills all but the last coordinate.
  have hZ (j : Fin (ϱ + 1)) : (J *ᵥ v) (besselFrame j) = (Z * Z.adjugate) j (Fin.last ϱ) := by
    dsimp only [v]
    rw [mulVec_mulVec, ← col_mul_eq_mulVec_col]
    have hf : J * γ.submatrix id besselFrame = (J * γ).submatrix id besselFrame := by
      rw [submatrix_mul _ _ _ _ _ Function.bijective_id, submatrix_id_id]
    rw [hf]
    simp only [col_apply, Matrix.mul_apply, submatrix_apply, id_eq, Z, frameGram_apply, J]
  have hdual (a : Fin ϱ) : v (.inr (.inr a)) = 0 := by
    simpa [J, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply, mul_adjugate,
      (Fin.castSucc_lt_last a).ne'] using hZ a.castSucc
  have hlast : -N * v (BesselIndex.z ϱ κ) = Z.det := by
    simpa [J, BesselIndex.z, mulVec, dotProduct, Fintype.sum_sum_type, mul_adjugate] using
      hZ (Fin.last ϱ)
  have hc : c (Fin.last ϱ) = D := adjugate_last_last_eq_det_submatrix_castSucc _
  have hv : v = F *ᵥ c := rfl
  have hform : star v ⬝ᵥ (J *ᵥ v) = -(N * (star D * D)) := by
    rw [hv, star_mulVec, mulVec_mulVec, dotProduct_mulVec, vecMul_vecMul,
      ← Matrix.mul_assoc, hF, ← dotProduct_mulVec, frameGram_one, middleGram_inr_inr,
      single_mulVec_eq, dotProduct_smul, dotProduct_single_one, Pi.star_apply, hc]
    ring
  have hmiddle := star_dotProduct_splitGram_middleGram_mulVec_of_dual_eq_zero N v hdual
  rw [hform] at hmiddle
  rw [← hlast, star_mul, star_neg, hN]
  linear_combination N * hmiddle

/-- For a nonnegative image of the negative-line weight, a star-preserving map into `ℂ`
sends the frame discriminant to a nonnegative real number. -/
theorem map_frameDiscr_frameGram_eq_ofReal (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
    {N : R} (hN : star N = N)
    (hγ : γᴴ * splitGram ϱ (middleGram N) * γ = splitGram ϱ (middleGram N))
    (σ : R →+* ℂ) (hσ : ∀ x, σ (star x) = star (σ x)) (hNσ : 0 ≤ (σ N).re) :
    ∃ t : ℝ, 0 ≤ t ∧ σ ((frameGram (middleGram N) γ).frameDiscr N) = (t : ℂ) := by
  have hn : ((σ N).re : ℂ) = σ N := Complex.conj_eq_iff_re.mp (by
    simpa only [hN, Complex.star_def] using (hσ N).symm)
  have h := congrArg σ (γ.frameDiscr_frameGram_eq_sum hN hγ)
  simp only [map_mul, map_sum, hσ, Complex.star_def, Complex.conj_mul'] at h
  rw [← hn] at h
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_sum, ← Complex.ofReal_mul] at h
  exact ⟨_, by positivity, h⟩

/-- If the Bessel frame discriminant is not zero, it is strictly positive at every
star-preserving complex embedding under which the negative-line weight is nonnegative,
and the cross Gram determinant is nonzero. -/
theorem frameDiscr_frameGram_eq_zero_or_forall_pos
    (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) {N : R} (hN : star N = N)
    (hγ : γᴴ * splitGram ϱ (middleGram N) * γ = splitGram ϱ (middleGram N)) :
    let Z := frameGram (middleGram N) γ
    Z.frameDiscr N = 0 ∨
      ∀ (σ : R →+* ℂ), Function.Injective σ → (∀ x, σ (star x) = star (σ x)) →
        0 ≤ (σ N).re → 0 < (σ (Z.frameDiscr N)).re ∧ Z.det ≠ 0 := by
  intro Z
  by_cases hδ : Z.frameDiscr N = 0
  · exact Or.inl hδ
  · refine Or.inr fun σ hinj hσ hNσ ↦ ?_
    obtain ⟨t, ht, he⟩ := γ.map_frameDiscr_frameGram_eq_ofReal hN hγ σ hσ hNσ
    have hne : σ (Z.frameDiscr N) ≠ 0 := fun h ↦ hδ (hinj (h.trans (map_zero σ).symm))
    have hpos : 0 < (σ (Z.frameDiscr N)).re := by
      rw [he] at hne ⊢
      simpa only [Complex.ofReal_re] using ht.lt_of_ne' (fun h ↦ hne (by simp [h]))
    refine ⟨hpos, fun hz ↦ ?_⟩
    rw [Z.map_frameDiscr_eq_ofReal hN σ hσ, Complex.ofReal_re, hz, map_zero, norm_zero,
      zero_pow (by decide : 2 ≠ 0), zero_sub] at hpos
    exact hpos.not_ge (neg_nonpos.mpr (by positivity))

end Matrix
