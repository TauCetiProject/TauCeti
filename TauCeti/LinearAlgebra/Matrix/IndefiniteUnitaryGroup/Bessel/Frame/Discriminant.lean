/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.FramePerp
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# The frame discriminant as a norm

Let `J = splitGram ϱ (middleGram N)` be the split form of `ϱ` hyperbolic planes and the middle
block `diag(1_κ, -N)`, with frame `f = (e₀, …, e_{ϱ-1}, z)`, let `γ` preserve `J`, and let
`Z = frameGram (middleGram N) γ` be the matrix of the products `h(f_a, γ f_b)`. If `Z c` is
`(0, …, 0, c')`, the vector `y = γ f c` has no `e*`-coordinates, and its part `y₀` in the
summand `X₀ = K^κ` satisfies the norm identity
`N ⟨y₀, y₀⟩ = c' * star c' - N² * c_z * star c_z`. Taking for `c` the last column of the adjugate
of `Z` writes the frame discriminant `|det Z|² - N² |D_ϱ|²` (`TauCeti.besselFrameDiscriminant`,
where `D_ϱ` is the leading principal minor of order `ϱ`) as `N` times the norm of a vector of
`X₀`.

Let `z⁺` be the basis vector of `κ ⊕ Unit` at `.inr ()`, so that `X₀ ⊥ K z⁺` carries the form
`diag(1_κ, N) = middleGram (-N)` and `z⁺` has norm `N`. When this form is anisotropic (as over a
CM field for a positive rational `N`), `N` is left-regular and the split form is nondegenerate.
It follows, over any commutative ring with involution and for self-adjoint `N`, that the frame
discriminant vanishes when `Z` is singular, and, over an integral domain, that it vanishes exactly
when the spans of `f` and of `γ f` meet in a nonzero vector. That a nonzero discriminant makes the
spans disjoint is `TauCeti.disjoint_range_besselFrameMatrix` with
`TauCeti.det_besselFramePairGram_ne_zero_iff`.

## Main results

* `TauCeti.mul_star_dotProduct_eq_of_frameGram_mulVec_eq_single`: the norm identity.
* `TauCeti.besselFrameDiscriminant_eq_mul_star_dotProduct`: the frame discriminant is
  `N ⟨y₀, y₀⟩` for the vector `y = γ f c` given by the last column `c` of the adjugate of `Z`.
* `TauCeti.besselFrameDiscriminant_eq_zero_of_det_eq_zero`: the frame discriminant vanishes when
  `Z` is singular.
* `TauCeti.besselFrameDiscriminant_eq_zero_iff_not_disjoint`: the frame discriminant vanishes
  exactly when the spans of `f` and `γ f` meet in a nonzero vector.
* `TauCeti.exists_besselFrameMatrix_mulVec_eq_of_frameGram_mulVec_eq_zero`: if `Z y = 0`, then
  `γ f y` lies in the span of `f`.

## References

Adapted from `New.Filling.mul_dotProduct_comp_indexX₀_eq_sub`, `New.Filling.map_termDisc_eq_norm`
and `New.Filling.termDisc_eq_zero_of_det_eq_zero` (`src/New/Spanning/Unfolding/Terms.lean`), and
`New.Filling.termDisc_eq_zero_iff_exists`, `New.Filling.termDisc_eq_zero_of_inf_ne_bot`
(`src/New/Spanning/Unfolding/Link.lean`) in
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0, Copyright
2026 Anthropic, PBC), which descends from lsernau/grh-lean; the last result is adapted from part
of the proof of `New.Filling.CharsAgree.leadingMinor_ne_zero`
(`src/New/Spanning/Unfolding/Climbing.lean`) at the same commit. There these are stated for the
rational points of the unitary group over a CM field, and the vanishing on singular `Z` is read off
at an infinite place; here the positivity is the anisotropy of `diag(1_κ, N)`.
-/

public section

open Matrix

namespace TauCeti

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

section CommRing

variable {K : Type*} [CommRing K] [StarRing K]

section NormIdentity

variable {N : K} {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K}

/-- **The norm identity.** Let `γ` preserve the split form `J` of `diag(1_κ, -N)` with `N`
self-adjoint, and let `Z c = (0, …, 0, c')` for the frame Gram matrix `Z` of `γ`. Then the part
`y₀` in `X₀` of `y = γ f c` satisfies `N ⟨y₀, y₀⟩ = c' * star c' - N² * c_z * star c_z`, where
`c_z` is the last coefficient of `c`. -/
theorem mul_star_dotProduct_eq_of_frameGram_mulVec_eq_single (hN : star N = N)
    (hγ : γᴴ * splitGram ϱ (middleGram N) * γ = splitGram ϱ (middleGram N))
    {c : Fin (ϱ + 1) → K} {c' : K}
    (hc : frameGram (middleGram N) γ *ᵥ c = Pi.single (Fin.last ϱ) c') :
    let y := γ *ᵥ (besselFrameMatrix *ᵥ c)
    N * (star (fun i : κ ↦ y (.inr (.inl (.inl i)))) ⬝ᵥ (fun i : κ ↦ y (.inr (.inl (.inl i))))) =
      c' * star c' - N ^ 2 * (c (Fin.last ϱ) * star (c (Fin.last ϱ))) := by
  intro y
  set J := splitGram ϱ (middleGram (κ := κ) N)
  have h_entry (a : Fin (ϱ + 1)) :
      (J *ᵥ y) (besselFrame a) = (Pi.single (Fin.last ϱ) c' : Fin (ϱ + 1) → K) a := by
    rw [← frameGram_mulVec_apply, hc]
  have h_eStar := apply_eStar_eq_zero_of_frameGram_mulVec_eq_single (middleGram N) hc
  have h_z : -(N * y (BesselIndex.z ϱ κ)) = c' := by
    simpa [J, mulVec, dotProduct, Fintype.sum_sum_type, BesselIndex.z] using h_entry (Fin.last ϱ)
  -- `γ` preserves the norm of `f c`, which is `-N * star c_z * c_z`.
  have h_form : star y ⬝ᵥ J *ᵥ y = -(N * (star (c (Fin.last ϱ)) * c (Fin.last ϱ))) := by
    rw [← star_dotProduct_conjTranspose_mul_mul_mulVec, hγ,
      ← star_dotProduct_conjTranspose_mul_mul_mulVec, besselFrameMatrix_selfGram]
    simp [dotProduct, mulVec, Matrix.single_apply, ite_and, mul_ite]
    ring
  rw [star_dotProduct_splitGram_middleGram_mulVec_of_apply_eStar_eq_zero h_eStar] at h_form
  rw [← h_z, star_neg, star_mul', hN]
  linear_combination N * h_form

/-- **The frame discriminant is `N` times a norm.** Let `γ` preserve the split form of
`diag(1_κ, -N)` with `N` self-adjoint, let `c = cramer Z e_ϱ` be the solution of
`Z c = (0, …, 0, det Z)` given by Cramer's rule for the frame Gram matrix `Z` of `γ` (the last
column of the adjugate of `Z`), and let `y₀` be the part in `X₀` of `y = γ f c`. Then
`besselFrameDiscriminant N γ = N ⟨y₀, y₀⟩`. -/
theorem besselFrameDiscriminant_eq_mul_star_dotProduct (hN : star N = N)
    (hγ : γᴴ * splitGram ϱ (middleGram N) * γ = splitGram ϱ (middleGram N)) :
    let y := γ *ᵥ (besselFrameMatrix *ᵥ
      cramer (frameGram (middleGram N) γ) (Pi.single (Fin.last ϱ) 1))
    besselFrameDiscriminant N γ = N * (star (fun i : κ ↦ y (.inr (.inl (.inl i)))) ⬝ᵥ
      (fun i : κ ↦ y (.inr (.inl (.inl i))))) := by
  intro y
  set Z := frameGram (middleGram N) γ
  have hc : Z *ᵥ cramer Z (Pi.single (Fin.last ϱ) 1) = Pi.single (Fin.last ϱ) Z.det := by
    rw [mulVec_cramer, ← Pi.single_smul', smul_eq_mul, mul_one]
  rw [mul_star_dotProduct_eq_of_frameGram_mulVec_eq_single hN hγ hc, cramer_eq_adjugate_mulVec,
    mulVec_single_one, col_apply, adjugate_last_last_eq_det_submatrix_castSucc,
    besselFrameDiscriminant_def]

end NormIdentity

section Anisotropic

variable {N : K} {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K}

/-- If `diag(1_κ, N)` is anisotropic and `N ⟨y₀, y₀⟩ + N² * t * star t = 0`, then `y₀ = 0` and
`t = 0`. -/
private theorem eq_zero_of_mul_add_eq_zero
    (hpos : ∀ v : κ ⊕ Unit → K, star v ⬝ᵥ middleGram (-N) *ᵥ v = 0 → v = 0)
    {y₀ : κ → K} {t : K} (h : N * (star y₀ ⬝ᵥ y₀) + N ^ 2 * (t * star t) = 0) :
    y₀ = 0 ∧ t = 0 := by
  have h' : star y₀ ⬝ᵥ y₀ + N * (star t * t) = 0 :=
    isLeftRegular_of_anisotropic_middleGram_neg hpos (by linear_combination h)
  have hv := hpos (Sum.elim y₀ fun _ ↦ t) (by
    rw [← h']
    simp [mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
    ring)
  exact ⟨funext fun i ↦ congr_fun hv (.inl i), congr_fun hv (.inr ())⟩

/-- Let `diag(1_κ, N)` be anisotropic and let `γ` preserve the split form of `diag(1_κ, -N)`. If
`Z y = 0` for the frame Gram matrix `Z` of `γ`, then `γ f y` is a combination `f x` of the frame
`f = (e₀, …, e_{ϱ-1}, z)`. -/
theorem exists_besselFrameMatrix_mulVec_eq_of_frameGram_mulVec_eq_zero
    (hpos : ∀ v : κ ⊕ Unit → K, star v ⬝ᵥ middleGram (-N) *ᵥ v = 0 → v = 0)
    (hγ : γᴴ * splitGram ϱ (middleGram N) * γ = splitGram ϱ (middleGram N))
    {y : Fin (ϱ + 1) → K} (hZ : frameGram (middleGram N) γ *ᵥ y = 0) :
    ∃ x, besselFrameMatrix *ᵥ x = γ *ᵥ (besselFrameMatrix *ᵥ y) := by
  have hZ' : frameGram (middleGram N) γ *ᵥ y = Pi.single (Fin.last ϱ) 0 := by
    rw [hZ, Pi.single_zero]
  have he := apply_eStar_eq_zero_of_frameGram_mulVec_eq_single (middleGram N) hZ'
  obtain ⟨w, hw⟩ : ∃ w, γ *ᵥ (besselFrameMatrix *ᵥ y) = w := ⟨_, rfl⟩
  rw [hw] at he
  -- The last row of `Z y = 0` is `-N w_z = 0`, so `w` has no `z`-coordinate.
  have hz : w (BesselIndex.z ϱ κ) = 0 := by
    have hJz (v : BesselIndex ϱ κ → K) :
        (splitGram ϱ (middleGram N) *ᵥ v) (besselFrame (Fin.last ϱ)) =
          -(N * v (BesselIndex.z ϱ κ)) := by
      simp [mulVec, dotProduct, Fintype.sum_sum_type, BesselIndex.z]
    have h := frameGram_mulVec_apply (middleGram N) γ y (Fin.last ϱ)
    rw [hZ, Pi.zero_apply, hw, hJz, zero_eq_neg] at h
    exact isLeftRegular_of_anisotropic_middleGram_neg hpos (h.trans (mul_zero N).symm)
  -- The norm of `w` is that of `f y`, so `⟨w₀, w₀⟩ + N * star y_z * y_z = 0` and `w₀ = 0`.
  have hnorm : star w ⬝ᵥ splitGram ϱ (middleGram N) *ᵥ w =
      star (besselFrameMatrix (κ := κ) *ᵥ y) ⬝ᵥ splitGram ϱ (middleGram N) *ᵥ
        (besselFrameMatrix *ᵥ y) := by
    rw [← hw, ← star_dotProduct_conjTranspose_mul_mul_mulVec, hγ]
  rw [star_dotProduct_splitGram_middleGram_mulVec_of_apply_eStar_eq_zero he, hz,
    besselFrameMatrix_eq_submatrix, star_mulVec_dotProduct_splitGram_mulVec_besselFrame] at hnorm
  have hw₀ := (eq_zero_of_mul_add_eq_zero hpos (t := y (Fin.last ϱ))
    (by linear_combination N * hnorm)).1
  exact ⟨w ∘ besselFrame,
    (besselFrameMatrix_mulVec_comp_besselFrame he fun i ↦ congr_fun hw₀ i).trans hw.symm⟩

/-- If the form `diag(1_κ, N)` of the positive space is anisotropic, `N` is self-adjoint and `γ`
preserves the split form of `diag(1_κ, -N)`, then the frame discriminant of `γ` vanishes when the
frame Gram matrix of `γ` is singular. -/
theorem besselFrameDiscriminant_eq_zero_of_det_eq_zero (hN : star N = N)
    (hpos : ∀ v : κ ⊕ Unit → K, star v ⬝ᵥ middleGram (-N) *ᵥ v = 0 → v = 0)
    (hγ : γᴴ * splitGram ϱ (middleGram N) * γ = splitGram ϱ (middleGram N))
    (hZ : (frameGram (middleGram N) γ).det = 0) :
    besselFrameDiscriminant N γ = 0 := by
  have h := besselFrameDiscriminant_eq_mul_star_dotProduct hN hγ
  set d := ((frameGram (middleGram N) γ).submatrix Fin.castSucc Fin.castSucc).det
  have h_def : besselFrameDiscriminant N γ = -(N ^ 2 * (d * star d)) := by
    rw [besselFrameDiscriminant_def, hZ]
    ring
  have hd : d = 0 := (eq_zero_of_mul_add_eq_zero hpos (by rw [← h, h_def]; ring)).2
  rw [h_def, hd]
  ring

/-- **The frame discriminant vanishes exactly on meeting spans.** Over an integral domain with
involution, let `diag(1_κ, N)` be anisotropic, `N` self-adjoint, and let `γ` preserve the split
form of `diag(1_κ, -N)`. Then `besselFrameDiscriminant N γ = 0` if and only if the span of the
frame `f = (e₀, …, e_{ϱ-1}, z)` and the span of `γ f` meet in a nonzero vector. -/
theorem besselFrameDiscriminant_eq_zero_iff_not_disjoint [IsDomain K] (hN : star N = N)
    (hpos : ∀ v : κ ⊕ Unit → K, star v ⬝ᵥ middleGram (-N) *ᵥ v = 0 → v = 0)
    (hγ : γᴴ * splitGram ϱ (middleGram N) * γ = splitGram ϱ (middleGram N)) :
    besselFrameDiscriminant N γ = 0 ↔
      ¬ Disjoint (besselFrameMatrix (ϱ := ϱ) (κ := κ) (K := K)).mulVecLin.range
        (γ * besselFrameMatrix).mulVecLin.range := by
  refine ⟨fun hdisc hdisj ↦ ?_, fun h ↦ by_contra fun hdisc ↦ h
    (disjoint_range_besselFrameMatrix γ ((det_besselFramePairGram_ne_zero_iff hN hγ).2 hdisc))⟩
  set Z := frameGram (middleGram N) γ
  -- A nonzero `c` with `Z c = (0, …, 0, c')` whose vector `γ f c` has no part in `X₀`.
  obtain ⟨c, c', hc0, hc, hy₀⟩ : ∃ (c : Fin (ϱ + 1) → K) (c' : K), c ≠ 0 ∧
      Z *ᵥ c = Pi.single (Fin.last ϱ) c' ∧
      ∀ i : κ, (γ *ᵥ (besselFrameMatrix *ᵥ c)) (.inr (.inl (.inl i))) = 0 := by
    by_cases hZ : Z.det = 0
    · obtain ⟨c, hc0, hc⟩ := exists_mulVec_eq_zero_iff.2 hZ
      have hc' : Z *ᵥ c = Pi.single (Fin.last ϱ) 0 := by rw [hc, Pi.single_zero]
      have h := mul_star_dotProduct_eq_of_frameGram_mulVec_eq_single hN hγ hc'
      refine ⟨c, 0, hc0, hc', fun i ↦ congr_fun (eq_zero_of_mul_add_eq_zero hpos
        (t := c (Fin.last ϱ)) (by rw [h]; ring)).1 i⟩
    · set c := cramer Z (Pi.single (Fin.last ϱ) 1)
      have hc : Z *ᵥ c = Pi.single (Fin.last ϱ) Z.det := by
        rw [mulVec_cramer, ← Pi.single_smul', smul_eq_mul, mul_one]
      have h := besselFrameDiscriminant_eq_mul_star_dotProduct hN hγ
      rw [hdisc] at h
      refine ⟨c, Z.det, fun h0 ↦ hZ ?_, hc, fun i ↦ congr_fun (eq_zero_of_mul_add_eq_zero hpos
        (t := 0) (by rw [← h]; ring)).1 i⟩
      simpa [h0] using (congr_fun hc (Fin.last ϱ)).symm
  set y := γ *ᵥ (besselFrameMatrix *ᵥ c)
  have hy : y ≠ 0 := fun h0 ↦ hc0 <| funext fun b ↦ by
    have h := congr_fun (mulVec_injective_of_conjTranspose_mul_splitGram_middleGram_mul_eq
      (isLeftRegular_of_anisotropic_middleGram_neg hpos) hγ (h0.trans (mulVec_zero γ).symm))
      (besselFrame b)
    rwa [besselFrameMatrix_mulVec_apply_besselFrame] at h
  refine hy (Submodule.disjoint_def.1 hdisj y ⟨y ∘ besselFrame,
    besselFrameMatrix_mulVec_comp_besselFrame
      (apply_eStar_eq_zero_of_frameGram_mulVec_eq_single (middleGram N) hc) hy₀⟩ ⟨c, ?_⟩)
  rw [mulVecLin_apply, ← mulVec_mulVec]

end Anisotropic

end CommRing

end TauCeti
