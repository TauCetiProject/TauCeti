/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.FramePerp
public import TauCeti.LinearAlgebra.SesquilinearForm.Link
import TauCeti.LinearAlgebra.Matrix.Lagrangian
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic

/-!
# The link of a Bessel translate

Let `A` be the span of the isotropic frame vectors `e₀, …, e_{ϱ-1}` (the frame without its last
vector `z`), for the split form with any middle block `T`; the Bessel case is
`T = middleGram N = diag(1, …, 1, -N)`. A vector is orthogonal to `A` exactly when its
`e*`-coordinates vanish, and then its middle block is its class in the reduction `A^⊥/A`. The
**link** of a translate `γ` is the module of pairs `(class of t, class of γ⁻¹ t)` for `t`
orthogonal to `A` and to `γ A`, each pair written as one function on two copies of the middle
coordinates `κ ⊕ Unit`.

## Main definitions

* `TauCeti.besselLinkMatrix`: the matrix of `t ↦ (middle t, middle (γ⁻¹ t))`.
* `TauCeti.besselLink`: the link, the image under the link matrix of the vectors orthogonal to the
  isotropic frames of `γ` (`TauCeti.besselIsotropicFramePerp`).

## Main results

* `TauCeti.mem_besselLink_iff`, `TauCeti.mem_besselLink_iff_exists`: membership in the link, the
  second in coordinates for a translate in the unitary group of the split form.
* `TauCeti.besselLink_eq_map_isometryLink`: over a field, the link of such a translate is the link
  `LinearMap.isometryLink` of `γ⁻¹` on the reduction `A^⊥/A`, with each pair written as one
  function.

Adapted from `New.linkMatrix`, `New.link` (`src/New/Spanning/Bessel/Basic.lean`) and
`New.mem_link` (`src/New/Spanning/Unfolding/Link.lean`) in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207),
which also descends to
https://github.com/leanprover-community/riemann-hypothesis (Apache 2.0, Copyright 2026 Anthropic,
PBC).
-/

public section

open Matrix

namespace TauCeti

variable {κ : Type*} [DecidableEq κ] [Fintype κ] {ϱ : ℕ}

section LinkMatrix

variable {K : Type*} [Semiring K]

/-- The matrix of the map `t ↦ (middle t, middle (g⁻¹ t))`, sending a vector to the pair of its
middle coordinates and those of `g⁻¹ t`. -/
def besselLinkMatrix (g : GL (BesselIndex ϱ κ) K) :
    Matrix ((κ ⊕ Unit) ⊕ (κ ⊕ Unit)) (BesselIndex ϱ κ) K :=
  fromRows
    ((1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix
      (fun c ↦ Sum.inr (Sum.inl c)) id)
    ((↑g⁻¹ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix
      (fun c ↦ Sum.inr (Sum.inl c)) id)

/-- The link matrix consists of the middle rows of `1` and the middle rows of `g⁻¹`. -/
theorem besselLinkMatrix_def (g : GL (BesselIndex ϱ κ) K) :
    besselLinkMatrix g =
      fromRows
        ((1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix
          (fun c ↦ Sum.inr (Sum.inl c)) id)
        ((↑g⁻¹ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix
          (fun c ↦ Sum.inr (Sum.inl c)) id) := (rfl)

/-- The link matrix sends `t` to the pair of the middle coordinates of `t` and of `g⁻¹ t`. -/
@[simp] theorem besselLinkMatrix_mulVec (g : GL (BesselIndex ϱ κ) K) (t : BesselIndex ϱ κ → K) :
    besselLinkMatrix g *ᵥ t =
      Sum.elim (fun c ↦ t (Sum.inr (Sum.inl c)))
        (fun c ↦ ((↑g⁻¹ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) *ᵥ t)
          (Sum.inr (Sum.inl c))) := by
  rw [besselLinkMatrix_def, fromRows_mulVec, submatrix_id_mulVec, submatrix_id_mulVec, one_mulVec]
  simp only [Function.comp_def]

end LinkMatrix

section Link

variable {K : Type*} [CommSemiring K] [StarRing K]

/-- The link of a translate `g`, for the split form with any middle block `T`: the image under the
link matrix of the vectors orthogonal to the isotropic frames of `g`. It is a submodule of two
copies of the middle coordinates `κ ⊕ Unit`. -/
def besselLink (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) K) (g : GL (BesselIndex ϱ κ) K) :
    Submodule K ((κ ⊕ Unit) ⊕ (κ ⊕ Unit) → K) :=
  (besselIsotropicFramePerp T (g : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K)).map
    (besselLinkMatrix g).mulVecLin

/-- The link is the image of the isotropic frame complement under the link matrix. -/
theorem besselLink_eq_map (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) K) (g : GL (BesselIndex ϱ κ) K) :
    besselLink T g =
      (besselIsotropicFramePerp T (g : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K)).map
        (besselLinkMatrix g).mulVecLin := (rfl)

/-- A pair lies in the link exactly when it is the image under the link matrix of a vector
orthogonal to the isotropic frames of `g`. -/
theorem mem_besselLink_iff {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) K} {g : GL (BesselIndex ϱ κ) K}
    {p : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → K} :
    p ∈ besselLink T g ↔ ∃ t : BesselIndex ϱ κ → K,
      t ∈ besselIsotropicFramePerp T (g : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) ∧
        besselLinkMatrix g *ᵥ t = p := by
  simp only [besselLink_eq_map, Submodule.mem_map, Matrix.mulVecLin_apply]

/-- Membership in the link in coordinates: for `g` in the unitary group of the split form, `p` lies
in the link of `g` exactly when it is `(middle t, middle (g⁻¹ t))` for some `t` whose
`e*`-coordinates, and those of `g⁻¹ t`, vanish. -/
theorem mem_besselLink_iff_exists {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) K} {g : GL (BesselIndex ϱ κ) K}
    (hg : g ∈ unitaryGroupOf (splitGram ϱ T)) {p : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → K} :
    p ∈ besselLink T g ↔ ∃ t : BesselIndex ϱ κ → K,
      (∀ a : Fin ϱ, t (Sum.inr (Sum.inr a)) = 0) ∧
      (∀ a : Fin ϱ, ((↑g⁻¹ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) *ᵥ t)
        (Sum.inr (Sum.inr a)) = 0) ∧ besselLinkMatrix g *ᵥ t = p := by
  simp only [mem_besselLink_iff, mem_besselIsotropicFramePerp_iff_apply_eStar hg, and_assoc]

end Link

/-- Over a field, for `g` in the unitary group of the split form, the link of `g` is the link
`LinearMap.isometryLink` of `g⁻¹` with respect to the span `A` of the isotropic frame, where the
middle coordinates realize the reduction `A^⊥/A` and a pair of middle vectors is written as one
function on two copies of `κ ⊕ Unit`. -/
theorem besselLink_eq_map_isometryLink {K : Type*} [Field K] [StarRing K]
    {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) K} {g : GL (BesselIndex ϱ κ) K}
    (hg : g ∈ unitaryGroupOf (splitGram ϱ T)) :
    besselLink T g =
      ((toLinearMap₂'Aux (starRingEnd K) (RingHom.id K) (splitGram ϱ T)).isometryLink
        (LinearMap.range (besselIsotropicFrameMatrix (ϱ := ϱ) (κ := κ) (K := K)).mulVecLin)
        ((LinearMap.funLeft K K fun c : κ ⊕ Unit ↦ (.inr (.inl c) : BesselIndex ϱ κ)).domRestrict _)
        (GeneralLinearGroup.toLin g⁻¹).toLinearEquiv).map
      (LinearEquiv.sumArrowLequivProdArrow (κ ⊕ Unit) (κ ⊕ Unit) K K).symm.toLinearMap := by
  have hA (y : BesselIndex ϱ κ → K) :
      y ∈ (LinearMap.range
          (besselIsotropicFrameMatrix (ϱ := ϱ) (κ := κ) (K := K)).mulVecLin).orthogonalBilin
          (toLinearMap₂'Aux (starRingEnd K) (RingHom.id K) (splitGram ϱ T)) ↔
        ∀ a : Fin ϱ, y (.inr (.inr a)) = 0 := by
    rw [orthogonalBilin_range_mulVecLin, LinearMap.mem_ker, mulVecLin_apply]
    simp only [funext_iff, besselIsotropicFrameMatrix_conjTranspose_mul_splitGram_mulVec_apply,
      Pi.zero_apply]
  have hgl (t : BesselIndex ϱ κ → K) : (GeneralLinearGroup.toLin g⁻¹).toLinearEquiv t =
      (↑g⁻¹ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) *ᵥ t := by
    rw [LinearMap.GeneralLinearGroup.coe_toLinearEquiv, GeneralLinearGroup.coe_toLin,
      mulVecLin_apply]
  ext p
  simp only [mem_besselLink_iff_exists hg, Submodule.mem_map, LinearMap.mem_isometryLink_iff]
  constructor
  · rintro ⟨t, h₁, h₂, rfl⟩
    refine ⟨_, ⟨⟨t, (hA t).2 h₁⟩, ⟨_, (hA _).2 h₂⟩, hgl t, rfl⟩, ?_⟩
    rw [besselLinkMatrix_mulVec]
    ext (c | c) <;> simp [LinearMap.funLeft_apply]
  · rintro ⟨_, ⟨x, y, hxy, rfl⟩, rfl⟩
    rw [hgl] at hxy
    refine ⟨x, (hA x).1 x.property, hxy ▸ (hA y).1 y.property, ?_⟩
    rw [besselLinkMatrix_mulVec, hxy]
    ext (c | c) <;> simp [LinearMap.funLeft_apply]

end TauCeti
