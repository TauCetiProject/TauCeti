/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.FramePerp
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form

/-!
# The link of a Bessel translate

Let `A` be the span of the isotropic frame vectors `e₀, …, e_{ϱ-1}` (the frame without its last
vector `z`), for the split form with middle block `diag(1, …, 1, -N)`. A vector is orthogonal to
`A` exactly when its `e*`-coordinates vanish, and then its middle block is its class in the
reduction `A^⊥/A`. The **link** of a translate `γ` is the module of pairs
`(class of t, class of γ⁻¹ t)` for `t` orthogonal to `A` and to `γ A`, each pair written as one
function on two copies of the middle coordinates `κ ⊕ Unit`.

## Main definitions

* `TauCeti.besselIsotropicFrameMatrix`: the isotropic part `e₀, …, e_{ϱ-1}` of the frame.
* `TauCeti.besselIsotropicFramePerp`: the vectors orthogonal to the isotropic frames of `γ`.
* `TauCeti.besselLinkMatrix`: the matrix of `t ↦ (middle t, middle (γ⁻¹ t))`.
* `TauCeti.besselLink`: the link, the image of that orthogonal complement under the link matrix.

## Main results

* `TauCeti.mem_besselIsotropicFramePerp_iff`: the two row blocks of the orthogonality equations.
* `TauCeti.mem_besselIsotropicFramePerp_iff_apply_eStar`: for a unitary translate, membership in
  coordinates: the `e*`-coordinates of `t` and of `γ⁻¹ t` vanish.
* `TauCeti.mem_besselLink_iff`, `TauCeti.mem_besselLink_iff_exists`: membership in the link.

The link carries the metric `TauCeti.besselLinkMetric`; a later construction exhibits it as the
graph of an isometry of the positive middle space `X₀ ⊥ E z⁺`.

Adapted from `New.linkMatrix`, `New.link` (`src/New/Spanning/Bessel/Basic.lean`),
`New.orthogonal_isotropicFramePair_iff` and `New.mem_link`
(`src/New/Spanning/Unfolding/Link.lean`) in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207),
which also descends to
https://github.com/leanprover-community/riemann-hypothesis (Apache 2.0, Copyright 2026 Anthropic,
PBC).
-/

public section

open Matrix

namespace TauCeti

variable {κ : Type*} [DecidableEq κ] {ϱ : ℕ}

section Frames

/-- The isotropic part of the Bessel frame: the columns `e₀, …, e_{ϱ-1}`, dropping the last frame
vector `z`. -/
def besselIsotropicFrameMatrix {K : Type*} [Zero K] [One K] :
    Matrix (BesselIndex ϱ κ) (Fin ϱ) K :=
  besselFrameMatrix.submatrix id Fin.castSucc

variable {K : Type*} [Fintype κ]

/-- The isotropic frames of a translate `γ`, side by side: the columns `e_a` and `γ e_a`. -/
def besselIsotropicFramePairMatrix [NonAssocSemiring K]
    (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) :
    Matrix (BesselIndex ϱ κ) (Fin ϱ ⊕ Fin ϱ) K :=
  fromCols besselIsotropicFrameMatrix (γ * besselIsotropicFrameMatrix)

theorem besselIsotropicFramePairMatrix_def [NonAssocSemiring K]
    (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) :
    besselIsotropicFramePairMatrix γ =
      fromCols besselIsotropicFrameMatrix (γ * besselIsotropicFrameMatrix) := (rfl)

variable [CommRing K]

/-- The matrix of the map `t ↦ (middle t, middle (g⁻¹ t))`, sending a vector to the pair of its
middle coordinates and those of `g⁻¹ t`. -/
def besselLinkMatrix (g : GL (BesselIndex ϱ κ) K) :
    Matrix ((κ ⊕ Unit) ⊕ (κ ⊕ Unit)) (BesselIndex ϱ κ) K :=
  fromRows
    ((1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix
      (fun c ↦ Sum.inr (Sum.inl c)) id)
    ((↑g⁻¹ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix
      (fun c ↦ Sum.inr (Sum.inl c)) id)

@[simp] theorem besselLinkMatrix_mulVec (g : GL (BesselIndex ϱ κ) K) (t : BesselIndex ϱ κ → K) :
    besselLinkMatrix g *ᵥ t =
      Sum.elim (fun c ↦ t (Sum.inr (Sum.inl c)))
        (fun c ↦ ((↑g⁻¹ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) *ᵥ t)
          (Sum.inr (Sum.inl c))) := by
  have hsub (M : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) (c : κ ⊕ Unit) :
      (M.submatrix (fun c ↦ (Sum.inr (Sum.inl c) : BesselIndex ϱ κ)) id *ᵥ t) c =
        (M *ᵥ t) (Sum.inr (Sum.inl c)) := by
    simp only [Matrix.mulVec, dotProduct, submatrix_apply, id_eq]
  rw [besselLinkMatrix, fromRows_mulVec]
  ext (c | c)
  · rw [Sum.elim_inl, Sum.elim_inl, hsub 1 c, one_mulVec]
  · rw [Sum.elim_inr, Sum.elim_inr, hsub]

end Frames

section Form

variable {K : Type*} [CommRing K] [StarRing K] [Fintype κ]

/-- The vectors orthogonal to the isotropic frames `e_a` and `γ e_a` (the span `A + γ A`, which
does not contain `z`), for the split form with middle block `diag(1, …, 1, -N)`. -/
def besselIsotropicFramePerp (N : K) (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) :
    Submodule K (BesselIndex ϱ κ → K) :=
  LinearMap.ker (((besselIsotropicFramePairMatrix γ)ᴴ * splitGram ϱ (middleGram N)).mulVecLin)

theorem besselIsotropicFramePerp_eq_ker (N : K)
    (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) :
    besselIsotropicFramePerp N γ =
      LinearMap.ker
        (((besselIsotropicFramePairMatrix γ)ᴴ * splitGram ϱ (middleGram N)).mulVecLin) := (rfl)

/-- A vector lies in the isotropic frame complement exactly when it is orthogonal to each of the
two frames: one row block of equations per frame. -/
@[simp] theorem mem_besselIsotropicFramePerp_iff {N : K}
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K} {y : BesselIndex ϱ κ → K} :
    y ∈ besselIsotropicFramePerp N γ ↔
      (((besselIsotropicFrameMatrix (ϱ := ϱ) (κ := κ) (K := K))ᴴ *
          splitGram ϱ (middleGram (κ := κ) N)) *ᵥ y = 0) ∧
      (((γ * besselIsotropicFrameMatrix (ϱ := ϱ) (κ := κ) (K := K))ᴴ *
          splitGram ϱ (middleGram (κ := κ) N)) *ᵥ y = 0) := by
  simp only [besselIsotropicFramePerp_eq_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply,
    besselIsotropicFramePairMatrix_def, conjTranspose_fromCols_eq_fromRows_conjTranspose,
    fromRows_mul, fromRows_mulVec, ← Sum.elim_zero_zero, Sum.elim_eq_iff]

omit [Fintype κ] in
/-- The `e`-row `a` of `(besselIsotropicFrameMatrix)ᴴ` is the covector `Pi.single (Sum.inl a) 1`. -/
private theorem conjTranspose_besselIsotropicFrameMatrix_apply (a : Fin ϱ) :
    (besselIsotropicFrameMatrix (ϱ := ϱ) (κ := κ) (K := K))ᴴ a =
      Pi.single (Sum.inl a) (1 : K) := by
  funext i
  simp only [besselIsotropicFrameMatrix, conjTranspose_apply, submatrix_apply, id_eq,
    besselFrameMatrix_apply, besselFrame_castSucc, Pi.single_apply]
  rw [apply_ite star, star_one, star_zero]

/-- Reading the split form against an isotropic frame vector `e_a` picks out the `e*`-coordinate:
the `a`-th component of `(besselIsotropicFrameMatrix)ᴴ J w` is `w` at the index `e*_a`. -/
theorem besselIsotropicFrameMatrix_conjTranspose_mul_splitGram_mulVec_apply {N : K}
    (w : BesselIndex ϱ κ → K) (a : Fin ϱ) :
    (((besselIsotropicFrameMatrix (ϱ := ϱ) (κ := κ) (K := K))ᴴ *
        splitGram ϱ (middleGram N)) *ᵥ w) a = w (Sum.inr (Sum.inr a)) := by
  rw [← mulVec_mulVec,
    show ((besselIsotropicFrameMatrix (ϱ := ϱ) (κ := κ) (K := K))ᴴ *ᵥ
          (splitGram ϱ (middleGram N) *ᵥ w)) a =
        (besselIsotropicFrameMatrix (ϱ := ϱ) (κ := κ) (K := K))ᴴ a ⬝ᵥ
          (splitGram ϱ (middleGram N) *ᵥ w) from rfl,
    conjTranspose_besselIsotropicFrameMatrix_apply, single_dotProduct, one_mul,
    splitGram_mulVec_apply_inl]

/-- For a unitary translate `g`, a vector lies in the isotropic frame complement exactly when the
`e*`-coordinates of both `t` and `g⁻¹ t` vanish. -/
theorem mem_besselIsotropicFramePerp_iff_apply_eStar {N : K} (hN : star N = N)
    {g : GL (BesselIndex ϱ κ) K}
    (hg : g ∈ unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))
    {y : BesselIndex ϱ κ → K} :
    y ∈ besselIsotropicFramePerp N (g : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) ↔
      (∀ a : Fin ϱ, y (Sum.inr (Sum.inr a)) = 0) ∧
      (∀ a : Fin ϱ, ((↑g⁻¹ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) *ᵥ y)
        (Sum.inr (Sum.inr a)) = 0) := by
  have hJ : (splitGram ϱ (middleGram (κ := κ) N))ᴴ = splitGram ϱ (middleGram (κ := κ) N) :=
    (isHermitian_hyperbolicGram (isHermitian_middleGram hN)).eq
  have hblock2 (w : BesselIndex ϱ κ → K) :
      (((g : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) *
            besselIsotropicFrameMatrix (ϱ := ϱ) (κ := κ) (K := K))ᴴ *
          splitGram ϱ (middleGram N)) *ᵥ w =
        ((besselIsotropicFrameMatrix (ϱ := ϱ) (κ := κ) (K := K))ᴴ *
          splitGram ϱ (middleGram N)) *ᵥ
          ((↑g⁻¹ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) *ᵥ w) := by
    have h := conjTranspose_mul_mul_mulVec_of_mem_unitaryGroupOf hg
      (besselIsotropicFrameMatrix (ϱ := ϱ) (κ := κ) (K := K)) w
    rwa [show (splitGram ϱ (middleGram N) *
            ((g : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) *
              besselIsotropicFrameMatrix (ϱ := ϱ) (κ := κ) (K := K)))ᴴ =
          ((g : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) *
            besselIsotropicFrameMatrix (ϱ := ϱ) (κ := κ) (K := K))ᴴ *
            splitGram ϱ (middleGram N) by rw [conjTranspose_mul, hJ],
        show (splitGram ϱ (middleGram N) *
            besselIsotropicFrameMatrix (ϱ := ϱ) (κ := κ) (K := K))ᴴ =
          (besselIsotropicFrameMatrix (ϱ := ϱ) (κ := κ) (K := K))ᴴ *
            splitGram ϱ (middleGram N) by rw [conjTranspose_mul, hJ]] at h
  rw [mem_besselIsotropicFramePerp_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩
    · simpa [besselIsotropicFrameMatrix_conjTranspose_mul_splitGram_mulVec_apply] using
        congrFun h1 a
    · rw [hblock2] at h2
      simpa [besselIsotropicFrameMatrix_conjTranspose_mul_splitGram_mulVec_apply] using
        congrFun h2 a
  · rintro ⟨h1, h2⟩
    refine ⟨funext fun a ↦ ?_, ?_⟩
    · simpa [besselIsotropicFrameMatrix_conjTranspose_mul_splitGram_mulVec_apply] using h1 a
    · rw [hblock2]
      funext a
      simpa [besselIsotropicFrameMatrix_conjTranspose_mul_splitGram_mulVec_apply] using h2 a

/-- The link of a translate `g`: the image under the link matrix of the vectors orthogonal to the
isotropic frames of `g`. It is a submodule of two copies of the middle coordinates `κ ⊕ Unit`. -/
def besselLink (N : K) (g : GL (BesselIndex ϱ κ) K) :
    Submodule K ((κ ⊕ Unit) ⊕ (κ ⊕ Unit) → K) :=
  (besselIsotropicFramePerp N (g : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K)).map
    (besselLinkMatrix g).mulVecLin

theorem besselLink_eq_map (N : K) (g : GL (BesselIndex ϱ κ) K) :
    besselLink N g =
      (besselIsotropicFramePerp N (g : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K)).map
        (besselLinkMatrix g).mulVecLin := (rfl)

/-- A pair lies in the link exactly when it is the image under the link matrix of a vector
orthogonal to the isotropic frames of `g`. -/
theorem mem_besselLink_iff {N : K} {g : GL (BesselIndex ϱ κ) K}
    {p : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → K} :
    p ∈ besselLink N g ↔ ∃ t : BesselIndex ϱ κ → K,
      t ∈ besselIsotropicFramePerp N (g : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) ∧
        besselLinkMatrix g *ᵥ t = p := by
  simp only [besselLink_eq_map, Submodule.mem_map, Matrix.mulVecLin_apply]

/-- Membership in the link in coordinates: `p` is a link pair of a unitary translate `g` exactly
when it is `(middle t, middle (g⁻¹ t))` for some `t` whose `e*`-coordinates, and those of `g⁻¹ t`,
vanish. -/
theorem mem_besselLink_iff_exists {N : K} (hN : star N = N) {g : GL (BesselIndex ϱ κ) K}
    (hg : g ∈ unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))
    {p : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → K} :
    p ∈ besselLink N g ↔ ∃ t : BesselIndex ϱ κ → K,
      (∀ a : Fin ϱ, t (Sum.inr (Sum.inr a)) = 0) ∧
      (∀ a : Fin ϱ, ((↑g⁻¹ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) *ᵥ t)
        (Sum.inr (Sum.inr a)) = 0) ∧ besselLinkMatrix g *ᵥ t = p := by
  simp only [mem_besselLink_iff, mem_besselIsotropicFramePerp_iff_apply_eStar hN hg]
  constructor
  · rintro ⟨t, ⟨h1, h2⟩, hp⟩
    exact ⟨t, h1, h2, hp⟩
  · rintro ⟨t, h1, h2, hp⟩
    exact ⟨t, ⟨h1, h2⟩, hp⟩

end Form

end TauCeti
