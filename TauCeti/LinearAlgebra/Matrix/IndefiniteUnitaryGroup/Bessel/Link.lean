/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic

/-!
# The link of an isometry of a split form

Let `h` be the split form with Gram matrix `splitGram ϱ T`: `ϱ` hyperbolic pairs `(e_a, e*_a)` and
a middle block `T` on `μ`. Let `A` be the span of `e_0, …, e_{ϱ-1}`. A vector orthogonal to `A`
has vanishing coordinates at the `e*_a`, and its middle coordinates are its class in `A^⊥ / A`.

* `TauCeti.besselIsotropicPerp T γ`: the vectors orthogonal to `A` and to `γ A`, for a matrix `γ`.
* `TauCeti.besselLink T γ`: the *link* of an isometry `γ` of `h`, the module of the pairs
  (class of `t`, class of `γ⁻¹ t`) for `t` orthogonal to `A` and `γ A`, written as one function on
  `μ ⊕ μ`.

For an isometry `γ`, `t` is orthogonal to `A` and `γ A` if and only if the coordinates of `t` and
of `γ⁻¹ t` at the `e*_a` vanish (`TauCeti.mem_besselIsotropicPerp_iff`). Hence a pair `(y, y')`
is in the link if and only if `γ` maps some vector with blocks `(x, y', 0)` to a vector with last
two blocks `(y, 0)` (`TauCeti.mem_besselLink_iff`).

## References

* Adapted from `New.isotropicFramePair`, `New.linkMatrix` and `New.link` in
  `grh/src/New/Spanning/Bessel/Basic.lean`, and `New.linkMatrix_mulVec`,
  `New.orthogonal_isotropicFramePair_iff` and `New.mem_link` in
  `grh/src/New/Spanning/Unfolding/Link.lean`, in `grh-lean` (revision `72fead1`, Apache 2.0,
  Copyright 2026 Anthropic PBC). There the middle block is that of the Bessel shape; here it is
  any square matrix.
-/

public section

open Matrix

namespace TauCeti

variable {R : Type*} [CommRing R] {ϱ : ℕ} {μ : Type*} [Fintype μ] [DecidableEq μ]

/-- The matrix with columns `e_0, …, e_{ϱ-1}`, the first vectors of the hyperbolic pairs. -/
def besselIsotropicFrameMatrix : Matrix (SplitIndex ϱ μ) (Fin ϱ) R :=
  (1 : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R).submatrix id Sum.inl

/-- The matrix of `t ↦ ([t], [γ' t])`, for `γ'` standing for `γ⁻¹`, where `[·]` takes the middle
coordinates. -/
def besselLinkMatrix (γ' : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) :
    Matrix (μ ⊕ μ) (SplitIndex ϱ μ) R :=
  fromRows ((1 : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R).submatrix
    (fun i ↦ Sum.inr (Sum.inl i)) id) (γ'.submatrix (fun i ↦ Sum.inr (Sum.inl i)) id)

/-- `besselLinkMatrix γ'` sends `t` to the pair of the middle blocks of `t` and of `γ' t`. -/
@[simp]
theorem besselLinkMatrix_mulVec (γ' : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R)
    (t : SplitIndex ϱ μ → R) :
    besselLinkMatrix γ' *ᵥ t =
      Sum.elim (fun i ↦ t (Sum.inr (Sum.inl i))) (fun i ↦ (γ' *ᵥ t) (Sum.inr (Sum.inl i))) := by
  ext (i | i) <;> simp [besselLinkMatrix, mulVec, dotProduct, Matrix.one_apply]

variable [StarRing R]

/-- The vectors orthogonal, for the split form of `T`, to `A = ⟨e_0, …, e_{ϱ-1}⟩` and to `γ A`. -/
def besselIsotropicPerp (T : Matrix μ μ R) (γ : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) :
    Submodule R (SplitIndex ϱ μ → R) :=
  LinearMap.ker ((fromCols (besselIsotropicFrameMatrix (ϱ := ϱ) (μ := μ))
    (γ * besselIsotropicFrameMatrix (ϱ := ϱ) (μ := μ) (R := R)))ᴴ * splitGram ϱ T).mulVecLin

/-- The *link* of an isometry `γ` of the split form of `T`: the pairs (class of `t`, class of
`γ⁻¹ t`) in `(A^⊥ / A)²`, for `t` orthogonal to `A = ⟨e_0, …, e_{ϱ-1}⟩` and to `γ A`. The class of
a vector orthogonal to `A` is its block of middle coordinates, and a pair is written as one
function on `μ ⊕ μ`. The definition makes sense for every invertible `γ`; the statements about
it assume that `γ` is an isometry. -/
def besselLink (T : Matrix μ μ R) (γ : GL (SplitIndex ϱ μ) R) : Submodule R (μ ⊕ μ → R) :=
  (besselIsotropicPerp T (γ : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R)).map
    (besselLinkMatrix (↑γ⁻¹ : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R)).mulVecLin

theorem besselLink_def (T : Matrix μ μ R) (γ : GL (SplitIndex ϱ μ) R) :
    besselLink T γ = (besselIsotropicPerp T (γ : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R)).map
      (besselLinkMatrix (↑γ⁻¹ : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R)).mulVecLin :=
  (rfl)

/-- The products of `t` with the `e_a` and the `γ e_a`: for an isometry `γ`, the vector `t` is
orthogonal to `A` and to `γ A` if and only if the coordinates of `t` and of `γ⁻¹ t` at the `e*_a`
vanish. -/
theorem mem_besselIsotropicPerp_iff {T : Matrix μ μ R} {γ : GL (SplitIndex ϱ μ) R}
    (hγ : γ ∈ unitaryGroupOf (splitGram ϱ T)) {t : SplitIndex ϱ μ → R} :
    t ∈ besselIsotropicPerp T (γ : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) ↔
      (∀ a : Fin ϱ, t (Sum.inr (Sum.inr a)) = 0) ∧
        ∀ a : Fin ϱ,
          ((↑γ⁻¹ : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) *ᵥ t) (Sum.inr (Sum.inr a)) = 0 := by
  set g : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R := ↑γ
  set g' : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R := ↑γ⁻¹
  -- `γᴴ J = J γ⁻¹`
  have hγ' : gᴴ * splitGram ϱ T = splitGram ϱ T * g' :=
    (mul_val_inv_eq_star_mul_of_mem_unitaryGroupOf hγ).symm
  have hE (v : SplitIndex ϱ μ → R) (a : Fin ϱ) :
      ((besselIsotropicFrameMatrix (ϱ := ϱ) (μ := μ) (R := R))ᴴ *ᵥ v) a = v (Sum.inl a) := by
    simp [besselIsotropicFrameMatrix, mulVec, dotProduct, Matrix.one_apply]
  have h : ((fromCols (besselIsotropicFrameMatrix (ϱ := ϱ) (μ := μ))
      (g * besselIsotropicFrameMatrix))ᴴ * splitGram ϱ T) *ᵥ t =
      Sum.elim (fun a ↦ t (Sum.inr (Sum.inr a))) (fun a ↦ (g' *ᵥ t) (Sum.inr (Sum.inr a))) := by
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, fromRows_mulVec,
      conjTranspose_mul, Matrix.mul_assoc, hγ', ← Matrix.mul_assoc]
    ext (a | a)
    · simp only [Sum.elim_inl, ← mulVec_mulVec, hE, splitGram_mulVec_apply_inl]
    · simp only [Sum.elim_inr, ← mulVec_mulVec, hE, splitGram_mulVec_apply_inl]
  rw [besselIsotropicPerp, LinearMap.mem_ker, mulVecLin_apply, h, ← Sum.elim_zero_zero,
    Sum.elim_eq_iff, funext_iff, funext_iff]
  rfl

/-- The link in coordinates: a pair `p = (y, y')` of middle vectors is in the link of `γ` if and
only if `γ` maps some vector with blocks `(x, y', 0)` to a vector with last two blocks `(y, 0)`. -/
theorem mem_besselLink_iff {T : Matrix μ μ R} {γ : GL (SplitIndex ϱ μ) R}
    (hγ : γ ∈ unitaryGroupOf (splitGram ϱ T)) {p : μ ⊕ μ → R} :
    p ∈ besselLink T γ ↔ ∃ x : Fin ϱ → R,
      ((γ : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) *ᵥ
        Sum.elim x (Sum.elim (p ∘ Sum.inr) 0)) ∘ Sum.inr = Sum.elim (p ∘ Sum.inl) 0 := by
  set g : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R := ↑γ
  set g' : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R := ↑γ⁻¹
  have hgg' : g' * g = 1 := by simp [g, g']
  have hg'g : g * g' = 1 := by simp [g, g']
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨ht, hγt⟩ := (mem_besselIsotropicPerp_iff hγ).1 ht
    refine ⟨fun a ↦ (g' *ᵥ t) (Sum.inl a), ?_⟩
    -- the blocks of `γ⁻¹ t` are a free one, the middle block of `γ⁻¹ t` and `0`
    have h_blocks : Sum.elim (fun a ↦ (g' *ᵥ t) (Sum.inl a))
        (Sum.elim ((besselLinkMatrix g' *ᵥ t) ∘ Sum.inr) 0) = g' *ᵥ t := by
      ext (a | i | a)
      · rfl
      · simp
      · exact (hγt a).symm
    rw [mulVecLin_apply, h_blocks, mulVec_mulVec, hg'g, one_mulVec]
    ext (i | a)
    · simp
    · exact ht a
  · rintro ⟨x, hx⟩
    have hback : g' *ᵥ (g *ᵥ Sum.elim x (Sum.elim (p ∘ Sum.inr) 0)) =
        Sum.elim x (Sum.elim (p ∘ Sum.inr) 0) := by
      rw [mulVec_mulVec, hgg', one_mulVec]
    refine ⟨g *ᵥ Sum.elim x (Sum.elim (p ∘ Sum.inr) 0),
      (mem_besselIsotropicPerp_iff hγ).2 ⟨fun a ↦ ?_, fun a ↦ ?_⟩, ?_⟩
    · simpa using congrFun hx (Sum.inr a)
    · rw [hback]
      rfl
    · rw [mulVecLin_apply, besselLinkMatrix_mulVec, hback]
      ext (i | i)
      · simpa using congrFun hx (Sum.inl i)
      · rfl

end TauCeti
