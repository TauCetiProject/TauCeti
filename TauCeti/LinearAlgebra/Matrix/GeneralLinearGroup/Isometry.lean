/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Isometry.Basic
import TauCeti.LinearAlgebra.Matrix.Congruence

/-!
# The isometry group of a sesquilinear Gram matrix

Let `σ` be an endomorphism of a commutative ring `K` and `Q` a square matrix over `K`. Together they
define the `σ`-sesquilinear form `h(x, y) = (σ ∘ x) ⬝ᵥ (Q *ᵥ y)` on `n → K`, and a matrix `g`
preserves it exactly when `(g ^ σ)ᵀ * Q * g = Q`, where `g ^ σ` applies `σ` to every entry
(`Matrix.transpose_map_mul_mul_eq_self_iff`). The invertible matrices with this property form the
subgroup `Matrix.isometryGroup Q σ` of the general linear group. For an involution `σ` and a
Hermitian `Q` it is the unitary group `U(Q)`. Over the finite field `𝔽_{q²}`, with `σ` the `q`-th
power map and `Q` nondegenerate Hermitian, it is the finite general unitary group `GU_n(q)`. Its
elements of determinant one form the special isometry group `Matrix.specialIsometryGroup Q σ`
(`Matrix.toGL_mem_isometryGroup_iff`).

Applying a ring homomorphism `f` that intertwines `σ` with an endomorphism `τ` of the target maps
`Q.isometryGroup σ` into `(Q.map f).isometryGroup τ` (`Matrix.map_mem_isometryGroup`), so an
isometry with entries in `K` also preserves the form over every `K`-algebra on which `σ` extends.

## Main definitions

* `Matrix.isometryGroup Q σ`: the invertible matrices preserving the `σ`-sesquilinear form of Gram
  matrix `Q`.

## Main results

* `Matrix.mem_isometryGroup_iff`: the defining matrix equation.
* `Matrix.map_mem_isometryGroup`: change of rings along a homomorphism intertwining the twists.
* `Matrix.toGL_mem_isometryGroup_iff`: the special isometry group consists of the isometries of
  determinant one.

## References

* D. E. Taylor, *The Geometry of the Classical Groups* (1992), Chapters 7 and 10.
-/

public section

namespace Matrix

variable {n K L : Type*} [Fintype n] [DecidableEq n] [CommRing K] [CommRing L]

variable (Q : Matrix n n K) (σ : K →+* K)

/-- **The isometry group of a sesquilinear Gram matrix**: the invertible matrices `g` with
`(g ^ σ)ᵀ * Q * g = Q`, that is, the linear automorphisms preserving the `σ`-sesquilinear form
`h(x, y) = (σ ∘ x) ⬝ᵥ (Q *ᵥ y)`. For an involution `σ` and a Hermitian `Q` it is the unitary
group of `Q`. -/
def isometryGroup : Subgroup (GL n K) where
  carrier := {g | ((g : Matrix n n K).map σ)ᵀ * Q * g = Q}
  one_mem' := by
    simp [Matrix.map_one σ σ.map_zero σ.map_one]
  mul_mem' {g g'} hg hg' := by
    simp only [Set.mem_ofPred_eq, Units.val_mul] at hg hg' ⊢
    rw [transpose_map_mul_mul_mul, hg, hg']
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq] at hg ⊢
    have h := transpose_map_mul_mul_mul σ Q (g : Matrix n n K) ((g⁻¹ : GL n K) : Matrix n n K)
    rw [hg, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.map_one σ σ.map_zero σ.map_one,
      transpose_one, Matrix.one_mul, Matrix.mul_one] at h
    exact h.symm

variable {Q σ}

/-- An invertible matrix is an isometry exactly when `(g ^ σ)ᵀ * Q * g = Q`. -/
@[simp]
theorem mem_isometryGroup_iff {g : GL n K} :
    g ∈ Q.isometryGroup σ ↔ ((g : Matrix n n K).map σ)ᵀ * Q * g = Q :=
  Iff.rfl

/-- **Change of rings.** Applying a ring homomorphism `f` with `f ∘ σ = τ ∘ f` to the entries of
an isometry of `Q` gives an isometry of `Q.map f` for the twist `τ`. -/
theorem map_mem_isometryGroup {τ : L →+* L} (f : K →+* L) (hf : ∀ x, f (σ x) = τ (f x))
    {g : GL n K} (hg : g ∈ Q.isometryGroup σ) :
    GeneralLinearGroup.map f g ∈ (Q.map f).isometryGroup τ := by
  have hστ : ((g : Matrix n n K).map f).map τ = ((g : Matrix n n K).map σ).map f := by
    ext i j
    simp [hf]
  have hcoe : (GeneralLinearGroup.map f g : Matrix n n L) = (g : Matrix n n K).map f := by
    ext i j
    exact GeneralLinearGroup.map_apply f i j g
  rw [mem_isometryGroup_iff] at hg ⊢
  rw [hcoe, hστ, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, hg]

/-- **The special isometries are the isometries of determinant one**: a matrix of determinant one
lies in `Q.specialIsometryGroup σ` exactly when it lies in `Q.isometryGroup σ`. -/
theorem toGL_mem_isometryGroup_iff {g : SpecialLinearGroup n K} :
    SpecialLinearGroup.toGL g ∈ Q.isometryGroup σ ↔ g ∈ Q.specialIsometryGroup σ := by
  rw [mem_isometryGroup_iff, mem_specialIsometryGroup_iff, SpecialLinearGroup.coe_GL_coe_matrix]

end Matrix
