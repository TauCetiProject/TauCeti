/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Similitude
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Similitude.BaseChange

/-!
# The isometry group of a sesquilinear Gram matrix

Let `σ` be an endomorphism of a commutative ring `K` and `Q` a square matrix over `K`. Together they
define the `σ`-sesquilinear form `h(x, y) = (σ ∘ x) ⬝ᵥ (Q *ᵥ y)` on `n → K`, and a matrix `g`
preserves it exactly when `(g ^ σ)ᵀ * Q * g = Q`, where `g ^ σ` applies `σ` to every entry
(`Matrix.transpose_map_mul_mul_eq_self_iff`). The invertible matrices with this property form the
subgroup `Matrix.isometryGroup Q σ` of the general linear group: the similitudes of multiplier `1`
in `Matrix.similitudeGroupOf K σ Q`. For an involution `σ` and a Hermitian `Q` it is the unitary
group `U(Q)`. Over the finite field `𝔽_{q²}`, with `σ` the `q`-th power map and `Q` nondegenerate
Hermitian, it is the finite general unitary group `GU_n(q)`. Its elements of determinant one form
the special isometry group `Matrix.specialIsometryGroup Q σ`.

Applying a ring homomorphism `f` that intertwines `σ` with an endomorphism `τ` of the target maps
`Q.isometryGroup σ` into `(Q.map f).isometryGroup τ` (`Matrix.map_mem_isometryGroup`), so an
isometry with entries in `K` also preserves the form over every `K`-algebra on which `σ` extends.

## Main definitions

* `Matrix.isometryGroup Q σ`: the invertible matrices preserving the `σ`-sesquilinear form of Gram
  matrix `Q`, as the preimage of `Matrix.similitudeGroupOf K σ Q` under `g ↦ (g, 1)`.

## Main results

* `Matrix.mem_isometryGroup_iff`: the defining matrix equation.
* `Matrix.isometryGroup_starRingEnd`: for the conjugation of a star ring, this is `unitaryGroupOf`.
* `Matrix.map_mem_isometryGroup`: change of rings along a homomorphism intertwining the twists.

## References

* D. E. Taylor, *The Geometry of the Classical Groups* (1992), Chapters 7 and 10.
-/

public section

namespace Matrix

variable {n K L : Type*} [Fintype n] [DecidableEq n] [CommRing K] [CommRing L]

variable (Q : Matrix n n K) (σ : K →+* K)

/-- **The isometry group of a sesquilinear Gram matrix**: the invertible matrices `g` with
`(g ^ σ)ᵀ * Q * g = Q`, that is, the linear automorphisms preserving the `σ`-sesquilinear form
`h(x, y) = (σ ∘ x) ⬝ᵥ (Q *ᵥ y)`. These are the similitudes of multiplier `1`, so the group is the
preimage of `Matrix.similitudeGroupOf K σ Q` under `g ↦ (g, 1)`. For an involution `σ` and a
Hermitian `Q` it is the unitary group of `Q`. -/
def isometryGroup : Subgroup (GL n K) :=
  (similitudeGroupOf K σ Q).comap (MonoidHom.inl (GL n K) Kˣ)

variable {Q σ}

/-- An invertible matrix is an isometry exactly when `(g ^ σ)ᵀ * Q * g = Q`. -/
@[simp]
theorem mem_isometryGroup_iff {g : GL n K} :
    g ∈ Q.isometryGroup σ ↔ ((g : Matrix n n K).map σ)ᵀ * Q * g = Q :=
  mk_one_mem_similitudeGroupOf_iff

/-- For the conjugation of a star ring, the isometry group is the unitary group of the form. -/
theorem isometryGroup_starRingEnd [StarRing K] (Q : Matrix n n K) :
    Q.isometryGroup (starRingEnd K) = unitaryGroupOf Q := by
  ext g
  rw [mem_isometryGroup_iff, mem_unitaryGroupOf_iff, transpose_map_starRingEnd,
    star_eq_conjTranspose]

/-- **Change of rings.** Applying a ring homomorphism `f` with `f ∘ σ = τ ∘ f` to the entries of
an isometry of `Q` gives an isometry of `Q' = Q.map f` for the twist `τ`. -/
theorem map_mem_isometryGroup {τ : L →+* L} {Q' : Matrix n n L}
    (f : K →+* L) (hf : ∀ x, f (σ x) = τ (f x)) (hQ : Q.map f = Q')
    {g : GL n K} (hg : g ∈ Q.isometryGroup σ) :
    GeneralLinearGroup.map f g ∈ Q'.isometryGroup τ := by
  have hmap := (similitudeGroupOf.map f f (fun _ ↦ rfl) hf hQ
    (⟨(g, 1), mk_one_mem_similitudeGroupOf_iff.mpr (mem_isometryGroup_iff.mp hg)⟩ :
      similitudeGroupOf K σ Q)).property
  rw [mem_isometryGroup_iff, ← mk_one_mem_similitudeGroupOf_iff (K := L)]
  simpa only [similitudeGroupOf.coe_map, map_one] using hmap

end Matrix
