/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Adjoint

/-!
# The Weyl module as a Hermitian inner product space

Let `Φ` be a finite index type (of places), `N : Φ → ℕ` and `μ : Φ → YoungDiagram`. The tensor
product over `τ : Φ` of the Weyl modules of `GL_{N τ}` of highest weight `μ τ` has the basis of
families of semistandard tableaux `∀ τ, BoundedSSYT (N τ) (μ τ)`. In these minor-product
coordinates, the contravariant (normalised Fischer) form of the Weyl lattice has the integer Gram
matrix `TauCeti.DualWeylModule.prodGramMatrix`, which is positive definite. Its complexification
makes the Weyl module a Hermitian inner product space, on which the compact unitary group acts
unitarily through the (determinant-twisted) Schur representations.

The inner product is built from an `InnerProductSpace.Core` whose form is the Gram pairing
`star x ⬝ᵥ (G *ᵥ y)` of `G = prodGramMatrix ℂ N μ` (as in Mathlib's `Matrix.toInnerProductSpace`),
on the one-field structure `WeylCoord N μ` wrapping the coordinate vectors, so that it does not
clash with the sup norm of the function space.

## Main definitions

* `TauCeti.DualWeylModule.WeylCoord N μ`: the coordinate space
  `(∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ` with `⟪x, y⟫ = xᴴ G y` for `G = prodGramMatrix ℂ N μ`.
* `TauCeti.DualWeylModule.WeylCoord.equiv`: the coordinates of a point of `WeylCoord N μ`, a
  linear equivalence with the function space.
* `TauCeti.DualWeylModule.WeylCoord.innerCore`: the inner product core given by `G`.

## Main results

* `TauCeti.DualWeylModule.WeylCoord.posDef_prodGramMatrix_complex`: `G` is positive definite.
* `TauCeti.DualWeylModule.WeylCoord.inner_eq` and `TauCeti.DualWeylModule.WeylCoord.norm_sq_eq`:
  `⟪x, y⟫ = star x ⬝ᵥ (G *ᵥ y)` and `‖x‖ ^ 2 = re (star x ⬝ᵥ (G *ᵥ x))` in coordinates.
* `TauCeti.DualWeylModule.WeylCoord.inner_schurRep`: the Kronecker product of the Schur
  representations of a family of unitary matrices preserves the inner product.
* `TauCeti.DualWeylModule.WeylCoord.inner_mem_of_mem`: if the conjugated coordinates of `x` and
  the coordinates of `y` lie in a subring `S ⊆ ℂ`, then so does `⟪x, y⟫`, because `G` is the
  integer Gram matrix cast to `ℂ` (`TauCeti.DualWeylModule.prodGramMatrix_map`).

## Attribution

The inner product in Gram coordinates and its positivity are adapted from
`New.LevelPlaces.LevelForm.valueMetric`, `New.LevelPlaces.LevelForm.posDef_valueMetric`,
`New.LevelPlaces.LevelForm.map_valueMetric` and `New.LevelPlaces.LevelForm.inner_eq_valueCoord`
in `grh/src/Lib/Adelic/AutomorphicForms/PAdicGauge.lean` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC) at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`. There the Gram form lives on bare coordinate vectors;
here it is the inner product of a coordinate structure.
-/

public section

open Matrix
open scoped ComplexOrder InnerProductSpace

namespace TauCeti.DualWeylModule

variable {Φ : Type*} (N : Φ → ℕ) (μ : Φ → YoungDiagram)

/-- The coordinate space `(∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ` of the Weyl module in the
minor-product basis, with the Hermitian inner product `⟪x, y⟫ = xᴴ G y` of the Gram matrix
`G = prodGramMatrix ℂ N μ` of its contravariant form. -/
@[ext]
structure WeylCoord where
  /-- The point of `WeylCoord N μ` with the given coordinates. -/
  ofCoord ::
  /-- The coordinates of a point of `WeylCoord N μ`. -/
  coord : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ

namespace WeylCoord

/-- `WeylCoord N μ` is in bijection with its coordinate vectors. -/
def equivFun : WeylCoord N μ ≃ ((∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) where
  toFun := coord
  invFun := ofCoord
  left_inv _ := rfl
  right_inv _ := rfl

/-- The coordinatewise additive group structure of `WeylCoord N μ`. -/
instance : AddCommGroup (WeylCoord N μ) := (equivFun N μ).addCommGroup

/-- The coordinatewise `ℂ`-module structure of `WeylCoord N μ`. -/
noncomputable instance : Module ℂ (WeylCoord N μ) := (equivFun N μ).addEquiv.module ℂ

/-- The coordinates of a point of `WeylCoord N μ`, a linear equivalence with the function space
`(∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ`. -/
noncomputable def equiv : WeylCoord N μ ≃ₗ[ℂ] ((∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) :=
  (equivFun N μ).addEquiv.linearEquiv ℂ

variable {N μ}

/-- `equiv` reads off the coordinates. -/
@[simp]
theorem equiv_apply (x : WeylCoord N μ) : equiv N μ x = x.coord :=
  (rfl)

/-- The inverse of `equiv` is `WeylCoord.ofCoord`. -/
@[simp]
theorem equiv_symm_apply (v : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) :
    (equiv N μ).symm v = ofCoord v :=
  (rfl)

/-- `WeylCoord N μ` is finite dimensional over `ℂ`. -/
instance [Finite Φ] : FiniteDimensional ℂ (WeylCoord N μ) := (equiv N μ).symm.finiteDimensional

variable [Fintype Φ]

variable (N μ) in
/-- The Gram matrix `prodGramMatrix ℂ N μ` is positive definite over `ℂ`. -/
theorem posDef_prodGramMatrix_complex : (prodGramMatrix ℂ N μ).PosDef :=
  posDef_prodGramMatrix μ fun _ hx ↦ star_mul_self_pos (isRegular_iff_ne_zero.mpr hx)

variable [DecidableEq Φ]

variable (N μ) in
/-- The Hermitian form `⟪x, y⟫ = star x ⬝ᵥ (G *ᵥ y)` of the Gram matrix `G = prodGramMatrix ℂ N μ`
on `WeylCoord N μ`, an inner product since `G` is positive definite. -/
@[instance_reducible]
noncomputable def innerCore : InnerProductSpace.Core ℂ (WeylCoord N μ) where
  inner x y := star (equiv N μ x) ⬝ᵥ (prodGramMatrix ℂ N μ *ᵥ equiv N μ y)
  conj_inner_symm x y := by
    rw [starRingEnd_apply, star_dotProduct, star_star, star_mulVec, ← dotProduct_mulVec,
      (posDef_prodGramMatrix_complex N μ).isHermitian.eq]
  re_inner_nonneg x := (posDef_prodGramMatrix_complex N μ).posSemidef.re_dotProduct_nonneg _
  add_left x y z := by rw [map_add, star_add, add_dotProduct]
  smul_left x y c := by
    rw [map_smul, star_smul, smul_dotProduct, starRingEnd_apply, smul_eq_mul]
  definite x hx := by
    by_contra h
    have := (posDef_prodGramMatrix_complex N μ).re_dotProduct_pos
      ((equiv N μ).map_ne_zero_iff.2 h)
    simp_all

/-- The norm `‖x‖ = √(re (xᴴ G x))` of `WeylCoord N μ`. -/
noncomputable instance : NormedAddCommGroup (WeylCoord N μ) :=
  (innerCore N μ).toNormedAddCommGroup

/-- The inner product `⟪x, y⟫ = xᴴ G y` of `WeylCoord N μ`. -/
noncomputable instance : InnerProductSpace ℂ (WeylCoord N μ) :=
  .ofCore (innerCore N μ).toCore

/-- The inner product of `WeylCoord N μ` is the Gram pairing `star x ⬝ᵥ (G *ᵥ y)` of the
coordinates. -/
theorem inner_eq (x y : WeylCoord N μ) :
    ⟪x, y⟫_ℂ = star (equiv N μ x) ⬝ᵥ (prodGramMatrix ℂ N μ *ᵥ equiv N μ y) :=
  (rfl)

/-- The squared norm of `x : WeylCoord N μ` is the real part of `xᴴ G x`. -/
theorem norm_sq_eq (x : WeylCoord N μ) :
    ‖x‖ ^ 2 = (star (equiv N μ x) ⬝ᵥ (prodGramMatrix ℂ N μ *ᵥ equiv N μ x)).re := by
  rw [← inner_eq, ← RCLike.re_to_complex, inner_self_eq_norm_sq]

/-- **Unitary invariance.** For a family of unitary matrices `u τ` and twists `e τ : ℤ`, the
Kronecker product of the Schur representations `schurRep (μ τ) (e τ) (u τ)`, acting on
coordinates, preserves the inner product of `WeylCoord N μ`. -/
theorem inner_schurRep [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))]
    (e : Φ → ℤ) (u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ) (x y : WeylCoord N μ) :
    ⟪(equiv N μ).symm ((kroneckerPi fun τ ↦
        (schurRep (μ τ) (e τ) (Unitary.toUnits (u τ)) : Matrix _ _ ℂ)) *ᵥ equiv N μ x),
      (equiv N μ).symm ((kroneckerPi fun τ ↦
        (schurRep (μ τ) (e τ) (Unitary.toUnits (u τ)) : Matrix _ _ ℂ)) *ᵥ equiv N μ y)⟫_ℂ =
      ⟪x, y⟫_ℂ := by
  rw [inner_eq, inner_eq, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  exact star_dotProduct_prodGramMatrix_mulVec_schurRep e u _ _

/-- **Integrality.** If the conjugated coordinates of `x` and the coordinates of `y` lie in a
subring `S ⊆ ℂ`, then so does `⟪x, y⟫`, since the Gram matrix has integer entries. -/
theorem inner_mem_of_mem (S : Subring ℂ) {x y : WeylCoord N μ}
    (hx : ∀ T, star (equiv N μ x T) ∈ S) (hy : ∀ T, equiv N μ y T ∈ S) : ⟪x, y⟫_ℂ ∈ S := by
  rw [inner_eq, ← prodGramMatrix_map (Int.castRingHom ℂ)]
  refine S.sum_mem fun T _ ↦ S.mul_mem (hx T) (S.sum_mem fun U _ ↦ S.mul_mem ?_ (hy U))
  simpa only [map_apply, eq_intCast] using intCast_mem S _

end WeylCoord

end TauCeti.DualWeylModule
