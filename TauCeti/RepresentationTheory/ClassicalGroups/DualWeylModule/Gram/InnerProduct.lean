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
makes the Weyl module a Hermitian inner product space. A family `u` of unitary matrices acts on it
by the isometry `TauCeti.DualWeylModule.WeylCoord.schurAction e u`, the Kronecker product of the
determinant-twisted Schur representations.

The inner product is the core of Mathlib's `Matrix.toInnerProductSpace` of
`G = prodGramMatrix ℂ N μ`, pulled back along the coordinates of the one-field structure
`WeylCoord N μ` (as for `WithLp`), so that it does not clash with the sup norm of the function
space. A type synonym would need `@[expose]` for the instances to unfold, and
`InnerProductSpace.induced` does not unify with an induced norm here, since the check needs
definitions that are not exposed.

## Main definitions

* `TauCeti.DualWeylModule.WeylCoord N μ`: the coordinate space
  `(∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ` with `⟪x, y⟫ = xᴴ G y`.
* `TauCeti.DualWeylModule.WeylCoord.toCoords`: the coordinates of a point of `WeylCoord N μ`, a
  linear equivalence with the function space.
* `TauCeti.DualWeylModule.WeylCoord.innerCore`: the pulled-back inner product core.
* `TauCeti.DualWeylModule.WeylCoord.schurAction e u`: the linear isometry given by the Kronecker
  product of the Schur representations `schurRep (μ τ) (e τ) (u τ)` of unitary matrices `u τ`.

## Main results

* `TauCeti.DualWeylModule.WeylCoord.inner_eq` and `TauCeti.DualWeylModule.WeylCoord.norm_sq_eq`:
  `⟪x, y⟫ = star x ⬝ᵥ (G *ᵥ y)` and `‖x‖ ^ 2 = re (star x ⬝ᵥ (G *ᵥ x))` in coordinates.
* `TauCeti.DualWeylModule.WeylCoord.inner_eq_map_rat`: the same with `G` the rational Gram matrix
  mapped to `ℂ`.
* `TauCeti.DualWeylModule.WeylCoord.toCoords_schurAction`: `schurAction e u` in coordinates.
* `TauCeti.DualWeylModule.WeylCoord.inner_mem_of_mem`: if the conjugated coordinates of `x` and
  the coordinates of `y` lie in a subring `S ⊆ ℂ`, then so does `⟪x, y⟫`.

## Provenance

The Hermitian Gram form and its positivity follow `New.gramForm` in
`src/Lib/GLn/SchurModule/SchurOrthogonality.lean` and `New.weylGramOver_posDef` in
`src/Lib/GLn/SchurModule/WeylKernel.lean` of [grh-lean](https://github.com/lsernau/grh-lean)
(Apache 2.0, Copyright 2026 Anthropic PBC) at revision `72fead1`, here made the inner product of a
coordinate structure.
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
  ofCoords ::
  /-- The coordinates of a point of `WeylCoord N μ`. -/
  coords : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ

namespace WeylCoord

/-- `WeylCoord N μ` is in bijection with its coordinate vectors. -/
def equivFun : WeylCoord N μ ≃ ((∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) where
  toFun := coords
  invFun := ofCoords
  left_inv _ := rfl
  right_inv _ := rfl

/-- The coordinatewise additive group structure of `WeylCoord N μ`. -/
instance : AddCommGroup (WeylCoord N μ) := (equivFun N μ).addCommGroup

/-- The coordinatewise `ℂ`-module structure of `WeylCoord N μ`. -/
noncomputable instance : Module ℂ (WeylCoord N μ) := (equivFun N μ).addEquiv.module ℂ

/-- The coordinates of a point of `WeylCoord N μ`, a linear equivalence with the function space
`(∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ`. -/
noncomputable def toCoords : WeylCoord N μ ≃ₗ[ℂ] ((∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) :=
  (equivFun N μ).addEquiv.linearEquiv ℂ

variable {N μ}

/-- `toCoords` reads off the coordinates. -/
@[simp]
theorem toCoords_apply (x : WeylCoord N μ) : toCoords N μ x = x.coords :=
  (rfl)

/-- The inverse of `toCoords` is `WeylCoord.ofCoords`. -/
@[simp]
theorem toCoords_symm_apply (v : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) :
    (toCoords N μ).symm v = ofCoords v :=
  (rfl)

/-- `WeylCoord N μ` is finite dimensional over `ℂ`. -/
instance [Finite Φ] : FiniteDimensional ℂ (WeylCoord N μ) :=
  (toCoords N μ).symm.finiteDimensional

variable [Fintype Φ] [DecidableEq Φ]

variable (N μ) in
/-- The inner product core of `WeylCoord N μ`, pulled back along `toCoords` from the core of
Mathlib's `Matrix.toInnerProductSpace` of `G = prodGramMatrix ℂ N μ`. -/
@[instance_reducible]
noncomputable def innerCore : InnerProductSpace.Core ℂ (WeylCoord N μ) :=
  letI := (prodGramMatrix ℂ N μ).toNormedAddCommGroup (posDef_prodGramMatrix_complex μ)
  letI := (prodGramMatrix ℂ N μ).toInnerProductSpace (posDef_prodGramMatrix_complex μ).posSemidef
  let c : InnerProductSpace.Core ℂ _ := InnerProductSpace.toCore
  { inner x y := c.inner (toCoords N μ x) (toCoords N μ y)
    conj_inner_symm x y := c.conj_inner_symm _ _
    re_inner_nonneg x := c.re_inner_nonneg _
    add_left x y z := by rw [map_add]; exact c.add_left _ _ _
    smul_left x y r := by rw [map_smul]; exact c.smul_left _ _ _
    definite x hx := (toCoords N μ).map_eq_zero_iff.1 (c.definite _ hx) }

/-- The norm `‖x‖ = √(re (xᴴ G x))` of `WeylCoord N μ`. -/
noncomputable instance : NormedAddCommGroup (WeylCoord N μ) :=
  (innerCore N μ).toNormedAddCommGroup

/-- The inner product `⟪x, y⟫ = xᴴ G y` of `WeylCoord N μ`. -/
noncomputable instance : InnerProductSpace ℂ (WeylCoord N μ) :=
  .ofCore (innerCore N μ).toCore

/-- The inner product of `WeylCoord N μ` is the Gram pairing `star x ⬝ᵥ (G *ᵥ y)` of the
coordinates. -/
theorem inner_eq (x y : WeylCoord N μ) :
    ⟪x, y⟫_ℂ = star (toCoords N μ x) ⬝ᵥ (prodGramMatrix ℂ N μ *ᵥ toCoords N μ y) := by
  rw [dotProduct_comm]
  exact (rfl)

/-- The inner product of `WeylCoord N μ` is the pairing of the coordinates by the rational Gram
matrix mapped to `ℂ`. -/
theorem inner_eq_map_rat (x y : WeylCoord N μ) :
    ⟪x, y⟫_ℂ = star (toCoords N μ x) ⬝ᵥ
      ((prodGramMatrix ℚ N μ).map (algebraMap ℚ ℂ) *ᵥ toCoords N μ y) := by
  rw [inner_eq, prodGramMatrix_map]

/-- The squared norm of `x : WeylCoord N μ` is the real part of `xᴴ G x`. -/
theorem norm_sq_eq (x : WeylCoord N μ) :
    ‖x‖ ^ 2 = (star (toCoords N μ x) ⬝ᵥ (prodGramMatrix ℂ N μ *ᵥ toCoords N μ x)).re := by
  rw [← inner_eq, ← RCLike.re_to_complex, inner_self_eq_norm_sq]

/-- If the conjugated coordinates of `x` and the coordinates of `y` lie in a subring `S ⊆ ℂ`, then
so does `⟪x, y⟫`. -/
theorem inner_mem_of_mem (S : Subring ℂ) {x y : WeylCoord N μ}
    (hx : ∀ T, star (toCoords N μ x T) ∈ S) (hy : ∀ T, toCoords N μ y T ∈ S) :
    ⟪x, y⟫_ℂ ∈ S := by
  rw [inner_eq]
  exact S.sum_mem fun T _ ↦ S.mul_mem (hx T) <|
    S.sum_mem fun U _ ↦ S.mul_mem (prodGramMatrix_apply_mem S μ T U) (hy U)

variable [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))]

/-- The action of a family `u` of unitary matrices, twisted by `e : Φ → ℤ`, on `WeylCoord N μ`: the
Kronecker product of the Schur representations `schurRep (μ τ) (e τ) (u τ)` acting on coordinates,
a linear isometry. -/
noncomputable def schurAction (e : Φ → ℤ) (u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ) :
    WeylCoord N μ →ₗᵢ[ℂ] WeylCoord N μ :=
  ((toCoords N μ).symm.toLinearMap ∘ₗ (kroneckerPi fun τ ↦
      (schurRep (μ τ) (e τ) (Unitary.toUnits (u τ)) : Matrix _ _ ℂ)).mulVecLin ∘ₗ
    (toCoords N μ).toLinearMap).isometryOfInner fun x y ↦ by
    simpa only [inner_eq, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply, mulVecLin_apply] using
      star_dotProduct_prodGramMatrix_mulVec_schurRep (μ := μ) e u _ _

/-- In coordinates, `schurAction e u` is multiplication by the Kronecker product of the Schur
representations `schurRep (μ τ) (e τ) (u τ)`. -/
@[simp]
theorem toCoords_schurAction (e : Φ → ℤ) (u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ)
    (x : WeylCoord N μ) :
    toCoords N μ (schurAction e u x) = (kroneckerPi fun τ ↦
      (schurRep (μ τ) (e τ) (Unitary.toUnits (u τ)) : Matrix _ _ ℂ)) *ᵥ toCoords N μ x := by
  simp only [schurAction, LinearMap.coe_isometryOfInner, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, mulVecLin_apply, LinearEquiv.apply_symm_apply]

end WeylCoord

end TauCeti.DualWeylModule
