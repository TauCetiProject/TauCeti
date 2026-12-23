/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import TauCeti.AlgebraicGeometry.TangentSpace.Basic
public import TauCeti.RingTheory.Ideal.Cotangent.LocalRing

/-!
# The tangent map of a morphism over a field

Let `f : X ⟶ Y` be a morphism of schemes over `Spec k` and `f x = y`. Pullback of germs
`𝒪_{Y,y} → 𝒪_{X,x}` is a local homomorphism of `k`-algebras, so it induces a `k`-linear map
`𝔪_y ⧸ 𝔪_y ^ 2 → 𝔪_x ⧸ 𝔪_x ^ 2`. Its `k`-linear dual is the tangent map of `f` at `x`.

The tangent map is defined here on the `k`-dual `Module.Dual k (ZariskiCotangentSpace X x)` of the
cotangent space. At a point with residue field `k` this is the Zariski tangent space
`ZariskiTangentSpace X x`, the dual over the residue field; the identification is
`zariskiTangentSpaceEquivDual`. Working with the `k`-dual keeps the tangent map free of any
comparison between the residue fields of `x` and `y`.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.tangentMap`: the tangent map of a morphism over `Spec k` at a
  point `x`, with values at a point `y` equal to `f x`.
* `AlgebraicGeometry.Scheme.Hom.tangentMap_id`, `AlgebraicGeometry.Scheme.Hom.tangentMap_comp`:
  the tangent map is functorial.
* `AlgebraicGeometry.Scheme.Hom.tangentMap_injective`: the tangent map is injective where the
  stalk map is surjective, for instance for a closed immersion.
* `AlgebraicGeometry.Scheme.Hom.tangentMap_bijective`: the tangent map is bijective where the
  stalk map is an isomorphism, for instance for an open immersion.
* `TauCeti.AlgebraicGeometry.zariskiTangentSpaceEquivDual`: at a point with residue field `k`, the
  Zariski tangent space is the `k`-dual of the cotangent space.
-/

public section

open CategoryTheory AlgebraicGeometry IsLocalRing TauCeti.AlgebraicGeometry

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Hom

variable (k : Type u) [CommRing k] {X Y Z : Scheme.{u}} [X.Over (Spec (.of k))]
  [Y.Over (Spec (.of k))] [Z.Over (Spec (.of k))]

/-- The tangent map at `x` of a morphism `f : X ⟶ Y` over `Spec k` with `f x = y`: the `k`-dual of
the map `𝔪_y ⧸ 𝔪_y ^ 2 → 𝔪_x ⧸ 𝔪_x ^ 2` induced by pulling back germs. -/
def tangentMap (f : X ⟶ Y) [f.IsOver (Spec (.of k))] {x : X} {y : Y} (h : f x = y) :
    Module.Dual k (ZariskiCotangentSpace X x) →ₗ[k] Module.Dual k (ZariskiCotangentSpace Y y) :=
  (f.stalkAlgHom k h).cotangentSpaceMap.dualMap

/-- The tangent map is the `k`-dual of the map on cotangent spaces. -/
theorem tangentMap_eq_dualMap (f : X ⟶ Y) [f.IsOver (Spec (.of k))] {x : X} {y : Y}
    (h : f x = y) : f.tangentMap k h = (f.stalkAlgHom k h).cotangentSpaceMap.dualMap :=
  (rfl)

/-- The image of a tangent vector `v` takes the class of a germ `a` at `y` to the value of `v` on
the class of the pullback of `a`. -/
@[simp]
theorem tangentMap_apply_toCotangent (f : X ⟶ Y) [f.IsOver (Spec (.of k))] {x : X} {y : Y}
    (h : f x = y) (v : Module.Dual k (ZariskiCotangentSpace X x))
    (a : maximalIdeal (Y.presheaf.stalk y)) :
    f.tangentMap k h v (Ideal.toCotangent _ a) =
      v (Ideal.toCotangent _
        ⟨f.stalkAlgHom k h a, map_nonunit
          (f.stalkAlgHom k h : Y.presheaf.stalk y →+* X.presheaf.stalk x) a a.property⟩) := by
  rw [tangentMap_eq_dualMap, LinearMap.dualMap_apply, AlgHom.cotangentSpaceMap_toCotangent]

/-- The tangent map of the identity is the identity. -/
@[simp]
theorem tangentMap_id {x : X} (h : (𝟙 X : X ⟶ X) x = x) :
    tangentMap k (𝟙 X) h = LinearMap.id := by
  refine LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ ?_
  obtain ⟨a, rfl⟩ := Ideal.toCotangent_surjective _ w
  simp

/-- **Chain rule.** The tangent map of a composite is the composite of the tangent maps. -/
theorem tangentMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) [f.IsOver (Spec (.of k))]
    [g.IsOver (Spec (.of k))] {x : X} {y : Y} {z : Z} (hf : f x = y) (hg : g y = z)
    (h : (f ≫ g) x = z) :
    (f ≫ g).tangentMap k h = g.tangentMap k hg ∘ₗ f.tangentMap k hf := by
  refine LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ ?_
  obtain ⟨a, rfl⟩ := Ideal.toCotangent_surjective _ w
  simp [stalkAlgHom_comp k f g hf hg h]

/-- The tangent map is injective at a point where the stalk map is surjective, for instance at
every point of the source of a closed immersion. -/
theorem tangentMap_injective (f : X ⟶ Y) [f.IsOver (Spec (.of k))] {x : X} {y : Y}
    (h : f x = y) (hf : Function.Surjective (f.stalkMap x)) :
    Function.Injective (f.tangentMap k h) := by
  subst h
  rw [tangentMap_eq_dualMap]
  exact LinearMap.dualMap_injective_of_surjective <| AlgHom.cotangentSpaceMap_surjective <| by
    rwa [f.coe_stalkAlgHom_rfl k x]

/-- The tangent map is bijective at a point where the stalk map is an isomorphism, for instance at
every point of the source of an open immersion. -/
theorem tangentMap_bijective (f : X ⟶ Y) [f.IsOver (Spec (.of k))] {x : X} {y : Y}
    (h : f x = y) [IsIso (f.stalkMap x)] : Function.Bijective (f.tangentMap k h) := by
  rw [tangentMap_eq_dualMap]
  -- `LinearEquiv.dualMap` is `LinearMap.dualMap` of the underlying linear map, by definition.
  exact (LinearEquiv.ofBijective _
    (AlgHom.cotangentSpaceMap_bijective (f.stalkAlgHom_bijective k h))).dualMap.bijective

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] {x : X}

/-- At a point with residue field `k`, the Zariski tangent space, which is the dual of
`𝔪_x ⧸ 𝔪_x ^ 2` over the residue field, is its dual over `k`. -/
def zariskiTangentSpaceEquivDual
    (hx : Function.Surjective (algebraMap k (ResidueField (X.presheaf.stalk x)))) :
    ZariskiTangentSpace X x ≃ₗ[k] Module.Dual k (ZariskiCotangentSpace X x) :=
  (LinearMap.extendScalarsOfSurjectiveEquiv hx).symm ≪≫ₗ
    (LinearEquiv.ofBijective (Algebra.linearMap k (ResidueField (X.presheaf.stalk x)))
      ⟨(algebraMap k _).injective, hx⟩).symm.congrRight

/-- Under `zariskiTangentSpaceEquivDual`, the values of a tangent vector in the residue field
`κ(x)` are the images of its values in `k`. -/
@[simp]
theorem algebraMap_zariskiTangentSpaceEquivDual_apply
    (hx : Function.Surjective (algebraMap k (ResidueField (X.presheaf.stalk x))))
    (v : ZariskiTangentSpace X x) (w : ZariskiCotangentSpace X x) :
    algebraMap k (ResidueField (X.presheaf.stalk x)) (zariskiTangentSpaceEquivDual hx v w) =
      v w := by
  rw [zariskiTangentSpaceEquivDual, LinearEquiv.trans_apply]
  -- By definition, `LinearEquiv.congrRight` composes with the given equivalence, and the inverse of
  -- `LinearMap.extendScalarsOfSurjectiveEquiv` does not change the values of a linear map.
  exact (LinearEquiv.ofBijective (Algebra.linearMap k (ResidueField (X.presheaf.stalk x)))
    ⟨(algebraMap k _).injective, hx⟩).apply_symm_apply (v w)

/-- The inverse of `zariskiTangentSpaceEquivDual` composes a functional with `k → κ(x)`. -/
@[simp]
theorem zariskiTangentSpaceEquivDual_symm_apply
    (hx : Function.Surjective (algebraMap k (ResidueField (X.presheaf.stalk x))))
    (v : Module.Dual k (ZariskiCotangentSpace X x)) (w : ZariskiCotangentSpace X x) :
    (zariskiTangentSpaceEquivDual hx).symm v w =
      algebraMap k (ResidueField (X.presheaf.stalk x)) (v w) := by
  rw [← algebraMap_zariskiTangentSpaceEquivDual_apply hx, LinearEquiv.apply_symm_apply]

end TauCeti.AlgebraicGeometry
