/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Cover.Directed
public import TauCeti.AlgebraicGeometry.Grassmannian.Points

/-!
# Morphisms to the Grassmannian scheme from an arbitrary scheme

Let `R` be a commutative ring, `M` an `R`-module and `k` a natural number, and let `Y` be a scheme
over `Spec R`, with structure morphism `π`. The universal property of the Grassmannian scheme
`G(k, M) = Module.Grassmannian.scheme R M k` (`Module.Grassmannian.schemeHomEquiv`) describes the
morphisms `Spec A ⟶ G(k, M)` over `Spec R` as the points of `G(k, A ⊗[R] M; A)`. This file extends
it to an arbitrary scheme `Y` over `Spec R`: the morphisms `Y ⟶ G(k, M)` over `Spec R` are the
**compatible families of points** over the affine opens of `Y`, a point `N_U` of
`G(k, Γ(Y, U) ⊗[R] M)` for every affine open `U` such that `N_V` is the base change of `N_U`
along restriction `Γ(Y, U) → Γ(Y, V)` whenever `V ≤ U`
(`Module.Grassmannian.homEquivCompatiblePoints`).

A morphism `f` gives the family of points classified by its restrictions to the affine opens,
`Module.Grassmannian.sectionsPoint`, compatible by `Module.Grassmannian.map_sectionsPoint`.
Conversely, the morphisms `U ≅ Spec Γ(Y, U) ⟶ G(k, M)` classifying the points `N_U` are compatible
with the inclusions of affine opens, so they glue along the directed cover of `Y` by all of its
affine opens (Mathlib's `AlgebraicGeometry.Scheme.OpenCover.glueMorphismsOfLocallyDirected`).

## Main definitions

* `Module.Grassmannian.CompatiblePoints π M k`: the compatible families of points of the
  Grassmannian over the affine opens of `Y`.
* `Module.Grassmannian.ofCompatiblePoints N`: the morphism `Y ⟶ G(k, M)` glued from a compatible
  family `N`.
* `Module.Grassmannian.compatiblePointsOf f hf`: the family of points classified by the
  restrictions of a morphism `f` over `Spec R` to the affine opens.
* `Module.Grassmannian.homEquivCompatiblePoints π M k`: the bijection between the morphisms
  `Y ⟶ G(k, M)` over `Spec R` and the compatible families of points.

## Main results

* `Module.Grassmannian.ofCompatiblePoints_toSpec`: the glued morphism lies over `Spec R`.
* `Module.Grassmannian.fromSpec_ofCompatiblePoints`: on an affine open `U`, the glued morphism is
  the morphism classifying `N_U`.
* `Module.Grassmannian.compatiblePointsOf_ofCompatiblePoints` and
  `Module.Grassmannian.ofCompatiblePoints_compatiblePointsOf`: the two constructions are inverse.

## References

* [The Stacks Project, Tag 089R](https://stacks.math.columbia.edu/tag/089R), for the Grassmannian
  functor.
-/

public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct

namespace Module.Grassmannian

variable {R : Type u} [CommRing R] {Y : Scheme.{u}} (π : Y ⟶ Spec (.of R))
  (M : Type u) [AddCommGroup M] [Module R M] (k : ℕ)

/-- A **compatible family of points** of the Grassmannian over the affine opens of a scheme `Y`
over `Spec R`: a point `N_U` of `G(k, Γ(Y, U) ⊗[R] M)` for every affine open `U` of `Y`, for the
`R`-algebra structure induced by `π`, such that `N_V` is the base change of `N_U` along restriction
`Γ(Y, U) → Γ(Y, V)` whenever `V ≤ U`. These are the morphisms `Y ⟶ G(k, M)` over `Spec R`
(`Module.Grassmannian.homEquivCompatiblePoints`). -/
@[ext]
structure CompatiblePoints : Type u where
  /-- The point `N_U` of `G(k, Γ(Y, U) ⊗[R] M)` over the affine open `U`. -/
  point (U : Y.affineOpens) : letI := π.sectionsAlgebra U.val; G(k, Γ(Y, U) ⊗[R] M; Γ(Y, U))
  /-- For affine opens `V ≤ U`, the point `N_V` is the base change of `N_U`. -/
  map_point (U V : Y.affineOpens) (h : V.val ≤ U.val) :
    letI := π.sectionsAlgebra U.val
    letI := π.sectionsAlgebra V.val
    map (π.resₐ h) (point U) = point V

variable {π M k}

-- The morphisms `U ≅ Spec Γ(Y, U) ⟶ G(k, M)` classifying the points of a compatible family are
-- compatible with the inclusions of affine opens.
private lemma homOfLE_comp_isoSpec_hom_toSchemeHom (N : CompatiblePoints π M k)
    {U V : Y.affineOpens} (h : U.val ≤ V.val) :
    Y.homOfLE h ≫ (letI := π.sectionsAlgebra V.val;
      V.property.isoSpec.hom ≫ toSchemeHom (N.point V)) =
      letI := π.sectionsAlgebra U.val; U.property.isoSpec.hom ≫ toSchemeHom (N.point U) := by
  let := π.sectionsAlgebra U.val
  let := π.sectionsAlgebra V.val
  rw [← N.map_point V U h, toSchemeHom_map, ← AlgHom.toRingHom_eq_coe,
    Scheme.Hom.resₐ_toRingHom, CommRingCat.ofHom_hom]
  exact (Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_assoc _ _ h _).symm

-- Morphisms out of `Y` agree when they agree on `Spec Γ(Y, U)` for every affine open `U`.
private lemma hom_ext_of_fromSpec {X : Scheme.{u}} {f g : Y ⟶ X}
    (h : ∀ U : Y.affineOpens, U.property.fromSpec ≫ f = U.property.fromSpec ≫ g) : f = g := by
  refine Y.directedAffineCover.hom_ext _ _ fun U ↦ ?_
  -- The index of `directedAffineCover` is an affine open `U`, and its map is `U.ι`.
  change U.val.ι ≫ f = U.val.ι ≫ g
  rw [← U.property.isoSpec_hom_fromSpec, Category.assoc, Category.assoc, h U]

/-- The morphism `Y ⟶ G(k, M)` glued from a compatible family of points: on each affine open `U`
it is `U ≅ Spec Γ(Y, U)` followed by the morphism classifying `N_U`. -/
def ofCompatiblePoints (N : CompatiblePoints π M k) : Y ⟶ scheme R M k :=
  Y.directedAffineCover.glueMorphismsOfLocallyDirected
    (fun U ↦ letI := π.sectionsAlgebra U.val; U.property.isoSpec.hom ≫ toSchemeHom (N.point U))
    fun hUV ↦ homOfLE_comp_isoSpec_hom_toSchemeHom N hUV.le

/-- On an affine open `U` of `Y`, the glued morphism is the morphism classifying `N_U`. -/
@[reassoc]
theorem fromSpec_ofCompatiblePoints (N : CompatiblePoints π M k) (U : Y.affineOpens) :
    letI := π.sectionsAlgebra U.val
    U.property.fromSpec ≫ ofCompatiblePoints N = toSchemeHom (N.point U) := by
  let := π.sectionsAlgebra U.val
  rw [← U.property.isoSpec_inv_ι, Category.assoc]
  have h := Y.directedAffineCover.map_glueMorphismsOfLocallyDirected
    (fun U ↦ letI := π.sectionsAlgebra U.val; U.property.isoSpec.hom ≫ toSchemeHom (N.point U))
    (fun hUV ↦ homOfLE_comp_isoSpec_hom_toSchemeHom N hUV.le) U
  exact (congrArg (U.property.isoSpec.inv ≫ ·) h).trans (Iso.inv_hom_id_assoc _ _)

/-- **The glued morphism lies over `Spec R`.** -/
@[reassoc (attr := simp)]
theorem ofCompatiblePoints_toSpec (N : CompatiblePoints π M k) :
    ofCompatiblePoints N ≫ toSpec R M k = π := by
  refine hom_ext_of_fromSpec fun U ↦ ?_
  let := π.sectionsAlgebra U.val
  rw [fromSpec_ofCompatiblePoints_assoc, toSchemeHom_toSpec, π.fromSpec_toSpec U.property]

/-- **The glued morphism classifies the given points**: its restriction to each affine open `U`
classifies `N_U`. -/
@[simp]
theorem sectionsPoint_ofCompatiblePoints (N : CompatiblePoints π M k) (U : Y.affineOpens) :
    letI := π.sectionsAlgebra U.val
    sectionsPoint (ofCompatiblePoints N) (ofCompatiblePoints_toSpec N) U.property = N.point U := by
  let := π.sectionsAlgebra U.val
  exact toSchemeHom_injective ((toSchemeHom_sectionsPoint _ _ U.property).trans
    (fromSpec_ofCompatiblePoints N U))

/-- The family of points classified by the restrictions of a morphism `f : Y ⟶ G(k, M)` over
`Spec R` to the affine opens of `Y` (`Module.Grassmannian.sectionsPoint`). -/
def compatiblePointsOf (f : Y ⟶ scheme R M k) (hf : f ≫ toSpec R M k = π) :
    CompatiblePoints π M k where
  point U := sectionsPoint f hf U.property
  map_point U V h := map_sectionsPoint f hf U.property V.property h

@[simp]
theorem compatiblePointsOf_point (f : Y ⟶ scheme R M k) (hf : f ≫ toSpec R M k = π)
    (U : Y.affineOpens) :
    (compatiblePointsOf f hf).point U = sectionsPoint f hf U.property :=
  (rfl)

/-- **A morphism is glued from the points classified by its restrictions.** -/
@[simp]
theorem ofCompatiblePoints_compatiblePointsOf (f : Y ⟶ scheme R M k)
    (hf : f ≫ toSpec R M k = π) :
    ofCompatiblePoints (compatiblePointsOf f hf) = f := by
  refine hom_ext_of_fromSpec fun U ↦ ?_
  let := π.sectionsAlgebra U.val
  rw [fromSpec_ofCompatiblePoints, compatiblePointsOf_point]
  exact toSchemeHom_sectionsPoint f hf U.property

/-- **The points classified by the restrictions of the glued morphism are the given points.** -/
@[simp]
theorem compatiblePointsOf_ofCompatiblePoints (N : CompatiblePoints π M k) :
    compatiblePointsOf (ofCompatiblePoints N) (ofCompatiblePoints_toSpec N) = N :=
  CompatiblePoints.ext (funext (sectionsPoint_ofCompatiblePoints N))

variable (π M k) in
/-- **Morphisms to the Grassmannian scheme from an arbitrary scheme over `Spec R`.** For a
scheme `Y` over `Spec R`, the morphisms `Y ⟶ G(k, M)` over `Spec R` are the compatible families
of points of the Grassmannian over the affine opens of `Y`, by restriction to the affine opens
(`Module.Grassmannian.sectionsPoint`) and gluing
(`Module.Grassmannian.ofCompatiblePoints`). -/
def homEquivCompatiblePoints :
    {f : Y ⟶ scheme R M k // f ≫ toSpec R M k = π} ≃ CompatiblePoints π M k where
  toFun f := compatiblePointsOf f.val f.property
  invFun N := ⟨ofCompatiblePoints N, ofCompatiblePoints_toSpec N⟩
  left_inv f := Subtype.ext (ofCompatiblePoints_compatiblePointsOf f.val f.property)
  right_inv := compatiblePointsOf_ofCompatiblePoints

@[simp]
theorem homEquivCompatiblePoints_apply (f : {f : Y ⟶ scheme R M k // f ≫ toSpec R M k = π}) :
    homEquivCompatiblePoints π M k f = compatiblePointsOf f.val f.property :=
  (rfl)

@[simp]
theorem coe_homEquivCompatiblePoints_symm_apply (N : CompatiblePoints π M k) :
    ((homEquivCompatiblePoints π M k).symm N : Y ⟶ scheme R M k) = ofCompatiblePoints N :=
  (rfl)

end Module.Grassmannian
