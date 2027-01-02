/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EnriquesSurface.Family.AlgebraicSpace
public import TauCeti.Examples.AlgebraicGeometry.EnriquesSurface.Family

/-!
# Checks on families of Enriques surfaces whose total space is an algebraic space

For an Enriques surface `X` over a field `k`, the constant family over `Spec k[t]` is a family of
Enriques surfaces as a morphism of algebraic spaces, and so is its restriction to the nonreduced
base `Spec k[t]/(t²)`. The constant family over `Spec k[t]` with fibre the projective plane is not a
family of Enriques surfaces.

The families form a category fibred in groupoids over algebraic spaces, and isomorphisms over the
base are the same as arrows over its identity.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.SymmetricAlgebra
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace TauCeti.Examples

universe u

variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]

/-- The constant family over `Spec k[t]` with fibre an Enriques surface over `k` is a family of
Enriques surfaces. -/
theorem isEnriquesFamilySpace_constant_affineLine {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (h : IsEnriques k X) :
    IsEnriquesFamilySpace (AlgSpace.ofScheme.map (pullback.snd (X ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k)))))) :=
  isEnriquesFamilySpace_ofScheme_map_iff.2 (isEnriquesFamily_constant_affineLine h)

-- The restriction of a family over `Spec k[t]` to the nonreduced closed subscheme `Spec k[t]/(t²)`
-- is a family, for every algebraic space `Y` over `Spec k[t]`.
example {Y : AlgSpace.{u}} {f : Y ⟶ AlgSpace.ofScheme.obj (Spec (.of (Polynomial k)))}
    (hf : IsEnriquesFamilySpace f) :
    IsEnriquesFamilySpace (pullback.snd f (AlgSpace.ofScheme.map (Spec.map (CommRingCat.ofHom
      (Ideal.Quotient.mk (Ideal.span {(Polynomial.X ^ 2 : Polynomial k)})))))) :=
  hf.of_isPullback (.of_hasPullback _ _)

-- In particular this holds for the constant family with fibre an Enriques surface.
example {X : Scheme.{u}} [X.Over (Spec (.of k))] (h : IsEnriques k X) :
    IsEnriquesFamilySpace (pullback.snd
      (AlgSpace.ofScheme.map (pullback.snd (X ↘ Spec (.of k))
        (Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))))))
      (AlgSpace.ofScheme.map (Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.mk (Ideal.span {(Polynomial.X ^ 2 : Polynomial k)})))))) :=
  (isEnriquesFamilySpace_constant_affineLine h).of_isPullback (.of_hasPullback _ _)

-- The projective plane over `Spec k[t]` is not a family of Enriques surfaces.
example (hV : Module.finrank k V = 3) :
    ¬IsEnriquesFamilySpace (AlgSpace.ofScheme.map
      (pullback.snd (Proj (homogeneousSubmodule k V) ↘ Spec (.of k))
        (Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k)))))) :=
  fun h ↦ not_isEnriquesFamily_projectivePlane hV _ (isEnriquesFamilySpace_ofScheme_map_iff.1 h)

-- The families and their cartesian squares form a category fibred in groupoids.
example : (MorphismProperty.CartesianArrow.forget enriquesFamilySpaces.{u}).IsFiberedInGroupoids :=
  inferInstance

-- An isomorphism over `S` between families over `S` is an arrow over the identity of `S`.
noncomputable example {S : Scheme.{u}} {Y₁ Y₂ : AlgSpace.{u}} {f₁ : Y₁ ⟶ AlgSpace.ofScheme.obj S}
    {f₂ : Y₂ ⟶ AlgSpace.ofScheme.obj S} (h₁ : IsEnriquesFamilySpace f₁)
    (h₂ : IsEnriquesFamilySpace f₂) (e : Over.mk f₁ ≅ Over.mk f₂) :
    (⟨_, _, f₁, h₁⟩ : EnriquesFamilySpace.{u}) ⟶ ⟨_, _, f₂, h₂⟩ :=
  ((MorphismProperty.CartesianArrow.homOverIdEquivIsoOver
    (P := enriquesFamilySpaces) h₁ h₂).symm e).val

end TauCeti.Examples
