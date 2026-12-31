/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Adjunction.Evaluation
public import TauCeti.CategoryTheory.GradedObject.VecTwisted
public import TauCeti.CategoryTheory.ObjectProperty.FiniteProducts
public import TauCeti.CategoryTheory.ObjectProperty.Kernels

/-!
# The abelian category of finite-dimensional twisted graded vector spaces

Over a field, subobjects and quotients of finite-dimensional vector spaces are again
finite-dimensional, and every vector space is projective.  Consequently the objects defining
`VecTwisted k G c` are closed under subobjects, quotients and finite products in the pointwise
abelian category of graded vector spaces.  This gives `VecTwisted k G c` its inherited abelian
structure.

For a group grading this also supplies the coequalizers used by relative tensor products of
internal bimodules.  Tensoring preserves them: `VecTwisted` is rigid, so either tensor functor is
a left adjoint.

## Main declaration

* `TauCeti.VecTwisted.abelian`: the abelian structure on `VecTwisted k G c` for a field `k`.
-/

public section

noncomputable section

open CategoryTheory Limits

universe u

namespace TauCeti.VecTwisted

variable {k G : Type u} [Field k] [Monoid G]
  (c : GradedObject.TwistingCocycle (Additive G) k)

/-- The cocycle changes only the monoidal associator, so twisted graded modules retain the
pointwise finite limits of graded modules. -/
instance twistedGradedObjectHasFiniteLimits :
    HasFiniteLimits (TwistedGradedObject c (ModuleCat.{u} k)) :=
  inferInstanceAs (HasFiniteLimits (GradedObject (Additive G) (ModuleCat.{u} k)))

/-- The cocycle changes only the monoidal associator, so twisted graded modules retain the
pointwise finite colimits of graded modules. -/
instance twistedGradedObjectHasFiniteColimits :
    HasFiniteColimits (TwistedGradedObject c (ModuleCat.{u} k)) :=
  inferInstanceAs (HasFiniteColimits (GradedObject (Additive G) (ModuleCat.{u} k)))

/-- The cocycle changes only the monoidal associator, so the ambient category of twisted graded
modules retains the pointwise abelian structure of graded modules. -/
noncomputable instance twistedGradedObjectAbelian :
    Abelian (TwistedGradedObject c (ModuleCat.{u} k)) :=
  inferInstanceAs (Abelian (GradedObject (Additive G) (ModuleCat.{u} k)))

/-- The zero graded vector space belongs to `VecTwisted`. -/
instance objectsContainsZero : (objects k G c).ContainsZero where
  exists_zero := by
    let Z : TwistedGradedObject c (ModuleCat.{u} k) := fun _ ↦ ModuleCat.of k PUnit
    refine ⟨Z, ?_, ?_⟩
    · rw [IsZero.iff_id_eq_zero]
      funext g
      exact (ModuleCat.isZero_of_subsingleton (Z g)).eq_of_src _ _
    · rw [objects_iff]
      refine ⟨(GradedObject.hasFiniteSupport_iff Z).2 ⟨∅, fun g _ ↦ ?_⟩, fun g ↦ ⟨?_, ?_⟩⟩
      · exact ModuleCat.isZero_of_subsingleton (Z g)
      · infer_instance
      · infer_instance

/-- The defining property of `VecTwisted` is closed under subobjects over a field. -/
instance objectsIsClosedUnderSubobjects : (objects k G c).IsClosedUnderSubobjects where
  prop_of_mono {X Y} f hf hY := by
    rw [objects_iff] at hY ⊢
    unfold TwistedGradedObject at X Y f
    have _ : Mono f := hf
    refine ⟨ObjectProperty.prop_of_mono (P := GradedObject.HasFiniteSupport) f hY.1,
      fun g ↦ ⟨?_, inferInstance⟩⟩
    have _ : Module.Finite k (Y g) := (hY.2 g).1
    have hfg : Mono (f g) := by
      change Mono ((GradedObject.eval g).map f)
      exact (GradedObject.eval g).map_mono f
    exact Module.Finite.of_injective (f g).hom
      ((ModuleCat.mono_iff_injective (f g)).1 hfg)

/-- The defining property of `VecTwisted` is closed under quotients over a field. -/
instance objectsIsClosedUnderQuotients : (objects k G c).IsClosedUnderQuotients where
  prop_of_epi {X Y} f hf hX := by
    rw [objects_iff] at hX ⊢
    unfold TwistedGradedObject at X Y f
    have _ : Epi f := hf
    refine ⟨ObjectProperty.prop_of_epi (P := GradedObject.HasFiniteSupport) f hX.1,
      fun g ↦ ⟨?_, inferInstance⟩⟩
    have _ : Module.Finite k (X g) := (hX.2 g).1
    have hfg : Epi (f g) := by
      change Epi ((GradedObject.eval g).map f)
      exact (GradedObject.eval g).map_epi f
    exact Module.Finite.of_surjective (f g).hom
      ((ModuleCat.epi_iff_surjective (f g)).1 hfg)

/-- The defining property of `VecTwisted` is closed under binary products over a field. -/
instance objectsIsClosedUnderBinaryProducts : (objects k G c).IsClosedUnderBinaryProducts :=
  (objects k G c).isClosedUnderBinaryProducts_of_prop_biprod fun X Y hX hY ↦ by
    rw [objects_iff] at hX hY ⊢
    let hpre : Preadditive (GradedObject (Additive G) (ModuleCat.{u} k)) :=
      TauCeti.gradedObjectPreadditive _
    let hzero : HasZeroMorphisms (GradedObject (Additive G) (ModuleCat.{u} k)) :=
      GradedObject.hasZeroMorphisms (Additive G)
    let hproducts : HasBinaryProducts (GradedObject (Additive G) (ModuleCat.{u} k)) :=
      hasLimitsOfShape_discrete _ WalkingPair
    let hbiproducts : HasBinaryBiproducts
        (GradedObject (Additive G) (ModuleCat.{u} k)) :=
      @HasBinaryBiproducts.of_hasBinaryProducts _ _ hpre hproducts
    let hbiproduct : HasBinaryBiproduct X Y := hbiproducts.has_binary_biproduct X Y
    refine ⟨@ObjectProperty.prop_biprod_of_isClosedUnderBinaryProducts _ _ hzero
      GradedObject.HasFiniteSupport _ X Y hbiproduct hX.1 hY.1,
      fun g ↦ ⟨?_, inferInstance⟩⟩
    have _ : Module.Finite k (X g) := (hX.2 g).1
    have _ : Module.Finite k (Y g) := (hY.2 g).1
    have hfiniteBiprod : Module.Finite k (((X g) ⊞ (Y g) : ModuleCat k) : Type u) :=
      Module.Finite.equiv (ModuleCat.biprodIsoProd (X g) (Y g)).symm.toLinearEquiv
    let F := GradedObject.eval (C := ModuleCat.{u} k) (β := Additive G) g
    let hpresZero : F.PreservesZeroMorphisms := inferInstance
    let hpres : PreservesBinaryBiproducts F :=
      @preservesBinaryBiproducts_of_preservesBinaryProducts _ _ hpre _ _ _ F hpresZero _
    let e := @Functor.mapBiprod _ _ _ _ hzero _ F X Y hbiproduct hpresZero hpres.preserves
    exact @Module.Finite.equiv k _ _ _ _ _ _ _ hfiniteBiprod e.symm.toLinearEquiv

/-- The defining property of `VecTwisted` is closed under finite products over a field. -/
instance objectsIsClosedUnderFiniteProducts : (objects k G c).IsClosedUnderFiniteProducts :=
  .mk'

/-- Finite-dimensional twisted graded vector spaces form an abelian category. -/
noncomputable instance abelian : Abelian (VecTwisted k G c) :=
  inferInstanceAs (Abelian (objects k G c).FullSubcategory)

end TauCeti.VecTwisted
