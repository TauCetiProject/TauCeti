/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Monoidal
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.ChangeOfRings
public import TauCeti.CategoryTheory.Inserter.Monoidal

/-!
# Finite projective modules with an identification of two base changes

Let `a b : A →+* B` be homomorphisms of commutative rings. This file defines the category of pairs
`(M, α)` of a finite projective `A`-module `M` and a `B`-linear isomorphism
`α : B ⊗[A, a] M ≅ B ⊗[A, b] M`, and shows that it is a symmetric monoidal category. Such pairs
describe vector bundles on a quotient by a Frobenius: `A` is the ring of a fundamental annulus, `B`
the ring of its boundary circle, `a` the restriction, and `b` the restriction to the other boundary
circle followed by the Frobenius.

## Main definitions

* `TauCeti.baseChangeIdentifiedFiniteProjectiveModules a b`: the property of an object of the
  inserter of the two scalar extensions that its module is finite projective and its structure
  morphism is invertible.
* `TauCeti.BaseChangeIdentifiedFiniteProjectiveModules a b`: the category of the pairs `(M, α)`.
* `TauCeti.BaseChangeIdentifiedFiniteProjectiveModules.identification`: the isomorphism `α`
  of a pair.
* `TauCeti.BaseChangeIdentifiedFiniteProjectiveModules.of`: the pair of a finite projective
  module and an isomorphism.

## Main results

* `TauCeti.isMonoidal_baseChangeIdentifiedFiniteProjectiveModules`: the pairs are closed under
  tensor products and contain the unit, so that they form a symmetric monoidal category.
* `TauCeti.BaseChangeIdentifiedFiniteProjectiveModules.identification_tensorObj`: the
  isomorphism of a tensor product is the tensor product of the isomorphisms.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, Section II.2.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

universe u

variable {A B : Type u} [CommRing A] [CommRing B] (a b : A →+* B)

/-- The property of an `A`-module `M` with a `B`-linear map `α : B ⊗[A, a] M ⟶ B ⊗[A, b] M` that
`M` is finite projective and `α` is an isomorphism. -/
def baseChangeIdentifiedFiniteProjectiveModules :
    ObjectProperty (Inserter (ModuleCat.extendScalars.{u, u, u} a) (ModuleCat.extendScalars b)) :=
  fun M ↦ finiteProjectiveModules A M.obj ∧ IsIso M.hom

variable {a b} in
@[simp] theorem baseChangeIdentifiedFiniteProjectiveModules_iff
    {M : Inserter (ModuleCat.extendScalars.{u, u, u} a) (ModuleCat.extendScalars b)} :
    baseChangeIdentifiedFiniteProjectiveModules a b M ↔
      finiteProjectiveModules A M.obj ∧ IsIso M.hom :=
  Iff.rfl

/-- Finite projective modules with an identification of their two base changes contain the unit and
are closed under tensor products. -/
instance isMonoidal_baseChangeIdentifiedFiniteProjectiveModules :
    (baseChangeIdentifiedFiniteProjectiveModules a b).IsMonoidal where
  prop_unit := ⟨(finiteProjectiveModules A).prop_unit, Inserter.isMonoidal_isIso_hom.prop_unit⟩
  prop_tensor M N hM hN :=
    ⟨(finiteProjectiveModules A).prop_tensor hM.1 hN.1,
      Inserter.isMonoidal_isIso_hom.prop_tensor M N hM.2 hN.2⟩

/-- The category of pairs of a finite projective `A`-module `M` and an isomorphism
`B ⊗[A, a] M ≅ B ⊗[A, b] M` of its base changes along two ring homomorphisms `a b : A →+* B`. It is
an abbreviation, so that it has the symmetric monoidal structure of a full subcategory. -/
abbrev BaseChangeIdentifiedFiniteProjectiveModules :=
  (baseChangeIdentifiedFiniteProjectiveModules a b).FullSubcategory

namespace BaseChangeIdentifiedFiniteProjectiveModules

variable {a b}

instance (M : BaseChangeIdentifiedFiniteProjectiveModules a b) : Module.Finite A M.obj.obj :=
  (finiteProjectiveModules_iff.1
    (baseChangeIdentifiedFiniteProjectiveModules_iff.1 M.property).1).1

instance (M : BaseChangeIdentifiedFiniteProjectiveModules a b) : Module.Projective A M.obj.obj :=
  (finiteProjectiveModules_iff.1
    (baseChangeIdentifiedFiniteProjectiveModules_iff.1 M.property).1).2

instance (M : BaseChangeIdentifiedFiniteProjectiveModules a b) : IsIso M.obj.hom :=
  (baseChangeIdentifiedFiniteProjectiveModules_iff.1 M.property).2

/-- The isomorphism `B ⊗[A, a] M ≅ B ⊗[A, b] M` of a pair. -/
noncomputable def identification (M : BaseChangeIdentifiedFiniteProjectiveModules a b) :
    (ModuleCat.extendScalars a).obj M.obj.obj ≅ (ModuleCat.extendScalars b).obj M.obj.obj :=
  asIso M.obj.hom

@[simp] theorem identification_hom (M : BaseChangeIdentifiedFiniteProjectiveModules a b) :
    M.identification.hom = M.obj.hom := (rfl)

@[simp] theorem identification_inv (M : BaseChangeIdentifiedFiniteProjectiveModules a b) :
    M.identification.inv = inv M.obj.hom := (rfl)

/-- The pair of a finite projective `A`-module `M` and an isomorphism
`B ⊗[A, a] M ≅ B ⊗[A, b] M`. The body is exposed because the types of `of_obj_hom` and
`identification_of` contain the module of the pair. -/
@[expose] noncomputable def of (M : ModuleCat.{u} A) [Module.Finite A M] [Module.Projective A M]
    (α : (ModuleCat.extendScalars a).obj M ≅ (ModuleCat.extendScalars b).obj M) :
    BaseChangeIdentifiedFiniteProjectiveModules a b :=
  ⟨⟨α.hom⟩, baseChangeIdentifiedFiniteProjectiveModules_iff.2
    ⟨finiteProjectiveModules_iff.2 ⟨inferInstance, inferInstance⟩, inferInstanceAs (IsIso α.hom)⟩⟩

@[simp] theorem of_obj_obj (M : ModuleCat.{u} A) [Module.Finite A M] [Module.Projective A M]
    (α : (ModuleCat.extendScalars a).obj M ≅ (ModuleCat.extendScalars b).obj M) :
    (of M α).obj.obj = M := (rfl)

@[simp] theorem of_obj_hom (M : ModuleCat.{u} A) [Module.Finite A M] [Module.Projective A M]
    (α : (ModuleCat.extendScalars a).obj M ≅ (ModuleCat.extendScalars b).obj M) :
    (of M α).obj.hom = α.hom := (rfl)

@[simp] theorem identification_of (M : ModuleCat.{u} A) [Module.Finite A M]
    [Module.Projective A M]
    (α : (ModuleCat.extendScalars a).obj M ≅ (ModuleCat.extendScalars b).obj M) :
    (of M α).identification = α :=
  Iso.ext (identification_hom _)

@[simp] theorem of_identification (M : BaseChangeIdentifiedFiniteProjectiveModules a b) :
    of M.obj.obj M.identification = M := (rfl)

/-- The isomorphism of a tensor product is the tensor product of the isomorphisms, under the
comparison of scalar extension with tensor products. -/
@[simp] theorem identification_tensorObj (M N : BaseChangeIdentifiedFiniteProjectiveModules a b) :
    (M ⊗ N).identification =
      (Functor.Monoidal.μIso (ModuleCat.extendScalars a) M.obj.obj N.obj.obj).symm ≪≫
        (M.identification ⊗ᵢ N.identification) ≪≫
          Functor.Monoidal.μIso (ModuleCat.extendScalars b) M.obj.obj N.obj.obj :=
  Iso.ext (Inserter.monoidalCategoryStruct_tensorObj_hom M.obj N.obj)

/-- The isomorphism of the unit is the comparison of the two base changes of `A` with `B`. -/
@[simp] theorem identification_tensorUnit :
    (𝟙_ (BaseChangeIdentifiedFiniteProjectiveModules a b)).identification =
      (Functor.Monoidal.εIso (ModuleCat.extendScalars a)).symm ≪≫
        Functor.Monoidal.εIso (ModuleCat.extendScalars b) :=
  Iso.ext Inserter.monoidalCategoryStruct_tensorUnit_hom

end BaseChangeIdentifiedFiniteProjectiveModules

end TauCeti
