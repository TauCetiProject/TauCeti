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

* `RingHom.baseChangeIdentifiedFiniteProjectiveModules a b`: the property of an object of the
  inserter of the two scalar extensions that its module is finite projective and its structure
  morphism is invertible.
* `RingHom.BaseChangeIdentifiedFiniteProjectiveModules a b`: the category of the pairs `(M, α)`.
* `RingHom.BaseChangeIdentifiedFiniteProjectiveModules.identification`: the isomorphism `α`
  of a pair.
* `RingHom.BaseChangeIdentifiedFiniteProjectiveModules.of`: the pair of a finite projective
  module and an isomorphism.

* `RingHom.BaseChangeIdentifiedFiniteProjectiveModules.forget`: the braided monoidal functor to
  the underlying modules.
* `RingHom.BaseChangeIdentifiedFiniteProjectiveModules.homMk` and
  `RingHom.BaseChangeIdentifiedFiniteProjectiveModules.isoMk`: morphisms and isomorphisms from
  compatible module maps.

## Main results

* `RingHom.isMonoidal_baseChangeIdentifiedFiniteProjectiveModules`: the pairs are closed under
  tensor products and contain the unit, so that they form a symmetric monoidal category.
* `RingHom.BaseChangeIdentifiedFiniteProjectiveModules.identification_tensorObj`: the
  isomorphism of a tensor product is the tensor product of the isomorphisms.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, Section II.2.
-/

public section

open CategoryTheory MonoidalCategory

namespace RingHom

open TauCeti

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
  prop_unit := ⟨(finiteProjectiveModules A).prop_unit, Inserter.isMonoidalIsIsoHom.prop_unit⟩
  prop_tensor M N hM hN :=
    ⟨(finiteProjectiveModules A).prop_tensor hM.1 hN.1,
      Inserter.isMonoidalIsIsoHom.prop_tensor M N hM.2 hN.2⟩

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

noncomputable section

variable {M N : BaseChangeIdentifiedFiniteProjectiveModules a b}

/-- The underlying module map of a morphism of pairs intertwines the two base-change
identifications. -/
@[reassoc (attr := grind _=_)]
theorem comm (f : M ⟶ N) :
    (ModuleCat.extendScalars a).map f.hom.hom ≫ N.identification.hom =
      M.identification.hom ≫ (ModuleCat.extendScalars b).map f.hom.hom := by
  simpa only [identification_hom] using f.hom.comm

/-- Two morphisms of pairs agree when their underlying module maps agree. -/
@[ext]
theorem hom_ext {f g : M ⟶ N} (h : f.hom.hom = g.hom.hom) : f = g :=
  ObjectProperty.hom_ext _ (Inserter.hom_ext h)

/-- A morphism of pairs from a module map intertwining the base-change identifications. -/
def homMk (f : M.obj.obj ⟶ N.obj.obj)
    (h : (ModuleCat.extendScalars a).map f ≫ N.identification.hom =
      M.identification.hom ≫ (ModuleCat.extendScalars b).map f) : M ⟶ N :=
  ObjectProperty.homMk ⟨f, by
    simpa only [identification_hom] using h⟩

@[simp] theorem homMk_hom_hom (f : M.obj.obj ⟶ N.obj.obj) (h) : (homMk f h).hom.hom = f :=
  (rfl)

/-- An isomorphism of pairs from a module isomorphism intertwining the base-change
identifications. -/
def isoMk (e : M.obj.obj ≅ N.obj.obj)
    (h : (ModuleCat.extendScalars a).map e.hom ≫ N.identification.hom =
      M.identification.hom ≫ (ModuleCat.extendScalars b).map e.hom) : M ≅ N :=
  ObjectProperty.isoMk _ (Inserter.mkIso e (by
    simpa only [identification_hom] using h))

@[simp] theorem isoMk_hom_hom_hom (e : M.obj.obj ≅ N.obj.obj) (h) :
    (isoMk e h).hom.hom.hom = e.hom :=
  (rfl)

@[simp] theorem isoMk_inv_hom_hom (e : M.obj.obj ≅ N.obj.obj) (h) :
    (isoMk e h).inv.hom.hom = e.inv :=
  (rfl)

variable (a b) in
/-- The forgetful functor from pairs to `A`-modules. -/
-- Exposed so that `(forget a b).obj M` reduces to `M.obj.obj` in dependent morphism types.
@[expose] def forget : BaseChangeIdentifiedFiniteProjectiveModules a b ⥤ ModuleCat.{u} A :=
  ObjectProperty.ι _ ⋙ Inserter.proj _ _

@[simp] theorem forget_obj (M : BaseChangeIdentifiedFiniteProjectiveModules a b) :
    (forget a b).obj M = M.obj.obj := (rfl)

@[simp] theorem forget_map (f : M ⟶ N) : (forget a b).map f = f.hom.hom := (rfl)

/-- The forgetful functor preserves the tensor product and unit. -/
instance : (forget a b).Monoidal :=
  inferInstanceAs (ObjectProperty.ι _ ⋙ Inserter.proj _ _).Monoidal

/-- The forgetful functor preserves the braiding. -/
instance : (forget a b).Braided :=
  inferInstanceAs (ObjectProperty.ι _ ⋙ Inserter.proj _ _).Braided

@[simp] theorem braiding_hom_hom_hom (M N : BaseChangeIdentifiedFiniteProjectiveModules a b) :
    (β_ M N).hom.hom.hom = (β_ M.obj.obj N.obj.obj).hom := (rfl)

@[simp] theorem braiding_inv_hom_hom (M N : BaseChangeIdentifiedFiniteProjectiveModules a b) :
    (β_ M N).inv.hom.hom = (β_ M.obj.obj N.obj.obj).inv := (rfl)

/-- The unit map of the forgetful functor is the identity. -/
@[simp] theorem forget_ε : Functor.LaxMonoidal.ε (forget a b) = 𝟙 (𝟙_ (ModuleCat A)) := (rfl)

/-- The inverse unit map of the forgetful functor is the identity. -/
@[simp] theorem forget_η : Functor.OplaxMonoidal.η (forget a b) = 𝟙 (𝟙_ (ModuleCat A)) := (rfl)

/-- The tensor map of the forgetful functor is the identity. -/
@[simp] theorem forget_μ (M N : BaseChangeIdentifiedFiniteProjectiveModules a b) :
    Functor.LaxMonoidal.μ (forget a b) M N = 𝟙 (M.obj.obj ⊗ N.obj.obj) := (rfl)

/-- The inverse tensor map of the forgetful functor is the identity. -/
@[simp] theorem forget_δ (M N : BaseChangeIdentifiedFiniteProjectiveModules a b) :
    Functor.OplaxMonoidal.δ (forget a b) M N = 𝟙 (M.obj.obj ⊗ N.obj.obj) := (rfl)

instance : (forget a b).Faithful :=
  inferInstanceAs (ObjectProperty.ι _ ⋙ Inserter.proj _ _).Faithful

/-- A morphism of pairs is an isomorphism when its underlying module map is. -/
instance : (forget a b).ReflectsIsomorphisms :=
  inferInstanceAs (ObjectProperty.ι _ ⋙ Inserter.proj _ _).ReflectsIsomorphisms

end

end BaseChangeIdentifiedFiniteProjectiveModules

end RingHom
