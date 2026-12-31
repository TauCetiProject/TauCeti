/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Square
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Monoidal
public import TauCeti.Algebra.Ring.Hom
public import TauCeti.CategoryTheory.Inserter.Monoidal
import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Counit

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

* `RingHom.BaseChangeIdentifiedFiniteProjectiveModules.baseChange`: extension along two
  commuting squares, with the transported isomorphism `baseChangeIdentification` and the
  monoidal comparison `baseChangeCompForgetIso` with extension of scalars on underlying modules.
* `RingHom.BaseChangeIdentifiedFiniteProjectiveModules.baseChangeId` and
  `RingHom.BaseChangeIdentifiedFiniteProjectiveModules.baseChangeComp`: monoidal comparisons
  with the identity and successive extensions for identity and pasted squares.

## Main results

* `RingHom.isMonoidal_baseChangeIdentifiedFiniteProjectiveModules`: the pairs are closed under
  tensor products and contain the unit, so that they form a symmetric monoidal category.
* `RingHom.BaseChangeIdentifiedFiniteProjectiveModules.identification_tensorObj`: the
  isomorphism of a tensor product is the tensor product of the isomorphisms.
* `RingHom.BaseChangeIdentifiedFiniteProjectiveModules.tensor_identification_hom_one_tmul` and
  `RingHom.BaseChangeIdentifiedFiniteProjectiveModules.baseChangeIdentification_hom_one_tmul`
  give the corresponding formulas on pure tensors for tensor products and base change.
* `RingHom.BaseChangeIdentifiedFiniteProjectiveModules.tensorUnit_identification_hom_one_tmul`
  gives the unit identification on `1 ⊗ x`.
* `RingHom.BaseChangeIdentifiedFiniteProjectiveModules.baseChangeBraided`: extension along
  two commuting squares preserves the unit, tensor products and braiding.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, Section II.2.
* The comparisons generalize those for `TauCeti.Prismatic.FCrystal.OverPrism`.
-/

public section

open CategoryTheory MonoidalCategory
open scoped ChangeOfRings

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
  Iso.ext ((Inserter.monoidalCategoryStruct_tensorObj_hom M.obj N.obj).trans
    (Functor.tensorObjHom_def _ _))

/-- The identification of a tensor product sends `1 ⊗ (m ⊗ n)` to the tensor of the
images of `1 ⊗ m` and `1 ⊗ n`, under the tensor comparison for the second map. -/
-- Use this formula explicitly. The simp rules first expand the identification or its hom.
theorem tensor_identification_hom_one_tmul (M N : BaseChangeIdentifiedFiniteProjectiveModules a b)
    (m : M.obj.obj) (n : N.obj.obj) :
    (M ⊗ N).identification.hom ((1 : B) ⊗ₜ[A,a] (m ⊗ₜ[A] n)) =
      Functor.LaxMonoidal.μ (ModuleCat.extendScalars b) M.obj.obj N.obj.obj
        (M.identification.hom ((1 : B) ⊗ₜ[A,a] m) ⊗ₜ[B]
          N.identification.hom ((1 : B) ⊗ₜ[A,a] n)) := by
  rw [identification_tensorObj M N]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv,
    tensorIso_hom, Functor.Monoidal.μIso_hom]
  -- The carrier of the tensor in the full subcategory reduces to the module tensor.
  erw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.extendScalars_δ_tmul,
    ModuleCat.MonoidalCategory.tensorHom_tmul]

/-- The isomorphism of the unit is the comparison of the two base changes of `A` with `B`. -/
@[simp] theorem identification_tensorUnit :
    (𝟙_ (BaseChangeIdentifiedFiniteProjectiveModules a b)).identification =
      (Functor.Monoidal.εIso (ModuleCat.extendScalars a)).symm ≪≫
        Functor.Monoidal.εIso (ModuleCat.extendScalars b) :=
  Iso.ext Inserter.monoidalCategoryStruct_tensorUnit_hom

variable (a b) in
/-- The identification of the unit sends `1 ⊗ x` along `a` to `a x ⊗ 1` along `b`. -/
theorem tensorUnit_identification_hom_one_tmul (x : A) :
    (𝟙_ (BaseChangeIdentifiedFiniteProjectiveModules a b)).identification.hom
        ((1 : B) ⊗ₜ[A,a] x) = a x ⊗ₜ[A,b] (1 : A) := by
  rw [identification_tensorUnit, Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.εIso_inv,
    Functor.Monoidal.εIso_hom]
  -- The carrier of the unit in the full subcategory reduces to ModuleCat.of A A.
  erw [ModuleCat.comp_apply, ModuleCat.extendScalars_η_tmul, mul_one,
    ModuleCat.extendScalars_ε_apply]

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

open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- The unit map of the forgetful functor is the identity. -/
@[simp] theorem forget_ε : Functor.LaxMonoidal.ε (forget a b) = 𝟙 (𝟙_ (ModuleCat A)) := by
  refine (comp_ε (baseChangeIdentifiedFiniteProjectiveModules a b).ι
    (Inserter.proj (ModuleCat.extendScalars a) (ModuleCat.extendScalars b))).trans ?_
  simp only [ObjectProperty.ι_ε, Inserter.proj_ε]
  -- The inclusion and projection preserve the unit and tensor objects definitionally.
  erw [(Inserter.proj (ModuleCat.extendScalars a) (ModuleCat.extendScalars b)).map_id,
    Category.comp_id]

/-- The inverse unit map of the forgetful functor is the identity. -/
@[simp] theorem forget_η : Functor.OplaxMonoidal.η (forget a b) = 𝟙 (𝟙_ (ModuleCat A)) := by
  refine (comp_η (baseChangeIdentifiedFiniteProjectiveModules a b).ι
    (Inserter.proj (ModuleCat.extendScalars a) (ModuleCat.extendScalars b))).trans ?_
  simp only [ObjectProperty.ι_η, Inserter.proj_η]
  -- The inclusion and projection preserve the unit and tensor objects definitionally.
  erw [(Inserter.proj (ModuleCat.extendScalars a) (ModuleCat.extendScalars b)).map_id,
    Category.id_comp]

/-- The tensor map of the forgetful functor is the identity. -/
@[simp] theorem forget_μ (M N : BaseChangeIdentifiedFiniteProjectiveModules a b) :
    Functor.LaxMonoidal.μ (forget a b) M N = 𝟙 (M.obj.obj ⊗ N.obj.obj) := by
  refine (comp_μ (baseChangeIdentifiedFiniteProjectiveModules a b).ι
    (Inserter.proj (ModuleCat.extendScalars a) (ModuleCat.extendScalars b)) M N).trans ?_
  simp only [ObjectProperty.ι_μ, Inserter.proj_μ, ObjectProperty.ι_obj]
  -- The inclusion and projection preserve the unit and tensor objects definitionally.
  erw [(Inserter.proj (ModuleCat.extendScalars a) (ModuleCat.extendScalars b)).map_id,
    Category.comp_id]

/-- The inverse tensor map of the forgetful functor is the identity. -/
@[simp] theorem forget_δ (M N : BaseChangeIdentifiedFiniteProjectiveModules a b) :
    Functor.OplaxMonoidal.δ (forget a b) M N = 𝟙 (M.obj.obj ⊗ N.obj.obj) := by
  refine (comp_δ (baseChangeIdentifiedFiniteProjectiveModules a b).ι
    (Inserter.proj (ModuleCat.extendScalars a) (ModuleCat.extendScalars b)) M N).trans ?_
  simp only [ObjectProperty.ι_δ, Inserter.proj_δ, ObjectProperty.ι_obj]
  -- The inclusion and projection preserve the unit and tensor objects definitionally.
  erw [(Inserter.proj (ModuleCat.extendScalars a) (ModuleCat.extendScalars b)).map_id,
    Category.id_comp]

instance : (forget a b).Faithful :=
  inferInstanceAs (ObjectProperty.ι _ ⋙ Inserter.proj _ _).Faithful

/-- A morphism of pairs is an isomorphism when its underlying module map is. -/
instance : (forget a b).ReflectsIsomorphisms :=
  inferInstanceAs (ObjectProperty.ι _ ⋙ Inserter.proj _ _).ReflectsIsomorphisms

/-- The tensor product of morphisms acts by the tensor product of the underlying maps. -/
@[simp] theorem tensorHom_hom_hom {M' N' : BaseChangeIdentifiedFiniteProjectiveModules a b}
    (f : M ⟶ M') (g : N ⟶ N') : (f ⊗ₘ g).hom.hom = f.hom.hom ⊗ₘ g.hom.hom := by
  have h := (μ_natural (forget a b) f g).symm
  simp only [forget_μ, forget_map] at h
  -- The forgetful functor preserves tensor objects definitionally.
  refine (Category.id_comp (f ⊗ₘ g).hom.hom).symm.trans ?_
  exact h.trans (Category.comp_id (f.hom.hom ⊗ₘ g.hom.hom))

section BaseChange

variable {L L' : Type u} [CommRing L] [CommRing L']
  {a₁ b₁ : A →+* L} {a₂ b₂ : B →+* L'} (f : A →+* B) (g : L →+* L')
  (ha : a₂.comp f = g.comp a₁) (hb : b₂.comp f = g.comp b₁)

/-- Base change along two commutative squares restricts the map of iso-inserters to
finite projective modules. The body is exposed for the dependent projection formulas. -/
@[expose] def baseChange :
    BaseChangeIdentifiedFiniteProjectiveModules a₁ b₁ ⥤
      BaseChangeIdentifiedFiniteProjectiveModules a₂ b₂ :=
  let i : BaseChangeIdentifiedFiniteProjectiveModules a₁ b₁ ⥤
      Inserter.IsoInserter (ModuleCat.extendScalars a₁) (ModuleCat.extendScalars b₁) :=
    ObjectProperty.ιOfLE (fun _ h ↦ (baseChangeIdentifiedFiniteProjectiveModules_iff.mp h).2)
  let T := Inserter.IsoInserter.map (ModuleCat.extendScalars f) (ModuleCat.extendScalars g)
    (ModuleCat.extendScalarsSquareIso f a₂ a₁ g ha).symm
    (ModuleCat.extendScalarsSquareIso f b₂ b₁ g hb).symm
  (baseChangeIdentifiedFiniteProjectiveModules a₂ b₂).lift
    (i ⋙ T ⋙ ObjectProperty.ι _) fun M ↦
      baseChangeIdentifiedFiniteProjectiveModules_iff.mpr
        ⟨finiteProjectiveModules_iff.mpr
          ⟨inferInstanceAs (Module.Finite B ((ModuleCat.extendScalars f).obj M.obj.obj)),
            inferInstanceAs (Module.Projective B ((ModuleCat.extendScalars f).obj M.obj.obj))⟩,
          (T.obj (i.obj M)).property⟩

/-- The underlying module is the extension of scalars along `f`. -/
@[simp] theorem baseChange_obj_obj_obj (M : BaseChangeIdentifiedFiniteProjectiveModules a₁ b₁) :
    ((baseChange f g ha hb).obj M).obj.obj = (ModuleCat.extendScalars f).obj M.obj.obj := by
  simp only [baseChange, ObjectProperty.lift_obj_obj, Functor.comp_obj, ObjectProperty.ι_obj,
    Inserter.IsoInserter.map_obj_obj_obj, ObjectProperty.ιOfLE_obj_obj]

/-- On underlying maps, base change extends scalars along `f`. -/
@[simp] theorem baseChange_map_hom_hom {M N : BaseChangeIdentifiedFiniteProjectiveModules a₁ b₁}
    (α : M ⟶ N) :
    ((baseChange f g ha hb).map α).hom.hom = (ModuleCat.extendScalars f).map α.hom.hom := by
  let i : BaseChangeIdentifiedFiniteProjectiveModules a₁ b₁ ⥤
      Inserter.IsoInserter (ModuleCat.extendScalars a₁) (ModuleCat.extendScalars b₁) :=
    ObjectProperty.ιOfLE (fun _ h ↦ (baseChangeIdentifiedFiniteProjectiveModules_iff.mp h).2)
  -- In `baseChange`, projecting through `ObjectProperty.lift` recovers the iso-inserter map.
  -- The morphism `i.map α` for `ιOfLE` has underlying module map `α.hom.hom` by definition.
  exact Inserter.IsoInserter.map_map_hom_hom
    (ModuleCat.extendScalars f) (ModuleCat.extendScalars g)
    (ModuleCat.extendScalarsSquareIso f a₂ a₁ g ha).symm
    (ModuleCat.extendScalarsSquareIso f b₂ b₁ g hb).symm (i.map α)

/-- The identification transported along the two commutative squares. -/
def baseChangeIdentification (M : BaseChangeIdentifiedFiniteProjectiveModules a₁ b₁) :
    (ModuleCat.extendScalars a₂).obj ((ModuleCat.extendScalars f).obj M.obj.obj) ≅
      (ModuleCat.extendScalars b₂).obj ((ModuleCat.extendScalars f).obj M.obj.obj) :=
  ((baseChange f g ha hb).obj M).identification

/-- The identification of the new pair is the transport along both squares. -/
@[simp] theorem baseChange_obj_identification
    (M : BaseChangeIdentifiedFiniteProjectiveModules a₁ b₁) :
    ((baseChange f g ha hb).obj M).identification = baseChangeIdentification f g ha hb M := (rfl)

/-- The forward map uses the first square and then the inverse of the second. -/
theorem baseChangeIdentification_hom (M : BaseChangeIdentifiedFiniteProjectiveModules a₁ b₁) :
    (baseChangeIdentification f g ha hb M).hom =
      (ModuleCat.extendScalarsSquareIso f a₂ a₁ g ha).hom.app M.obj.obj ≫
        (ModuleCat.extendScalars g).map M.identification.hom ≫
          (ModuleCat.extendScalarsSquareIso f b₂ b₁ g hb).inv.app M.obj.obj := by
  simp only [baseChangeIdentification, identification_hom, baseChange, ObjectProperty.lift_obj_obj,
    Functor.comp_obj, ObjectProperty.ι_obj, Inserter.IsoInserter.map_obj_obj_hom,
    ObjectProperty.ιOfLE_obj_obj, Iso.symm_inv, Iso.symm_hom]

/-- The transported identification intertwines the inverse square comparisons. -/
@[reassoc]
theorem baseChangeIdentification_hom_comm
    (M : BaseChangeIdentifiedFiniteProjectiveModules a₁ b₁) :
    (ModuleCat.extendScalarsSquareIso f a₂ a₁ g ha).inv.app M.obj.obj ≫
        (baseChangeIdentification f g ha hb M).hom =
      (ModuleCat.extendScalars g).map M.identification.hom ≫
        (ModuleCat.extendScalarsSquareIso f b₂ b₁ g hb).inv.app M.obj.obj := by
  rw [baseChangeIdentification_hom]
  exact Iso.inv_hom_id_app_assoc (ModuleCat.extendScalarsSquareIso f a₂ a₁ g ha) M.obj.obj _

/-- The inverse map uses the second square and then the inverse of the first. -/
theorem baseChangeIdentification_inv (M : BaseChangeIdentifiedFiniteProjectiveModules a₁ b₁) :
    (baseChangeIdentification f g ha hb M).inv =
      (ModuleCat.extendScalarsSquareIso f b₂ b₁ g hb).hom.app M.obj.obj ≫
        (ModuleCat.extendScalars g).map M.identification.inv ≫
          (ModuleCat.extendScalarsSquareIso f a₂ a₁ g ha).inv.app M.obj.obj := by
  rw [← cancel_epi (baseChangeIdentification f g ha hb M).hom, Iso.hom_inv_id,
    baseChangeIdentification_hom]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id]
  -- The square and the extension see definitionally equal underlying modules.
  erw [(ModuleCat.extendScalars g).map_id, Category.id_comp]
  exact (Iso.hom_inv_id_app (ModuleCat.extendScalarsSquareIso f a₂ a₁ g ha) M.obj.obj).symm

/-- On `1 ⊗ (1 ⊗ m)`, transport applies the old identification to `1 ⊗ m` and returns
along the second square. -/
@[simp] theorem baseChangeIdentification_hom_one_tmul
    (M : BaseChangeIdentifiedFiniteProjectiveModules a₁ b₁) (m : M.obj.obj) :
    (baseChangeIdentification f g ha hb M).hom
        (TensorProduct.tmul B (M := (ModuleCat.restrictScalars a₂).obj (ModuleCat.of L' L'))
          (N := (ModuleCat.extendScalars f).obj M.obj.obj) (1 : L') ((1 : B) ⊗ₜ[A,f] m)) =
      (ModuleCat.extendScalarsSquareIso f b₂ b₁ g hb).inv.app M.obj.obj
        ((1 : L') ⊗ₜ[L,g] M.identification.hom ((1 : L) ⊗ₜ[A,a₁] m)) := by
  rw [baseChangeIdentification_hom]
  -- Evaluate the two composites on the pure tensor before applying the square formulas.
  erw [ModuleCat.comp_apply, ModuleCat.comp_apply]
  refine congrArg ((ModuleCat.extendScalarsSquareIso f b₂ b₁ g hb).inv.app M.obj.obj) ?_
  refine (congrArg ((ModuleCat.extendScalars g).map M.identification.hom)
    (ModuleCat.extendScalarsSquareIso_hom_app_tmul f a₂ a₁ g ha M.obj.obj 1 m)).trans ?_
  exact ModuleCat.ExtendScalars.map_tmul g M.identification.hom 1 _

/-- Forgetting the transported identification gives extension of scalars along `f`. -/
def baseChangeCompForgetIso :
    baseChange f g ha hb ⋙ forget a₂ b₂ ≅
      forget a₁ b₁ ⋙ ModuleCat.extendScalars f :=
  -- Restrict the comparison of `IsoInserter.map_comp_forget` to finite projective modules.
  -- The lift and inclusions preserve the underlying module by definition. Unfolding
  -- `baseChange` and both forgetful functors gives the same extended module at `M`.
  NatIso.ofComponents (fun M ↦ Iso.refl ((ModuleCat.extendScalars f).obj M.obj.obj))
    fun α ↦ by
      simp only [Functor.comp_map, forget_map, Iso.refl_hom]
      -- The lift preserves the underlying objects by definition, so the two identity
      -- laws apply to the projected map and to its extension of scalars, respectively.
      exact (Category.comp_id ((baseChange f g ha hb).map α).hom.hom).trans
        ((baseChange_map_hom_hom f g ha hb α).trans
          (Category.id_comp ((ModuleCat.extendScalars f).map α.hom.hom)).symm)

/-- The components of `baseChangeCompForgetIso` are identities. -/
@[simp] theorem baseChangeCompForgetIso_hom_app
    (M : BaseChangeIdentifiedFiniteProjectiveModules a₁ b₁) :
    (baseChangeCompForgetIso f g ha hb).hom.app M =
      𝟙 ((ModuleCat.extendScalars f).obj M.obj.obj) := by
  -- By construction, `NatIso.ofComponents` takes the forward map of `Iso.refl` at `M`.
  exact Iso.refl_hom ((ModuleCat.extendScalars f).obj M.obj.obj)

/-- The inverse components of `baseChangeCompForgetIso` are identities. -/
@[simp] theorem baseChangeCompForgetIso_inv_app
    (M : BaseChangeIdentifiedFiniteProjectiveModules a₁ b₁) :
    (baseChangeCompForgetIso f g ha hb).inv.app M =
      𝟙 ((ModuleCat.extendScalars f).obj M.obj.obj) := by
  -- By construction, `NatIso.ofComponents` takes the inverse map of `Iso.refl` at `M`.
  exact Iso.refl_inv ((ModuleCat.extendScalars f).obj M.obj.obj)

/-- Base change along two commuting squares preserves the unit and tensor products. -/
instance baseChangeMonoidal : (baseChange f g ha hb).Monoidal := by
  unfold baseChange
  infer_instance

@[simp] theorem baseChange_ε_hom_hom :
    (ε (baseChange f g ha hb)).hom.hom = ε (ModuleCat.extendScalars f) := by
  unfold baseChangeMonoidal baseChange
  rw [ObjectProperty.lift_ε_hom, comp_ε, ObjectProperty.ιOfLE_ε]
  -- The inclusion preserves the objects in the comparison by definition.
  erw [CategoryTheory.Functor.map_id, Category.comp_id, comp_ε, ObjectProperty.ι_ε,
    Category.id_comp, ObjectProperty.ι_map, Inserter.IsoInserter.map_ε_hom_hom]

@[simp] theorem baseChange_η_hom_hom :
    (η (baseChange f g ha hb)).hom.hom = η (ModuleCat.extendScalars f) := by
  unfold baseChangeMonoidal baseChange
  rw [ObjectProperty.lift_η_hom, comp_η, ObjectProperty.ιOfLE_η]
  -- The inclusion preserves the objects in the comparison by definition.
  erw [CategoryTheory.Functor.map_id, Category.id_comp, comp_η, ObjectProperty.ι_η,
    Category.comp_id, ObjectProperty.ι_map, Inserter.IsoInserter.map_η_hom_hom]

@[simp] theorem baseChange_μ_hom_hom (M N : BaseChangeIdentifiedFiniteProjectiveModules a₁ b₁) :
    (μ (baseChange f g ha hb) M N).hom.hom = μ (ModuleCat.extendScalars f) M.obj.obj N.obj.obj := by
  unfold baseChangeMonoidal baseChange
  rw [ObjectProperty.lift_μ_hom, comp_μ, ObjectProperty.ιOfLE_μ]
  -- The inclusion preserves the objects in the comparison by definition.
  erw [CategoryTheory.Functor.map_id, Category.comp_id, comp_μ, ObjectProperty.ι_μ,
    Category.id_comp, ObjectProperty.ι_map]
  exact Inserter.IsoInserter.map_μ_hom_hom _ _ _ _ _ _

@[simp] theorem baseChange_δ_hom_hom (M N : BaseChangeIdentifiedFiniteProjectiveModules a₁ b₁) :
    (δ (baseChange f g ha hb) M N).hom.hom = δ (ModuleCat.extendScalars f) M.obj.obj N.obj.obj := by
  unfold baseChangeMonoidal baseChange
  rw [ObjectProperty.lift_δ_hom, comp_δ, ObjectProperty.ιOfLE_δ]
  -- The inclusion preserves the objects in the comparison by definition.
  erw [CategoryTheory.Functor.map_id, Category.id_comp, comp_δ, ObjectProperty.ι_δ,
    Category.comp_id, ObjectProperty.ι_map]
  exact Inserter.IsoInserter.map_δ_hom_hom _ _ _ _ _ _

/-- Base change along two commuting squares preserves the braiding. -/
instance baseChangeBraided : (baseChange f g ha hb).Braided := by
  unfold baseChange
  infer_instance

/-- Forgetting after base change agrees monoidally with extending scalars after forgetting. -/
instance baseChangeCompForgetIso_hom_isMonoidal :
    NatTrans.IsMonoidal (baseChangeCompForgetIso f g ha hb).hom where
  unit := by
    simp only [comp_ε, forget_ε, forget_map, baseChange_ε_hom_hom,
      baseChangeCompForgetIso_hom_app]
    -- The forgetful functor preserves the unit definitionally.
    erw [(ModuleCat.extendScalars f).map_id, Category.id_comp, Category.comp_id]
  tensor M N := by
    simp only [comp_μ, forget_μ, forget_map, baseChange_μ_hom_hom,
      baseChangeCompForgetIso_hom_app]
    -- The forgetful functor preserves the tensor product definitionally.
    erw [(ModuleCat.extendScalars f).map_id, tensorHom_id, id_whiskerRight, Category.id_comp,
      Category.comp_id]

end BaseChange

section Functoriality

variable (a b) in
/-- Base change along the two identity maps is naturally isomorphic to the identity. -/
def baseChangeId :
    baseChange (RingHom.id A) (RingHom.id B)
        ((RingHom.comp_id a).trans (RingHom.id_comp a).symm)
        ((RingHom.comp_id b).trans (RingHom.id_comp b).symm) ≅
      𝟭 (BaseChangeIdentifiedFiniteProjectiveModules a b) :=
  NatIso.ofComponents
    (fun M ↦ isoMk ((ModuleCat.extendScalarsId A).app M.obj.obj) (by
      -- Rewriting the identity functor's object would also change the type of the component.
      change (ModuleCat.extendScalars a).map ((ModuleCat.extendScalarsId A).hom.app M.obj.obj) ≫
          M.identification.hom =
        (baseChangeIdentification (RingHom.id A) (RingHom.id B)
          ((RingHom.comp_id a).trans (RingHom.id_comp a).symm)
          ((RingHom.comp_id b).trans (RingHom.id_comp b).symm) M).hom ≫
          (ModuleCat.extendScalars b).map ((ModuleCat.extendScalarsId A).hom.app M.obj.obj)
      apply (cancel_epi ((ModuleCat.extendScalarsSquareIso (RingHom.id A) a a (RingHom.id B)
        ((RingHom.comp_id a).trans (RingHom.id_comp a).symm)).inv.app M.obj.obj)).mp
      rw [ModuleCat.extendScalarsSquareIso_id_inv_app_assoc,
        baseChangeIdentification_hom_comm_assoc, ModuleCat.extendScalarsSquareIso_id_inv_app]
      exact ((ModuleCat.extendScalarsId B).hom.naturality M.identification.hom).symm))
    fun α ↦ hom_ext <| by
      simp only [ObjectProperty.FullSubcategory.comp_hom, Inserter.comp_hom,
        baseChange_map_hom_hom, Functor.id_map]
      -- The projected endpoints are definitionally the modules in the comparison.
      refine (congrArg (_ ≫ ·) (isoMk_hom_hom_hom _ _)).trans ?_
      refine Eq.trans ?_ (congrArg (· ≫ _) (isoMk_hom_hom_hom _ _)).symm
      exact (ModuleCat.extendScalarsId A).hom.naturality α.hom.hom

@[simp] theorem baseChangeId_hom_app_hom_hom (M : BaseChangeIdentifiedFiniteProjectiveModules a b) :
    ((baseChangeId a b).hom.app M).hom.hom = (ModuleCat.extendScalarsId A).hom.app M.obj.obj := by
  simp only [baseChangeId, NatIso.ofComponents_hom_app]
  -- The component has definitionally equal endpoints after projecting to modules.
  erw [isoMk_hom_hom_hom, Iso.app_hom]

@[simp] theorem baseChangeId_inv_app_hom_hom (M : BaseChangeIdentifiedFiniteProjectiveModules a b) :
    ((baseChangeId a b).inv.app M).hom.hom = (ModuleCat.extendScalarsId A).inv.app M.obj.obj := by
  simp only [baseChangeId, NatIso.ofComponents_inv_app]
  -- The component has definitionally equal endpoints after projecting to modules.
  erw [isoMk_inv_hom_hom, Iso.app_inv]

variable (a b) in
/-- The comparison with the identity functor preserves the unit and tensor products. -/
instance baseChangeId_hom_isMonoidal : NatTrans.IsMonoidal (baseChangeId a b).hom where
  unit := by
    apply hom_ext
    simp only [ObjectProperty.FullSubcategory.comp_hom, Inserter.comp_hom,
      baseChange_ε_hom_hom, baseChangeId_hom_app_hom_hom]
    exact NatTrans.IsMonoidal.unit (τ := (ModuleCat.extendScalarsId A).hom)
  tensor M N := by
    apply hom_ext
    simp only [ObjectProperty.FullSubcategory.comp_hom, Inserter.comp_hom, tensorHom_hom_hom,
      baseChange_μ_hom_hom, baseChangeId_hom_app_hom_hom]
    exact NatTrans.IsMonoidal.tensor (τ := (ModuleCat.extendScalarsId A).hom) M.obj.obj N.obj.obj

variable {C L L' L'' : Type u} [CommRing C] [CommRing L] [CommRing L'] [CommRing L'']
  {a₁ b₁ : A →+* L} {a₂ b₂ : B →+* L'} {a₃ b₃ : C →+* L''}
  (f₁ : A →+* B) (g₁ : L →+* L') (ha₁ : a₂.comp f₁ = g₁.comp a₁) (hb₁ : b₂.comp f₁ = g₁.comp b₁)
  (f₂ : B →+* C) (g₂ : L' →+* L'') (ha₂ : a₃.comp f₂ = g₂.comp a₂) (hb₂ : b₃.comp f₂ = g₂.comp b₂)

/-- Base change along two pasted pairs of squares is naturally isomorphic to successive
base change. Its underlying comparison is the composition isomorphism for scalar extension. -/
def baseChangeComp :
    baseChange (f₂.comp f₁) (g₂.comp g₁)
        (a₁ := a₁) (b₁ := b₁) (a₂ := a₃) (b₂ := b₃)
        (RingHom.comp_intertwines ha₁.symm ha₂.symm).symm
        (RingHom.comp_intertwines hb₁.symm hb₂.symm).symm ≅
      baseChange f₁ g₁ ha₁ hb₁ ⋙ baseChange f₂ g₂ ha₂ hb₂ :=
  NatIso.ofComponents
    (fun M ↦ isoMk ((ModuleCat.extendScalarsComp f₁ f₂).app M.obj.obj) (by
      let ha := (RingHom.comp_intertwines ha₁.symm ha₂.symm).symm
      let hb := (RingHom.comp_intertwines hb₁.symm hb₂.symm).symm
      -- The projected endpoints are extensions of scalars only by definition.
      change (ModuleCat.extendScalars a₃).map
          ((ModuleCat.extendScalarsComp f₁ f₂).hom.app M.obj.obj) ≫
          (baseChangeIdentification f₂ g₂ ha₂ hb₂ ((baseChange f₁ g₁ ha₁ hb₁).obj M)).hom =
        (baseChangeIdentification (f₂.comp f₁) (g₂.comp g₁) ha hb M).hom ≫
          (ModuleCat.extendScalars b₃).map ((ModuleCat.extendScalarsComp f₁ f₂).hom.app M.obj.obj)
      apply (cancel_epi ((ModuleCat.extendScalarsSquareIso (f₂.comp f₁) a₃ a₁ (g₂.comp g₁)
        ha).inv.app M.obj.obj)).mp
      -- Paste each square before comparing the two transported identifications.
      refine (ModuleCat.extendScalarsSquareIso_comp_inv_app_assoc f₁ f₂ g₁ g₂ a₁ a₂ a₃ ha₁ ha₂
        M.obj.obj (baseChangeIdentification f₂ g₂ ha₂ hb₂
          ((baseChange f₁ g₁ ha₁ hb₁).obj M)).hom).trans ?_
      refine Eq.trans ?_ (baseChangeIdentification_hom_comm_assoc (f₂.comp f₁) (g₂.comp g₁)
        ha hb M ((ModuleCat.extendScalars b₃).map
          ((ModuleCat.extendScalarsComp f₁ f₂).hom.app M.obj.obj))).symm
      refine Eq.trans ?_ (congrArg ((ModuleCat.extendScalars (g₂.comp g₁)).map
        M.identification.hom ≫ ·) (ModuleCat.extendScalarsSquareIso_comp_inv_app
          f₁ f₂ g₁ g₂ b₁ b₂ b₃ hb₁ hb₂ M.obj.obj)).symm
      refine (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (baseChangeIdentification_hom_comm
        f₂ g₂ ha₂ hb₂ ((baseChange f₁ g₁ ha₁ hb₁).obj M)))).trans ?_
      -- The projected first image is an extension of scalars definitionally.
      erw [← CategoryTheory.Functor.map_comp_assoc, baseChange_obj_identification,
        baseChangeIdentification_hom_comm f₁ g₁ ha₁ hb₁, CategoryTheory.Functor.map_comp_assoc]
      exact ((ModuleCat.extendScalarsComp g₁ g₂).hom.naturality_assoc
        M.identification.hom _).symm))
    fun α ↦ hom_ext <| by
      simp only [ObjectProperty.FullSubcategory.comp_hom, Inserter.comp_hom,
        baseChange_map_hom_hom, Functor.comp_map]
      -- As for the identity, the comparison has definitionally equal endpoints.
      refine (congrArg (_ ≫ ·) (isoMk_hom_hom_hom _ _)).trans ?_
      refine Eq.trans ?_ (congrArg (· ≫ _) (isoMk_hom_hom_hom _ _)).symm
      exact (ModuleCat.extendScalarsComp f₁ f₂).hom.naturality α.hom.hom

@[simp] theorem baseChangeComp_hom_app_hom_hom
    (M : BaseChangeIdentifiedFiniteProjectiveModules a₁ b₁) :
    ((baseChangeComp f₁ g₁ ha₁ hb₁ f₂ g₂ ha₂ hb₂).hom.app M).hom.hom =
      (ModuleCat.extendScalarsComp f₁ f₂).hom.app M.obj.obj := by
  simp only [baseChangeComp, NatIso.ofComponents_hom_app]
  -- The component has definitionally equal endpoints after projecting to modules.
  erw [isoMk_hom_hom_hom, Iso.app_hom]

@[simp] theorem baseChangeComp_inv_app_hom_hom
    (M : BaseChangeIdentifiedFiniteProjectiveModules a₁ b₁) :
    ((baseChangeComp f₁ g₁ ha₁ hb₁ f₂ g₂ ha₂ hb₂).inv.app M).hom.hom =
      (ModuleCat.extendScalarsComp f₁ f₂).inv.app M.obj.obj := by
  simp only [baseChangeComp, NatIso.ofComponents_inv_app]
  -- The component has definitionally equal endpoints after projecting to modules.
  erw [isoMk_inv_hom_hom, Iso.app_inv]

/-- The comparison with successive base changes preserves the unit and tensor products. -/
instance baseChangeComp_hom_isMonoidal :
    NatTrans.IsMonoidal (baseChangeComp f₁ g₁ ha₁ hb₁ f₂ g₂ ha₂ hb₂).hom where
  unit := by
    apply hom_ext
    simp only [comp_ε, ObjectProperty.FullSubcategory.comp_hom, Inserter.comp_hom,
      baseChange_ε_hom_hom, baseChange_map_hom_hom, baseChangeComp_hom_app_hom_hom]
    exact NatTrans.IsMonoidal.unit (τ := (ModuleCat.extendScalarsComp f₁ f₂).hom)
  tensor M N := by
    apply hom_ext
    simp only [comp_μ, ObjectProperty.FullSubcategory.comp_hom, Inserter.comp_hom,
      tensorHom_hom_hom, baseChange_μ_hom_hom, baseChange_map_hom_hom,
      baseChangeComp_hom_app_hom_hom]
    exact NatTrans.IsMonoidal.tensor (τ := (ModuleCat.extendScalarsComp f₁ f₂).hom)
      M.obj.obj N.obj.obj

end Functoriality

end

end BaseChangeIdentifiedFiniteProjectiveModules

end RingHom
