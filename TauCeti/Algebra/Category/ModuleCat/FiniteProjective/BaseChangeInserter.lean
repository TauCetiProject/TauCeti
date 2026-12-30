/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Square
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

* `RingHom.BaseChangeIdentifiedFiniteProjectiveModules.baseChange`: extension along two
  commuting squares, with the transported isomorphism `baseChangeIdentification` and the
  comparison `baseChangeCompForgetIso` with extension of scalars on underlying modules.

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
  Iso.ext ((Inserter.monoidalCategoryStruct_tensorObj_hom M.obj N.obj).trans
    (Functor.tensorObjHom_def _ _))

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

section BaseChange

variable {L L' : Type u} [CommRing L] [CommRing L']
  {a₁ b₁ : A →+* L} {a₂ b₂ : B →+* L'} (f : A →+* B) (g : L →+* L')
  (ha : a₂.comp f = g.comp a₁) (hb : b₂.comp f = g.comp b₁)

/-- Transport the identification along the two commutative squares with sides `f` and `g`. -/
def baseChangeIdentification (M : BaseChangeIdentifiedFiniteProjectiveModules a₁ b₁) :
    (ModuleCat.extendScalars a₂).obj ((ModuleCat.extendScalars f).obj M.obj.obj) ≅
      (ModuleCat.extendScalars b₂).obj ((ModuleCat.extendScalars f).obj M.obj.obj) :=
  (ModuleCat.extendScalarsSquareIso f a₂ a₁ g ha).app M.obj.obj ≪≫
    (ModuleCat.extendScalars g).mapIso M.identification ≪≫
      ((ModuleCat.extendScalarsSquareIso f b₂ b₁ g hb).app M.obj.obj).symm

/-- The forward map uses the first square and then the inverse of the second. -/
theorem baseChangeIdentification_hom (M : BaseChangeIdentifiedFiniteProjectiveModules a₁ b₁) :
    (baseChangeIdentification f g ha hb M).hom =
      (ModuleCat.extendScalarsSquareIso f a₂ a₁ g ha).hom.app M.obj.obj ≫
        (ModuleCat.extendScalars g).map M.identification.hom ≫
          (ModuleCat.extendScalarsSquareIso f b₂ b₁ g hb).inv.app M.obj.obj := by
  simp only [baseChangeIdentification, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
    Iso.symm_hom, Iso.app_inv]

/-- The inverse map uses the second square and then the inverse of the first. -/
theorem baseChangeIdentification_inv (M : BaseChangeIdentifiedFiniteProjectiveModules a₁ b₁) :
    (baseChangeIdentification f g ha hb M).inv =
      (ModuleCat.extendScalarsSquareIso f b₂ b₁ g hb).hom.app M.obj.obj ≫
        (ModuleCat.extendScalars g).map M.identification.inv ≫
          (ModuleCat.extendScalarsSquareIso f a₂ a₁ g ha).inv.app M.obj.obj := by
  simp only [baseChangeIdentification, Iso.trans_inv, Iso.app_inv, Functor.mapIso_inv,
    Iso.symm_inv, Iso.app_hom, Category.assoc]

/-- Extension of scalars on morphisms intertwines the transported identifications. -/
@[reassoc]
theorem baseChangeIdentification_hom_naturality
    {M N : BaseChangeIdentifiedFiniteProjectiveModules a₁ b₁} (α : M ⟶ N) :
    (ModuleCat.extendScalars a₂).map
        ((ModuleCat.extendScalars f).map α.hom.hom) ≫ (baseChangeIdentification f g ha hb N).hom =
      (baseChangeIdentification f g ha hb M).hom ≫
        (ModuleCat.extendScalars b₂).map
          ((ModuleCat.extendScalars f).map α.hom.hom) := by
  -- Each of the three isomorphisms making up the identification is natural.
  have n₁ := (ModuleCat.extendScalarsSquareIso f a₂ a₁ g ha).hom.naturality α.hom.hom
  have n₂ := (ModuleCat.extendScalarsSquareIso f b₂ b₁ g hb).inv.naturality α.hom.hom
  simp only [Functor.comp_map, Functor.comp_obj] at n₁ n₂
  simp only [baseChangeIdentification_hom, Category.assoc]
  rw [reassoc_of% n₁, ← Functor.map_comp_assoc,
    comm α, Functor.map_comp_assoc, n₂]

/-- Base change of identified finite projective modules along two commutative squares.
The body is exposed for the dependent types of the projection formulas. -/
@[expose] def baseChange :
    BaseChangeIdentifiedFiniteProjectiveModules a₁ b₁ ⥤
      BaseChangeIdentifiedFiniteProjectiveModules a₂ b₂ where
  obj M := of
    ((ModuleCat.extendScalars f).obj M.obj.obj) (baseChangeIdentification f g ha hb M)
  map {M N} α := homMk ((ModuleCat.extendScalars f).map α.hom.hom) <| by
    rw [identification_of, identification_of]
    exact baseChangeIdentification_hom_naturality f g ha hb α
  -- `homMk` is not exposed, so its module map is read off with `homMk_hom_hom`.
  map_id M := hom_ext ((homMk_hom_hom _ _).trans ((ModuleCat.extendScalars f).map_id M.obj.obj))
  map_comp α β := hom_ext <| by
    refine (homMk_hom_hom _ _).trans (((ModuleCat.extendScalars f).map_comp _ _).trans ?_)
    exact Eq.symm (congrArg₂ (· ≫ ·) (homMk_hom_hom _ _) (homMk_hom_hom _ _))

/-- The underlying module is the extension of scalars along `f`. -/
@[simp] theorem baseChange_obj_obj_obj (M : BaseChangeIdentifiedFiniteProjectiveModules a₁ b₁) :
    ((baseChange f g ha hb).obj M).obj.obj = (ModuleCat.extendScalars f).obj M.obj.obj :=
  of_obj_obj _ _

/-- On underlying maps, base change extends scalars along `f`. -/
@[simp] theorem baseChange_map_hom_hom {M N : BaseChangeIdentifiedFiniteProjectiveModules a₁ b₁}
    (α : M ⟶ N) :
    ((baseChange f g ha hb).map α).hom.hom = (ModuleCat.extendScalars f).map α.hom.hom := by
  -- The target pair is definitionally the pair constructed by `of`.
  dsimp only [baseChange]
  erw [homMk_hom_hom]

/-- The identification of the new pair is the transport along both squares. -/
@[simp] theorem baseChange_obj_identification
    (M : BaseChangeIdentifiedFiniteProjectiveModules a₁ b₁) :
    ((baseChange f g ha hb).obj M).identification = baseChangeIdentification f g ha hb M :=
  identification_of _ _

/-- Base change lifts extension of scalars along the forgetful functors. -/
def baseChangeCompForgetIso :
    baseChange f g ha hb ⋙ forget a₂ b₂ ≅
      forget a₁ b₁ ⋙ ModuleCat.extendScalars f :=
  NatIso.ofComponents (fun M ↦ Iso.refl ((ModuleCat.extendScalars f).obj M.obj.obj))
    fun α ↦ (Category.comp_id _).trans
      ((baseChange_map_hom_hom f g ha hb α).trans (Category.id_comp _).symm)

/-- The components of `baseChangeCompForgetIso` are identities. -/
@[simp]
theorem baseChangeCompForgetIso_hom_app
    (M : BaseChangeIdentifiedFiniteProjectiveModules a₁ b₁) :
    (baseChangeCompForgetIso f g ha hb).hom.app M =
      𝟙 ((ModuleCat.extendScalars f).obj M.obj.obj) := (rfl)

/-- The inverse components of `baseChangeCompForgetIso` are identities. -/
@[simp]
theorem baseChangeCompForgetIso_inv_app
    (M : BaseChangeIdentifiedFiniteProjectiveModules a₁ b₁) :
    (baseChangeCompForgetIso f g ha hb).inv.app M =
      𝟙 ((ModuleCat.extendScalars f).obj M.obj.obj) := (rfl)

end BaseChange

end

end BaseChangeIdentifiedFiniteProjectiveModules

end RingHom
