/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Conj
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
public import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Weak symmetric tensor structures

A *weak symmetric tensor structure* on a category `C`
(`TauCeti.WeakSymmetricTensorStructure C`) consists of a tensor bifunctor `C ⥤ C ⥤ C`, a unit
object `𝟙`, a natural involutive symmetry `s : X ⊗ Y ≅ Y ⊗ X`, and a natural left unitor
`λ : 𝟙 ⊗ X ≅ X` whose component at `𝟙` is compatible with the symmetry: `s ≫ λ = λ` on `𝟙 ⊗ 𝟙`.
There is no associator, and hence no pentagon or hexagon axiom.

A *weak symmetric monoidal functor* (`TauCeti.WeakSymmetricFunctor T T' F`) between two such
structures is a structure on a functor `F`: natural product isomorphisms
`F X ⊗ F Y ≅ F (X ⊗ Y)` and a unit isomorphism `𝟙 ≅ F 𝟙`, compatible with the symmetries and the
left unitors.

These are the data that a tensor product can carry before an associator has been constructed.
For instance, Dor's exotic tensor product of smooth representations of `GL₂` over a local field
is first constructed as a weak symmetric tensor structure whose unit is the Whittaker
representation; its associator is built afterwards, by comparison with categories of modules
through weak symmetric monoidal functors.

Every symmetric monoidal category forgets to a weak symmetric tensor structure
(`TauCeti.WeakSymmetricTensorStructure.ofSymmetricCategory`), and every braided monoidal functor
between symmetric monoidal categories to a weak symmetric monoidal functor
(`TauCeti.WeakSymmetricFunctor.ofBraided`). Weak symmetric monoidal functors compose
(`TauCeti.WeakSymmetricFunctor.comp`), and the identity functor carries the identity structure
(`TauCeti.WeakSymmetricFunctor.id`).

These weak data already support an Eckmann–Hilton argument: an endomorphism `f` of the unit
acts on every object `X` by `λ_X⁻¹ ≫ (f ⊗ X) ≫ λ_X`
(`TauCeti.WeakSymmetricTensorStructure.unitEndAction`), naturally in `X`; since the symmetry of
the unit with itself is the identity, `f` acts on the unit as itself, so the action is injective
and the endomorphisms of the unit commute
(`TauCeti.WeakSymmetricTensorStructure.commute_unitEnd`).

The weak data do not determine the scale of the unitor: in a linear category, rescaling the left
unitor by a unit scalar `c` gives another weak symmetric tensor structure
(`TauCeti.WeakSymmetricTensorStructure.smulLeftUnitor`). In a symmetric monoidal linear category
the identity functor, with identity product comparisons, is weak symmetric monoidal from the
original structure to the rescaled one when its unit comparison is `c • 𝟙`
(`TauCeti.WeakSymmetricFunctor.toSMulLeftUnitor`): a weak symmetric monoidal functor whose
underlying functor and product comparisons are identities can have a unit comparison other than
the identity.

## References

* Gal Dor, *Exotic Monoidal Structures and Abstractly Automorphic Representations for GL(2)*,
  Forum of Mathematics, Pi 11 (2023), e20, Definitions 3.7 and 3.8 and Remark 3.9; for the
  action of the endomorphisms of the unit, Corollary 3.21 and the proof of Claim 3.32.
-/

public section

namespace TauCeti

open CategoryTheory MonoidalCategory

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

/-- A *weak symmetric tensor structure* on a category `C`: a tensor bifunctor, a unit object, a
natural involutive symmetry and a natural left unitor, whose component at the unit is compatible
with the symmetry of the unit with itself. Unlike `CategoryTheory.SymmetricCategory`, there is no
associator, right unitor, pentagon or hexagon. Two such structures are equal when their tensor
bifunctors, units, symmetries and left unitors agree
(`TauCeti.WeakSymmetricTensorStructure.ext`). -/
@[ext]
structure WeakSymmetricTensorStructure (C : Type u₁) [Category.{v₁} C] where
  /-- The tensor product bifunctor, `X ↦ Y ↦ X ⊗ Y`. -/
  tensor : C ⥤ C ⥤ C
  /-- The unit object. -/
  unit : C
  /-- The symmetry `X ⊗ Y ≅ Y ⊗ X`, as a natural isomorphism of bifunctors. -/
  braiding : tensor ≅ tensor.flip
  /-- The symmetry is involutive. -/
  braiding_hom_app_braiding_hom_app (X Y : C) :
    (braiding.hom.app X).app Y ≫ (braiding.hom.app Y).app X = 𝟙 ((tensor.obj X).obj Y)
  /-- The left unitor `𝟙 ⊗ X ≅ X`, as a natural isomorphism. -/
  leftUnitor : tensor.obj unit ≅ 𝟭 C
  /-- The symmetry of `𝟙 ⊗ 𝟙` is compatible with the left unitor. -/
  braiding_hom_app_leftUnitor_hom_app :
    (braiding.hom.app unit).app unit ≫ leftUnitor.hom.app unit = leftUnitor.hom.app unit

namespace WeakSymmetricTensorStructure

attribute [reassoc (attr := simp)] braiding_hom_app_braiding_hom_app
attribute [reassoc] braiding_hom_app_leftUnitor_hom_app

variable {C : Type u₁} [Category.{v₁} C] (T : WeakSymmetricTensorStructure C)

/-- The symmetry is its own inverse. -/
@[simp]
theorem braiding_inv_app_app (X Y : C) :
    (T.braiding.inv.app X).app Y = (T.braiding.hom.app Y).app X := by
  rw [← cancel_epi ((T.braiding.hom.app X).app Y), braiding_hom_app_braiding_hom_app]
  exact congr_app (T.braiding.hom_inv_id_app X) Y

/-- The inverse of the left unitor of `𝟙` is compatible with the symmetry of `𝟙 ⊗ 𝟙`. -/
@[reassoc]
theorem leftUnitor_inv_app_braiding_hom_app :
    T.leftUnitor.inv.app T.unit ≫ (T.braiding.hom.app T.unit).app T.unit =
      T.leftUnitor.inv.app T.unit := by
  rw [← cancel_mono (T.leftUnitor.hom.app T.unit), Category.assoc,
    braiding_hom_app_leftUnitor_hom_app]

/-- The symmetry of the unit with itself is the identity, because the left unitor of the unit
is an isomorphism. -/
@[simp]
theorem braiding_hom_app_unit_app_unit :
    (T.braiding.hom.app T.unit).app T.unit = 𝟙 _ := by
  rw [← cancel_mono (T.leftUnitor.hom.app T.unit), braiding_hom_app_leftUnitor_hom_app,
    Category.id_comp]

/-- On an endomorphism of the unit, tensoring with the unit on the right agrees with tensoring
with the unit on the left: the symmetry of the unit with itself is the identity. -/
@[simp]
theorem tensor_map_app_unit (f : T.unit ⟶ T.unit) :
    (T.tensor.map f).app T.unit = (T.tensor.obj T.unit).map f := by
  have h := congr_app (T.braiding.hom.naturality f) T.unit
  rwa [NatTrans.comp_app, NatTrans.comp_app, braiding_hom_app_unit_app_unit, Category.comp_id,
    Category.id_comp, Functor.flip_map_app] at h

/-- The action of the endomorphisms of the unit on every object: `f` acts on `X` by
`λ_X⁻¹ ≫ (f ⊗ X) ≫ λ_X`. It is a monoid homomorphism to the endomorphisms of the identity
functor, so every endomorphism of the unit acts naturally on all objects. -/
def unitEndAction : End T.unit →* End (𝟭 C) :=
  T.leftUnitor.conj.toMonoidHom.comp (T.tensor.mapEnd T.unit)

/-- An endomorphism `f` of the unit acts on `X` by `λ_X⁻¹ ≫ (f ⊗ X) ≫ λ_X`. -/
@[simp]
theorem unitEndAction_asHom_app (f : End T.unit) (X : C) :
    (T.unitEndAction f).asHom.app X =
      T.leftUnitor.inv.app X ≫ (T.tensor.map f.asHom).app X ≫ T.leftUnitor.hom.app X := by
  simp [unitEndAction]

/-- An endomorphism of the unit acts on the unit as itself. -/
theorem unitEndAction_asHom_app_unit (f : End T.unit) :
    (T.unitEndAction f).asHom.app T.unit = f.asHom := by
  simp

/-- The action of the endomorphisms of the unit on all objects is injective. -/
theorem unitEndAction_injective : Function.Injective T.unitEndAction := fun f g h ↦ by
  ext
  simpa using congr_arg (fun e : End (𝟭 C) ↦ e.asHom.app T.unit) h

/-- The endomorphisms of the unit commute (Eckmann–Hilton): `g` commutes with the action of `f`,
which is natural, and `f` acts on the unit as itself. No associator is needed. -/
theorem commute_unitEnd (f g : End T.unit) : Commute f g := by
  ext
  simpa using (T.unitEndAction f).asHom.naturality g.asHom

/-- The weak symmetric tensor structure underlying a symmetric monoidal category, forgetting the
associator and the right unitor.

This is reducible, so that its tensor bifunctor and unit are seen as `curriedTensor C` and `𝟙_ C`
when statements about it are elaborated and simplified. -/
@[simps! tensor_obj_obj tensor_obj_map tensor_map_app unit]
abbrev ofSymmetricCategory (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
    [SymmetricCategory C] : WeakSymmetricTensorStructure C where
  tensor := curriedTensor C
  unit := 𝟙_ C
  braiding := BraidedCategory.curriedBraidingNatIso C
  braiding_hom_app_braiding_hom_app X Y := by simp
  leftUnitor := leftUnitorNatIso C
  braiding_hom_app_leftUnitor_hom_app := by
    simpa using (braiding_leftUnitor (𝟙_ C)).trans unitors_equal.symm

section Linear

variable {R : Type*} [Semiring R] [Preadditive C] [Linear R C]

/-- The weak symmetric tensor structure obtained by rescaling the left unitor by a unit scalar
`c`. The tensor bifunctor, unit and symmetry are unchanged.

This is reducible, so that its tensor bifunctor, unit and symmetry are seen as those of `T` when
statements about it are elaborated and simplified. -/
@[simps!]
abbrev smulLeftUnitor (c : Rˣ) : WeakSymmetricTensorStructure C where
  tensor := T.tensor
  unit := T.unit
  braiding := T.braiding
  braiding_hom_app_braiding_hom_app := T.braiding_hom_app_braiding_hom_app
  leftUnitor := NatIso.ofComponents fun X ↦
    { hom := c • T.leftUnitor.hom.app X
      inv := c⁻¹ • T.leftUnitor.inv.app X
      hom_inv_id := by simp [smul_smul]
      inv_hom_id := by simp [smul_smul] }
  braiding_hom_app_leftUnitor_hom_app := by simp

end Linear

end WeakSymmetricTensorStructure

/-- A *weak symmetric monoidal functor* structure on a functor `F` between categories with weak
symmetric tensor structures `T` and `T'`: product isomorphisms `F X ⊗ F Y ≅ F (X ⊗ Y)`, natural
in both variables, and a unit isomorphism `𝟙 ≅ F 𝟙`, compatible with the symmetries and with the
left unitors. No compatibility with associators is asked for. -/
structure WeakSymmetricFunctor {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (T : WeakSymmetricTensorStructure C) (T' : WeakSymmetricTensorStructure D) (F : C ⥤ D) where
  /-- The product comparison `F X ⊗ F Y ≅ F (X ⊗ Y)`. -/
  μIso (X Y : C) : (T'.tensor.obj (F.obj X)).obj (F.obj Y) ≅ F.obj ((T.tensor.obj X).obj Y)
  /-- The product comparison is natural in its first variable. -/
  μIso_natural_left {X Y : C} (f : X ⟶ Y) (X' : C) :
    (T'.tensor.map (F.map f)).app (F.obj X') ≫ (μIso Y X').hom =
      (μIso X X').hom ≫ F.map ((T.tensor.map f).app X')
  /-- The product comparison is natural in its second variable. -/
  μIso_natural_right (X' : C) {X Y : C} (f : X ⟶ Y) :
    (T'.tensor.obj (F.obj X')).map (F.map f) ≫ (μIso X' Y).hom =
      (μIso X' X).hom ≫ F.map ((T.tensor.obj X').map f)
  /-- The unit comparison `𝟙 ≅ F 𝟙`. -/
  εIso : T'.unit ≅ F.obj T.unit
  /-- The product comparison is compatible with the symmetries. -/
  braided (X Y : C) :
    (μIso X Y).hom ≫ F.map ((T.braiding.hom.app X).app Y) =
      (T'.braiding.hom.app (F.obj X)).app (F.obj Y) ≫ (μIso Y X).hom
  /-- The product and unit comparisons are compatible with the left unitors. -/
  left_unitality (X : C) :
    T'.leftUnitor.hom.app (F.obj X) =
      (T'.tensor.map εIso.hom).app (F.obj X) ≫ (μIso T.unit X).hom ≫
        F.map (T.leftUnitor.hom.app X)

namespace WeakSymmetricFunctor

attribute [reassoc (attr := simp)] μIso_natural_left μIso_natural_right
attribute [reassoc] braided left_unitality

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]

/-- A weak symmetric monoidal functor structure is determined by its product and unit
comparisons. -/
@[ext]
theorem ext {T : WeakSymmetricTensorStructure C} {T' : WeakSymmetricTensorStructure D} {F : C ⥤ D}
    {h h' : WeakSymmetricFunctor T T' F}
    (h_μIso : ∀ X Y : C, (h.μIso X Y).hom = (h'.μIso X Y).hom)
    (h_εIso : h.εIso.hom = h'.εIso.hom) : h = h' := by
  cases h; cases h'
  congr
  · exact funext₂ fun X Y ↦ Iso.ext (h_μIso X Y)
  · exact Iso.ext h_εIso

/-- The identity functor, with identity product and unit comparisons. -/
@[expose, simps]
def id (T : WeakSymmetricTensorStructure C) : WeakSymmetricFunctor T T (𝟭 C) where
  μIso _ _ := Iso.refl _
  μIso_natural_left _ _ := by simp
  μIso_natural_right _ _ _ := by simp
  εIso := Iso.refl _
  braided _ _ := by simp
  left_unitality _ := by simp

/-- The composite of two weak symmetric monoidal functors. Its product comparison is
`G (F X) ⊗ G (F Y) ≅ G (F X ⊗ F Y) ≅ G (F (X ⊗ Y))`, and its unit comparison is
`𝟙 ≅ G 𝟙 ≅ G (F 𝟙)`. -/
@[expose, simps]
def comp {T₁ : WeakSymmetricTensorStructure C} {T₂ : WeakSymmetricTensorStructure D}
    {T₃ : WeakSymmetricTensorStructure E}
    {F : C ⥤ D} {G : D ⥤ E} (hF : WeakSymmetricFunctor T₁ T₂ F)
    (hG : WeakSymmetricFunctor T₂ T₃ G) : WeakSymmetricFunctor T₁ T₃ (F ⋙ G) where
  μIso X Y := hG.μIso (F.obj X) (F.obj Y) ≪≫ G.mapIso (hF.μIso X Y)
  μIso_natural_left f X' := by
    simp only [Functor.comp_obj, Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom,
      Category.assoc]
    rw [hG.μIso_natural_left_assoc, ← G.map_comp, ← G.map_comp, hF.μIso_natural_left]
  μIso_natural_right X' _ _ f := by
    simp only [Functor.comp_obj, Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom,
      Category.assoc]
    rw [hG.μIso_natural_right_assoc, ← G.map_comp, ← G.map_comp, hF.μIso_natural_right]
  εIso := hG.εIso ≪≫ G.mapIso hF.εIso
  braided X Y := by
    simp only [Functor.comp_obj, Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom,
      Category.assoc]
    rw [← G.map_comp, hF.braided, G.map_comp, hG.braided_assoc]
  left_unitality X := by
    simp only [Functor.comp_obj, Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom,
      Functor.map_comp, NatTrans.comp_app, Category.assoc]
    rw [hG.left_unitality, hF.left_unitality, G.map_comp, G.map_comp,
      ← hG.μIso_natural_left_assoc]

@[simp]
theorem comp_id {T : WeakSymmetricTensorStructure C} {T' : WeakSymmetricTensorStructure D}
    {F : C ⥤ D}
    (h : WeakSymmetricFunctor T T' F) : h.comp (id T') = h := by
  ext <;> simp

@[simp]
theorem id_comp {T : WeakSymmetricTensorStructure C} {T' : WeakSymmetricTensorStructure D}
    {F : C ⥤ D}
    (h : WeakSymmetricFunctor T T' F) : (id T).comp h = h := by
  ext <;> simp

theorem comp_assoc {T₁ : WeakSymmetricTensorStructure C} {T₂ : WeakSymmetricTensorStructure D}
    {T₃ : WeakSymmetricTensorStructure E} {E' : Type u₄} [Category.{v₄} E']
    {T₄ : WeakSymmetricTensorStructure E'}
    {F : C ⥤ D} {G : D ⥤ E} {H : E ⥤ E'} (hF : WeakSymmetricFunctor T₁ T₂ F)
    (hG : WeakSymmetricFunctor T₂ T₃ G) (hH : WeakSymmetricFunctor T₃ T₄ H) :
    (hF.comp hG).comp hH = hF.comp (hG.comp hH) := by
  ext <;> simp

/-- A braided monoidal functor between symmetric monoidal categories is a weak symmetric monoidal
functor between the underlying weak symmetric tensor structures, with its tensorator and unit
isomorphism as comparisons. -/
@[expose, simps]
def ofBraided [MonoidalCategory C] [SymmetricCategory C] [MonoidalCategory D]
    [SymmetricCategory D] (F : C ⥤ D) [F.Braided] :
    WeakSymmetricFunctor (WeakSymmetricTensorStructure.ofSymmetricCategory C)
      (WeakSymmetricTensorStructure.ofSymmetricCategory D) F where
  μIso := Functor.Monoidal.μIso F
  μIso_natural_left _ _ := by simp
  μIso_natural_right _ _ _ _ := by simp
  εIso := Functor.Monoidal.εIso F
  braided _ _ := by simp
  left_unitality _ := by simp

/-- The identity braided functor gives the identity weak symmetric monoidal functor. -/
@[simp]
theorem ofBraided_id [MonoidalCategory C] [SymmetricCategory C] :
    ofBraided (𝟭 C) = id (WeakSymmetricTensorStructure.ofSymmetricCategory C) := by
  ext <;> simp

/-- The weak symmetric monoidal functor of a composite of braided functors is the composite. -/
theorem ofBraided_comp [MonoidalCategory C] [SymmetricCategory C] [MonoidalCategory D]
    [SymmetricCategory D] [MonoidalCategory E] [SymmetricCategory E] (F : C ⥤ D) (G : D ⥤ E)
    [F.Braided] [G.Braided] : ofBraided (F ⋙ G) = (ofBraided F).comp (ofBraided G) := by
  ext <;> simp

section Linear

variable {R : Type*} [Semiring R] [MonoidalCategory C] [SymmetricCategory C] [Preadditive C]
  [Linear R C] [MonoidalPreadditive C] [MonoidalLinear R C]

/-- In a symmetric monoidal linear category, the identity functor with identity product
comparisons and unit comparison `c • 𝟙` is a weak symmetric monoidal functor to the structure
whose left unitor is rescaled by `c`. -/
@[expose, simps]
def toSMulLeftUnitor (c : Rˣ) :
    WeakSymmetricFunctor (WeakSymmetricTensorStructure.ofSymmetricCategory C)
      ((WeakSymmetricTensorStructure.ofSymmetricCategory C).smulLeftUnitor c) (𝟭 C) where
  μIso _ _ := Iso.refl _
  μIso_natural_left _ _ := by simp
  μIso_natural_right _ _ _ := by simp
  εIso :=
    { hom := c • 𝟙 (𝟙_ C)
      inv := c⁻¹ • 𝟙 (𝟙_ C)
      hom_inv_id := by simp
      inv_hom_id := by simp }
  braided _ _ := by simp
  left_unitality _ := by simp [Units.smul_def]

end Linear

end WeakSymmetricFunctor

end TauCeti
