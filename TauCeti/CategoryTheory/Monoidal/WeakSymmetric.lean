/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Conj
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
public import Mathlib.CategoryTheory.Monoidal.Multifunctor

/-!
# Weak symmetric tensor structures

A *weak symmetric tensor structure* on a category `C`
(`TauCeti.WeakSymmetricTensorStructure C`) consists of a tensor bifunctor `C ⥤ C ⥤ C`, a unit
object `I`, a natural involutive symmetry `s : X ⊗ Y ≅ Y ⊗ X` and a natural left unitor
`λ : I ⊗ X ≅ X`, such that `s_{I,I} ≫ λ_I = λ_I`. There is no associator, no right unitor and no
pentagon or hexagon axiom. A *weak symmetric tensor functor*
(`TauCeti.WeakSymmetricTensorFunctor`) is a functor with natural product comparisons
`F X ⊗ F Y ≅ F (X ⊗ Y)` and a unit comparison `I ≅ F I`, compatible with the symmetries and the
left unitors. Weak symmetric tensor functors compose (`TauCeti.WeakSymmetricTensorFunctor.comp`),
and the identity functor is one (`TauCeti.WeakSymmetricTensorFunctor.id`).

Every symmetric monoidal category forgets to a weak symmetric tensor structure
(`TauCeti.WeakSymmetricTensorStructure.ofSymmetricCategory`), and every braided monoidal functor
between symmetric monoidal categories to a weak symmetric tensor functor
(`TauCeti.WeakSymmetricTensorFunctor.ofBraided`).

These weak data are what an exotic tensor product, given by an explicit kernel, provides before
any associator is constructed. They already support an Eckmann–Hilton argument: an endomorphism
`f` of the unit acts on every object `X` by `λ_X⁻¹ ≫ (f ⊗ X) ≫ λ_X`
(`TauCeti.WeakSymmetricTensorStructure.unitEndAction`), naturally in `X`; since the symmetry of
the unit with itself is the identity, `f` acts on the unit as itself, so the action is injective
and the endomorphisms of the unit commute
(`TauCeti.WeakSymmetricTensorStructure.commute_unitEnd`).

## References

* Gal Dor, *Exotic Monoidal Structures and Abstractly Automorphic Representations for GL(2)*,
  Forum of Mathematics, Pi 11 (2023), e20, Definitions 3.7 and 3.8 and Remark 3.9; for the
  action of the endomorphisms of the unit, Corollary 3.21 and the proof of Claim 3.32.
-/

public section

namespace TauCeti

open CategoryTheory MonoidalCategory

universe v₁ v₂ v₃ u₁ u₂ u₃

/-- A *weak symmetric tensor structure* on a category `C`: a tensor bifunctor, a unit object, a
natural involutive symmetry and a natural left unitor whose value on the unit is compatible with
the symmetry of the unit with itself. Unlike `CategoryTheory.SymmetricCategory`, there is no
associator and no right unitor, and no pentagon or hexagon axiom is imposed. -/
@[ext]
structure WeakSymmetricTensorStructure (C : Type u₁) [Category.{v₁} C] where
  /-- The tensor product bifunctor. -/
  tensor : C ⥤ C ⥤ C
  /-- The unit object. -/
  unit : C
  /-- The symmetry `X ⊗ Y ≅ Y ⊗ X`, natural in both variables. -/
  braiding : tensor ≅ tensor.flip
  /-- The symmetry is involutive. -/
  braiding_hom_braiding_hom (X Y : C) :
    (braiding.hom.app X).app Y ≫ (braiding.hom.app Y).app X = 𝟙 _
  /-- The left unitor `I ⊗ X ≅ X`, natural in `X`. -/
  leftUnitor : tensor.obj unit ≅ 𝟭 C
  /-- The left unitor of the unit is compatible with the symmetry of the unit with itself. -/
  braiding_hom_leftUnitor_hom :
    (braiding.hom.app unit).app unit ≫ leftUnitor.hom.app unit = leftUnitor.hom.app unit

namespace WeakSymmetricTensorStructure

attribute [reassoc (attr := simp)] braiding_hom_braiding_hom
attribute [reassoc] braiding_hom_leftUnitor_hom

variable {C : Type u₁} [Category.{v₁} C] (W : WeakSymmetricTensorStructure C)

/-- The inverse of the symmetry `X ⊗ Y ≅ Y ⊗ X` is the symmetry `Y ⊗ X ≅ X ⊗ Y`. -/
@[simp]
theorem braiding_inv_app_app (X Y : C) :
    (W.braiding.inv.app X).app Y = (W.braiding.hom.app Y).app X := by
  simpa using Iso.inv_ext (f := (W.braiding.app X).app Y) (W.braiding_hom_braiding_hom X Y)

/-- The symmetry of the unit with itself is the identity, because the left unitor of the unit
is an isomorphism. -/
@[simp]
theorem braiding_hom_app_unit_app_unit :
    (W.braiding.hom.app W.unit).app W.unit = 𝟙 _ := by
  rw [← cancel_mono (W.leftUnitor.hom.app W.unit), braiding_hom_leftUnitor_hom, Category.id_comp]

/-- On an endomorphism of the unit, tensoring with the unit on the right agrees with tensoring
with the unit on the left: the symmetry of the unit with itself is the identity. -/
@[simp]
theorem tensor_map_app_unit (f : W.unit ⟶ W.unit) :
    (W.tensor.map f).app W.unit = (W.tensor.obj W.unit).map f := by
  have h := congr_app (W.braiding.hom.naturality f) W.unit
  rwa [NatTrans.comp_app, NatTrans.comp_app, braiding_hom_app_unit_app_unit, Category.comp_id,
    Category.id_comp, Functor.flip_map_app] at h

/-- The action of the endomorphisms of the unit on every object: `f` acts on `X` by
`λ_X⁻¹ ≫ (f ⊗ X) ≫ λ_X`. It is a monoid homomorphism to the endomorphisms of the identity
functor, so every endomorphism of the unit acts naturally on all objects. -/
def unitEndAction : End W.unit →* End (𝟭 C) :=
  W.leftUnitor.conj.toMonoidHom.comp (W.tensor.mapEnd W.unit)

/-- An endomorphism `f` of the unit acts on `X` by `λ_X⁻¹ ≫ (f ⊗ X) ≫ λ_X`. -/
@[simp]
theorem unitEndAction_asHom_app (f : End W.unit) (X : C) :
    (W.unitEndAction f).asHom.app X =
      W.leftUnitor.inv.app X ≫ (W.tensor.map f.asHom).app X ≫ W.leftUnitor.hom.app X := by
  simp [unitEndAction]

/-- An endomorphism of the unit acts on the unit as itself. -/
theorem unitEndAction_asHom_app_unit (f : End W.unit) :
    (W.unitEndAction f).asHom.app W.unit = f.asHom := by
  simp

/-- The action of the endomorphisms of the unit on all objects is injective. -/
theorem unitEndAction_injective : Function.Injective W.unitEndAction := fun f g h ↦ by
  ext
  simpa using congr_arg (fun e : End (𝟭 C) ↦ e.asHom.app W.unit) h

/-- The endomorphisms of the unit commute (Eckmann–Hilton): `g` commutes with the action of `f`,
which is natural, and `f` acts on the unit as itself. No associator is needed. -/
theorem commute_unitEnd (f g : End W.unit) : Commute f g := by
  ext
  simpa using (W.unitEndAction f).asHom.naturality g.asHom

/-- A symmetric monoidal category forgets to a weak symmetric tensor structure: the tensor
bifunctor, the unit object, the braiding and the left unitor. -/
@[expose, simps! tensor_obj_obj tensor_obj_map tensor_map_app unit braiding_hom_app_app
  leftUnitor_hom_app leftUnitor_inv_app]
def ofSymmetricCategory (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
    [SymmetricCategory C] : WeakSymmetricTensorStructure C where
  tensor := curriedTensor C
  unit := 𝟙_ C
  braiding := BraidedCategory.curriedBraidingNatIso C
  braiding_hom_braiding_hom X Y := SymmetricCategory.symmetry X Y
  leftUnitor := leftUnitorNatIso C
  braiding_hom_leftUnitor_hom := by
    simpa [unitors_equal] using braiding_leftUnitor (𝟙_ C)

end WeakSymmetricTensorStructure

/-- A *weak symmetric tensor functor* between categories with weak symmetric tensor structures:
a functor `F` with natural product comparisons `F X ⊗ F Y ≅ F (X ⊗ Y)` and a unit comparison
`I ≅ F I`, compatible with the symmetries and with the left unitors. No compatibility with an
associator is asked for. -/
@[ext]
structure WeakSymmetricTensorFunctor {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] (W₁ : WeakSymmetricTensorStructure C)
    (W₂ : WeakSymmetricTensorStructure D) where
  /-- The underlying functor. -/
  functor : C ⥤ D
  /-- The product comparison `F X ⊗ F Y ≅ F (X ⊗ Y)`, natural in both variables. -/
  μIso : (((Functor.whiskeringLeft₂ D).obj functor).obj functor).obj W₂.tensor ≅
    (Functor.postcompose₂.obj functor).obj W₁.tensor
  /-- The unit comparison `I ≅ F I`. -/
  εIso : W₂.unit ≅ functor.obj W₁.unit
  /-- The product comparison intertwines the two symmetries. -/
  μIso_hom_app_app_map_braiding (X Y : C) :
    (μIso.hom.app X).app Y ≫ functor.map ((W₁.braiding.hom.app X).app Y) =
      (W₂.braiding.hom.app (functor.obj X)).app (functor.obj Y) ≫ (μIso.hom.app Y).app X
  /-- The product and unit comparisons intertwine the two left unitors. -/
  leftUnitor_hom_app (X : C) :
    W₂.leftUnitor.hom.app (functor.obj X) =
      (W₂.tensor.map εIso.hom).app (functor.obj X) ≫ (μIso.hom.app W₁.unit).app X ≫
        functor.map (W₁.leftUnitor.hom.app X)

namespace WeakSymmetricTensorFunctor

attribute [reassoc] μIso_hom_app_app_map_braiding
attribute [simp, reassoc] leftUnitor_hom_app

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {E : Type u₃}
  [Category.{v₃} E]

/-- The identity functor is a weak symmetric tensor functor, with identity comparisons. -/
@[expose, simps]
def id (W : WeakSymmetricTensorStructure C) : WeakSymmetricTensorFunctor W W where
  functor := 𝟭 C
  μIso := Iso.refl _
  εIso := Iso.refl _
  μIso_hom_app_app_map_braiding X Y := by simp
  leftUnitor_hom_app X := by simp

/-- The composite of two weak symmetric tensor functors, with the composite product comparison
`G (F X) ⊗ G (F Y) ≅ G (F X ⊗ F Y) ≅ G (F (X ⊗ Y))` and the composite unit comparison
`I ≅ G I ≅ G (F I)`. -/
@[expose, simps functor εIso]
def comp {W₁ : WeakSymmetricTensorStructure C} {W₂ : WeakSymmetricTensorStructure D}
    {W₃ : WeakSymmetricTensorStructure E} (F : WeakSymmetricTensorFunctor W₁ W₂)
    (G : WeakSymmetricTensorFunctor W₂ W₃) : WeakSymmetricTensorFunctor W₁ W₃ where
  functor := F.functor ⋙ G.functor
  μIso := NatIso.ofComponents (fun X ↦ NatIso.ofComponents (fun Y ↦
      (G.μIso.app (F.functor.obj X)).app (F.functor.obj Y) ≪≫
        G.functor.mapIso ((F.μIso.app X).app Y))
    (fun g ↦ by
      have h₁ := (G.μIso.hom.app (F.functor.obj X)).naturality (F.functor.map g)
      have h₂ := (F.μIso.hom.app X).naturality g
      dsimp at h₁ h₂ ⊢
      rw [reassoc_of% h₁, ← G.functor.map_comp, h₂, G.functor.map_comp, Category.assoc]))
    (fun f ↦ by
      ext Y
      have h₁ := congr_app (G.μIso.hom.naturality (F.functor.map f)) (F.functor.obj Y)
      have h₂ := congr_app (F.μIso.hom.naturality f) Y
      dsimp at h₁ h₂ ⊢
      rw [reassoc_of% h₁, ← G.functor.map_comp, h₂, G.functor.map_comp, Category.assoc])
  εIso := G.εIso ≪≫ G.functor.mapIso F.εIso
  μIso_hom_app_app_map_braiding X Y := by
    dsimp
    rw [Category.assoc, ← G.functor.map_comp, F.μIso_hom_app_app_map_braiding, G.functor.map_comp,
      G.μIso_hom_app_app_map_braiding_assoc]
  leftUnitor_hom_app X := by
    have h := congr_app (G.μIso.hom.naturality F.εIso.hom) (F.functor.obj X)
    dsimp at h ⊢
    rw [G.leftUnitor_hom_app (F.functor.obj X), F.leftUnitor_hom_app X]
    simp [reassoc_of% h]

/-- The product comparison of a composite is the product comparison of the second functor
followed by the image of the product comparison of the first. -/
@[simp]
theorem comp_μIso_hom_app_app {W₁ : WeakSymmetricTensorStructure C}
    {W₂ : WeakSymmetricTensorStructure D} {W₃ : WeakSymmetricTensorStructure E}
    (F : WeakSymmetricTensorFunctor W₁ W₂) (G : WeakSymmetricTensorFunctor W₂ W₃) (X Y : C) :
    ((F.comp G).μIso.hom.app X).app Y =
      (G.μIso.hom.app (F.functor.obj X)).app (F.functor.obj Y) ≫
        G.functor.map ((F.μIso.hom.app X).app Y) :=
  rfl

/-- A braided monoidal functor between symmetric monoidal categories is a weak symmetric tensor
functor, with the product comparison `Functor.Monoidal.μIso` and the unit comparison
`Functor.Monoidal.εIso`. -/
@[expose, simps functor εIso]
def ofBraided [MonoidalCategory C] [SymmetricCategory C] [MonoidalCategory D]
    [SymmetricCategory D] (F : C ⥤ D) [F.Braided] :
    WeakSymmetricTensorFunctor (.ofSymmetricCategory C) (.ofSymmetricCategory D) where
  functor := F
  μIso := MonoidalCategory.Functor.curriedTensorPreIsoPost F
  εIso := Functor.Monoidal.εIso F
  μIso_hom_app_app_map_braiding X Y := Functor.LaxBraided.braided X Y
  leftUnitor_hom_app X := Functor.LaxMonoidal.left_unitality F X

/-- The product comparison of a braided monoidal functor, viewed as a weak symmetric tensor
functor, is its tensorator. -/
@[simp]
theorem ofBraided_μIso_hom_app_app [MonoidalCategory C] [SymmetricCategory C] [MonoidalCategory D]
    [SymmetricCategory D] (F : C ⥤ D) [F.Braided] (X Y : C) :
    ((ofBraided F).μIso.hom.app X).app Y = Functor.LaxMonoidal.μ F X Y :=
  rfl

end WeakSymmetricTensorFunctor

end TauCeti
