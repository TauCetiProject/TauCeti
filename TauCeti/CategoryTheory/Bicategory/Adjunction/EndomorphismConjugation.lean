/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic
import TauCeti.CategoryTheory.Bicategory.Adjunction.TwoSided
import TauCeti.CategoryTheory.Monoidal.NaturalTransformation
public import TauCeti.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Bicategory.End

/-!
# Monoidal conjugation of bicategorical endomorphisms

Transport along a specified adjoint equivalence uses diagrammatic composition as tensor.
This is the endofunctor transport required after a Morita witness has supplied an equivalence
with the regular bimodule category in Kong–Zheng, Proposition 2.4.4.

The input is a specified adjoint equivalence in an arbitrary bicategory. The functor uses
native diagrammatic composition as tensor, and its inverse is conjugation by `Equivalence.symm`.
The unit and counit are monoidal for these two specified strong structures. Identity and
composition comparisons satisfy the functor unit and associativity diagrams, with the original
adjunction units and counits transported by the corresponding bicategorical unitors and
associators.

## References

* Liang Kong and Hao Zheng, *The center functor is fully faithful*, arXiv:1507.00503v3,
  p. 10, Definition 2.4.3 and Proposition 2.4.4.
* Christopher Douglas, Christopher Schommer-Pries and Noah Snyder, *Dualizable tensor
  categories*, arXiv:1312.7188v2, pp. 62–63, §3.2.1 and Proposition 3.2.1.

Implementation aided by Muse Spark and Codex.
Contribution disclosure: aided by Muse Spark, Codex, and Claude.
-/

public section

universe w v u

namespace CategoryTheory.Bicategory.Equivalence

open CategoryTheory Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B}

/-- Conjugation on the native endomorphism hom-categories. -/
@[expose] def conjugation (e : a ≌ b) : EndMonoidal a ⥤ EndMonoidal b :=
  Bicategory.precomp a e.inv ⋙ Bicategory.postcomp b e.hom

/-- The underlying endomorphism is conjugation in native diagrammatic order. -/
@[simp] theorem conjugation_obj (e : a ≌ b) (h : EndMonoidal a) :
    e.conjugation.obj h = (e.inv ≫ h) ≫ e.hom := rfl

/-- The action on a native two-morphism is left and right whiskering. -/
@[simp] theorem conjugation_map (e : a ≌ b) {h k : EndMonoidal a} (t : h ⟶ k) :
    e.conjugation.map t = (e.inv ◁ t) ▷ e.hom := rfl

/-- The unit comparison inserts the inverse counit of the specified equivalence. -/
def conjugationUnit (e : a ≌ b) : 𝟙 b ≅ (e.inv ≫ 𝟙 a) ≫ e.hom :=
  e.counit.symm ≪≫ whiskerRightIso (ρ_ e.inv).symm e.hom

/-- The hom map is the specified native bicategorical comparison. -/
@[simp] theorem conjugationUnit_hom (e : a ≌ b) :
    (conjugationUnit e).hom =
      (e.counit.symm ≪≫ whiskerRightIso (ρ_ e.inv).symm e.hom).hom := (rfl)

/-- The inv map is the specified native bicategorical comparison. -/
@[simp] theorem conjugationUnit_inv (e : a ≌ b) :
    (conjugationUnit e).inv =
      (e.counit.symm ≪≫ whiskerRightIso (ρ_ e.inv).symm e.hom).inv := (rfl)

/-- The tensor comparison cancels the middle hom–inverse pair by the inverse unit. -/
def conjugationTensor (e : a ≌ b) (h k : EndMonoidal a) :
    ((e.inv ≫ h) ≫ e.hom) ≫ (e.inv ≫ k) ≫ e.hom ≅
      (e.inv ≫ (h ≫ k)) ≫ e.hom :=
  α_ (e.inv ≫ h) e.hom ((e.inv ≫ k) ≫ e.hom) ≪≫
    whiskerLeftIso (e.inv ≫ h)
      ((α_ e.hom (e.inv ≫ k) e.hom).symm ≪≫
        whiskerRightIso ((α_ e.hom e.inv k).symm ≪≫
          whiskerRightIso e.unit.symm k ≪≫ λ_ k) e.hom) ≪≫
    (α_ (e.inv ≫ h) k e.hom).symm ≪≫ whiskerRightIso (α_ e.inv h k) e.hom

/-- The hom map is the specified native bicategorical comparison. -/
@[simp] theorem conjugationTensor_hom (e : a ≌ b) (h k : EndMonoidal a) :
    (conjugationTensor e h k).hom =
      (α_ (e.inv ≫ h) e.hom ((e.inv ≫ k) ≫ e.hom) ≪≫
    whiskerLeftIso (e.inv ≫ h)
      ((α_ e.hom (e.inv ≫ k) e.hom).symm ≪≫
        whiskerRightIso ((α_ e.hom e.inv k).symm ≪≫
          whiskerRightIso e.unit.symm k ≪≫ λ_ k) e.hom) ≪≫
    (α_ (e.inv ≫ h) k e.hom).symm ≪≫ whiskerRightIso (α_ e.inv h k) e.hom).hom := (rfl)

/-- The inv map is the specified native bicategorical comparison. -/
@[simp] theorem conjugationTensor_inv (e : a ≌ b) (h k : EndMonoidal a) :
    (conjugationTensor e h k).inv =
      (α_ (e.inv ≫ h) e.hom ((e.inv ≫ k) ≫ e.hom) ≪≫
    whiskerLeftIso (e.inv ≫ h)
      ((α_ e.hom (e.inv ≫ k) e.hom).symm ≪≫
        whiskerRightIso ((α_ e.hom e.inv k).symm ≪≫
          whiskerRightIso e.unit.symm k ≪≫ λ_ k) e.hom) ≪≫
    (α_ (e.inv ≫ h) k e.hom).symm ≪≫ whiskerRightIso (α_ e.inv h k) e.hom).inv := (rfl)

/-- Naturality of the specified tensor comparison in its first endomorphism. -/
theorem conjugationTensor_natural_left (e : a ≌ b) {X Y : EndMonoidal a}
    (t : X ⟶ Y) (k : EndMonoidal a) :
    e.conjugation.map t ▷ e.conjugation.obj k ≫ (e.conjugationTensor Y k).hom =
      (e.conjugationTensor X k).hom ≫ e.conjugation.map (t ▷ k) := by
  dsimp [conjugation, conjugationTensor, Bicategory.precomp, Bicategory.postcomp]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ ((e.inv ◁ t) ▷ (e.hom ≫ e.inv) ≫
        (e.inv ≫ Y) ◁ e.unit.inv) ▷ k ▷ e.hom ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- Naturality of the specified tensor comparison in its second endomorphism. -/
theorem conjugationTensor_natural_right (e : a ≌ b) {X Y : EndMonoidal a}
    (h : EndMonoidal a) (t : X ⟶ Y) :
    e.conjugation.obj h ◁ e.conjugation.map t ≫ (e.conjugationTensor h Y).hom =
      (e.conjugationTensor h X).hom ≫ e.conjugation.map (h ◁ t) := by
  dsimp [conjugation, conjugationTensor, Bicategory.precomp, Bicategory.postcomp]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ e.inv ◁ h ◁ ((e.hom ≫ e.inv) ◁ t ≫
        e.unit.inv ▷ Y) ▷ e.hom ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- Associativity of the specified tensor comparison in the native bicategory. -/
theorem conjugationTensor_associativity (e : a ≌ b) (h k l : EndMonoidal a) :
    (e.conjugationTensor h k).hom ▷ e.conjugation.obj l ≫
      (e.conjugationTensor (h ≫ k) l).hom ≫ e.conjugation.map (α_ h k l).hom =
        (α_ (e.conjugation.obj h) (e.conjugation.obj k) (e.conjugation.obj l)).hom ≫
          e.conjugation.obj h ◁ (e.conjugationTensor k l).hom ≫
            (e.conjugationTensor h (k ≫ l)).hom := by
  dsimp [conjugation, conjugationTensor, Bicategory.precomp, Bicategory.postcomp]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ e.inv ◁ h ◁ ((e.unit.inv ▷ k) ▷ (e.hom ≫ e.inv) ≫
        (𝟙 a ≫ k) ◁ e.unit.inv) ▷ l ▷ e.hom ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- Conjugation has the strong monoidal structure given by the specified adjunction. -/
private def conjugationCore (e : a ≌ b) : e.conjugation.CoreMonoidal where
  εIso := e.conjugationUnit
  μIso := e.conjugationTensor
  μIso_hom_natural_left := conjugationTensor_natural_left e
  μIso_hom_natural_right := conjugationTensor_natural_right e
  associativity := conjugationTensor_associativity e
  left_unitality := by
    intro h
    dsimp [conjugation, conjugationUnit, conjugationTensor, Bicategory.precomp,
      Bicategory.postcomp]
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    symm
    calc
      _ = 𝟙 _ ⊗≫ (leftZigzag e.counit.inv e.unit.inv ▷ h) ▷ e.hom ⊗≫ 𝟙 _ := by
        dsimp only [leftZigzag]
        bicategory
      _ = _ := by
        have ht := congrArg Iso.inv e.right_triangle
        simp only [rightZigzagIso_inv, Iso.trans_inv, Iso.symm_inv] at ht
        rw [ht]
        bicategory
  right_unitality := by
    intro h
    dsimp [conjugation, conjugationUnit, conjugationTensor, Bicategory.precomp,
      Bicategory.postcomp]
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    symm
    calc
      _ = 𝟙 _ ⊗≫ (e.inv ≫ h) ◁ rightZigzag e.counit.inv e.unit.inv ⊗≫ 𝟙 _ := by
        dsimp only [rightZigzag]
        bicategory
      _ = _ := by
        have ht := congrArg Iso.inv e.left_triangle
        simp only [leftZigzagIso_inv, Iso.trans_inv, Iso.symm_inv] at ht
        rw [ht]
        bicategory

/-- The strong monoidal structure of conjugation. -/
@[no_expose] instance (e : a ≌ b) : e.conjugation.Monoidal := e.conjugationCore.toMonoidal

/-- Insert the unit of the supplied adjoint equivalence on both sides of an endomorphism. -/
def conjugationUnitComponent (e : a ≌ b) (h : EndMonoidal a) :
    h ≅ (e.hom ≫ ((e.inv ≫ h) ≫ e.hom)) ≫ e.inv :=
  Iso.refl h ≪⊗≫ whiskerRightIso e.unit h ≪⊗≫
    whiskerLeftIso ((e.hom ≫ e.inv) ≫ h) e.unit ≪⊗≫
      Iso.refl ((e.hom ≫ ((e.inv ≫ h) ≫ e.hom)) ≫ e.inv)

/-- The hom map is the specified native bicategorical comparison. -/
@[simp] theorem conjugationUnitComponent_hom (e : a ≌ b) (h : EndMonoidal a) :
    (conjugationUnitComponent e h).hom =
      (Iso.refl h ≪⊗≫ whiskerRightIso e.unit h ≪⊗≫
    whiskerLeftIso ((e.hom ≫ e.inv) ≫ h) e.unit ≪⊗≫
      Iso.refl ((e.hom ≫ ((e.inv ≫ h) ≫ e.hom)) ≫ e.inv)).hom := (rfl)

/-- The inv map is the specified native bicategorical comparison. -/
@[simp] theorem conjugationUnitComponent_inv (e : a ≌ b) (h : EndMonoidal a) :
    (conjugationUnitComponent e h).inv =
      (Iso.refl h ≪⊗≫ whiskerRightIso e.unit h ≪⊗≫
    whiskerLeftIso ((e.hom ≫ e.inv) ≫ h) e.unit ≪⊗≫
      Iso.refl ((e.hom ≫ ((e.inv ≫ h) ≫ e.hom)) ≫ e.inv)).inv := (rfl)

/-- Cancel the counit of the supplied adjoint equivalence on both sides of an endomorphism. -/
def conjugationCounitComponent (e : a ≌ b) (k : EndMonoidal b) :
    (e.inv ≫ ((e.hom ≫ k) ≫ e.inv)) ≫ e.hom ≅ k :=
    Iso.refl ((e.inv ≫ ((e.hom ≫ k) ≫ e.inv)) ≫ e.hom) ≪⊗≫
      whiskerRightIso (whiskerRightIso e.counit k) (e.inv ≫ e.hom) ≪⊗≫
      whiskerLeftIso k e.counit ≪⊗≫ Iso.refl k

/-- The hom map is the specified native bicategorical comparison. -/
@[simp] theorem conjugationCounitComponent_hom (e : a ≌ b) (k : EndMonoidal b) :
    (conjugationCounitComponent e k).hom =
      (Iso.refl ((e.inv ≫ ((e.hom ≫ k) ≫ e.inv)) ≫ e.hom) ≪⊗≫
      whiskerRightIso (whiskerRightIso e.counit k) (e.inv ≫ e.hom) ≪⊗≫
      whiskerLeftIso k e.counit ≪⊗≫ Iso.refl k).hom := (rfl)

/-- The inv map is the specified native bicategorical comparison. -/
@[simp] theorem conjugationCounitComponent_inv (e : a ≌ b) (k : EndMonoidal b) :
    (conjugationCounitComponent e k).inv =
      (Iso.refl ((e.inv ≫ ((e.hom ≫ k) ≫ e.inv)) ≫ e.hom) ≪⊗≫
      whiskerRightIso (whiskerRightIso e.counit k) (e.inv ≫ e.hom) ≪⊗≫
      whiskerLeftIso k e.counit ≪⊗≫ Iso.refl k).inv := (rfl)

/-- Identify the native two-sided unit with the specified double insertion. -/
private theorem twoSided_unit_component (e : a ≌ b) (h : EndMonoidal a) :
    (e.adj.twoSided e.adj).unit.app h = (e.conjugationUnitComponent h).hom := by
  rw [Adjunction.twoSided_unit_app, adj_unit]
  dsimp only [conjugationUnitComponent, bicategoricalIsoComp, Iso.trans,
    Iso.refl, whiskerLeftIso, whiskerRightIso]
  bicategory

/-- The unit reuses naturality of the native two-sided adjunction. -/
def conjugationUnitIso (e : a ≌ b) :
    𝟭 (EndMonoidal a) ≅ e.conjugation ⋙ e.symm.conjugation :=
  NatIso.ofComponents e.conjugationUnitComponent (by
    intro X Y t
    simpa +instances only [conjugation, Equivalence.symm, twoSided_unit_component] using
      (e.adj.twoSided e.adj).unit.naturality t)

/-- The hom component is the specified native coherence map. -/
@[simp] theorem conjugationUnitIso_hom_app (e : a ≌ b) (h : EndMonoidal a) :
    (conjugationUnitIso e).hom.app h = (conjugationUnitComponent e h).hom := (rfl)

/-- The inv component is the specified native coherence map. -/
@[simp] theorem conjugationUnitIso_inv_app (e : a ≌ b) (h : EndMonoidal a) :
    (conjugationUnitIso e).inv.app h = (conjugationUnitComponent e h).inv := (rfl)

/-- Identify the native two-sided counit with the specified double contraction. -/
private theorem twoSided_counit_component (e : a ≌ b) (h : EndMonoidal b) :
    (e.adj.twoSided e.adj).counit.app h = (e.conjugationCounitComponent h).hom := by
  rw [Adjunction.twoSided_counit_app, adj_counit]
  dsimp only [conjugationCounitComponent, bicategoricalIsoComp, Iso.trans,
    Iso.refl, whiskerLeftIso, whiskerRightIso]
  bicategory

/-- The counit reuses naturality of the native two-sided adjunction. -/
def conjugationCounitIso (e : a ≌ b) :
    e.symm.conjugation ⋙ e.conjugation ≅ 𝟭 (EndMonoidal b) :=
  NatIso.ofComponents e.conjugationCounitComponent (by
    intro X Y t
    simpa +instances only [conjugation, Equivalence.symm, twoSided_counit_component] using
      (e.adj.twoSided e.adj).counit.naturality t)

/-- The hom component is the specified native coherence map. -/
@[simp] theorem conjugationCounitIso_hom_app (e : a ≌ b) (h : EndMonoidal b) :
    (conjugationCounitIso e).hom.app h = (conjugationCounitComponent e h).hom := (rfl)

/-- The inv component is the specified native coherence map. -/
@[simp] theorem conjugationCounitIso_inv_app (e : a ≌ b) (h : EndMonoidal b) :
    (conjugationCounitIso e).inv.app h = (conjugationCounitComponent e h).inv := (rfl)

/-- The equivalence on endomorphisms with the specified inverse and comparison maps. -/
@[expose] def conjugationEquivalence (e : a ≌ b) : EndMonoidal a ≌ EndMonoidal b where
  functor := e.conjugation
  inverse := e.symm.conjugation
  unitIso := e.conjugationUnitIso
  counitIso := e.conjugationCounitIso
  functor_unitIso_comp := by
    intro h
    simpa +instances only [conjugation, Equivalence.symm,
      conjugationUnitIso_hom_app, conjugationCounitIso_hom_app,
      ← twoSided_unit_component, ← twoSided_counit_component] using
      (e.adj.twoSided e.adj).left_triangle_components h


/-- The inverse monoidal unit is the specified counit comparison. -/
@[simp] theorem conjugation_η (e : a ≌ b) :
    Functor.OplaxMonoidal.η e.conjugation = e.conjugationUnit.inv := (rfl)

/-- The inverse tensorator is the inverse of the specified contraction. -/
@[simp] theorem conjugation_δ (e : a ≌ b) (h k : EndMonoidal a) :
    Functor.OplaxMonoidal.δ e.conjugation h k = (e.conjugationTensor h k).inv := (rfl)

/-- The forward functor of the specified endomorphism equivalence is conjugation. -/
@[simp] theorem conjugationEquivalence_functor (e : a ≌ b) :
    e.conjugationEquivalence.functor = e.conjugation := rfl

/-- The inverse functor is conjugation by the inverse adjoint equivalence. -/
@[simp] theorem conjugationEquivalence_inverse (e : a ≌ b) :
    e.conjugationEquivalence.inverse = e.symm.conjugation := rfl

/-- The equivalence unit is the specified double insertion. -/
@[simp] theorem conjugationEquivalence_unitIso (e : a ≌ b) :
    e.conjugationEquivalence.unitIso = e.conjugationUnitIso := rfl

/-- The equivalence counit is the specified double contraction. -/
@[simp] theorem conjugationEquivalence_counitIso (e : a ≌ b) :
    e.conjugationEquivalence.counitIso = e.conjugationCounitIso := rfl

/-- Conjugation is an equivalence of its native endomorphism categories. -/
instance (e : a ≌ b) : e.conjugation.IsEquivalence :=
  inferInstanceAs e.conjugationEquivalence.functor.IsEquivalence

/-- The monoidal unit is the inverse-counit comparison. -/
@[simp] theorem conjugation_ε (e : a ≌ b) :
    Functor.LaxMonoidal.ε e.conjugation = e.conjugationUnit.hom := (rfl)

/-- The monoidal tensorator is the inverse-unit contraction. -/
@[simp] theorem conjugation_μ (e : a ≌ b) (h k : EndMonoidal a) :
    Functor.LaxMonoidal.μ e.conjugation h k = (e.conjugationTensor h k).hom := (rfl)

/-- Identity conjugation is identified with the identity by native unitors. -/
def conjugationIdComponent (a : B) (h : EndMonoidal a) :
    (𝟙 a ≫ h) ≫ 𝟙 a ≅ h :=
  Iso.refl ((𝟙 a ≫ h) ≫ 𝟙 a) ≪⊗≫ Iso.refl h

/-- The hom map is the specified native bicategorical comparison. -/
@[simp] theorem conjugationIdComponent_hom (a : B) (h : EndMonoidal a) :
    (conjugationIdComponent a h).hom =
      (Iso.refl ((𝟙 a ≫ h) ≫ 𝟙 a) ≪⊗≫ Iso.refl h).hom := (rfl)

/-- The inv map is the specified native bicategorical comparison. -/
@[simp] theorem conjugationIdComponent_inv (a : B) (h : EndMonoidal a) :
    (conjugationIdComponent a h).inv =
      (Iso.refl ((𝟙 a ≫ h) ≫ 𝟙 a) ≪⊗≫ Iso.refl h).inv := (rfl)

/-- Identity conjugation uses the existing left and right unitor natural isomorphisms. -/
def conjugationIdIso (a : B) :
    (Equivalence.id a).conjugation ≅ 𝟭 (EndMonoidal a) :=
  NatIso.hcomp (leftUnitorNatIso a a) (rightUnitorNatIso a a)

/-- The hom component is the specified native coherence map. -/
@[simp] theorem conjugationIdIso_hom_app (a : B) (h : EndMonoidal a) :
    (conjugationIdIso a).hom.app h = (conjugationIdComponent a h).hom := by
  dsimp only [conjugationIdIso, conjugationIdComponent, NatIso.hcomp, Bicategory.precomp,
    Bicategory.postcomp,
    leftUnitorNatIso, rightUnitorNatIso,
    NatIso.ofComponents, bicategoricalIsoComp, Iso.trans, Iso.refl]
  rw [NatTrans.hcomp_app]
  dsimp only [Bicategory.precomp, Bicategory.postcomp, Bicategory.precomposing,
    Bicategory.postcomposing, Functor.id_map, Functor.id_obj]
  bicategory

/-- The inv component is the specified native coherence map. -/
@[simp] theorem conjugationIdIso_inv_app (a : B) (h : EndMonoidal a) :
    (conjugationIdIso a).inv.app h = (conjugationIdComponent a h).inv := by
  dsimp only [conjugationIdIso, conjugationIdComponent, NatIso.hcomp, Bicategory.precomp,
    Bicategory.postcomp,
    leftUnitorNatIso, rightUnitorNatIso,
    NatIso.ofComponents, bicategoricalIsoComp, Iso.trans, Iso.refl]
  rw [NatTrans.hcomp_app]
  dsimp only [Bicategory.precomp, Bicategory.postcomp, Bicategory.precomposing,
    Bicategory.postcomposing, Functor.id_map, Functor.id_obj]
  bicategory

/-- Rebracket successive conjugations into conjugation by the supplied composite equivalence. -/
def conjugationCompComponent (e₁ : a ≌ b) (e₂ : b ≌ c) (h : EndMonoidal a) :
    (e₂.inv ≫ ((e₁.inv ≫ h) ≫ e₁.hom)) ≫ e₂.hom ≅
      ((e₂.inv ≫ e₁.inv) ≫ h) ≫ e₁.hom ≫ e₂.hom :=
  Iso.refl ((e₂.inv ≫ ((e₁.inv ≫ h) ≫ e₁.hom)) ≫ e₂.hom) ≪⊗≫
    Iso.refl (((e₂.inv ≫ e₁.inv) ≫ h) ≫ e₁.hom ≫ e₂.hom)

/-- The hom map is the specified native bicategorical comparison. -/
@[simp] theorem conjugationCompComponent_hom (e₁ : a ≌ b) (e₂ : b ≌ c) (h : EndMonoidal a) :
    (conjugationCompComponent e₁ e₂ h).hom =
      (Iso.refl ((e₂.inv ≫ ((e₁.inv ≫ h) ≫ e₁.hom)) ≫ e₂.hom) ≪⊗≫
    Iso.refl (((e₂.inv ≫ e₁.inv) ≫ h) ≫ e₁.hom ≫ e₂.hom)).hom := (rfl)

/-- The inv map is the specified native bicategorical comparison. -/
@[simp] theorem conjugationCompComponent_inv (e₁ : a ≌ b) (e₂ : b ≌ c) (h : EndMonoidal a) :
    (conjugationCompComponent e₁ e₂ h).inv =
      (Iso.refl ((e₂.inv ≫ ((e₁.inv ≫ h) ≫ e₁.hom)) ≫ e₂.hom) ≪⊗≫
    Iso.refl (((e₂.inv ≫ e₁.inv) ≫ h) ≫ e₁.hom ≫ e₂.hom)).inv := (rfl)

/-- Successive conjugation naturally identifies with conjugation by `Equivalence.trans`. -/
def conjugationCompIso (e₁ : a ≌ b) (e₂ : b ≌ c) :
    e₁.conjugation ⋙ e₂.conjugation ≅ (e₁.trans e₂).conjugation :=
  NatIso.ofComponents (conjugationCompComponent e₁ e₂) (by
    intro X Y t
    simp only [Functor.comp_map, conjugation_map]
    -- Equivalence.trans composes inverse 1-cells in reverse order.
    change (e₂.inv ◁ ((e₁.inv ◁ t) ▷ e₁.hom)) ▷ e₂.hom ≫
      (conjugationCompComponent e₁ e₂ Y).hom =
        (conjugationCompComponent e₁ e₂ X).hom ≫
          ((e₂.inv ≫ e₁.inv) ◁ t) ▷ (e₁.hom ≫ e₂.hom)
    dsimp only [conjugationCompComponent, bicategoricalIsoComp]
    simp only [Iso.trans_hom, Iso.refl_hom]
    bicategory)


/-- The hom component is the specified native coherence map. -/
@[simp] theorem conjugationCompIso_hom_app (e₁ : a ≌ b) (e₂ : b ≌ c) (h : EndMonoidal a) :
    (conjugationCompIso e₁ e₂).hom.app h = (conjugationCompComponent e₁ e₂ h).hom := (rfl)

/-- The inv component is the specified native coherence map. -/
@[simp] theorem conjugationCompIso_inv_app (e₁ : a ≌ b) (e₂ : b ≌ c) (h : EndMonoidal a) :
    (conjugationCompIso e₁ e₂).inv.app h = (conjugationCompComponent e₁ e₂ h).inv := (rfl)

/-- The composition comparison preserves the specified monoidal unit and tensorator. -/
instance (e₁ : a ≌ b) (e₂ : b ≌ c) :
    NatTrans.IsMonoidal (conjugationCompIso e₁ e₂).hom :=
  NatTrans.IsMonoidal.of_tensor _ (by
    intro h k
    simp only [Functor.LaxMonoidal.comp_μ, conjugation_μ,
      conjugationCompIso_hom_app]
    -- Unfold Equivalence.trans and the native EndMonoidal tensor projections.
    change ((e₂.conjugationTensor ((e₁.inv ≫ h) ≫ e₁.hom)
      ((e₁.inv ≫ k) ≫ e₁.hom)).hom ≫
        (e₂.inv ◁ (e₁.conjugationTensor h k).hom) ▷ e₂.hom) ≫
          (conjugationCompComponent e₁ e₂ (h ≫ k)).hom =
            ((conjugationCompComponent e₁ e₂ h).hom ▷
                ((e₂.inv ≫ ((e₁.inv ≫ k) ≫ e₁.hom)) ≫ e₂.hom) ≫
              (((e₂.inv ≫ e₁.inv) ≫ h) ≫ e₁.hom ≫ e₂.hom) ◁
                (conjugationCompComponent e₁ e₂ k).hom) ≫
                  ((e₁.trans e₂).conjugationTensor h k).hom
    dsimp only [conjugationUnit, conjugationTensor, conjugationCompComponent]
    simp only [trans_unit]
    dsimp only [Equivalence.trans, mkOfAdjointifyCounit, bicategoricalIsoComp,
      Iso.symm, Iso.trans, Iso.refl, whiskerLeftIso, whiskerRightIso]
    bicategory)

/-- The identity comparison preserves the monoidal unit and tensorator. -/
instance (a : B) : NatTrans.IsMonoidal (conjugationIdIso a).hom :=
  NatTrans.IsMonoidal.of_tensor _ (by
    intro h k
    rw [conjugationIdIso_hom_app, conjugation_μ, Functor.LaxMonoidal.id_μ]
    simp only [conjugationIdIso_hom_app]
    -- EndMonoidal tensor projections reduce to native composition and whiskering.
    change ((Equivalence.id a).conjugationTensor h k).hom ≫
      (conjugationIdComponent a (h ≫ k)).hom =
        ((conjugationIdComponent a h).hom ▷ ((𝟙 a ≫ k) ≫ 𝟙 a) ≫
          h ◁ (conjugationIdComponent a k).hom) ≫ 𝟙 (h ≫ k)
    dsimp [conjugationTensor, Equivalence.id, conjugationIdComponent, bicategoricalIsoComp,
      conjugation, Bicategory.precomp, Bicategory.postcomp]
    simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
    bicategory)


/-- The inserted middle units contract using the original adjunction triangle. -/
private theorem conjugationUnitTensor_insert_contract (e : a ≌ b)
    (h k : EndMonoidal a) :
    let P : a ⟶ a := (e.hom ≫ e.inv) ≫ h
    let L : a ⟶ a := ((P ≫ (e.hom ≫ e.inv)) ≫ (e.hom ≫ e.inv)) ≫ k
    let σ : h ≫ k ⟶ L :=
      𝟙 (h ≫ k) ⊗≫ e.unit.hom ▷ h ▷ k ⊗≫
        (P ◁ e.unit.hom) ▷ k ⊗≫ ((P ≫ (e.hom ≫ e.inv)) ◁ e.unit.hom) ▷ k ⊗≫ 𝟙 L
    let β : L ⟶ P ≫ k :=
      𝟙 L ⊗≫ (P ◁ ((e.hom ◁ e.counit.hom) ▷ e.inv)) ▷ k ⊗≫
        (P ◁ e.unit.inv) ▷ k ⊗≫ 𝟙 (P ≫ k)
    σ ≫ β = 𝟙 (h ≫ k) ⊗≫ e.unit.hom ▷ h ▷ k ⊗≫ 𝟙 (P ≫ k) := by
  let P : a ⟶ a := (e.hom ≫ e.inv) ≫ h
  let L : a ⟶ a := ((P ≫ (e.hom ≫ e.inv)) ≫ (e.hom ≫ e.inv)) ≫ k
  let σ : h ≫ k ⟶ L :=
    𝟙 (h ≫ k) ⊗≫ e.unit.hom ▷ h ▷ k ⊗≫
      (P ◁ e.unit.hom) ▷ k ⊗≫ ((P ≫ (e.hom ≫ e.inv)) ◁ e.unit.hom) ▷ k ⊗≫ 𝟙 L
  let β : L ⟶ P ≫ k :=
    𝟙 L ⊗≫ (P ◁ ((e.hom ◁ e.counit.hom) ▷ e.inv)) ▷ k ⊗≫
      (P ◁ e.unit.inv) ▷ k ⊗≫ 𝟙 (P ≫ k)
  have middle : (𝟙 (𝟙 a) ⊗≫ e.unit.hom ⊗≫ (e.hom ≫ e.inv) ◁ e.unit.hom ⊗≫
      (e.hom ◁ e.counit.hom) ▷ e.inv ⊗≫ e.unit.inv ⊗≫ 𝟙 (𝟙 a)) = 𝟙 (𝟙 a) := by
    calc
      _ = 𝟙 _ ⊗≫ e.unit.hom ⊗≫ e.hom ◁ rightZigzag e.unit.hom e.counit.hom ⊗≫
          e.unit.inv ⊗≫ 𝟙 _ := by dsimp only [rightZigzag]; bicategory
      _ = e.unit.hom ≫ e.unit.inv := by rw [e.right_triangle_hom]; bicategory
      _ = _ := e.unit.hom_inv_id
  have hσβ : σ ≫ β = 𝟙 (h ≫ k) ⊗≫ e.unit.hom ▷ h ▷ k ⊗≫ 𝟙 (P ≫ k) := by
    dsimp only [σ, β]
    calc
      _ = 𝟙 (h ≫ k) ⊗≫ e.unit.hom ▷ h ▷ k ⊗≫
          (P ◁ (𝟙 (𝟙 a) ⊗≫ e.unit.hom ⊗≫ (e.hom ≫ e.inv) ◁ e.unit.hom ⊗≫
            (e.hom ◁ e.counit.hom) ▷ e.inv ⊗≫ e.unit.inv ⊗≫ 𝟙 (𝟙 a))) ▷ k ⊗≫
              𝟙 (P ≫ k) := by bicategory
      _ = _ := by rw [middle]; bicategory
  exact hσβ

/-- The equivalence unit respects the specified strong tensor comparisons. -/
theorem conjugationUnitIso_tensor (e : a ≌ b) (h k : EndMonoidal a) :
    (e.conjugationUnitComponent (h ≫ k)).hom =
      ((e.conjugationUnitComponent h).hom ▷ k ≫
        ((e.hom ≫ ((e.inv ≫ h) ≫ e.hom)) ≫ e.inv) ◁
          (e.conjugationUnitComponent k).hom) ≫
        Functor.LaxMonoidal.μ (e.conjugation ⋙ e.symm.conjugation) h k := by
  let P : a ⟶ a := (e.hom ≫ e.inv) ≫ h
  let L : a ⟶ a := ((P ≫ (e.hom ≫ e.inv)) ≫ (e.hom ≫ e.inv)) ≫ k
  let σ : h ≫ k ⟶ L :=
    𝟙 (h ≫ k) ⊗≫ e.unit.hom ▷ h ▷ k ⊗≫
      (P ◁ e.unit.hom) ▷ k ⊗≫ ((P ≫ (e.hom ≫ e.inv)) ◁ e.unit.hom) ▷ k ⊗≫ 𝟙 L
  let β : L ⟶ P ≫ k :=
    𝟙 L ⊗≫ (P ◁ ((e.hom ◁ e.counit.hom) ▷ e.inv)) ▷ k ⊗≫
      (P ◁ e.unit.inv) ▷ k ⊗≫ 𝟙 (P ≫ k)
  have hσβ : σ ≫ β =
      𝟙 (h ≫ k) ⊗≫ e.unit.hom ▷ h ▷ k ⊗≫ 𝟙 (P ≫ k) :=
    conjugationUnitTensor_insert_contract e h k
  symm
  calc
    _ = 𝟙 (h ≫ k) ⊗≫ σ ⊗≫
        (L ◁ e.unit.hom ≫ β ▷ (e.hom ≫ e.inv)) ⊗≫
          𝟙 ((e.hom ≫ ((e.inv ≫ (h ≫ k)) ≫ e.hom)) ≫ e.inv) := by
      simp only [Functor.LaxMonoidal.comp_μ, conjugation_μ]
      -- Reduce EndMonoidal tensorHom and Equivalence.symm hom/inv projections.
      change (((e.conjugationUnitComponent h).hom ▷ k ≫
        ((e.hom ≫ ((e.inv ≫ h) ≫ e.hom)) ≫ e.inv) ◁
          (e.conjugationUnitComponent k).hom) ≫
            ((e.symm.conjugationTensor ((e.inv ≫ h) ≫ e.hom)
              ((e.inv ≫ k) ≫ e.hom)).hom ≫
                (e.hom ◁ (e.conjugationTensor h k).hom) ▷ e.inv)) = _
      dsimp only [conjugationUnitComponent, conjugationTensor, Equivalence.symm,
        σ, β, P, L, bicategoricalIsoComp, Iso.symm, Iso.trans, Iso.refl,
        whiskerLeftIso, whiskerRightIso]
      bicategory
    _ = 𝟙 (h ≫ k) ⊗≫ σ ⊗≫ (β ▷ 𝟙 a ≫ (P ≫ k) ◁ e.unit.hom) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = 𝟙 (h ≫ k) ⊗≫ (σ ≫ β) ⊗≫ (P ≫ k) ◁ e.unit.hom ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by
      rw [hσβ]
      dsimp only [conjugationUnitComponent, bicategoricalIsoComp, P]
      simp only [Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
      bicategory

/-- The specified equivalence unit is a monoidal natural transformation. -/
instance (e : a ≌ b) : NatTrans.IsMonoidal e.conjugationUnitIso.hom :=
  NatTrans.IsMonoidal.of_tensor _ (by
    intro h k
    -- EndMonoidal tensor projections are native composition and whiskering;
    -- normalize their typeclass arguments before applying the tensor equation.
    rw [Functor.LaxMonoidal.id_μ, conjugationUnitIso_hom_app]
    -- EndMonoidal identifies tensorHom with horizontal composition.
    change 𝟙 (h ≫ k) ≫ (e.conjugationUnitComponent (h ≫ k)).hom =
      ((e.conjugationUnitComponent h).hom ▷ k ≫
        ((e.hom ≫ ((e.inv ≫ h) ≫ e.hom)) ≫ e.inv) ◁
          (e.conjugationUnitComponent k).hom) ≫
        Functor.LaxMonoidal.μ (e.conjugation ⋙ e.symm.conjugation) h k
    simpa only [Category.id_comp] using e.conjugationUnitIso_tensor h k)

/-- The equivalence unit respects the specified strong monoidal unit comparisons. -/
theorem conjugationUnitIso_unit (e : a ≌ b) :
    (e.conjugationUnitComponent (𝟙 a)).hom =
      Functor.LaxMonoidal.ε (e.conjugation ⋙ e.symm.conjugation) := by
  have h := NatTrans.IsMonoidal.unit (τ := e.conjugationUnitIso.hom)
  -- The endomorphism tensor unit is the native identity 1-morphism.
  rw [Functor.LaxMonoidal.id_ε, conjugationUnitIso_hom_app] at h
  -- EndMonoidal identifies its tensor unit with the identity 1-morphism.
  change 𝟙 (𝟙 a) ≫ (e.conjugationUnitComponent (𝟙 a)).hom =
    Functor.LaxMonoidal.ε (e.conjugation ⋙ e.symm.conjugation) at h
  simpa only [Category.id_comp] using h

/-- The forward functor of the specified endomorphism equivalence is strong monoidal. -/
instance (e : a ≌ b) : e.conjugationEquivalence.functor.Monoidal :=
  inferInstanceAs e.conjugation.Monoidal

/-- The inverse functor retains the strong structure of conjugation by the specified inverse. -/
instance (e : a ≌ b) : e.conjugationEquivalence.inverse.Monoidal :=
  inferInstanceAs e.symm.conjugation.Monoidal

/-- Both specified strong functors and their unit and counit form a monoidal equivalence. -/
instance (e : a ≌ b) : e.conjugationEquivalence.IsMonoidal := by
  have : NatTrans.IsMonoidal e.conjugationEquivalence.unit :=
    inferInstanceAs (NatTrans.IsMonoidal e.conjugationUnitIso.hom)
  exact CategoryTheory.Equivalence.isMonoidal_of_isMonoidal_unit e.conjugationEquivalence


variable {d : B}

/-- Rebracket the specified inverse and hom in the two triple composites. -/
def conjugationAssocComponent (e₁ : a ≌ b) (e₂ : b ≌ c) (e₃ : c ≌ d)
    (h : EndMonoidal a) :
    ((e₃.inv ≫ (e₂.inv ≫ e₁.inv)) ≫ h) ≫ ((e₁.hom ≫ e₂.hom) ≫ e₃.hom) ≅
      (((e₃.inv ≫ e₂.inv) ≫ e₁.inv) ≫ h) ≫ e₁.hom ≫ (e₂.hom ≫ e₃.hom) :=
  Iso.refl _ ≪⊗≫ Iso.refl _

/-- The hom map is the specified native bicategorical comparison. -/
@[simp] theorem conjugationAssocComponent_hom (e₁ : a ≌ b) (e₂ : b ≌ c) (e₃ : c ≌ d)
    (h : EndMonoidal a) :
    (conjugationAssocComponent e₁ e₂ e₃ h).hom =
      (Iso.refl _ ≪⊗≫ Iso.refl _).hom := (rfl)

/-- The inv map is the specified native bicategorical comparison. -/
@[simp] theorem conjugationAssocComponent_inv (e₁ : a ≌ b) (e₂ : b ≌ c) (e₃ : c ≌ d)
    (h : EndMonoidal a) :
    (conjugationAssocComponent e₁ e₂ e₃ h).inv =
      (Iso.refl _ ≪⊗≫ Iso.refl _).inv := (rfl)

/-- Associativity comparison for the two specified composite equivalences. -/
def conjugationAssocIso (e₁ : a ≌ b) (e₂ : b ≌ c) (e₃ : c ≌ d) :
    ((e₁.trans e₂).trans e₃).conjugation ≅ (e₁.trans (e₂.trans e₃)).conjugation :=
  NatIso.hcomp
    ((precomposing d a a).mapIso (α_ e₃.inv e₂.inv e₁.inv).symm)
    ((postcomposing d a d).mapIso (α_ e₁.hom e₂.hom e₃.hom))

/-- The native horizontal composition evaluates as two explicit whiskerings. -/
private theorem prePost_hcomp_hom_app {a b c d : B}
    {f₁ f₂ : a ⟶ b} {g₁ g₂ : c ⟶ d}
    (α : f₁ ≅ f₂) (β : g₁ ≅ g₂) (h : b ⟶ c) :
    (NatIso.hcomp ((precomposing a b c).mapIso α)
      ((postcomposing a c d).mapIso β)).hom.app h =
        (f₁ ≫ h) ◁ β.hom ≫ (α.hom ▷ h) ▷ g₂ := by
  rw [NatIso.hcomp_hom, NatTrans.hcomp_app]
  rfl

/-- The inverse native horizontal composition has the same explicit component formula. -/
private theorem prePost_hcomp_inv_app {a b c d : B}
    {f₁ f₂ : a ⟶ b} {g₁ g₂ : c ⟶ d}
    (α : f₁ ≅ f₂) (β : g₁ ≅ g₂) (h : b ⟶ c) :
    (NatIso.hcomp ((precomposing a b c).mapIso α)
      ((postcomposing a c d).mapIso β)).inv.app h =
        (f₂ ≫ h) ◁ β.inv ≫ (α.inv ▷ h) ▷ g₁ := by
  rw [NatIso.hcomp_inv, NatTrans.hcomp_app]
  rfl

/-- The hom component is the specified native coherence map. -/
@[simp] theorem conjugationAssocIso_hom_app (e₁ : a ≌ b) (e₂ : b ≌ c)
    (e₃ : c ≌ d) (h : EndMonoidal a) :
    (conjugationAssocIso e₁ e₂ e₃).hom.app h = (conjugationAssocComponent e₁ e₂ e₃ h).hom := by
  refine (prePost_hcomp_hom_app (α_ e₃.inv e₂.inv e₁.inv).symm (α_ e₁.hom e₂.hom e₃.hom) h).trans ?_
  dsimp only [conjugationAssocComponent, bicategoricalIsoComp, Iso.trans, Iso.refl, Iso.symm]
  bicategory

/-- The inv component is the specified native coherence map. -/
@[simp] theorem conjugationAssocIso_inv_app (e₁ : a ≌ b) (e₂ : b ≌ c)
    (e₃ : c ≌ d) (h : EndMonoidal a) :
    (conjugationAssocIso e₁ e₂ e₃).inv.app h = (conjugationAssocComponent e₁ e₂ e₃ h).inv := by
  refine (prePost_hcomp_inv_app (α_ e₃.inv e₂.inv e₁.inv).symm (α_ e₁.hom e₂.hom e₃.hom) h).trans ?_
  dsimp only [conjugationAssocComponent, bicategoricalIsoComp, Iso.trans, Iso.refl, Iso.symm]
  bicategory

/-- The triple-composition comparison is compatible with the functor associator. -/
theorem conjugationComp_assoc (e₁ : a ≌ b) (e₂ : b ≌ c) (e₃ : c ≌ d) :
    (Functor.whiskerRight (conjugationCompIso e₁ e₂).hom e₃.conjugation ≫
      (conjugationCompIso (e₁.trans e₂) e₃).hom) ≫
        (conjugationAssocIso e₁ e₂ e₃).hom =
      ((Functor.associator e₁.conjugation e₂.conjugation e₃.conjugation).hom ≫
        Functor.whiskerLeft e₁.conjugation (conjugationCompIso e₂ e₃).hom) ≫
          (conjugationCompIso e₁ (e₂.trans e₃)).hom := by
  ext h
  simp +instances only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    conjugationAssocIso_hom_app, conjugationCompIso_hom_app,
      Functor.associator_hom_app]
  dsimp only [conjugation, Bicategory.precomp, Bicategory.postcomp,
    Functor.comp_map, Functor.comp_obj, conjugationCompComponent, conjugationAssocComponent,
    bicategoricalIsoComp,
    Equivalence.trans, mkOfAdjointifyCounit, Iso.trans, Iso.refl]
  bicategory

/-- Associative rebracketing preserves the specified strong monoidal structures. -/
instance (e₁ : a ≌ b) (e₂ : b ≌ c) (e₃ : c ≌ d) :
    NatTrans.IsMonoidal (conjugationAssocIso e₁ e₂ e₃).hom := by
  let L := Functor.isoWhiskerRight (conjugationCompIso e₁ e₂) e₃.conjugation ≪≫
    conjugationCompIso (e₁.trans e₂) e₃
  let R := Functor.associator e₁.conjugation e₂.conjugation e₃.conjugation ≪≫
    Functor.isoWhiskerLeft e₁.conjugation (conjugationCompIso e₂ e₃) ≪≫
      conjugationCompIso e₁ (e₂.trans e₃)
  have h : (conjugationAssocIso e₁ e₂ e₃).hom = L.inv ≫ R.hom := by
    apply (cancel_epi L.hom).mp
    rw [← Category.assoc, L.hom_inv_id, Category.id_comp]
    simpa only [L, R, Iso.trans_hom, Functor.isoWhiskerRight_hom,
      Functor.isoWhiskerLeft_hom, Category.assoc] using conjugationComp_assoc e₁ e₂ e₃
  rw [h]
  dsimp only [L, R, Iso.trans_hom, Iso.trans_inv]
  simp only [Functor.isoWhiskerRight_inv, Functor.isoWhiskerLeft_hom]
  infer_instance

/-- Rebracket conjugation by the composite of an identity with an equivalence. -/
def conjugationLeftIdComponent (e : a ≌ b) (h : EndMonoidal a) :
    ((e.inv ≫ 𝟙 a) ≫ h) ≫ 𝟙 a ≫ e.hom ≅ (e.inv ≫ h) ≫ e.hom :=
  Iso.refl _ ≪⊗≫ Iso.refl _

/-- The hom map is the specified native bicategorical comparison. -/
@[simp] theorem conjugationLeftIdComponent_hom (e : a ≌ b) (h : EndMonoidal a) :
    (conjugationLeftIdComponent e h).hom =
      (Iso.refl _ ≪⊗≫ Iso.refl _).hom := (rfl)

/-- The inv map is the specified native bicategorical comparison. -/
@[simp] theorem conjugationLeftIdComponent_inv (e : a ≌ b) (h : EndMonoidal a) :
    (conjugationLeftIdComponent e h).inv =
      (Iso.refl _ ≪⊗≫ Iso.refl _).inv := (rfl)

/-- Rebracket conjugation by the composite of an equivalence with an identity. -/
def conjugationRightIdComponent (e : a ≌ b) (h : EndMonoidal a) :
    ((𝟙 b ≫ e.inv) ≫ h) ≫ (e.hom ≫ 𝟙 b) ≅ (e.inv ≫ h) ≫ e.hom :=
  Iso.refl _ ≪⊗≫ Iso.refl _

/-- The hom map is the specified native bicategorical comparison. -/
@[simp] theorem conjugationRightIdComponent_hom (e : a ≌ b) (h : EndMonoidal a) :
    (conjugationRightIdComponent e h).hom =
      (Iso.refl _ ≪⊗≫ Iso.refl _).hom := (rfl)

/-- The inv map is the specified native bicategorical comparison. -/
@[simp] theorem conjugationRightIdComponent_inv (e : a ≌ b) (h : EndMonoidal a) :
    (conjugationRightIdComponent e h).inv =
      (Iso.refl _ ≪⊗≫ Iso.refl _).inv := (rfl)

/-- Left identity comparison for specified composite equivalences. -/
def conjugationLeftIdIso (e : a ≌ b) :
    ((Equivalence.id a).trans e).conjugation ≅ e.conjugation :=
  NatIso.hcomp ((precomposing b a a).mapIso (ρ_ e.inv))
    ((postcomposing b a b).mapIso (λ_ e.hom))

/-- The hom component is the specified native coherence map. -/
@[simp] theorem conjugationLeftIdIso_hom_app (e : a ≌ b) (h : EndMonoidal a) :
    (conjugationLeftIdIso e).hom.app h = (conjugationLeftIdComponent e h).hom := by
  refine (prePost_hcomp_hom_app (ρ_ e.inv) (λ_ e.hom) h).trans ?_
  dsimp only [conjugationLeftIdComponent, bicategoricalIsoComp, Iso.trans, Iso.refl, Iso.symm]
  bicategory

/-- The inv component is the specified native coherence map. -/
@[simp] theorem conjugationLeftIdIso_inv_app (e : a ≌ b) (h : EndMonoidal a) :
    (conjugationLeftIdIso e).inv.app h = (conjugationLeftIdComponent e h).inv := by
  refine (prePost_hcomp_inv_app (ρ_ e.inv) (λ_ e.hom) h).trans ?_
  dsimp only [conjugationLeftIdComponent, bicategoricalIsoComp, Iso.trans, Iso.refl, Iso.symm]
  bicategory

/-- Right identity comparison for specified composite equivalences. -/
def conjugationRightIdIso (e : a ≌ b) :
    (e.trans (Equivalence.id b)).conjugation ≅ e.conjugation :=
  NatIso.hcomp ((precomposing b a a).mapIso (λ_ e.inv))
    ((postcomposing b a b).mapIso (ρ_ e.hom))

/-- The hom component is the specified native coherence map. -/
@[simp] theorem conjugationRightIdIso_hom_app (e : a ≌ b) (h : EndMonoidal a) :
    (conjugationRightIdIso e).hom.app h = (conjugationRightIdComponent e h).hom := by
  refine (prePost_hcomp_hom_app (λ_ e.inv) (ρ_ e.hom) h).trans ?_
  dsimp only [conjugationRightIdComponent, bicategoricalIsoComp, Iso.trans, Iso.refl, Iso.symm]
  bicategory

/-- The inv component is the specified native coherence map. -/
@[simp] theorem conjugationRightIdIso_inv_app (e : a ≌ b) (h : EndMonoidal a) :
    (conjugationRightIdIso e).inv.app h = (conjugationRightIdComponent e h).inv := by
  refine (prePost_hcomp_inv_app (λ_ e.inv) (ρ_ e.hom) h).trans ?_
  dsimp only [conjugationRightIdComponent, bicategoricalIsoComp, Iso.trans, Iso.refl, Iso.symm]
  bicategory

/-- The left identity comparison agrees with the composite comparison and functor unitor. -/
theorem conjugationComp_leftId (e : a ≌ b) :
    (conjugationCompIso (Equivalence.id a) e).hom ≫ e.conjugationLeftIdIso.hom =
      Functor.whiskerRight (conjugationIdIso a).hom e.conjugation ≫
        e.conjugation.leftUnitor.hom := by
  ext h
  simp +instances only [NatTrans.comp_app, Functor.whiskerRight_app,
    conjugationLeftIdIso_hom_app, conjugationCompIso_hom_app, conjugationIdIso_hom_app,
      Functor.leftUnitor_hom_app]
  dsimp only [conjugation, Bicategory.precomp, Bicategory.postcomp,
    Functor.comp_map, Functor.comp_obj, conjugationCompComponent, conjugationLeftIdComponent,
    conjugationIdComponent,
    Equivalence.id, bicategoricalIsoComp, Iso.trans, Iso.refl]
  bicategory

/-- The right identity comparison agrees with the composite comparison and functor unitor. -/
theorem conjugationComp_rightId (e : a ≌ b) :
    (conjugationCompIso e (Equivalence.id b)).hom ≫ e.conjugationRightIdIso.hom =
      Functor.whiskerLeft e.conjugation (conjugationIdIso b).hom ≫
        e.conjugation.rightUnitor.hom := by
  ext h
  simp +instances only [NatTrans.comp_app, Functor.whiskerLeft_app,
    conjugationRightIdIso_hom_app, conjugationCompIso_hom_app, conjugationIdIso_hom_app,
      Functor.rightUnitor_hom_app]
  dsimp only [conjugationCompComponent, conjugationRightIdComponent, conjugationIdComponent,
    Equivalence.id, bicategoricalIsoComp, Iso.trans, Iso.refl]
  bicategory

/-- Left identity rebracketing preserves the specified monoidal structure. -/
instance (e : a ≌ b) : NatTrans.IsMonoidal e.conjugationLeftIdIso.hom := by
  have h : e.conjugationLeftIdIso.hom =
      (conjugationCompIso (Equivalence.id a) e).inv ≫
        (Functor.whiskerRight (conjugationIdIso a).hom e.conjugation ≫
          e.conjugation.leftUnitor.hom) := by
    apply (cancel_epi (conjugationCompIso (Equivalence.id a) e).hom).mp
    rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    exact conjugationComp_leftId e
  rw [h]
  infer_instance

/-- Right identity rebracketing preserves the specified monoidal structure. -/
instance (e : a ≌ b) : NatTrans.IsMonoidal e.conjugationRightIdIso.hom := by
  have h : e.conjugationRightIdIso.hom =
      (conjugationCompIso e (Equivalence.id b)).inv ≫
        (Functor.whiskerLeft e.conjugation (conjugationIdIso b).hom ≫
          e.conjugation.rightUnitor.hom) := by
    apply (cancel_epi (conjugationCompIso e (Equivalence.id b)).hom).mp
    rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    exact conjugationComp_rightId e
  rw [h]
  infer_instance

/-- The specified counit is monoidal for the two independently supplied strong functors. -/
instance (e : a ≌ b) : NatTrans.IsMonoidal e.conjugationCounitIso.hom :=
  inferInstanceAs (NatTrans.IsMonoidal e.conjugationEquivalence.counit)

end CategoryTheory.Bicategory.Equivalence
