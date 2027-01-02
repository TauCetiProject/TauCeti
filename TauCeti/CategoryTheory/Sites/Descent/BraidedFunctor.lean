/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import TauCeti.CategoryTheory.Bicategory.Functor.Cat.BraidedFunctor
public import TauCeti.CategoryTheory.Sites.Descent.Monoidal

/-!
# Tensor functors into a stack form a stack

Let `F` be a pseudofunctor on `C` whose fibres are braided monoidal categories, with braided
pullback functors and monoidal comparison isomorphisms, such as the modules over the rings of
functions of affine schemes. For a braided monoidal category `A`, the strong braided monoidal
functors `A ⥤ F.obj X` form a pseudofunctor `F.braidedFunctor A`. This file shows that it satisfies
descent as soon as `F` does: if `F` is a prestack (resp. a stack) for a Grothendieck topology, so is
`F.braidedFunctor A`.

The reason is that a descent datum of braided functors along a family `f` gives a braided functor
from `A` to the category of descent data of `F` along `f`, which is braided monoidal for the tensor
product of descent data. This comparison is a fully faithful functor,
`CategoryTheory.Pseudofunctor.descentDataToBraidedFunctor`. It carries the canonical descent datum
of `ω : A ⥤ F.obj S` to the composite of `ω` with `F.toDescentData f`, a braided functor that is
fully faithful, or an equivalence, when `F` satisfies descent along `f`.

## Main definitions

* `CategoryTheory.Pseudofunctor.DescentData.evalBraidedFunctor`: the braided functor to descent data
  for `F` given by a descent datum of braided functors.
* `CategoryTheory.Pseudofunctor.descentDataToBraidedFunctor`: its functoriality, with
  `CategoryTheory.Pseudofunctor.fullyFaithfulDescentDataToBraidedFunctor`.
* `CategoryTheory.Pseudofunctor.toDescentDataCompDescentDataToBraidedFunctorIso`: compatibility with
  the canonical descent data.

## Main results

* `CategoryTheory.Pseudofunctor.isPrestack_braidedFunctor` and
  `CategoryTheory.Pseudofunctor.isStack_braidedFunctor`: braided functors into a prestack form a
  prestack, and braided functors into a stack form a stack.
-/

public section

namespace CategoryTheory.Pseudofunctor

open Opposite Bicategory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal TauCeti
open LocallyDiscreteOpToCat

universe t v v' u u' v₁ u₁

variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
  [∀ X, MonoidalCategory (F.obj X)] [∀ X, BraidedCategory (F.obj X)]
  [∀ {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y), (F.map f).toFunctor.Braided] [F.IsMonoidal]
  {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] [BraidedCategory A]

/-- Pullback of a morphism between pullbacks of braided functors is computed on components. -/
@[simp]
theorem braidedFunctor_pullHom_hom_app {X₁ X₂ Y Y' : C}
    {ω₁ : (F.braidedFunctor A).obj (.mk (op X₁))} {ω₂ : (F.braidedFunctor A).obj (.mk (op X₂))}
    {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂}
    (φ : ((F.braidedFunctor A).map f₁.op.toLoc).toFunctor.obj ω₁ ⟶
      ((F.braidedFunctor A).map f₂.op.toLoc).toFunctor.obj ω₂)
    (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂) (h₁ : g ≫ f₁ = gf₁) (h₂ : g ≫ f₂ = gf₂) (a : A) :
    (pullHom φ g gf₁ gf₂ h₁ h₂).hom.app a =
      pullHom (F := F) (M₁ := (braidedFunctor.val ω₁).obj a)
        (M₂ := (braidedFunctor.val ω₂).obj a) (φ.hom.app a) g gf₁ gf₂ h₁ h₂ := by
  simp only [pullHom, braidedFunctor_comp_hom_app, braidedFunctor_mapComp'_hom_app_hom_app,
    braidedFunctor_map_map_hom_app, braidedFunctor_mapComp'_inv_app_hom_app]
  -- The two sides are now the same composite. They differ only in the implicit intermediate
  -- objects, which are values of a pullback in `F.braidedFunctor A` on the left and pullbacks in
  -- `F` of values on the right. These are equal by definition of `F.braidedFunctor A`.
  rfl

variable {ι : Type t} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}

namespace DescentData

/-- A descent datum `D` of braided functors `A ⥤ F.obj (X i)`, read as a functor from `A` to descent
data for `F`: an object `a` is sent to the descent datum of the values of `D` at `a`. -/
@[expose, simps]
def evalBraidedFunctor (D : (F.braidedFunctor A).DescentData f) : A ⥤ F.DescentData f where
  obj a :=
    { obj i := (braidedFunctor.val (D.obj i)).obj a
      hom _ q _ _ f₁ f₂ h₁ h₂ := (D.hom q f₁ f₂ h₁ h₂).hom.app a
      pullHom_hom _ _ g q q' hq _ _ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ := by
        rw [← D.pullHom_hom g q q' hq f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂]
        exact (braidedFunctor_pullHom_hom_app _ _ _ _ _ _ a).symm
      hom_self _ q _ g hg := by
        rw [D.hom_self q g hg]
        exact braidedFunctor_id_hom_app _ a
      hom_comp _ q _ _ _ f₁ f₂ f₃ hf₁ hf₂ hf₃ := by
        rw [← D.hom_comp q f₁ f₂ f₃ hf₁ hf₂ hf₃]
        exact (braidedFunctor_comp_hom_app _ _ a).symm }
  map u :=
    { hom i := (braidedFunctor.val (D.obj i)).map u
      comm _ q _ _ f₁ f₂ h₁ h₂ := (D.hom q f₁ f₂ h₁ h₂).hom.naturality u }

/-- The transition morphisms of a descent datum of braided functors are monoidal natural
transformations between composites with the pullback functors. -/
private theorem isMonoidal_hom (D : (F.braidedFunctor A).DescentData f) {Y : C} (q : Y ⟶ S)
    {i₁ i₂ : ι} (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂) (h₁ : f₁ ≫ f i₁ = q) (h₂ : f₂ ≫ f i₂ = q) :
    NatTrans.IsMonoidal
      (F₁ := (braidedFunctor.val (D.obj i₁)).toFunctor ⋙ (F.map f₁.op.toLoc).toFunctor)
      (F₂ := (braidedFunctor.val (D.obj i₂)).toFunctor ⋙ (F.map f₂.op.toLoc).toFunctor)
      (D.hom q f₁ f₂ h₁ h₂).hom :=
  (D.hom q f₁ f₂ h₁ h₂).isMonoidal

/-- The functor to descent data given by a descent datum of braided functors is strong monoidal,
since the transition morphisms are monoidal natural transformations. -/
instance (D : (F.braidedFunctor A).DescentData f) : D.evalBraidedFunctor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
  { εIso := (isoMk (D₁ := D.evalBraidedFunctor.obj (𝟙_ A)) (D₂ := 𝟙_ (F.DescentData f))
      (fun i ↦ (Functor.Monoidal.εIso (braidedFunctor.val (D.obj i)).toFunctor).symm)
      fun _ q i₁ i₂ f₁ f₂ h₁ h₂ ↦ by
        have := isMonoidal_hom D q f₁ f₂ h₁ h₂
        simp only [evalBraidedFunctor_obj_hom, monoidalCategoryStruct_tensorUnit_hom,
          Iso.symm_hom, Functor.Monoidal.εIso_inv]
        exact Functor.map_η_comp_η_comp_ε (H := (braidedFunctor.val (D.obj i₁)).toFunctor)
          (K := (braidedFunctor.val (D.obj i₂)).toFunctor) (F := (F.map f₁.op.toLoc).toFunctor)
          (G := (F.map f₂.op.toLoc).toFunctor) (D.hom q f₁ f₂ h₁ h₂).hom).symm
    μIso a b := (isoMk (D₁ := D.evalBraidedFunctor.obj (a ⊗ b))
      (D₂ := D.evalBraidedFunctor.obj a ⊗ D.evalBraidedFunctor.obj b)
      (fun i ↦ (Functor.Monoidal.μIso (braidedFunctor.val (D.obj i)).toFunctor a b).symm)
      fun _ q i₁ i₂ f₁ f₂ h₁ h₂ ↦ by
        have := isMonoidal_hom D q f₁ f₂ h₁ h₂
        simp only [evalBraidedFunctor_obj_hom, monoidalCategoryStruct_tensorObj_hom,
          Iso.symm_hom, Functor.Monoidal.μIso_inv]
        exact Functor.map_δ_comp_tensorObjHom_app (H := (braidedFunctor.val (D.obj i₁)).toFunctor)
          (K := (braidedFunctor.val (D.obj i₂)).toFunctor) (F := (F.map f₁.op.toLoc).toFunctor)
          (G := (F.map f₂.op.toLoc).toFunctor) (D.hom q f₁ f₂ h₁ h₂).hom a b).symm
    μIso_hom_natural_left _ _ := hom_ext fun i ↦
      μ_natural_left (braidedFunctor.val (D.obj i)).toFunctor _ _
    μIso_hom_natural_right _ _ := hom_ext fun i ↦
      μ_natural_right (braidedFunctor.val (D.obj i)).toFunctor _ _
    associativity _ _ _ := hom_ext fun i ↦
      Functor.LaxMonoidal.associativity (braidedFunctor.val (D.obj i)).toFunctor _ _ _
    left_unitality _ := hom_ext fun i ↦
      Functor.LaxMonoidal.left_unitality (braidedFunctor.val (D.obj i)).toFunctor _
    right_unitality _ := hom_ext fun i ↦
      Functor.LaxMonoidal.right_unitality (braidedFunctor.val (D.obj i)).toFunctor _ }

/-- The unit comparison of `D.evalBraidedFunctor` is computed on the members of the family. -/
@[simp]
theorem evalBraidedFunctor_ε_hom (D : (F.braidedFunctor A).DescentData f) (i : ι) :
    (ε D.evalBraidedFunctor).hom i = ε (braidedFunctor.val (D.obj i)).toFunctor := (rfl)

/-- The tensor comparison of `D.evalBraidedFunctor` is computed on the members of the family. -/
@[simp]
theorem evalBraidedFunctor_μ_hom (D : (F.braidedFunctor A).DescentData f) (a b : A) (i : ι) :
    (μ D.evalBraidedFunctor a b).hom i = μ (braidedFunctor.val (D.obj i)).toFunctor a b := (rfl)

/-- The inverse unit comparison of `D.evalBraidedFunctor` is computed on the members of the
family. -/
@[simp]
theorem evalBraidedFunctor_η_hom (D : (F.braidedFunctor A).DescentData f) (i : ι) :
    (η D.evalBraidedFunctor).hom i = η (braidedFunctor.val (D.obj i)).toFunctor := (rfl)

/-- The inverse tensor comparison of `D.evalBraidedFunctor` is computed on the members of the
family. -/
@[simp]
theorem evalBraidedFunctor_δ_hom (D : (F.braidedFunctor A).DescentData f) (a b : A) (i : ι) :
    (δ D.evalBraidedFunctor a b).hom i = δ (braidedFunctor.val (D.obj i)).toFunctor a b := (rfl)

/-- The functor to descent data given by a descent datum of braided functors is braided. -/
instance (D : (F.braidedFunctor A).DescentData f) : D.evalBraidedFunctor.Braided where
  braided a b := hom_ext fun i ↦
    Functor.LaxBraided.braided (F := (braidedFunctor.val (D.obj i)).toFunctor) a b

end DescentData

variable (F A f) in
/-- Descent data of braided functors from `A` to the fibres of `F` give braided functors from `A` to
descent data for `F`. -/
@[expose]
def descentDataToBraidedFunctor :
    (F.braidedFunctor A).DescentData f ⥤ BraidedFunctor A (F.DescentData f) where
  obj D := .of D.evalBraidedFunctor
  map {D E} φ :=
    { hom :=
        { app a :=
            { hom i := (φ.hom i).hom.app a
              comm _ q _ _ f₁ f₂ h₁ h₂ :=
                congrArg (fun u ↦ u.hom.app a) (φ.comm q f₁ f₂ h₁ h₂) }
          naturality _ _ u := DescentData.hom_ext fun i ↦ (φ.hom i).hom.naturality u }
      isMonoidal :=
        { unit := DescentData.hom_ext fun i ↦ (φ.hom i).isMonoidal.unit
          tensor a b := DescentData.hom_ext fun i ↦ (φ.hom i).isMonoidal.tensor a b } }

/-- The braided functor to descent data given by `D` is `D.evalBraidedFunctor`. -/
@[simp]
theorem descentDataToBraidedFunctor_obj (D : (F.braidedFunctor A).DescentData f) :
    (descentDataToBraidedFunctor F A f).obj D = .of D.evalBraidedFunctor :=
  rfl

/-- The components of the image of a morphism of descent data are its components. -/
@[simp]
theorem descentDataToBraidedFunctor_map_hom_app_hom {D E : (F.braidedFunctor A).DescentData f}
    (φ : D ⟶ E) (a : A) (i : ι) :
    (((descentDataToBraidedFunctor F A f).map φ).hom.app a).hom i = (φ.hom i).hom.app a :=
  rfl

variable (F A f) in
/-- A morphism between descent data of braided functors is the same as a monoidal natural
transformation between the associated functors to descent data. -/
def fullyFaithfulDescentDataToBraidedFunctor :
    (descentDataToBraidedFunctor F A f).FullyFaithful where
  preimage {D E} α :=
    { hom i := (
        { hom :=
            { app a := (α.hom.app a).hom i
              naturality _ _ u := congrArg (fun a ↦ a.hom i) (α.hom.naturality u) }
          isMonoidal :=
            { unit := congrArg (fun a ↦ a.hom i) α.isMonoidal.unit
              tensor a b := congrArg (fun a ↦ a.hom i) (α.isMonoidal.tensor a b) } } :
        BraidedFunctor.Hom (braidedFunctor.val (D.obj i)) (braidedFunctor.val (E.obj i)))
      comm _ q _ _ f₁ f₂ h₁ h₂ := BraidedFunctor.hom_ext <| NatTrans.ext <| funext fun a ↦
        (α.hom.app a).comm q f₁ f₂ h₁ h₂ }

/-- The transition morphisms of the canonical descent datum of a braided functor `ω` have as
components those of the canonical descent data of the values of `ω`. -/
private theorem ofObj_hom_hom_app (ω : (F.braidedFunctor A).obj (.mk (op S))) {Y : C}
    (q : Y ⟶ S) {i₁ i₂ : ι} (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂) (h₁ : f₁ ≫ f i₁ = q)
    (h₂ : f₂ ≫ f i₂ = q) (a : A) :
    ((DescentData.ofObj (f := f) ω).hom q f₁ f₂ h₁ h₂).hom.app a =
      (DescentData.ofObj (f := f) ((braidedFunctor.val ω).obj a)).hom q f₁ f₂ h₁ h₂ := by
  rw [DescentData.ofObj_hom, DescentData.ofObj_hom, braidedFunctor_comp_hom_app,
    braidedFunctor_mapComp'_hom_app_hom_app, braidedFunctor_mapComp'_inv_app_hom_app]
  -- As in `braidedFunctor_pullHom_hom_app`, the two sides are now the same composite, with
  -- intermediate objects that are equal by definition of `F.braidedFunctor A`.
  rfl

/-- The compatibility of identity components with equal transition morphisms. -/
private theorem map_id_comp_eq_comp_map_id {D₁ D₂ E : Type*} [Category* D₁] [Category* D₂]
    [Category* E] (G : D₁ ⥤ E) (H : D₂ ⥤ E) {M : D₁} {N : D₂} {u v : G.obj M ⟶ H.obj N}
    (h : u = v) : G.map (𝟙 M) ≫ v = u ≫ H.map (𝟙 N) := by
  simp [h]

variable (F A f) in
/-- The canonical descent datum of a braided functor `ω : A ⥤ F.obj S` corresponds to the composite
of `ω` with the functor from `F.obj S` to descent data. -/
def toDescentDataCompDescentDataToBraidedFunctorIso :
    (F.braidedFunctor A).toDescentData f ⋙ descentDataToBraidedFunctor F A f ≅
      BraidedFunctor.whiskeringRight A (.of (F.toDescentData f)) :=
  NatIso.ofComponents (fun ω ↦ BraidedFunctor.isoOfComponents
      (F := .of ((F.braidedFunctor A).toDescentData f |>.obj ω).evalBraidedFunctor)
      (G := BraidedFunctor.comp ω (.of (F.toDescentData f)))
      (fun a ↦ DescentData.isoMk (fun i ↦ Iso.refl _) fun _ q _ _ f₁ f₂ h₁ h₂ ↦ by
        -- The components are identities by definition of `Iso.refl`, and the transition morphisms
        -- of the two descent data are those of `ofObj_hom_hom_app` by definition of
        -- `toDescentData` and `evalBraidedFunctor`. Rewriting fails, since their types depend on
        -- these objects.
        exact map_id_comp_eq_comp_map_id _ _ (ofObj_hom_hom_app ω q f₁ f₂ h₁ h₂ a))
      (fun u ↦ DescentData.hom_ext fun i ↦ (Category.comp_id _).trans (Category.id_comp _).symm)
      (DescentData.hom_ext fun i ↦ Category.comp_id _)
      (fun a b ↦ DescentData.hom_ext fun i ↦ (Category.comp_id _).trans <|
        ((congrArg (· ≫ _) (id_tensorHom_id _ _)).trans (Category.id_comp _)).symm))
    fun φ ↦ BraidedFunctor.hom_ext <| NatTrans.ext <| funext fun a ↦ DescentData.hom_ext fun i ↦
      (Category.comp_id _).trans (Category.id_comp _).symm

/-- The components of `toDescentDataCompDescentDataToBraidedFunctorIso` are identities. -/
@[simp]
theorem toDescentDataCompDescentDataToBraidedFunctorIso_hom_app_hom_app_hom
    (ω : (F.braidedFunctor A).obj (.mk (op S))) (a : A) (i : ι) :
    (((toDescentDataCompDescentDataToBraidedFunctorIso F A f).hom.app ω).hom.app a).hom i =
      𝟙 ((F.map (f i).op.toLoc).toFunctor.obj ((braidedFunctor.val ω).obj a)) :=
  (rfl)

/-- The components of the inverse of `toDescentDataCompDescentDataToBraidedFunctorIso` are
identities. -/
@[simp]
theorem toDescentDataCompDescentDataToBraidedFunctorIso_inv_app_hom_app_hom
    (ω : (F.braidedFunctor A).obj (.mk (op S))) (a : A) (i : ι) :
    (((toDescentDataCompDescentDataToBraidedFunctorIso F A f).inv.app ω).hom.app a).hom i =
      𝟙 ((F.map (f i).op.toLoc).toFunctor.obj ((braidedFunctor.val ω).obj a)) :=
  (rfl)

variable {J : GrothendieckTopology C}

/-- If morphisms of `F` satisfy descent along a presieve, then so do the monoidal natural
transformations between braided functors into `F`. -/
theorem IsPrestackFor.braidedFunctor {R : Presieve S} (h : F.IsPrestackFor R) :
    (F.braidedFunctor A).IsPrestackFor R where
  nonempty_fullyFaithful := by
    have := (fullyFaithfulDescentDataToBraidedFunctor F A fun f : R.category ↦ f.obj.hom).faithful
    exact ⟨((BraidedFunctor.fullyFaithfulWhiskeringRight A (.of (F.toDescentData _))
      h.fullyFaithful).ofIso
        (toDescentDataCompDescentDataToBraidedFunctorIso F A _).symm).ofCompFaithful⟩

/-- If `F` has effective descent along a presieve, then so do braided functors into `F`. -/
theorem IsStackFor.braidedFunctor {R : Presieve S} (h : F.IsStackFor R) :
    (F.braidedFunctor A).IsStackFor R where
  isEquivalence := by
    have := h.isEquivalence
    have hE := BraidedFunctor.isEquivalence_whiskeringRight (C := A)
      (.of (F.toDescentData fun f : R.category ↦ f.obj.hom))
    have : ((F.braidedFunctor A).toDescentData (fun f : R.category ↦ f.obj.hom) ⋙
        descentDataToBraidedFunctor F A _).IsEquivalence :=
      (Functor.isEquivalence_iff_of_iso
        (toDescentDataCompDescentDataToBraidedFunctorIso F A _)).2 hE
    have := (fullyFaithfulDescentDataToBraidedFunctor F A fun f : R.category ↦ f.obj.hom).full
    have := (fullyFaithfulDescentDataToBraidedFunctor F A fun f : R.category ↦ f.obj.hom).faithful
    have hff := (h.isPrestackFor.braidedFunctor (A := A)).fullyFaithful
    exact
      { full := hff.full
        faithful := hff.faithful
        essSurj := Functor.essSurj_of_comp_fully_faithful _ (descentDataToBraidedFunctor F A _) }

/-- **Braided functors into a prestack form a prestack**: monoidal natural transformations between
them form a sheaf. -/
instance isPrestack_braidedFunctor [F.IsPrestack J] : (F.braidedFunctor A).IsPrestack J :=
  .of_isPrestackFor fun _ _ hR ↦ (F.isPrestackFor' _ hR).braidedFunctor

/-- **Braided functors into a stack form a stack.** -/
instance isStack_braidedFunctor [F.IsStack J] : (F.braidedFunctor A).IsStack J :=
  .of_isStackFor fun _ _ hR ↦ (F.isStackFor' _ hR).braidedFunctor

end CategoryTheory.Pseudofunctor
