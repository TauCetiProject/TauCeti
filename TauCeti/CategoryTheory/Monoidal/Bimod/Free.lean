/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
public import TauCeti.CategoryTheory.Monoidal.Mod.RelativeTensor
public import TauCeti.CategoryTheory.Monoidal.Mod.Free.Right
public import TauCeti.CategoryTheory.Monoidal.Mod.Colimits
public import TauCeti.CategoryTheory.Monoidal.Rigid.Projective

/-!
# Free internal bimodules

The free bimodule on an object has the two monoids as its outer tensor factors.
The universal property gives free covers of projective bimodules. Relative tensor with a free
bimodule cancels the first monoid and leaves a free right module on the remaining generators.
The free covers then give projective relative tensor evaluations in the rigid algebra model.
-/

public section

universe v u

open CategoryTheory MonoidalCategory MonObj

namespace Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The free internal `A`–`B` bimodule on `X`. It multiplies the outer tensor factors. -/
@[expose] def freeObj (A B : Mon C) (X : C) : Bimod A B where
  X := (A.X ⊗ X) ⊗ B.X
  actLeft := (α_ A.X (A.X ⊗ X) B.X).inv ≫
    (((α_ A.X A.X X).inv ≫ μ[A.X] ▷ X) ▷ B.X)
  actRight := (α_ (A.X ⊗ X) B.X B.X).hom ≫ (A.X ⊗ X) ◁ μ[B.X]
  one_actLeft := by
    calc
      _ = (α_ _ _ _).inv ≫ (α_ _ _ _).inv ▷ B.X ≫
          ((η[A.X] ▷ A.X ≫ μ[A.X]) ▷ X) ▷ B.X := by monoidal
      _ = _ := by rw [MonObj.one_mul]; monoidal
  left_assoc := by
    calc
      _ = (α_ _ _ _).inv ≫ (α_ _ _ _).inv ▷ B.X ≫
          ((μ[A.X] ▷ A.X ≫ μ[A.X]) ▷ X) ▷ B.X := by monoidal
      _ = (α_ _ _ _).inv ≫ (α_ _ _ _).inv ▷ B.X ≫
          (((α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X] ≫ μ[A.X]) ▷ X) ▷ B.X := by
        rw [MonObj.mul_assoc]
      _ = _ := by monoidal
  actRight_one := by
    calc
      _ = (α_ _ _ _).hom ≫ (A.X ⊗ X) ◁ (B.X ◁ η[B.X] ≫ μ[B.X]) := by monoidal
      _ = _ := by rw [MonObj.mul_one]; monoidal
  right_assoc := by
    calc
      _ = (α_ (A.X ⊗ X) B.X (B.X ⊗ B.X)).hom ≫
          (A.X ⊗ X) ◁ (B.X ◁ μ[B.X] ≫ μ[B.X]) := by monoidal
      _ = (α_ (A.X ⊗ X) B.X (B.X ⊗ B.X)).hom ≫
          (A.X ⊗ X) ◁ ((α_ B.X B.X B.X).inv ≫ μ[B.X] ▷ B.X ≫ μ[B.X]) := by
        rw [MonObj.mul_assoc_flip]
      _ = _ := by monoidal
  middle_assoc := by
    let reassoc : (A.X ⊗ ((A.X ⊗ X) ⊗ B.X)) ⊗ B.X ⟶
        ((A.X ⊗ A.X) ⊗ X) ⊗ (B.X ⊗ B.X) :=
      ((α_ A.X (A.X ⊗ X) B.X).inv ▷ B.X) ≫
        (α_ A.X A.X X).inv ▷ B.X ▷ B.X ≫ (α_ _ _ _).hom
    calc
      _ = reassoc ≫ ((μ[A.X] ▷ X) ⊗ₘ μ[B.X]) := by
        dsimp [reassoc]
        rw [MonoidalCategory.tensorHom_def]
        monoidal
      _ = _ := by
        dsimp [reassoc]
        rw [MonoidalCategory.tensorHom_def']
        monoidal

variable {A B : Mon C} {X : C} {V : Bimod A B}

/-- Insert the two monoid units into the underlying object of the free bimodule. -/
def freeι (A B : Mon C) (X : C) : X ⟶ (freeObj A B X).X :=
  (λ_ X).inv ≫ η[A.X] ▷ X ≫ (ρ_ (A.X ⊗ X)).inv ≫ (A.X ⊗ X) ◁ η[B.X]

/-- Extend a morphism on the generators by the left and right bimodule actions. -/
def freeDesc (f : X ⟶ V.X) : freeObj A B X ⟶ V where
  hom := (A.X ◁ f) ▷ B.X ≫ V.actLeft ▷ B.X ≫ V.actRight
  left_act_hom := by
    dsimp [freeObj]
    calc
      _ = (α_ _ _ _).inv ≫ (α_ _ _ _).inv ▷ B.X ≫
          (((μ[A.X] ▷ X) ≫ A.X ◁ f ≫ V.actLeft) ▷ B.X) ≫ V.actRight := by monoidal
      _ = (α_ _ _ _).inv ≫ (α_ _ _ _).inv ▷ B.X ≫
          (((A.X ⊗ A.X) ◁ f ≫ (μ[A.X] ▷ V.X ≫ V.actLeft)) ▷ B.X) ≫ V.actRight := by
        rw [whisker_exchange_assoc]
      _ = (A.X ◁ ((A.X ◁ f) ▷ B.X)) ≫
          (α_ _ _ _).inv ≫ (A.X ◁ V.actLeft) ▷ B.X ≫ V.actLeft ▷ B.X ≫ V.actRight := by
        rw [V.left_assoc]
        monoidal
      _ = _ := by
        conv_lhs => rw [V.middle_assoc]
        monoidal
  right_act_hom := by
    dsimp [freeObj]
    calc
      _ = (α_ _ _ _).hom ≫ (A.X ⊗ X) ◁ μ[B.X] ≫
          (A.X ◁ f ≫ V.actLeft) ▷ B.X ≫ V.actRight := by monoidal
      _ = (α_ _ _ _).hom ≫ (A.X ◁ f ≫ V.actLeft) ▷ (B.X ⊗ B.X) ≫
          V.X ◁ μ[B.X] ≫ V.actRight := by rw [whisker_exchange_assoc]
      _ = _ := by rw [V.right_assoc]; monoidal

/-- Restricting the extension to the generators recovers the original morphism. -/
@[reassoc (attr := simp)]
theorem freeι_freeDesc_hom (f : X ⟶ V.X) :
    freeι A B X ≫ (freeDesc f).hom = f := by
  dsimp [freeι, freeDesc]
  let lift : A.X ⊗ X ⟶ V.X := A.X ◁ f ≫ V.actLeft
  calc
    _ = (λ_ X).inv ≫ η[A.X] ▷ X ≫ (ρ_ _).inv ≫
        (A.X ⊗ X) ◁ η[B.X] ≫ lift ▷ B.X ≫ V.actRight := by
      dsimp [lift]
      monoidal
    _ = (λ_ X).inv ≫ η[A.X] ▷ X ≫ lift ≫ (ρ_ V.X).inv ≫
        V.X ◁ η[B.X] ≫ V.actRight := by
      rw [whisker_exchange_assoc lift η[B.X], rightUnitor_inv_naturality_assoc lift]
    _ = f := by
      simp only [lift, Category.assoc]
      rw [← whisker_exchange_assoc η[A.X] f, V.one_actLeft_assoc, V.actRight_one]
      monoidal

/-- Extension commutes with postcomposition by a bimodule morphism. -/
theorem freeDesc_comp {W : Bimod A B} (f : X ⟶ V.X) (g : V ⟶ W) :
    freeDesc (f ≫ g.hom) = freeDesc f ≫ g := by
  apply Bimod.hom_ext
  dsimp [freeDesc, freeObj]
  calc
    _ = (A.X ◁ f) ▷ B.X ≫ (A.X ◁ g.hom ≫ W.actLeft) ▷ B.X ≫ W.actRight := by
      monoidal
    _ = _ := by
      rw [← g.left_act_hom]
      simp only [comp_whiskerRight, Category.assoc, ← g.right_act_hom]

/-- Extending the generator inclusion gives the identity of the free bimodule. -/
@[simp]
theorem freeDesc_freeι (A B : Mon C) (X : C) :
    freeDesc (freeι A B X) = 𝟙 (freeObj A B X) := by
  apply Bimod.hom_ext
  dsimp [freeDesc, freeι, freeObj]
  let insertLeft : A.X ⊗ X ⟶ (A.X ⊗ A.X) ⊗ X :=
    A.X ◁ (λ_ X).inv ≫ (α_ A.X (𝟙_ C) X).inv ≫ (A.X ◁ η[A.X]) ▷ X
  let insertRight : B.X ⟶ B.X ⊗ B.X := (λ_ B.X).inv ≫ η[B.X] ▷ B.X
  have hL : insertLeft ≫ μ[A.X] ▷ X = 𝟙 _ := by
    dsimp [insertLeft]
    simp only [Category.assoc, ← comp_whiskerRight, MonObj.mul_one]
    monoidal
  have hR : insertRight ≫ μ[B.X] = 𝟙 _ := by
    dsimp [insertRight]
    rw [Category.assoc, MonObj.one_mul, Iso.inv_hom_id]
  calc
    _ = insertLeft ▷ B.X ≫ ((A.X ⊗ A.X) ⊗ X) ◁ insertRight ≫
        (μ[A.X] ▷ X) ▷ (B.X ⊗ B.X) ≫ (A.X ⊗ X) ◁ μ[B.X] := by
      dsimp [insertLeft, insertRight]
      monoidal
    _ = _ := by
      rw [whisker_exchange_assoc (μ[A.X] ▷ X) insertRight]
      rw [← comp_whiskerRight_assoc, hL, id_whiskerRight, Category.id_comp,
        ← whiskerLeft_comp, hR, whiskerLeft_id]

/-- Restriction and extension give the universal property of the free bimodule. -/
def freeHomEquiv (A B : Mon C) (X : C) (V : Bimod A B) :
    (freeObj A B X ⟶ V) ≃ (X ⟶ V.X) where
  toFun g := freeι A B X ≫ g.hom
  invFun := freeDesc
  left_inv g := by rw [freeDesc_comp, freeDesc_freeι, Category.id_comp]
  right_inv := freeι_freeDesc_hom

/-- The free bimodule construction is functorial in the generators. -/
@[expose] def free (A B : Mon C) : C ⥤ Bimod A B where
  obj := freeObj A B
  map {X Y} f := freeDesc (f ≫ freeι A B Y)
  map_id X := by rw [Category.id_comp, freeDesc_freeι]
  map_comp {X Y Z} f g := by
    rw [← freeDesc_comp]
    simp only [Category.assoc, freeι_freeDesc_hom]

/-- The free bimodule functor is left adjoint to the underlying-object functor. -/
def freeAdjunction (A B : Mon C) : free A B ⊣ Bimod.forget (A := A) (B := B) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X V => freeHomEquiv A B X V
      homEquiv_naturality_left_symm := by
        intro X Y V f g
        change freeDesc (f ≫ g) = freeDesc (f ≫ freeι A B Y) ≫ freeDesc g
        rw [← freeDesc_comp]
        simp only [Category.assoc]
        exact congrArg (fun k : Y ⟶ V.X => freeDesc (f ≫ k))
          (freeι_freeDesc_hom (A := A) (B := B) (V := V) g).symm
      homEquiv_naturality_right := by
        intro X V W f g
        change freeι A B X ≫ (f.hom ≫ g.hom) = (freeι A B X ≫ f.hom) ≫ g.hom
        exact (Category.assoc _ _ _).symm }

/-- The underlying map of a free bimodule morphism tensors the map on both sides. -/
@[simp]
theorem free_map_hom (A B : Mon C) {X Y : C} (f : X ⟶ Y) :
    ((free A B).map f).hom = (A.X ◁ f) ▷ B.X := by
  change (A.X ◁ (f ≫ freeι A B Y)) ▷ B.X ≫
    (freeObj A B Y).actLeft ▷ B.X ≫ (freeObj A B Y).actRight = _
  rw [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  change (A.X ◁ f) ▷ B.X ≫ (freeDesc (freeι A B Y)).hom = _
  rw [freeDesc_freeι]
  exact Category.comp_id _

section Projective

variable [EnoughProjectives C]
  [(tensorLeft A.X).PreservesEpimorphisms] [(tensorRight B.X).PreservesEpimorphisms]

/-- A projective bimodule is a retract of a free bimodule on an ambient projective object. -/
theorem exists_free_retract (V : Bimod A B) [Projective V] :
    ∃ P : C, Projective P ∧ Nonempty (Retract V (freeObj A B P)) := by
  let P := Projective.over V.X
  let p : P ⟶ V.X := Projective.π V.X
  let e : freeObj A B P ⟶ V := (free A B).map p ≫ freeDesc (𝟙 V.X)
  have : Epi ((A.X ◁ p) ▷ B.X) :=
    inferInstanceAs (Epi ((tensorRight B.X).map ((tensorLeft A.X).map p)))
  have hCounit : Epi (freeDesc (V := V) (𝟙 V.X) |>.hom) :=
    epi_of_epi_fac (freeι_freeDesc_hom (A := A) (B := B) (𝟙 V.X))
  have : Epi e.hom := by
    change Epi (((free A B).map p).hom ≫ (freeDesc (𝟙 V.X)).hom)
    rw [free_map_hom A B]
    change Epi (((A.X ◁ p) ▷ B.X) ≫ (freeDesc (A := A) (B := B) (V := V) (𝟙 V.X)).hom)
    exact (epi_comp_iff_of_epi _ _).2 hCounit
  have : Epi e := ⟨fun f g h => Bimod.hom_ext _ _
    ((cancel_epi e.hom).1 (congrArg Bimod.Hom.hom h))⟩
  exact ⟨P, inferInstance, ⟨⟨Projective.factorThru (𝟙 V) e, e, by simp⟩⟩⟩

end Projective

section RelativeTensor

open Limits MonoidalOpposite

private def freeTensorAction (M : Mod Cᴹᵒᵖ (mop A.X)) (X : C) :
    unmop M.X ⊗ (freeObj A B X).X ⟶ (unmop M.X ⊗ X) ⊗ B.X :=
  (α_ (unmop M.X) (A.X ⊗ X) B.X).inv ≫
    (((α_ (unmop M.X) A.X X).inv ≫ M.mod.smul.unmop ▷ X) ▷ B.X)

private theorem freeTensorAction_balanced (M : Mod Cᴹᵒᵖ (mop A.X)) (X : C) :
    M.mod.smul.unmop ▷ (freeObj A B X).X ≫ freeTensorAction (B := B) M X =
      (α_ (unmop M.X) A.X (freeObj A B X).X).hom ≫
        unmop M.X ◁ (freeObj A B X).actLeft ≫ freeTensorAction (B := B) M X := by
  let Z := unmop M.X
  let r : Z ⊗ A.X ⟶ Z := M.mod.smul.unmop
  have h : r ▷ A.X ≫ r = (α_ Z A.X A.X).hom ≫ Z ◁ μ[A.X] ≫ r := by
    have assoc := ((ofRightMod A).obj M).right_assoc
    change Z ◁ μ[A.X] ≫ r = (α_ Z A.X A.X).inv ≫ r ▷ A.X ≫ r at assoc
    rw [assoc, Iso.hom_inv_id_assoc]
  change r ▷ (freeObj A B X).X ≫ freeTensorAction (B := B) M X = _
  dsimp [freeObj, freeTensorAction]
  calc
    _ = (α_ _ _ _).inv ≫ (α_ _ _ _).inv ▷ B.X ≫
        ((r ▷ A.X ≫ r) ▷ X) ▷ B.X := by dsimp [r, Z]; monoidal
    _ = (α_ _ _ _).inv ≫ (α_ _ _ _).inv ▷ B.X ≫
        (((α_ Z A.X A.X).hom ≫ Z ◁ μ[A.X] ≫ r) ▷ X) ▷ B.X := by rw [h]
    _ = _ := by dsimp [r, Z]; monoidal

private def freeTensorInsert (M : Mod Cᴹᵒᵖ (mop A.X)) (X : C) :
    (unmop M.X ⊗ X) ⊗ B.X ⟶ unmop M.X ⊗ (freeObj A B X).X :=
  (α_ _ _ _).hom ≫ unmop M.X ◁ (((λ_ X).inv ≫ η[A.X] ▷ X) ▷ B.X)

private theorem freeTensorInsert_action (M : Mod Cᴹᵒᵖ (mop A.X)) (X : C) :
    freeTensorInsert (B := B) M X ≫ freeTensorAction (B := B) M X = 𝟙 _ := by
  let Z := unmop M.X
  let r : Z ⊗ A.X ⟶ Z := M.mod.smul.unmop
  have h : Z ◁ η[A.X] ≫ r = (ρ_ Z).hom := ((ofRightMod A).obj M).actRight_one
  dsimp [freeTensorInsert, freeTensorAction]
  calc
    _ = (((ρ_ Z).inv ≫ Z ◁ η[A.X] ≫ r) ▷ X) ▷ B.X := by dsimp [r, Z]; monoidal
    _ = _ := by rw [h, Iso.inv_hom_id, id_whiskerRight, id_whiskerRight]

variable [HasCoequalizers C]
  [∀ Z : C, PreservesColimitsOfSize.{0, 0} (tensorLeft Z)]
  [∀ Z : C, PreservesColimitsOfSize.{0, 0} (tensorRight Z)]

private noncomputable def freeTensorDesc (M : Mod Cᴹᵒᵖ (mop A.X)) (X : C) :
    unmop ((rightModTensor (freeObj A B X)).obj M).X ⟶ (unmop M.X ⊗ X) ⊗ B.X :=
  rightModTensorDesc (freeObj A B X) (freeTensorAction M X) (freeTensorAction_balanced M X)

private theorem freeTensorAction_insert_π (M : Mod Cᴹᵒᵖ (mop A.X)) (X : C) :
    freeTensorAction (B := B) M X ≫ freeTensorInsert (B := B) M X ≫
      rightModTensorπ (freeObj A B X) M = rightModTensorπ (freeObj A B X) M := by
  let Z := unmop M.X
  let r : Z ⊗ A.X ⟶ Z := M.mod.smul.unmop
  let s : Z ⊗ (freeObj A B X).X ⟶ (Z ⊗ A.X) ⊗ (X ⊗ B.X) :=
    Z ◁ (α_ A.X X B.X).hom ≫ (α_ Z A.X (X ⊗ B.X)).inv
  let j : X ⊗ B.X ⟶ (freeObj A B X).X := ((λ_ X).inv ≫ η[A.X] ▷ X) ▷ B.X
  let q := rightModTensorπ (freeObj A B X) M
  have hbal : r ▷ (freeObj A B X).X ≫ q =
      (α_ _ _ _).hom ≫ Z ◁ (freeObj A B X).actLeft ≫ q :=
    rightModTensorπ_condition (freeObj A B X) M
  let unitAct : Z ⊗ (freeObj A B X).X ⟶ Z ⊗ (freeObj A B X).X :=
    Z ◁ ((((ρ_ A.X).inv ≫ A.X ◁ η[A.X] ≫ μ[A.X]) ▷ X) ▷ B.X)
  have hunit : unitAct = 𝟙 _ := by
    dsimp [unitAct, Z, freeObj]
    simp only [MonObj.mul_one, Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id]
  change freeTensorAction (B := B) M X ≫ freeTensorInsert (B := B) M X ≫ q = q
  calc
    _ = s ≫ r ▷ (X ⊗ B.X) ≫ Z ◁ j ≫ q := by
      dsimp [s, j, r, Z, freeTensorAction, freeTensorInsert, freeObj]
      monoidal
    _ = s ≫ (Z ⊗ A.X) ◁ j ≫ (α_ _ _ _).hom ≫
        Z ◁ (freeObj A B X).actLeft ≫ q := by
      rw [← whisker_exchange_assoc r j, hbal]
    _ = unitAct ≫ q := by
      dsimp [s, j, Z, freeObj, unitAct]
      monoidal
    _ = q := by rw [hunit, Category.id_comp]

private theorem freeTensorDesc_comm (M : Mod Cᴹᵒᵖ (mop A.X)) (X : C) :
    γ[mop B.X, ((rightModTensor (freeObj A B X)).obj M).X].unmop ≫
        freeTensorDesc (B := B) M X =
      freeTensorDesc (B := B) M X ▷ B.X ≫
        ((TauCeti.freeMod (mop B.X)).obj (mop (unmop M.X ⊗ X))).mod.smul.unmop := by
  apply (cancel_epi (rightModTensorπ (freeObj A B X) M ▷ B.X)).1
  simp only [rightModTensorπ_whiskerRight_smul_assoc, ← comp_whiskerRight_assoc,
    freeTensorDesc, rightModTensorπ_rightModTensorDesc, TauCeti.freeMod_mop_smul_unmop]
  dsimp [freeObj, freeTensorAction]
  let f : ((unmop M.X ⊗ A.X) ⊗ X) ⟶ unmop M.X ⊗ X := M.mod.smul.unmop ▷ X
  let s : (unmop M.X ⊗ (freeObj A B X).X) ⊗ B.X ⟶
      ((unmop M.X ⊗ A.X) ⊗ X) ⊗ (B.X ⊗ B.X) :=
    ((α_ (unmop M.X) (A.X ⊗ X) B.X).inv ≫
      (α_ (unmop M.X) A.X X).inv ▷ B.X) ▷ B.X ≫ (α_ _ _ _).hom
  calc
    _ = s ≫ ((unmop M.X ⊗ A.X) ⊗ X) ◁ μ[B.X] ≫ f ▷ B.X := by
      dsimp [s, f]
      monoidal
    _ = s ≫ f ▷ (B.X ⊗ B.X) ≫ (unmop M.X ⊗ X) ◁ μ[B.X] := by
      rw [whisker_exchange]
    _ = _ := by dsimp [s, f]; monoidal

/-- Tensoring a right module with a free bimodule gives the free right module on the tensor
product of the underlying module object with the free generators. -/
noncomputable def rightModTensorFreeIso (M : Mod Cᴹᵒᵖ (mop A.X)) (X : C) :
    (rightModTensor (freeObj A B X)).obj M ≅
      (TauCeti.freeMod (mop B.X)).obj (mop (unmop M.X ⊗ X)) :=
  Mod.mkIso
    { hom := (freeTensorDesc M X).mop
      inv := (freeTensorInsert M X ≫ rightModTensorπ (freeObj A B X) M).mop
      hom_inv_id := by
        apply Quiver.Hom.unmop_inj
        change freeTensorDesc (B := B) M X ≫ freeTensorInsert (B := B) M X ≫
          rightModTensorπ (freeObj A B X) M = 𝟙 _
        apply rightModTensor_hom_ext (freeObj A B X)
        simp only [freeTensorDesc, rightModTensorπ_rightModTensorDesc_assoc,
          freeTensorAction_insert_π, Category.comp_id]
      inv_hom_id := by
        apply Quiver.Hom.unmop_inj
        change (freeTensorInsert (B := B) M X ≫ rightModTensorπ (freeObj A B X) M) ≫
          freeTensorDesc (B := B) M X = 𝟙 _
        simp only [Category.assoc, freeTensorDesc, rightModTensorπ_rightModTensorDesc,
          freeTensorInsert_action] }
    (Quiver.Hom.unmop_inj (freeTensorDesc_comm M X))

/-- On representatives, the free bimodule tensor comparison acts by the first monoid. -/
@[reassoc]
theorem rightModTensorπ_freeIso_hom (M : Mod Cᴹᵒᵖ (mop A.X)) (X : C) :
    rightModTensorπ (freeObj A B X) M ≫
        (rightModTensorFreeIso (B := B) M X).hom.hom.unmop =
      (α_ _ _ _).inv ≫ (((α_ _ _ _).inv ≫ M.mod.smul.unmop ▷ X) ▷ B.X) := by
  rw [rightModTensorFreeIso, Mod.mkIso_hom_hom]
  exact rightModTensorπ_rightModTensorDesc (freeObj A B X) (freeTensorAction M X) _

/-- The free bimodule tensor comparison is natural in the right module. -/
theorem rightModTensorFreeIso_naturality_module {M N : Mod Cᴹᵒᵖ (mop A.X)}
    (f : M ⟶ N) (X : C) :
    (rightModTensor (freeObj A B X)).map f ≫ (rightModTensorFreeIso (B := B) N X).hom =
      (rightModTensorFreeIso (B := B) M X).hom ≫
        (mopFunctor C ⋙ TauCeti.freeMod (mop B.X)).map (f.hom.unmop ▷ X) := by
  apply Mod.hom_ext
  apply Quiver.Hom.unmop_inj
  change ((rightModTensor (freeObj A B X)).map f).hom.unmop ≫
      (rightModTensorFreeIso (B := B) N X).hom.hom.unmop =
    (rightModTensorFreeIso (B := B) M X).hom.hom.unmop ≫ (f.hom.unmop ▷ X) ▷ B.X
  apply rightModTensor_hom_ext (freeObj A B X)
  rw [rightModTensorπ_map_hom_assoc, rightModTensorπ_freeIso_hom,
    rightModTensorπ_freeIso_hom_assoc]
  have h := congrArg Quiver.Hom.unmop f.isModHom.smul_hom
  change M.mod.smul.unmop ≫ f.hom.unmop = f.hom.unmop ▷ A.X ≫ N.mod.smul.unmop at h
  calc
    _ = (α_ _ _ _).inv ≫ (((α_ _ _ _).inv ≫
        ((f.hom.unmop ▷ A.X) ≫ N.mod.smul.unmop) ▷ X) ▷ B.X) := by
      monoidal
    _ = _ := by rw [← h]; monoidal

/-- The free bimodule tensor comparison is natural in the ambient generators. -/
theorem rightModTensorFreeIso_naturality_generators (M : Mod Cᴹᵒᵖ (mop A.X))
    {X Y : C} (f : X ⟶ Y) :
    (rightModTensorMap ((free A B).map f)).app M ≫ (rightModTensorFreeIso (B := B) M Y).hom =
      (rightModTensorFreeIso (B := B) M X).hom ≫
        (mopFunctor C ⋙ TauCeti.freeMod (mop B.X)).map (unmop M.X ◁ f) := by
  let g : freeObj A B X ⟶ freeObj A B Y := (free A B).map f
  have hg : g.hom = (A.X ◁ f) ▷ B.X := free_map_hom A B f
  apply Mod.hom_ext
  apply Quiver.Hom.unmop_inj
  change ((rightModTensorMap g).app M).hom.unmop ≫
      (rightModTensorFreeIso (B := B) M Y).hom.hom.unmop =
    (rightModTensorFreeIso (B := B) M X).hom.hom.unmop ≫ (unmop M.X ◁ f) ▷ B.X
  apply rightModTensor_hom_ext (freeObj A B X)
  rw [rightModTensorπ_rightModTensorMap_app_hom_assoc g M, hg,
    rightModTensorπ_freeIso_hom, rightModTensorπ_freeIso_hom_assoc]
  let r : unmop M.X ⊗ A.X ⟶ unmop M.X := M.mod.smul.unmop
  calc
    _ = (α_ _ _ _).inv ≫
        (((α_ _ _ _).inv ≫ (unmop M.X ⊗ A.X) ◁ f ≫ r ▷ Y) ▷ B.X) := by
      dsimp [r]
      monoidal
    _ = _ := by erw [whisker_exchange r f]; dsimp [r]; monoidal

end RelativeTensor

section ProjectiveTensor

open Limits MonoidalOpposite

/-- Since the carrier functor creates coequalizers, it sends a regular epimorphism to an
epimorphism. In particular, this applies to every epimorphism in the abelian case. -/
private theorem forgetRight_preservesEpimorphisms (B : Mon C) [HasCoequalizers C]
    [IsRegularEpiCategory (Mod Cᴹᵒᵖ (mop B.X))]
    [PreservesColimitsOfShape WalkingParallelPair (tensorRight B.X)] :
    (Mod.forget (mop B.X) ⋙ unmopFunctor C).PreservesEpimorphisms where
  preserves f := by
    intro hf
    let F := Mod.forget (mop B.X) ⋙ unmopFunctor C
    let h := regularEpiOfEpi f
    have : CreatesColimitsOfShape WalkingParallelPair F :=
      Mod.forgetRightCreatesColimitsOfShape B.X
    have : PreservesColimitsOfShape WalkingParallelPair F := inferInstance
    exact epi_of_isColimit_cofork (isColimitCoforkMapOfIsColimit F h.w h.isColimit)

variable [HasCoequalizers C] [RigidCategory C] [EnoughProjectives C]
  [IsRegularEpiCategory (Mod Cᴹᵒᵖ (mop B.X))]

/-- Evaluation at a right module sends projective bimodules to projective right modules.
This gives the algebra-model step of EGNO, Lemma 7.12.7, when the right module category is
abelian. -/
theorem projective_rightModTensor_obj (V : Bimod A B) [Projective V]
    (M : Mod Cᴹᵒᵖ (mop A.X)) : Projective ((rightModTensor V).obj M) := by
  obtain ⟨P, hP, ⟨r⟩⟩ := exists_free_retract V
  have hTensor : Projective (unmop M.X ⊗ P) := TauCeti.projective_tensorObj_right _ _
  have := forgetRight_preservesEpimorphisms B
  have hFree := (TauCeti.freeRightModAdjunction B.X).map_projective _ hTensor
  let F := rightModTensorFunctor A B ⋙ (evaluation _ _).obj M
  have : Projective (F.obj (freeObj A B P)) :=
    Projective.of_iso (rightModTensorFreeIso (B := B) M P).symm hFree
  exact (r.map F).projective

end ProjectiveTensor

end Bimod
