/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.End
public import Mathlib.CategoryTheory.Adjunction.Limits
public import TauCeti.CategoryTheory.Monoidal.Center.OfHom
public import TauCeti.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Right adjunction for the Drinfeld centre from ends

Right duality converts the end projections into a natural family. The same universal
property after left tensoring gives the forward half-braiding. Left rigidity supplies its
inverse, and an arbitrary central source lifts uniquely by its own half-braiding.

See [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15],
Definition 7.13.1 and Proposition 7.16.5.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite TauCeti

universe v u

namespace CategoryTheory.Center

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The end diagram sending `(Y, Z)` to `Z ⊗ (X ⊗ Yᘁ)`. -/
@[expose, simps]
def rigidEndDiagram (X : C) : Cᵒᵖ ⥤ C ⥤ C where
  obj Y := tensorRight (X ⊗ (unop Y)ᘁ)
  map g :=
    { app := fun Z ↦ Z ◁ X ◁ (g.unop)ᘁ
      naturality := by
        intro Z Z' f
        exact (whisker_exchange f _).symm }
  map_id Y := by ext Z; simp
  map_comp f g := by ext Z; simp [comp_rightAdjointMate, whiskerLeft_comp]

namespace RigidEnd

variable {X : C} (w : Wedge (rigidEndDiagram X))

/-- The projection of the end, uncurried using the right dual of the indexing object. -/
def π (Y : C) : w.pt ⊗ Y ⟶ Y ⊗ X :=
  (tensorRightHomEquiv w.pt Y Yᘁ (Y ⊗ X)).symm (w.ι Y ≫ (α_ Y X Yᘁ).inv)

/-- Currying the uncurried projection recovers the wedge leg. -/
theorem curry_π (Y : C) :
    tensorRightHomEquiv w.pt Y Yᘁ (Y ⊗ X) (π w Y) ≫ (α_ Y X Yᘁ).hom = w.ι Y := by
  let p : w.pt ⟶ Y ⊗ (X ⊗ Yᘁ) := w.ι Y
  unfold π
  rw [Equiv.apply_symm_apply]
  change (p ≫ (α_ Y X Yᘁ).inv) ≫ (α_ Y X Yᘁ).hom = p
  simp

/-- The uncurried end projections are natural in the indexing object. -/
@[reassoc]
theorem π_naturality {Y Z : C} (g : Y ⟶ Z) :
    w.pt ◁ g ≫ π w Z = π w Y ≫ g ▷ X := by
  apply (tensorRightHomEquiv w.pt Y Yᘁ (Z ⊗ X)).injective
  rw [tensorRightHomEquiv_whiskerLeft_comp, tensorRightHomEquiv_naturality]
  simp only [π, Equiv.apply_symm_apply]
  let pY : w.pt ⟶ Y ⊗ (X ⊗ Yᘁ) := w.ι Y
  let pZ : w.pt ⟶ Z ⊗ (X ⊗ Zᘁ) := w.ι Z
  have h : pY ≫ g ▷ (X ⊗ Yᘁ) = pZ ≫ Z ◁ X ◁ (gᘁ) := w.condition g
  change (pZ ≫ (α_ Z X Zᘁ).inv) ≫ (Z ⊗ X) ◁ (gᘁ) =
    (pY ≫ (α_ Y X Yᘁ).inv) ≫ (g ▷ X) ▷ Yᘁ
  simp only [Category.assoc]
  rw [← associator_inv_naturality_right, ← associator_inv_naturality_left,
    ← Category.assoc, ← Category.assoc, h]

/-- Reassociate the target of a left-tensored projection for right duality. -/
private def curryIso (U Y X D : C) : (U ⊗ (Y ⊗ X)) ⊗ D ≅ U ⊗ (Y ⊗ (X ⊗ D)) :=
  α_ U (Y ⊗ X) D ≪≫ whiskerLeftIso U (α_ Y X D)

variable {U W : C}

/-- Transpose a member of a natural family to an arrow into the tensor of a diagonal term. -/
private def curry (U : C) {Y : C} (f : W ⊗ Y ⟶ U ⊗ (Y ⊗ X)) :
    W ⟶ U ⊗ (Y ⊗ (X ⊗ Yᘁ)) :=
  tensorRightHomEquiv W Y Yᘁ (U ⊗ (Y ⊗ X)) f ≫ (curryIso U Y X Yᘁ).hom

private theorem curry_dinatural (f : ∀ Y : C, W ⊗ Y ⟶ U ⊗ (Y ⊗ X))
    (hf : ∀ {Y Z : C} (g : Y ⟶ Z), W ◁ g ≫ f Z = f Y ≫ U ◁ (g ▷ X))
    {Y Z : C} (g : Y ⟶ Z) :
    curry U (f Y) ≫ U ◁ (g ▷ (X ⊗ Yᘁ)) =
      curry U (f Z) ≫ U ◁ Z ◁ X ◁ (gᘁ) := by
  have h := congrArg (tensorRightHomEquiv W Y Yᘁ (U ⊗ (Z ⊗ X))) (hf g)
  rw [tensorRightHomEquiv_whiskerLeft_comp, tensorRightHomEquiv_naturality] at h
  simp only [curry, curryIso, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc]
  rw [← whiskerLeft_comp, ← associator_naturality_left, whiskerLeft_comp,
    ← associator_naturality_middle_assoc, ← Category.assoc, ← h]
  simp only [Category.assoc]
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp,
    associator_naturality_right, whiskerLeft_comp]

private theorem curry_comp_π (f : W ⟶ U ⊗ w.pt) (Y : C) :
    curry U (f ▷ Y ≫ (α_ U w.pt Y).hom ≫ U ◁ π w Y) = f ≫ U ◁ w.ι Y := by
  rw [curry, tensorRightHomEquiv_whiskerRight_comp]
  have h : tensorRightHomEquiv (U ⊗ w.pt) Y Yᘁ (U ⊗ (Y ⊗ X))
      ((α_ U w.pt Y).hom ≫ U ◁ π w Y) ≫ (curryIso U Y X Yᘁ).hom =
      U ◁ (tensorRightHomEquiv w.pt Y Yᘁ (Y ⊗ X) (π w Y) ≫ (α_ Y X Yᘁ).hom) := by
    simp only [tensorRightHomEquiv, Equiv.coe_fn_mk, curryIso, Iso.trans_hom,
      whiskerLeftIso_hom, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    monoidal
  rw [Category.assoc, h]
  rw [curry_π]
  rfl

/-- Left tensoring preserves the chosen limit, by the right dual adjunction. -/
private def isLimitTensorLeft (hw : IsLimit w) (U : C) :
    IsLimit ((tensorLeft U).mapCone w) := by
  exact isLimitOfPreserves (tensorLeft U) hw

/-- The projections of the preserved wedge jointly detect morphisms, in uncurried form. -/
theorem hom_ext (hw : IsLimit w) {f g : W ⟶ U ⊗ w.pt}
    (h : ∀ Y : C, f ▷ Y ≫ (α_ U w.pt Y).hom ≫ U ◁ π w Y =
      g ▷ Y ≫ (α_ U w.pt Y).hom ≫ U ◁ π w Y) : f = g := by
  have he (Y : C) : f ≫ U ◁ w.ι Y = g ≫ U ◁ w.ι Y := by
    have hy := congrArg (fun s ↦ curry U s) (h Y)
    rw [curry_comp_π, curry_comp_π] at hy
    exact hy
  apply (isLimitTensorLeft w hw U).hom_ext
  intro j
  cases j with
  | left Y => exact he Y
  | right a =>
    change f ≫ U ◁ w.π.app (.right a) = g ≫ U ◁ w.π.app (.right a)
    rw [Multifork.app_right_eq_ι_comp_fst, whiskerLeft_comp, ← Category.assoc,
      ← Category.assoc]
    exact congrArg (fun k ↦ k ≫ U ◁ (multicospanIndexEnd (rigidEndDiagram X)).fst a)
      (he a.left)

/-- A natural family into the left-tensored targets has a unique representative in the
left-tensored end. -/
def lift (hw : IsLimit w) (f : ∀ Y : C, W ⊗ Y ⟶ U ⊗ (Y ⊗ X))
    (hf : ∀ {Y Z : C} (g : Y ⟶ Z), W ◁ g ≫ f Z = f Y ≫ U ◁ (g ▷ X)) :
    W ⟶ U ⊗ w.pt :=
  (isLimitTensorLeft w hw U).lift
    { pt := W
      π :=
        { app := fun j ↦ match j with
          | .left Y => curry U (f Y)
          | .right a => curry U (f a.left) ≫ U ◁ (a.hom ▷ (X ⊗ a.leftᘁ))
          naturality := by
            rintro _ _ (_ | a | a)
            · simp
            · exact Category.id_comp _
            · change 𝟙 W ≫ (curry U (f a.left) ≫ U ◁ (a.hom ▷ (X ⊗ a.leftᘁ))) =
                curry U (f a.right) ≫ U ◁ a.right ◁ X ◁ (a.homᘁ)
              rw [Category.id_comp]
              exact curry_dinatural f hf a.hom } }

/-- The representative of a natural family has the prescribed uncurried projections. -/
theorem lift_π (hw : IsLimit w) (f : ∀ Y : C, W ⊗ Y ⟶ U ⊗ (Y ⊗ X))
    (hf : ∀ {Y Z : C} (g : Y ⟶ Z), W ◁ g ≫ f Z = f Y ≫ U ◁ (g ▷ X)) (Y : C) :
    lift w hw f hf ▷ Y ≫ (α_ U w.pt Y).hom ≫ U ◁ π w Y = f Y := by
  apply (tensorRightHomEquiv W Y Yᘁ (U ⊗ (Y ⊗ X))).injective
  apply (cancel_mono (curryIso U Y X Yᘁ).hom).mp
  change curry U _ = curry U _
  rw [curry_comp_π]
  exact (isLimitTensorLeft w hw U).fac _ (.left Y)

/-- The left-tensored end represents natural families of uncurried projections. -/
def leftTensorHomEquiv (hw : IsLimit w) :
    (W ⟶ U ⊗ w.pt) ≃ (tensorLeft W ⟶ tensorRight X ⋙ tensorLeft U) where
  toFun f :=
    { app := fun Y ↦ f ▷ Y ≫ (α_ U w.pt Y).hom ≫ U ◁ π w Y
      naturality := by
        intro Y Z g
        change W ◁ g ≫ (f ▷ Z ≫ (α_ U w.pt Z).hom ≫ U ◁ π w Z) =
          (f ▷ Y ≫ (α_ U w.pt Y).hom ≫ U ◁ π w Y) ≫ U ◁ (g ▷ X)
        simp only [Category.assoc, whisker_exchange_assoc, associator_naturality_right_assoc,
          ← whiskerLeft_comp, π_naturality] }
  invFun f := lift w hw f.app (fun g ↦ f.naturality g)
  left_inv f := hom_ext w hw (fun Y ↦ lift_π w hw _ _ Y)
  right_inv f := by
    ext Y
    exact lift_π w hw f.app (fun g ↦ f.naturality g) Y

variable (hw : IsLimit w)

private def braidFamily (U Y : C) :
    (w.pt ⊗ U) ⊗ Y ⟶ U ⊗ (Y ⊗ X) :=
  (α_ w.pt U Y).hom ≫ π w (U ⊗ Y) ≫ (α_ U Y X).hom

private theorem braidFamily_naturality (U : C) {Y Z : C} (g : Y ⟶ Z) :
    (w.pt ⊗ U) ◁ g ≫ braidFamily w U Z =
      braidFamily w U Y ≫ U ◁ (g ▷ X) := by
  simp only [braidFamily, Category.assoc, associator_naturality_right_assoc,
    π_naturality_assoc, associator_naturality_middle]

/-- The forward half-braiding is represented by the shifted family of end projections. -/
def β (U : C) : w.pt ⊗ U ⟶ U ⊗ w.pt :=
  lift w hw (braidFamily w U) (braidFamily_naturality w U)

/-- The defining projection formula for the forward half-braiding. -/
theorem β_π (U Y : C) :
    β w hw U ▷ Y ≫ (α_ U w.pt Y).hom ≫ U ◁ π w Y =
      (α_ w.pt U Y).hom ≫ π w (U ⊗ Y) ≫ (α_ U Y X).hom :=
  lift_π w hw (braidFamily w U) (braidFamily_naturality w U) Y

/-- The forward crossings are natural in the object being crossed. -/
theorem β_naturality {U V : C} (g : U ⟶ V) :
    w.pt ◁ g ≫ β w hw V = β w hw U ≫ g ▷ w.pt := by
  apply hom_ext w hw
  intro Y
  simp only [comp_whiskerRight, Category.assoc, β_π, associator_naturality_middle_assoc,
    associator_naturality_left_assoc, π_naturality_assoc]
  rw [← whisker_exchange g (π w Y)]
  simp only [← Category.assoc]
  rw [show (β w hw U ▷ Y ≫ (α_ U w.pt Y).hom) ≫ U ◁ π w Y =
    _ by simpa only [Category.assoc] using β_π w hw U Y]
  simp only [Category.assoc, associator_naturality_left]

/-- The forward crossing at the tensor unit is the composite of unitors. -/
theorem β_unit :
    β w hw (𝟙_ C) = (ρ_ w.pt).hom ≫ (λ_ w.pt).inv := by
  apply hom_ext w hw
  intro Y
  rw [β_π]
  have h : (α_ w.pt (𝟙_ C) Y).hom ≫ π w (𝟙_ C ⊗ Y) ≫ (α_ (𝟙_ C) Y X).hom =
      (α_ w.pt (𝟙_ C) Y).hom ≫ (w.pt ◁ (λ_ Y).hom ≫ π w Y) ≫
        (λ_ (Y ⊗ X)).inv := by
    rw [π_naturality w (λ_ Y).hom]
    monoidal
  rw [h]
  simp only [comp_whiskerRight]
  monoidal

/-- The forward crossing of a tensor product is the successive crossing. -/
theorem β_tensor (U V : C) :
    β w hw (U ⊗ V) = (α_ _ _ _).inv ≫ β w hw U ▷ V ≫ (α_ _ _ _).hom ≫
      U ◁ β w hw V ≫ (α_ _ _ _).inv := by
  apply hom_ext w hw
  intro Y
  rw [β_π]
  symm
  calc
    _ = (α_ w.pt U V).inv ▷ Y ≫ (α_ (w.pt ⊗ U) V Y).hom ≫
        β w hw U ▷ (V ⊗ Y) ≫ (α_ U w.pt (V ⊗ Y)).hom ≫
        U ◁ ((α_ w.pt V Y).inv ≫ (β w hw V ▷ Y ≫ (α_ V w.pt Y).hom ≫ V ◁ π w Y)) ≫
        (α_ U V (Y ⊗ X)).inv := by
      simp only [comp_whiskerRight, whiskerLeft_comp]
      monoidal
    _ = (α_ w.pt U V).inv ▷ Y ≫ (α_ (w.pt ⊗ U) V Y).hom ≫
        ((β w hw U ▷ (V ⊗ Y)) ≫ (α_ U w.pt (V ⊗ Y)).hom ≫ U ◁ π w (V ⊗ Y)) ≫
        U ◁ (α_ V Y X).hom ≫ (α_ U V (Y ⊗ X)).inv := by
      rw [β_π, Iso.inv_hom_id_assoc]
      simp only [whiskerLeft_comp, Category.assoc]
    _ = _ := by
      rw [β_π]
      calc
        _ = (α_ w.pt (U ⊗ V) Y).hom ≫ w.pt ◁ (α_ U V Y).hom ≫
            π w (U ⊗ (V ⊗ Y)) ≫ (α_ U (V ⊗ Y) X).hom ≫
            U ◁ (α_ V Y X).hom ≫ (α_ U V (Y ⊗ X)).inv := by monoidal
        _ = _ := by rw [π_naturality_assoc]; monoidal

variable [LeftRigidCategory C]

/-- The centre object of a limiting wedge, with inverse crossing supplied by left duality. -/
@[expose] def centerObj : Center C :=
  ⟨w.pt, HalfBraiding.ofHom (β_unit w hw) (β_tensor w hw) (β_naturality w hw)⟩

/-- The underlying object of the centre construction is the wedge point. -/
@[simp]
theorem centerObj_fst : (centerObj w hw).1 = w.pt := by
  rfl

/-- The half-braiding has the forward components given by the preserved wedge. -/
theorem centerObj_β_hom (U : C) :
    ((centerObj w hw).2.β U).hom = β w hw U :=
   HalfBraiding.ofHom_β_hom _ _ _ U

omit [LeftRigidCategory C] in
/-- Evaluating the uncurried projection at the tensor unit gives the counit. -/
@[expose] def counit : w.pt ⟶ X :=
  (ρ_ w.pt).inv ≫ π w (𝟙_ C) ≫ (λ_ X).hom

omit [LeftRigidCategory C] in
/-- Postcomposing the half-braiding with the counit on its second factor gives the end projection. -/
theorem β_counit (U : C) : β w hw U ≫ U ◁ counit w = π w U := by
  calc
    _ = (ρ_ (w.pt ⊗ U)).inv ≫
        (β w hw U ▷ 𝟙_ C ≫ (α_ U w.pt (𝟙_ C)).hom ≫ U ◁ π w (𝟙_ C)) ≫
        U ◁ (λ_ X).hom := by
      simp only [counit, whiskerLeft_comp]
      monoidal
    _ = (w.pt ◁ (ρ_ U).inv) ≫ π w (U ⊗ 𝟙_ C) ≫ (ρ_ U).hom ▷ X := by
      rw [β_π]
      monoidal
    _ = _ := by rw [π_naturality_assoc]; simp [← comp_whiskerRight]

omit [RightRigidCategory C] [LeftRigidCategory C] in
private theorem unitFamily_naturality (f : ∀ Y : C, W ⊗ Y ⟶ Y ⊗ X)
    (hf : ∀ {Y Z : C} (g : Y ⟶ Z), W ◁ g ≫ f Z = f Y ≫ g ▷ X)
    {Y Z : C} (g : Y ⟶ Z) :
    W ◁ g ≫ f Z ≫ (λ_ (Z ⊗ X)).inv =
      (f Y ≫ (λ_ (Y ⊗ X)).inv) ≫ 𝟙_ C ◁ (g ▷ X) := by
  rw [← Category.assoc, hf, Category.assoc, leftUnitor_inv_naturality,
    Category.assoc]

omit [LeftRigidCategory C] in
private def liftUnderlying (f : ∀ Y : C, W ⊗ Y ⟶ Y ⊗ X)
    (hf : ∀ {Y Z : C} (g : Y ⟶ Z), W ◁ g ≫ f Z = f Y ≫ g ▷ X) : W ⟶ w.pt :=
  lift w hw (fun Y ↦ f Y ≫ (λ_ (Y ⊗ X)).inv) (unitFamily_naturality f hf) ≫
    (λ_ w.pt).hom

omit [LeftRigidCategory C] in
private theorem liftUnderlying_π (f : ∀ Y : C, W ⊗ Y ⟶ Y ⊗ X)
    (hf : ∀ {Y Z : C} (g : Y ⟶ Z), W ◁ g ≫ f Z = f Y ≫ g ▷ X) (Y : C) :
    liftUnderlying w hw f hf ▷ Y ≫ π w Y = f Y := by
  apply (cancel_mono (λ_ (Y ⊗ X)).inv).mp
  calc
    _ = lift w hw (fun T ↦ f T ≫ (λ_ (T ⊗ X)).inv) (unitFamily_naturality f hf) ▷ Y ≫
        (α_ (𝟙_ C) w.pt Y).hom ≫ 𝟙_ C ◁ π w Y := by
      simp only [liftUnderlying, comp_whiskerRight]
      monoidal
    _ = _ := lift_π w hw _ _ Y

include hw in
omit [LeftRigidCategory C] in
/-- The uncurried end projections jointly detect maps into the wedge point. -/
theorem underlying_hom_ext {f g : W ⟶ w.pt}
    (h : ∀ Y : C, f ▷ Y ≫ π w Y = g ▷ Y ≫ π w Y) : f = g := by
  apply (cancel_mono (λ_ w.pt).inv).mp
  apply hom_ext w hw
  intro Y
  calc
    _ = (f ▷ Y ≫ π w Y) ≫ (λ_ (Y ⊗ X)).inv := by
      simp only [comp_whiskerRight]
      monoidal
    _ = (g ▷ Y ≫ π w Y) ≫ (λ_ (Y ⊗ X)).inv := by rw [h Y]
    _ = _ := by simp only [comp_whiskerRight]; monoidal

private def centralFamily (A : Center C) (f : A.1 ⟶ X) (Y : C) :
    A.1 ⊗ Y ⟶ Y ⊗ X :=
  (A.2.β Y).hom ≫ Y ◁ f

omit [RightRigidCategory C] [LeftRigidCategory C] in
private theorem centralFamily_naturality (A : Center C) (f : A.1 ⟶ X)
    {Y Z : C} (g : Y ⟶ Z) :
    A.1 ◁ g ≫ centralFamily A f Z = centralFamily A f Y ≫ g ▷ X := by
  simp only [centralFamily, Category.assoc, A.2.naturality_assoc, whisker_exchange]

omit [LeftRigidCategory C] in
private theorem liftUnderlying_central (A : Center C) (f : A.1 ⟶ X) (U : C) :
    liftUnderlying w hw (centralFamily A f) (centralFamily_naturality A f) ▷ U ≫ β w hw U =
      (A.2.β U).hom ≫ U ◁ liftUnderlying w hw (centralFamily A f) (centralFamily_naturality A f) := by
  let l := liftUnderlying w hw (centralFamily A f) (centralFamily_naturality A f)
  have hl (Y : C) : l ▷ Y ≫ π w Y = centralFamily A f Y :=
    liftUnderlying_π w hw _ _ Y
  change l ▷ U ≫ β w hw U = (A.2.β U).hom ≫ U ◁ l
  apply hom_ext w hw
  intro Y
  calc
    _ = (α_ A.1 U Y).hom ≫ (l ▷ (U ⊗ Y) ≫ π w (U ⊗ Y)) ≫ (α_ U Y X).hom := by
      simp only [comp_whiskerRight, Category.assoc, β_π, associator_naturality_left_assoc]
    _ = (A.2.β U).hom ▷ Y ≫ (α_ U A.1 Y).hom ≫ U ◁ centralFamily A f Y := by
      rw [hl, centralFamily, A.2.monoidal]
      simp only [centralFamily, whiskerLeft_comp, Category.assoc]
      monoidal
    _ = _ := by
      rw [← hl]
      simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc,
        associator_naturality_middle_assoc]

/-- The unique central lift with the prescribed morphism to the target of the counit. -/
def centralLift (A : Center C) (f : A.1 ⟶ X) : A ⟶ centerObj w hw where
  f := liftUnderlying w hw (centralFamily A f) (centralFamily_naturality A f)
  comm U := by
    rw [centerObj_β_hom]
    exact liftUnderlying_central w hw A f U

/-- Each projection of a central lift is the source crossing followed by the given arrow. -/
theorem centralLift_π (A : Center C) (f : A.1 ⟶ X) (Y : C) :
    (centralLift w hw A f).f ▷ Y ≫ π w Y = (A.2.β Y).hom ≫ Y ◁ f :=
  liftUnderlying_π w hw (centralFamily A f) (centralFamily_naturality A f) Y

private theorem centralLift_counit (A : Center C) (f : A.1 ⟶ X) :
    (centralLift w hw A f).f ≫ counit w = f := by
  calc
    _ = (ρ_ A.1).inv ≫ ((centralLift w hw A f).f ▷ 𝟙_ C ≫ π w (𝟙_ C)) ≫
        (λ_ X).hom := by rw [counit]; monoidal
    _ = _ := by rw [centralLift_π, HalfBraiding.β_tensorUnit_hom]; monoidal

/-- Every central morphism into the wedge object is recovered from its counit composite. -/
theorem centralHom_π {A : Center C} (f : A ⟶ centerObj w hw) (Y : C) :
    f.f ▷ Y ≫ π w Y = (A.2.β Y).hom ≫ Y ◁ (f.f ≫ counit w) := by
  have h := f.comm Y
  rw [centerObj_β_hom] at h
  calc
    _ = f.f ▷ Y ≫ β w hw Y ≫ Y ◁ counit w :=
      congrArg (fun t ↦ f.f ▷ Y ≫ t) (β_counit w hw Y).symm
    _ = (f.f ▷ Y ≫ β w hw Y) ≫ Y ◁ counit w := (Category.assoc _ _ _).symm
    _ = ((A.2.β Y).hom ≫ Y ◁ f.f) ≫ Y ◁ counit w :=
      congrArg (fun t ↦ t ≫ Y ◁ counit w) h
    _ = _ := (Category.assoc _ _ _).trans
      (congrArg (fun t ↦ (A.2.β Y).hom ≫ t) (whiskerLeft_comp _ _ _).symm)

/-- The central lift and postcomposition with the counit are inverse. -/
def homEquiv (A : Center C) :
    ((forget C).obj A ⟶ X) ≃ (A ⟶ centerObj w hw) where
  toFun := centralLift w hw A
  invFun f := f.f ≫ counit w
  left_inv := centralLift_counit w hw A
  right_inv f := by
    apply Center.ext
    apply underlying_hom_ext w hw
    intro Y
    exact (centralLift_π w hw A (f.f ≫ counit w) Y).trans (centralHom_π w hw f Y).symm

/-- The lift is natural under precomposition by a central morphism. -/
theorem homEquiv_naturality {A B : Center C} (f : A ⟶ B)
    (g : (forget C).obj B ⟶ X) :
    homEquiv w hw A ((forget C).map f ≫ g) = f ≫ homEquiv w hw B g := by
  apply (homEquiv w hw A).symm.injective
  rw [Equiv.symm_apply_apply]
  change f.f ≫ g = (f.f ≫ (centralLift w hw B g).f) ≫ counit w
  exact (congrArg (fun t ↦ f.f ≫ t) (centralLift_counit w hw B g).symm).trans
    (Category.assoc _ _ _).symm

variable (ends : ∀ X : C, Wedge (rigidEndDiagram X))
  (limits : ∀ X : C, IsLimit (ends X))

/-- The functor to the centre determined by the family of limiting wedges. -/
@[expose] def rightAdjoint : C ⥤ Center C :=
  Adjunction.rightAdjointOfEquiv (F := forget C) (fun A X ↦ homEquiv (ends X) (limits X) A)
    (fun _ _ X f g ↦ homEquiv_naturality (ends X) (limits X) f g)

/-- The centre forgetful functor is left adjoint to the functor formed from the limiting wedges. -/
def adjunction : forget C ⊣ rightAdjoint ends limits :=
  Adjunction.adjunctionOfEquivRight (fun A X ↦ homEquiv (ends X) (limits X) A)
    (fun _ _ X f g ↦ homEquiv_naturality (ends X) (limits X) f g)

/-- The unit projects to the half-braiding of its central source. -/
theorem adjunction_unit_π (A : Center C) (Y : C) :
    ((adjunction ends limits).unit.app A).f ▷ Y ≫ π (ends A.1) Y = (A.2.β Y).hom := by
  change (centralLift (ends A.1) (limits A.1) A (𝟙 A.1)).f ▷ Y ≫ π (ends A.1) Y = _
  exact (centralLift_π (ends A.1) (limits A.1) A (𝟙 A.1) Y).trans
    (by simp only [whiskerLeft_id, Category.comp_id])

/-- The adjunction counit is evaluation at the unit with the two unitors. -/
theorem adjunction_counit (X : C) :
    (adjunction ends limits).counit.app X =
      (ρ_ (ends X).pt).inv ≫ π (ends X) (𝟙_ C) ≫ (λ_ X).hom := by
  change (𝟙 (ends X).pt) ≫ counit (ends X) = _
  exact Category.id_comp _

end RigidEnd

end CategoryTheory.Center
