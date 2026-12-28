/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.Product.Restrictions
public import TauCeti.CategoryTheory.Monoidal.Rigid.LeftDualFunctor
public import TauCeti.CategoryTheory.Monoidal.Opposite.Linear

/-!
# The duality-twisted opposite of a bimodule action

The opposite of a D–C bimodule category has a C–D action. Its actors are swapped
and sent to their left duals, as in Douglas–Schommer-Pries–Snyder, Remark 3.5.
Both mixed pentagons and both unit triangles are the instances of
`productRestricted_mixedPentagonC`, `productRestricted_mixedPentagonD`,
`productRestricted_unitLeft` and `productRestricted_unitRight`
for the resulting product action.
-/

public section

open CategoryTheory MonoidalCategory MonoidalOpposite Opposite
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped MonoidalLeftAction

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
  (D : Type u₂) [Category.{v₂} D] [MonoidalCategory D]

/-- Swapping factors preserves the tensor and unit of componentwise monoidal products. -/
instance swapMonoidal : (CategoryTheory.Prod.swap C D).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso _ _ := Iso.refl _
      μIso_hom_natural_left _ _ := by simp
      μIso_hom_natural_right _ _ := by simp
      associativity _ _ _ := by simp
      left_unitality _ := by simp
      right_unitality _ := by simp }

/-- Collect the categorical opposites of the two factors into one opposite product.
The first factor's two monoidal opposites cancel. The second factor retains one. -/
@[expose] def wrapDualActors : (Dᵒᵖᴹᵒᵖ)ᴹᵒᵖ × Cᵒᵖᴹᵒᵖ ⥤ (D × Cᴹᵒᵖ)ᵒᵖ where
  obj X := op (X.1.unmop.unmop.unop, mop X.2.unmop.unop)
  map f := (Prod.mkHom f.1.unmop.unmop.unop f.2.unmop.unop.mop).op
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Repackaging the two dual actors preserves tensor products and units strictly. -/
instance wrapDualActorsMonoidal : (wrapDualActors C D).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso _ _ := Iso.refl _
      μIso_hom_natural_left _ _ := by simp [wrapDualActors]; rfl
      μIso_hom_natural_right _ _ := by simp [wrapDualActors]; rfl
      associativity _ _ _ := by simp [wrapDualActors]; rfl
      left_unitality _ := by simp [wrapDualActors]; rfl
      right_unitality _ := by simp [wrapDualActors]; rfl }

private theorem swap_μ (X Y : C × D) :
    μ (CategoryTheory.Prod.swap C D) X Y = 𝟙 _ := rfl

private theorem swap_ε : ε (CategoryTheory.Prod.swap C D) = 𝟙 _ := rfl

private theorem wrapDualActors_μ (X Y : (Dᵒᵖᴹᵒᵖ)ᴹᵒᵖ × Cᵒᵖᴹᵒᵖ) :
    μ (wrapDualActors C D) X Y = 𝟙 _ := rfl

private theorem wrapDualActors_ε : ε (wrapDualActors C D) = 𝟙 _ := rfl

variable [LeftRigidCategory C] [LeftRigidCategory D]

/-- Swap the two actors and apply their left duals, as a functor into the opposite product. -/
@[expose] noncomputable def twistedOppositeActor : C × Dᴹᵒᵖ ⥤ (D × Cᴹᵒᵖ)ᵒᵖ :=
  CategoryTheory.Prod.swap C Dᴹᵒᵖ ⋙
    ((leftDualFunctor D).opMop.prod (leftDualFunctor C)) ⋙ wrapDualActors C D

/-- The twisted actor uses the strong monoidal structure of the left dual functors. -/
noncomputable instance twistedOppositeActorMonoidal : (twistedOppositeActor C D).Monoidal := by
  unfold twistedOppositeActor
  infer_instance

/-- The twisted actor exchanges the factors and takes their left duals. -/
@[simp] theorem twistedOppositeActor_obj (c : C) (d : D) :
    (twistedOppositeActor C D).obj (c, mop d) = op (ᘁd, mop (ᘁc)) := rfl

/-- The twisted actor sends a pair of maps to their left mates in the swapped order. -/
theorem twistedOppositeActor_map {c c' : C} {d d' : D} (f : c ⟶ c') (g : d ⟶ d') :
    (twistedOppositeActor C D).map (Prod.mkHom f g.mop) =
      (Prod.mkHom (ᘁg) (ᘁf).mop).op := rfl

/-- The tensorator combines the left-dual comparisons, reversing the D inputs. -/
theorem twistedOppositeActor_μ (c c' : C) (d d' : D) :
    μ (twistedOppositeActor C D) (c, mop d) (c', mop d') =
      (Prod.mkHom (leftDualTensorIso d' d).hom (leftDualTensorIso c c').hom.mop).op := by
  change μ (CategoryTheory.Prod.swap C Dᴹᵒᵖ ⋙
    ((leftDualFunctor D).opMop.prod (leftDualFunctor C)) ⋙ wrapDualActors C D)
    (c, mop d) (c', mop d') = _
  simp only [comp_μ, swap_μ, Functor.map_id, Category.comp_id,
    wrapDualActors_μ]
  erw [Category.id_comp]
  apply Quiver.Hom.unop_inj
  apply Prod.hom_ext
  · change (μ ((leftDualFunctor D).opMop.prod (leftDualFunctor C))
      (mop d, c) (mop d', c')).1.unmop.unmop.unop = _
    simp only [Functor.prod_μ_fst, Functor.opMop_μ, TauCeti.leftDualFunctor_μ]
    rfl
  · change (μ ((leftDualFunctor D).opMop.prod (leftDualFunctor C))
      (mop d, c) (mop d', c')).2.unmop.unop.mop = _
    simp only [Functor.prod_μ_snd, TauCeti.leftDualFunctor_μ]
    rfl

/-- The unit comparison combines the identifications of the two left duals of the unit. -/
theorem twistedOppositeActor_ε :
    ε (twistedOppositeActor C D) =
      (Prod.mkHom (TauCeti.leftDualUnitIso D).hom (TauCeti.leftDualUnitIso C).hom.mop).op := by
  change ε (CategoryTheory.Prod.swap C Dᴹᵒᵖ ⋙
    ((leftDualFunctor D).opMop.prod (leftDualFunctor C)) ⋙ wrapDualActors C D) = _
  simp only [comp_ε, swap_ε, Functor.map_id, Category.comp_id,
    wrapDualActors_ε]
  erw [Category.id_comp]
  apply Quiver.Hom.unop_inj
  apply Prod.hom_ext
  · change (ε ((leftDualFunctor D).opMop.prod (leftDualFunctor C))).1.unmop.unmop.unop = _
    simp only [Functor.prod_ε_fst, Functor.opMop_ε, TauCeti.leftDualFunctor_ε,
      TauCeti.leftDualUnitIso_hom]
    rfl
  · change (ε ((leftDualFunctor D).opMop.prod (leftDualFunctor C))).2.unmop.unop.mop = _
    simp only [Functor.prod_ε_snd, TauCeti.leftDualFunctor_ε, TauCeti.leftDualUnitIso_hom]
    rfl

/-- The inverse tensorator uses the inverse comparisons for the left duals. -/
theorem twistedOppositeActor_δ (c c' : C) (d d' : D) :
    δ (twistedOppositeActor C D) (c, mop d) (c', mop d') =
      (Prod.mkHom (leftDualTensorIso d' d).inv (leftDualTensorIso c c').inv.mop).op := by
  apply (cancel_epi (μ (twistedOppositeActor C D) (c, mop d) (c', mop d'))).1
  rw [Functor.Monoidal.μ_δ, twistedOppositeActor_μ]
  apply Quiver.Hom.unop_inj
  exact Prod.hom_ext (Iso.inv_hom_id _).symm (Quiver.Hom.unmop_inj (Iso.inv_hom_id _).symm)

/-- The inverse unit comparison uses the inverse identifications of the left duals. -/
theorem twistedOppositeActor_η :
    η (twistedOppositeActor C D) =
      (Prod.mkHom (TauCeti.leftDualUnitIso D).inv (TauCeti.leftDualUnitIso C).inv.mop).op := by
  apply (cancel_epi (ε (twistedOppositeActor C D))).1
  rw [Functor.Monoidal.ε_η, twistedOppositeActor_ε]
  apply Quiver.Hom.unop_inj
  exact Prod.hom_ext (Iso.inv_hom_id _).symm (Quiver.Hom.unmop_inj (Iso.inv_hom_id _).symm)

/-- Swapping and dualizing twice, after removing the two categorical opposites. -/
@[expose] noncomputable def twiceTwistedActor : D × Cᴹᵒᵖ ⥤ D × Cᴹᵒᵖ :=
  twistedOppositeActor D C ⋙ (twistedOppositeActor C D).op ⋙ unopUnop (D × Cᴹᵒᵖ)

/-- The strong monoidal structure remembers the mate of the first tensorator. -/
noncomputable instance twiceTwistedActorMonoidal : (twiceTwistedActor C D).Monoidal := by
  unfold twiceTwistedActor
  infer_instance

/-- The two successive swaps leave each actor in its original position with two left duals. -/
theorem twiceTwistedActor_obj (X : D × Cᴹᵒᵖ) :
    (twiceTwistedActor C D).obj X =
      ((TauCeti.doubleLeftDualFunctor D).prod (TauCeti.doubleLeftDualFunctor C).opMop).obj X :=
  rfl

/-- After both twists, each morphism is the corresponding double left mate. -/
theorem twiceTwistedActor_map {X Y : D × Cᴹᵒᵖ} (f : X ⟶ Y) :
    (twiceTwistedActor C D).map f =
      ((TauCeti.doubleLeftDualFunctor D).prod (TauCeti.doubleLeftDualFunctor C).opMop).map f :=
  rfl

/-- The twice-twisted tensorator is the product of the double-left-dual tensorators. -/
theorem twiceTwistedActor_μ (d d' : D) (c c' : C) :
    μ (twiceTwistedActor C D) (d, mop c) (d', mop c') =
      μ ((TauCeti.doubleLeftDualFunctor D).prod (TauCeti.doubleLeftDualFunctor C).opMop)
        (d, mop c) (d', mop c') := by
  change μ (twistedOppositeActor D C ⋙ (twistedOppositeActor C D).op ⋙
    unopUnop (D × Cᴹᵒᵖ)) (d, mop c) (d', mop c') = _
  rw [comp_μ, comp_μ]
  change (𝟙 _ ≫ (δ (twistedOppositeActor C D) (ᘁc, mop (ᘁd)) (ᘁc', mop (ᘁd'))).unop) ≫
      ((twistedOppositeActor C D).map (μ (twistedOppositeActor D C)
      (d, mop c) (d', mop c')).unop).unop =
    _
  erw [Category.id_comp, twistedOppositeActor_δ, twistedOppositeActor_μ]
  change (Prod.mkHom (leftDualTensorIso (ᘁd') (ᘁd)).inv
      (leftDualTensorIso (ᘁc) (ᘁc')).inv.mop) ≫
    ((twistedOppositeActor C D).map (Prod.mkHom (leftDualTensorIso c' c).hom
      (leftDualTensorIso d d').hom.mop)).unop = _
  rw [twistedOppositeActor_map]
  apply Prod.hom_ext
  · exact (TauCeti.doubleLeftDualFunctor_μ D d d').symm
  · apply Quiver.Hom.unmop_inj
    exact (TauCeti.doubleLeftDualFunctor_μ C c' c).symm

/-- The unit of the twice-twisted actor is the product of the double-left-dual units. -/
theorem twiceTwistedActor_ε :
    ε (twiceTwistedActor C D) =
      ε ((TauCeti.doubleLeftDualFunctor D).prod (TauCeti.doubleLeftDualFunctor C).opMop) := by
  change ε (twistedOppositeActor D C ⋙ (twistedOppositeActor C D).op ⋙
    unopUnop (D × Cᴹᵒᵖ)) = _
  rw [comp_ε, comp_ε]
  change (𝟙 _ ≫ (η (twistedOppositeActor C D)).unop) ≫
      ((twistedOppositeActor C D).map (ε (twistedOppositeActor D C)).unop).unop = _
  erw [Category.id_comp, twistedOppositeActor_η, twistedOppositeActor_ε]
  change (Prod.mkHom (TauCeti.leftDualUnitIso D).inv (TauCeti.leftDualUnitIso C).inv.mop) ≫
    ((twistedOppositeActor C D).map (Prod.mkHom (TauCeti.leftDualUnitIso C).hom
      (TauCeti.leftDualUnitIso D).hom.mop)).unop = _
  rw [twistedOppositeActor_map]
  apply Prod.hom_ext
  · let : HasLeftDual (𝟙_ D) := LeftRigidCategory.leftDual _
    change (TauCeti.leftDualUnitIso D).inv ≫ (ᘁ((TauCeti.leftDualUnitIso D).hom)) =
      ε (TauCeti.doubleLeftDualFunctor D)
    rw [TauCeti.leftAdjointMate_eq_leftMate, TauCeti.leftDualUnitIso_hom,
      TauCeti.leftDualUnitIso_inv, TauCeti.doubleLeftDualFunctor_ε]
  · apply Quiver.Hom.unmop_inj
    let : HasLeftDual (𝟙_ C) := LeftRigidCategory.leftDual _
    change (TauCeti.leftDualUnitIso C).inv ≫ (ᘁ((TauCeti.leftDualUnitIso C).hom)) =
      ε (TauCeti.doubleLeftDualFunctor C)
    rw [TauCeti.leftAdjointMate_eq_leftMate, TauCeti.leftDualUnitIso_hom,
      TauCeti.leftDualUnitIso_inv, TauCeti.doubleLeftDualFunctor_ε]

/-- The inverse tensorator also agrees with the double-left-dual product. -/
theorem twiceTwistedActor_δ (d d' : D) (c c' : C) :
    δ (twiceTwistedActor C D) (d, mop c) (d', mop c') =
      δ ((TauCeti.doubleLeftDualFunctor D).prod (TauCeti.doubleLeftDualFunctor C).opMop)
        (d, mop c) (d', mop c') := by
  apply (cancel_epi (μ (twiceTwistedActor C D) (d, mop c) (d', mop c'))).1
  rw [Functor.Monoidal.μ_δ, twiceTwistedActor_μ]
  exact (Functor.Monoidal.μ_δ
    ((TauCeti.doubleLeftDualFunctor D).prod (TauCeti.doubleLeftDualFunctor C).opMop)
    (d, mop c) (d', mop c')).symm

/-- The inverse unit also agrees with the double-left-dual product. -/
theorem twiceTwistedActor_η :
    η (twiceTwistedActor C D) =
      η ((TauCeti.doubleLeftDualFunctor D).prod (TauCeti.doubleLeftDualFunctor C).opMop) := by
  apply (cancel_epi (ε (twiceTwistedActor C D))).1
  rw [Functor.Monoidal.ε_η, twiceTwistedActor_ε]
  exact (Functor.Monoidal.ε_η
    ((TauCeti.doubleLeftDualFunctor D).prod (TauCeti.doubleLeftDualFunctor C).opMop)).symm

private theorem leftDual_unitExchange (x : C) :
    letI : HasLeftDual (𝟙_ C) := LeftRigidCategory.leftDual _
    (TauCeti.leftDualUnitIso C).inv ▷ (ᘁx) ≫ (leftDualTensorIso x (𝟙_ C)).inv ≫
        (ᘁ((λ_ x).hom ≫ (ρ_ x).inv)) ≫ (leftDualTensorIso (𝟙_ C) x).hom =
      (λ_ (ᘁx)).hom ≫ (ρ_ (ᘁx)).inv ≫ (ᘁx) ◁ (TauCeti.leftDualUnitIso C).inv := by
  let : HasLeftDual (𝟙_ C) := LeftRigidCategory.leftDual _
  let e := TauCeti.leftDualUnitIso C
  have hR := TauCeti.leftDualTensorIso_rightUnitality x
  have hL := TauCeti.leftDualTensorIso_leftUnitality x
  rw [← TauCeti.leftDualUnitIso_hom] at hR hL
  have h₁ : e.inv ▷ (ᘁx) ≫ (leftDualTensorIso x (𝟙_ C)).inv ≫
      (ᘁ((ρ_ x).inv)) = (λ_ (ᘁx)).hom := by
    apply (cancel_epi (λ_ (ᘁx)).inv).1
    rw [Iso.inv_hom_id, hR]
    simp only [Category.assoc, ← comp_whiskerRight_assoc, Iso.hom_inv_id, e,
      id_whiskerRight, Category.id_comp, Iso.hom_inv_id_assoc, ← comp_leftAdjointMate,
      Iso.inv_hom_id, leftAdjointMate_id]
  have h₂ : (ᘁ((λ_ x).hom)) ≫ (leftDualTensorIso (𝟙_ C) x).hom =
      (ρ_ (ᘁx)).inv ≫ (ᘁx) ◁ e.inv := by
    apply (cancel_mono ((ᘁx) ◁ e.hom)).1
    simp only [Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id,
      Category.comp_id, e]
    exact hL.symm
  calc
    _ = (e.inv ▷ (ᘁx) ≫ (leftDualTensorIso x (𝟙_ C)).inv ≫ (ᘁ((ρ_ x).inv))) ≫
        ((ᘁ((λ_ x).hom)) ≫ (leftDualTensorIso (𝟙_ C) x).hom) := by
      simp only [comp_leftAdjointMate, Category.assoc]
      rfl
    _ = _ := by rw [h₁, h₂]

private theorem twistedActor_exchange (c : C) (d : D) :
    let p : C × Dᴹᵒᵖ := (c, mop (𝟙_ D))
    let q : C × Dᴹᵒᵖ := (𝟙_ C, mop d)
    let f := Prod.mkHom (TauCeti.leftDualUnitIso D).inv (𝟙 (mop (ᘁc)))
    let g := Prod.mkHom (𝟙 (ᘁd : D)) (TauCeti.leftDualUnitIso C).inv.mop
    (f ⊗ₘ g) ≫ (δ (twistedOppositeActor C D) p q).unop ≫
        ((twistedOppositeActor C D).map (Prod.productActorExchange c (mop d)).hom).unop ≫
        (μ (twistedOppositeActor C D) q p).unop =
      (Prod.productActorExchange (ᘁd : D) (mop (ᘁc))).hom ≫ (g ⊗ₘ f) := by
  dsimp only
  rw [twistedOppositeActor_δ, twistedOppositeActor_μ]
  have h : (Prod.productActorExchange c (mop d)).hom =
      Prod.mkHom ((λ_ c).hom ≫ (ρ_ c).inv) (((λ_ d).hom ≫ (ρ_ d).inv).mop) := by
    rw [Prod.productActorExchange_hom]
    rfl
  rw [h, twistedOppositeActor_map, Prod.productActorExchange_hom]
  apply Prod.hom_ext
  · let : HasLeftDual (𝟙_ D) := LeftRigidCategory.leftDual _
    change ((TauCeti.leftDualUnitIso D).inv ⊗ₘ (𝟙 (ᘁd : D))) ≫
        (leftDualTensorIso d (𝟙_ D)).inv ≫ (ᘁ((λ_ d).hom ≫ (ρ_ d).inv)) ≫
        (leftDualTensorIso (𝟙_ D) d).hom =
      ((λ_ (ᘁd : D)).hom ≫ (ρ_ (ᘁd : D)).inv) ≫
        (𝟙 (ᘁd : D) ⊗ₘ (TauCeti.leftDualUnitIso D).inv)
    simpa only [tensorHom_id, id_tensorHom, Category.assoc] using leftDual_unitExchange D d
  · apply Quiver.Hom.unmop_inj
    let : HasLeftDual (𝟙_ C) := LeftRigidCategory.leftDual _
    change ((TauCeti.leftDualUnitIso C).inv ⊗ₘ (𝟙 (ᘁc : C))) ≫
        (leftDualTensorIso c (𝟙_ C)).inv ≫ (ᘁ((λ_ c).hom ≫ (ρ_ c).inv)) ≫
        (leftDualTensorIso (𝟙_ C) c).hom =
      ((λ_ (ᘁc : C)).hom ≫ (ρ_ (ᘁc : C)).inv) ≫
        (𝟙 (ᘁc : C) ⊗ₘ (TauCeti.leftDualUnitIso C).inv)
    simpa only [tensorHom_id, id_tensorHom, Category.assoc] using leftDual_unitExchange C c

attribute [local instance] endofunctorMonoidalCategory

variable (M : Type u₃) [Category.{v₃} M] [MonoidalLeftAction (D × Cᴹᵒᵖ) M]

/-- The C–D action on the opposite of a D–C bimodule category. -/
@[expose, instance_reducible] noncomputable def twistedOpposite :
    MonoidalLeftAction (C × Dᴹᵒᵖ) Mᵒᵖ :=
  letI := oppositeLeftAction (C := D × Cᴹᵒᵖ) (D := M)
  actionOfMonoidalFunctorToEndofunctorMop
    (twistedOppositeActor C D ⋙ curriedActionMop (D × Cᴹᵒᵖ)ᵒᵖ Mᵒᵖ)

/-- The twisted action acts on an opposite object by the swapped pair of left duals. -/
theorem twistedOpposite_actionObj (c : C) (d : D) (m : M) :
    letI := twistedOpposite C D M
    (c, mop d) ⊙ₗ op m = op ((ᘁd, mop (ᘁc)) ⊙ₗ m) := rfl

/-- On actor morphisms the twisted action uses the two left mates. -/
theorem twistedOpposite_actionHomLeft {c c' : C} {d d' : D} (f : c ⟶ c')
    (g : d ⟶ d') (m : M) :
    letI := twistedOpposite C D M
    Prod.mkHom f g.mop ⊵ₗ op m = (Prod.mkHom (ᘁg) (ᘁf).mop ⊵ₗ m).op := rfl

/-- On module morphisms the twisted action uses the original action on the underlying map. -/
theorem twistedOpposite_actionHomRight (c : C) (d : D) {m m' : M} (h : m ⟶ m') :
    letI := twistedOpposite C D M
    (c, mop d) ⊴ₗ h.op = ((ᘁd, mop (ᘁc)) ⊴ₗ h).op := rfl

/-- A joint morphism is sent to the opposite of the action on the mates and the module map. -/
theorem twistedOpposite_actionHom {c c' : C} {d d' : D} {m m' : M} (f : c ⟶ c')
    (g : d ⟶ d') (h : m ⟶ m') :
    letI := twistedOpposite C D M
    Prod.mkHom f g.mop ⊙ₗₘ h.op = (Prod.mkHom (ᘁg) (ᘁf).mop ⊙ₗₘ h).op := by
  let : MonoidalLeftAction (C × Dᴹᵒᵖ) Mᵒᵖ := twistedOpposite C D M
  simp only [actionHom_def]
  apply Quiver.Hom.unop_inj
  exact action_exchange (Prod.mkHom (ᘁg) (ᘁf).mop) h

/-- The twisted associator uses the opposite associator and the inverse actor tensorator. -/
theorem twistedOpposite_actionAssocIso_hom (c c' : C) (d d' : D) (m : M) :
    letI := twistedOpposite C D M
    (αₗ (c, mop d) (c', mop d') (op m)).hom =
      ((αₗ ((ᘁd, mop (ᘁc)) : D × Cᴹᵒᵖ) (ᘁd', mop (ᘁc')) m).inv ≫
        (δ (twistedOppositeActor C D) (c, mop d) (c', mop d')).unop ⊵ₗ m).op := rfl

private theorem twistedOpposite_actionAssocIso_inv (c c' : C) (d d' : D) (m : M) :
    letI := twistedOpposite C D M
    (αₗ (c, mop d) (c', mop d') (op m)).inv =
      (((μ (twistedOppositeActor C D) (c, mop d) (c', mop d')).unop ⊵ₗ m) ≫
        (αₗ ((ᘁd, mop (ᘁc)) : D × Cᴹᵒᵖ) (ᘁd', mop (ᘁc')) m).hom).op := rfl

/-- The twisted unit uses the opposite unit and the inverse actor unit comparison. -/
theorem twistedOpposite_actionUnitIso_hom (m : M) :
    letI := twistedOpposite C D M
    (λₗ[C × Dᴹᵒᵖ] (op m)).hom =
      ((λₗ[D × Cᴹᵒᵖ] m).inv ≫ (η (twistedOppositeActor C D)).unop ⊵ₗ m).op := rfl

/-- The literal left restriction uses the left dual of the D unit. -/
theorem twistedOpposite_left_obj (c : C) (m : M) :
    letI := twistedOpposite C D M
    letI := productFirstLeftAction C Dᴹᵒᵖ Mᵒᵖ
    c ⊙ₗ op m = op (((LeftRigidCategory.leftDual (𝟙_ D)).leftDual, mop (ᘁc)) ⊙ₗ m) := rfl

open scoped MonoidalRightAction

/-- The literal right restriction uses the left dual of the C unit. -/
theorem twistedOpposite_right_obj (d : D) (m : M) :
    letI := twistedOpposite C D M
    letI := productSecondRightAction C D Mᵒᵖ
    op m ⊙ᵣ d = op ((ᘁd, mop ((LeftRigidCategory.leftDual (𝟙_ C)).leftDual)) ⊙ₗ m) := rfl

/-- The left restriction acts on maps by the left mate and an identity on the dual D unit. -/
theorem twistedOpposite_left_hom {c c' : C} (f : c ⟶ c') {m m' : M} (h : m ⟶ m') :
    letI := twistedOpposite C D M
    letI := productFirstLeftAction C Dᴹᵒᵖ Mᵒᵖ
    f ⊙ₗₘ h.op =
      (Prod.mkHom (𝟙 ((LeftRigidCategory.leftDual (𝟙_ D)).leftDual)) (ᘁf).mop ⊙ₗₘ h).op := by
  let : MonoidalLeftAction (C × Dᴹᵒᵖ) Mᵒᵖ := twistedOpposite C D M
  let : HasLeftDual (𝟙_ D) := LeftRigidCategory.leftDual _
  rw [productFirstLeft_actionHom_eq C Dᴹᵒᵖ Mᵒᵖ]
  erw [twistedOpposite_actionHom C D, leftAdjointMate_id]
  rfl

/-- The right restriction acts on maps by the left mate and an identity on the dual C unit. -/
theorem twistedOpposite_right_hom {d d' : D} (g : d ⟶ d') {m m' : M} (h : m ⟶ m') :
    letI := twistedOpposite C D M
    letI := productSecondRightAction C D Mᵒᵖ
    h.op ⊙ᵣₘ g =
      (Prod.mkHom (ᘁg) (𝟙 (mop ((LeftRigidCategory.leftDual (𝟙_ C)).leftDual))) ⊙ₗₘ h).op := by
  let : MonoidalLeftAction (C × Dᴹᵒᵖ) Mᵒᵖ := twistedOpposite C D M
  let : HasLeftDual (𝟙_ C) := LeftRigidCategory.leftDual _
  rw [productSecondRight_actionHom_eq C D Mᵒᵖ]
  erw [twistedOpposite_actionHom C D, leftAdjointMate_id]
  rfl

/-- The left associator keeps the section tensorator at the D unit before applying the
twisted product associator. -/
theorem twistedOpposite_left_assoc (c c' : C) (m : M) :
    letI := twistedOpposite C D M
    let T := Functor.Monoidal.μIso (Prod.sectL C (𝟙_ Dᴹᵒᵖ)) c c'
    let A := (αₗ (c, 𝟙_ Dᴹᵒᵖ) (c', 𝟙_ Dᴹᵒᵖ) (op m)).hom
    letI := productFirstLeftAction C Dᴹᵒᵖ Mᵒᵖ
    (αₗ c c' (op m)).hom =
      (((twistedOppositeActor C D).map T.inv).unop ⊵ₗ m).op ≫ A := rfl

/-- The right associator uses the section tensorator in the reversed D tensor order. -/
theorem twistedOpposite_right_assoc (d d' : D) (m : M) :
    letI := twistedOpposite C D M
    let T := Functor.Monoidal.μIso (Prod.sectR (𝟙_ C) Dᴹᵒᵖ) (mop d') (mop d)
    let A := (αₗ (𝟙_ C, mop d') (𝟙_ C, mop d) (op m)).hom
    letI := productSecondRightAction C D Mᵒᵖ
    (αᵣ (op m) d d').hom =
      (((twistedOppositeActor C D).map T.inv).unop ⊵ₗ m).op ≫ A := rfl

/-- The left restriction has the full twisted product unit. -/
theorem twistedOpposite_left_unit (m : M) :
    letI := twistedOpposite C D M
    let u := (λₗ[C × Dᴹᵒᵖ] (op m)).hom
    letI := productFirstLeftAction C Dᴹᵒᵖ Mᵒᵖ
    (λₗ[C] (op m)).hom = u := by
  let : MonoidalLeftAction (C × Dᴹᵒᵖ) Mᵒᵖ := twistedOpposite C D M
  rw [productFirstLeft_actionUnitIso_hom, productRestrictedCUnit_eq, actionUnitNatIso_hom_app]

/-- The right restriction has the same full twisted product unit. -/
theorem twistedOpposite_right_unit (m : M) :
    letI := twistedOpposite C D M
    letI := productSecondRightAction C D Mᵒᵖ
    (ρᵣ[D] (op m)).hom = (λₗ[C × Dᴹᵒᵖ] (op m)).hom := by
  let : MonoidalLeftAction (C × Dᴹᵒᵖ) Mᵒᵖ := twistedOpposite C D M
  rw [productSecondRight_actionUnitIso_hom, productRestrictedDUnit_eq, actionUnitNatIso_hom_app]

/-- Normalize the literal left action by identifying the dual of the D unit with that unit. -/
noncomputable def twistedOppositeLeftObjIso (c : C) (m : M) :
    letI := twistedOpposite C D M
    letI := productFirstLeftAction C Dᴹᵒᵖ Mᵒᵖ
    (c ⊙ₗ op m) ≅ op (((𝟙_ D, mop (ᘁc)) : D × Cᴹᵒᵖ) ⊙ₗ m) :=
  ((actionRight (D × Cᴹᵒᵖ) m).mapIso
    ((TauCeti.leftDualUnitIso D).symm.prod (Iso.refl (mop (ᘁc))))).op

/-- Normalize the literal right action by identifying the dual of the C unit with that unit. -/
noncomputable def twistedOppositeRightObjIso (d : D) (m : M) :
    letI := twistedOpposite C D M
    letI := productSecondRightAction C D Mᵒᵖ
    (op m ⊙ᵣ d) ≅ op (((ᘁd, 𝟙_ Cᴹᵒᵖ) : D × Cᴹᵒᵖ) ⊙ₗ m) :=
  ((actionRight (D × Cᴹᵒᵖ) m).mapIso
    ((Iso.refl (ᘁd : D)).prod ((mopFunctor C).mapIso (TauCeti.leftDualUnitIso C).symm))).op

private theorem twistedOpposite_mixed_unop (c : C) (d : D) (m : M) :
    letI := twistedOpposite C D M
    let p : C × Dᴹᵒᵖ := (c, mop (𝟙_ D))
    let q : C × Dᴹᵒᵖ := (𝟙_ C, mop d)
    let F : C × Dᴹᵒᵖ ⥤ (D × Cᴹᵒᵖ)ᵒᵖ := twistedOppositeActor C D
    ((productActionCommute Mᵒᵖ c (mop d)).hom.app (op m)).unop =
      (αₗ (unop (F.obj p)) (unop (F.obj q)) m).inv ≫
        ((δ (twistedOppositeActor C D) p q).unop ≫
          (F.map (Prod.productActorExchange c (mop d)).hom).unop ≫
          (μ (twistedOppositeActor C D) q p).unop) ⊵ₗ m ≫
        (αₗ (unop (F.obj q)) (unop (F.obj p)) m).hom := by
  let : MonoidalLeftAction (C × Dᴹᵒᵖ) Mᵒᵖ := twistedOpposite C D M
  dsimp only
  rw [productActionCommute_hom_app]
  change (((αₗ (𝟙_ C, mop d) (c, mop (𝟙_ D)) (op m)).inv) ≫
    (Prod.productActorExchange c (mop d)).hom ⊵ₗ op m ≫
    (αₗ (c, mop (𝟙_ D)) (𝟙_ C, mop d) (op m)).hom).unop = _
  rw [twistedOpposite_actionAssocIso_inv, twistedOpposite_actionAssocIso_hom]
  have hmap : (Prod.productActorExchange c (mop d)).hom ⊵ₗ op m =
      ((((twistedOppositeActor C D).map (Prod.productActorExchange c (mop d)).hom).unop) ⊵ₗ m).op :=
    rfl
  rw [hmap]
  erw [unop_comp, unop_comp]
  let F := twistedOppositeActor C D
  let p : C × Dᴹᵒᵖ := (c, mop (𝟙_ D))
  let q : C × Dᴹᵒᵖ := (𝟙_ C, mop d)
  let a := (αₗ (F.obj p).unop (F.obj q).unop m).inv
  let b := (δ (twistedOppositeActor C D) p q).unop
  let e := (F.map (Prod.productActorExchange c (mop d)).hom).unop
  let k := (μ (twistedOppositeActor C D) q p).unop
  let z := (αₗ (F.obj q).unop (F.obj p).unop m).hom
  change ((a ≫ b ⊵ₗ m) ≫ e ⊵ₗ m) ≫ (k ⊵ₗ m ≫ z) =
    a ≫ (b ≫ e ≫ k) ⊵ₗ m ≫ z
  simp only [comp_actionHomLeft, Category.assoc]

/-- After removing the unit factors from the two literal restrictions, the mixed comparison
is the opposite of the original mixed hom at the two left duals. The two vertical maps are
the inverse unit normalizations on the original category. -/
theorem twistedOpposite_mixed_normalized (c : C) (d : D) (m : M) :
    letI := twistedOpposite C D M
    let f := Prod.mkHom (TauCeti.leftDualUnitIso D).inv (𝟙 (mop (ᘁc)))
    let g := Prod.mkHom (𝟙 (ᘁd : D)) (TauCeti.leftDualUnitIso C).inv.mop
    (f ⊙ₗₘ g ⊙ₗₘ 𝟙 m) ≫ ((productActionCommute Mᵒᵖ c (mop d)).hom.app (op m)).unop =
      (productActionCommute M (ᘁd : D) (mop (ᘁc))).hom.app m ≫ (g ⊙ₗₘ f ⊙ₗₘ 𝟙 m) := by
  let : MonoidalLeftAction (C × Dᴹᵒᵖ) Mᵒᵖ := twistedOpposite C D M
  let F : C × Dᴹᵒᵖ ⥤ (D × Cᴹᵒᵖ)ᵒᵖ := twistedOppositeActor C D
  let p : C × Dᴹᵒᵖ := (c, mop (𝟙_ D))
  let q : C × Dᴹᵒᵖ := (𝟙_ C, mop d)
  let f : (𝟙_ D, mop (ᘁc)) ⟶ unop (F.obj p) :=
    Prod.mkHom (TauCeti.leftDualUnitIso D).inv (𝟙 _)
  let g : ((ᘁd : D), 𝟙_ Cᴹᵒᵖ) ⟶ unop (F.obj q) :=
    Prod.mkHom (𝟙 _) (TauCeti.leftDualUnitIso C).inv.mop
  have h₁ := actionAssocIso_inv_naturality f g (𝟙 m)
  have h₂ := actionAssocIso_hom_naturality g f (𝟙 m)
  simp only [actionHom_id] at h₁ h₂
  change (f ⊙ₗₘ g ⊙ₗₘ 𝟙 m) ≫ _ = _ ≫ (g ⊙ₗₘ f ⊙ₗₘ 𝟙 m)
  rw [twistedOpposite_mixed_unop C D, productActionCommute_hom_app]
  simp only [Category.assoc, actionHom_id]
  erw [reassoc_of% h₁, ← h₂]
  erw [← comp_actionHomLeft_assoc, ← comp_actionHomLeft_assoc]
  erw [twistedActor_exchange C D c d]
  rfl

/-- The twice-twisted action on the double categorical opposite. -/
@[expose, instance_reducible] noncomputable def twiceTwisted :
    MonoidalLeftAction (D × Cᴹᵒᵖ) Mᵒᵖᵒᵖ :=
  letI := twistedOpposite C D M
  twistedOpposite D C Mᵒᵖ

/-- Two twists act through the double left dual of each actor. -/
theorem twiceTwisted_actionObj (X : D × Cᴹᵒᵖ) (m : M) :
    letI := twiceTwisted C D M
    X ⊙ₗ op (op m) = op (op ((twiceTwistedActor C D).obj X ⊙ₗ m)) := rfl

/-- Transport through the double opposite acts on actor maps by the double left mates. -/
theorem twiceTwisted_actionHomLeft {X Y : D × Cᴹᵒᵖ} (f : X ⟶ Y) (m : M) :
    letI := twiceTwisted C D M
    f ⊵ₗ op (op m) = (((twiceTwistedActor C D).map f) ⊵ₗ m).op.op := rfl

/-- Transport through the double opposite recovers the forward module morphism. -/
theorem twiceTwisted_actionHomRight (X : D × Cᴹᵒᵖ) {m m' : M} (h : m ⟶ m') :
    letI := twiceTwisted C D M
    X ⊴ₗ h.op.op = ((twiceTwistedActor C D).obj X ⊴ₗ h).op.op := rfl

private theorem twiceTwistedActor_δ_unop (X Y : D × Cᴹᵒᵖ) :
    δ (twiceTwistedActor C D) X Y =
      ((twistedOppositeActor C D).map (δ (twistedOppositeActor D C) X Y).unop).unop ≫
      (μ (twistedOppositeActor C D) (unop ((twistedOppositeActor D C).obj X))
        (unop ((twistedOppositeActor D C).obj Y))).unop := by
  change δ (twistedOppositeActor D C ⋙ (twistedOppositeActor C D).op ⋙
    unopUnop (D × Cᴹᵒᵖ)) X Y = _
  rw [comp_δ, comp_δ]
  erw [Category.comp_id]
  rfl

/-- The twice-twisted associator is the associator of the pulled-back action. -/
theorem twiceTwisted_actionAssocIso_hom (X Y : D × Cᴹᵒᵖ) (m : M) :
    letI := twiceTwisted C D M
    (αₗ X Y (op (op m))).hom =
      ((δ (twiceTwistedActor C D) X Y ⊵ₗ m) ≫
        (αₗ ((twiceTwistedActor C D).obj X) ((twiceTwistedActor C D).obj Y) m).hom).op.op := by
  let : MonoidalLeftAction (D × Cᴹᵒᵖ) Mᵒᵖᵒᵖ := twiceTwisted C D M
  let F := twistedOppositeActor C D
  let G := twistedOppositeActor D C
  let a := (μ (twistedOppositeActor C D) (G.obj X).unop (G.obj Y).unop).unop
  let b := (F.map (δ (twistedOppositeActor D C) X Y).unop).unop
  let z := (αₗ ((twiceTwistedActor C D).obj X) ((twiceTwistedActor C D).obj Y) m).hom
  change ((b ⊵ₗ m) ≫ (a ⊵ₗ m) ≫ z).op.op = _
  rw [twiceTwistedActor_δ_unop C D]
  change (b ⊵ₗ m ≫ a ⊵ₗ m ≫ z).op.op = ((b ≫ a) ⊵ₗ m ≫ z).op.op
  exact congrArg (fun f => f.op.op) (comp_actionHomLeft_assoc b a m z).symm

private theorem twiceTwistedActor_η_unop :
    η (twiceTwistedActor C D) =
      ((twistedOppositeActor C D).map (η (twistedOppositeActor D C)).unop).unop ≫
      (ε (twistedOppositeActor C D)).unop := by
  change η (twistedOppositeActor D C ⋙ (twistedOppositeActor C D).op ⋙
    unopUnop (D × Cᴹᵒᵖ)) = _
  rw [comp_η, comp_η]
  erw [Category.comp_id]
  rfl

/-- The twice-twisted unit is the unit of the pulled-back action. -/
theorem twiceTwisted_actionUnitIso_hom (m : M) :
    letI := twiceTwisted C D M
    (λₗ[D × Cᴹᵒᵖ] (op (op m))).hom =
      ((η (twiceTwistedActor C D) ⊵ₗ m) ≫ (λₗ[D × Cᴹᵒᵖ] m).hom).op.op := by
  let : MonoidalLeftAction (D × Cᴹᵒᵖ) Mᵒᵖᵒᵖ := twiceTwisted C D M
  let a := (ε (twistedOppositeActor C D)).unop
  let b := ((twistedOppositeActor C D).map (η (twistedOppositeActor D C)).unop).unop
  change ((b ⊵ₗ m) ≫ (a ⊵ₗ m) ≫ (λₗ[D × Cᴹᵒᵖ] m).hom).op.op = _
  rw [twiceTwistedActor_η_unop C D]
  change (b ⊵ₗ m ≫ a ⊵ₗ m ≫ (λₗ[D × Cᴹᵒᵖ] m).hom).op.op =
    ((b ≫ a) ⊵ₗ m ≫ (λₗ[D × Cᴹᵒᵖ] m).hom).op.op
  rw [comp_actionHomLeft_assoc]

private theorem twistedOpposite_left_map {X Y : C} (f : X ⟶ Y) (m : M) :
    letI := twistedOpposite C D M
    letI := productFirstLeftAction C Dᴹᵒᵖ Mᵒᵖ
    let B := Prod.sectR (LeftRigidCategory.leftDual (𝟙_ D)).leftDual Cᴹᵒᵖ ⋙
      actionRight (D × Cᴹᵒᵖ) m
    (actionRight C (op m)).map f = (B.map (ᘁf).mop).op := by
  have h := twistedOpposite_left_hom C D M f (𝟙 m)
  simp only [op_id, actionHom_id] at h
  exact h

private theorem twistedOpposite_right_map {X Y : D} (g : X ⟶ Y) (m : M) :
    letI := twistedOpposite C D M
    letI := productSecondRightAction C D Mᵒᵖ
    let B := Prod.sectL D (mop (LeftRigidCategory.leftDual (𝟙_ C)).leftDual) ⋙
      actionRight (D × Cᴹᵒᵖ) m
    (MonoidalRightAction.actionLeft D (op m)).map g = (B.map (ᘁg)).op := by
  have h := twistedOpposite_right_hom C D M g (𝟙 m)
  simp only [op_id, MonoidalRightAction.id_actionHom, actionHom_id] at h
  exact h

section Additive

open MonoidalPreadditive

variable [Preadditive C] [MonoidalPreadditive C]

private theorem leftMate_add {X Y : C} (f g : X ⟶ Y) :
    (ᘁ(f + g)) = (ᘁf) + (ᘁg) := by
  apply ExactPairing.leftDualHom_ext (Y := X)
  rw [leftAdjointMate_comp_evaluation]
  simp only [whiskerLeft_add, Preadditive.add_comp, leftAdjointMate_comp_evaluation,
    add_whiskerRight]

end Additive

section AdditiveActions

variable [Preadditive M]

/-- The module-variable functor of the twisted action preserves addition. -/
theorem twistedOpposite_module_additive (c : C) (d : D)
    [(actionLeft M ((ᘁd, mop (ᘁc)) : D × Cᴹᵒᵖ)).Additive] :
    letI := twistedOpposite C D M
    (actionLeft Mᵒᵖ ((c, mop d) : C × Dᴹᵒᵖ)).Additive := by
  let B := actionLeft M ((ᘁd, mop (ᘁc)) : D × Cᴹᵒᵖ)
  constructor
  intro X Y f g
  change (B.map (f.unop + g.unop)).op = (B.map f.unop + B.map g.unop).op
  rw [Functor.map_add]

/-- The left actor partial functor preserves addition when its original counterpart does. -/
theorem twistedOpposite_left_additive [Preadditive C] [MonoidalPreadditive C] (m : M)
    [(Prod.sectR (LeftRigidCategory.leftDual (𝟙_ D)).leftDual Cᴹᵒᵖ ⋙
      actionRight (D × Cᴹᵒᵖ) m).Additive] :
    letI := twistedOpposite C D M
    letI := productFirstLeftAction C Dᴹᵒᵖ Mᵒᵖ
    (actionRight C (op m)).Additive := by
  let : MonoidalLeftAction (C × Dᴹᵒᵖ) Mᵒᵖ := twistedOpposite C D M
  let : MonoidalLeftAction C Mᵒᵖ := productFirstLeftAction C Dᴹᵒᵖ Mᵒᵖ
  let B := Prod.sectR (LeftRigidCategory.leftDual (𝟙_ D)).leftDual Cᴹᵒᵖ ⋙
    actionRight (D × Cᴹᵒᵖ) m
  constructor
  intro X Y f g
  have map_eq (h : X ⟶ Y) := twistedOpposite_left_map C D M h m
  rw [map_eq, map_eq, map_eq, leftMate_add]
  change (B.map ((ᘁf).mop + (ᘁg).mop)).op = (B.map (ᘁf).mop + B.map (ᘁg).mop).op
  rw [Functor.map_add]

/-- The right actor partial functor preserves addition when its original counterpart does. -/
theorem twistedOpposite_right_additive [Preadditive D] [MonoidalPreadditive D] (m : M)
    [(Prod.sectL D (mop (LeftRigidCategory.leftDual (𝟙_ C)).leftDual) ⋙
      actionRight (D × Cᴹᵒᵖ) m).Additive] :
    letI := twistedOpposite C D M
    letI := productSecondRightAction C D Mᵒᵖ
    (MonoidalRightAction.actionLeft D (op m)).Additive := by
  let : MonoidalLeftAction (C × Dᴹᵒᵖ) Mᵒᵖ := twistedOpposite C D M
  let : MonoidalRightAction D Mᵒᵖ := productSecondRightAction C D Mᵒᵖ
  let B := Prod.sectL D (mop (LeftRigidCategory.leftDual (𝟙_ C)).leftDual) ⋙
    actionRight (D × Cᴹᵒᵖ) m
  constructor
  intro X Y f g
  have map_eq (h : X ⟶ Y) := twistedOpposite_right_map C D M h m
  rw [map_eq, map_eq, map_eq, leftMate_add]
  change (B.map ((ᘁf) + (ᘁg))).op = (B.map (ᘁf) + B.map (ᘁg)).op
  rw [Functor.map_add]

end AdditiveActions

section LinearModule

variable {R : Type*} [Semiring R] [Preadditive M] [Linear R M]

/-- The twisted module-variable functor preserves scalars whenever the original one does. -/
theorem twistedOpposite_module_linear (c : C) (d : D)
    [(actionLeft M ((ᘁd, mop (ᘁc)) : D × Cᴹᵒᵖ)).Linear R] :
    letI := twistedOpposite C D M
    (actionLeft Mᵒᵖ ((c, mop d) : C × Dᴹᵒᵖ)).Linear R := by
  let : MonoidalLeftAction (C × Dᴹᵒᵖ) Mᵒᵖ := twistedOpposite C D M
  let B := actionLeft M ((ᘁd, mop (ᘁc)) : D × Cᴹᵒᵖ)
  constructor
  intro X Y f r
  change (B.map (r • f.unop)).op = (r • B.map f.unop).op
  rw [Functor.map_smul]

end LinearModule

section Linear

variable {R : Type*} [Semiring R]
  [Preadditive C] [Linear R C] [MonoidalPreadditive C] [MonoidalLinear R C]

private theorem leftMate_smul {X Y : C} (r : R) (f : X ⟶ Y) :
    (ᘁ(r • f)) = r • (ᘁf) := by
  apply ExactPairing.leftDualHom_ext (Y := X)
  rw [leftAdjointMate_comp_evaluation]
  simp only [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    leftAdjointMate_comp_evaluation, MonoidalLinear.smul_whiskerRight]

variable [Preadditive D] [Linear R D] [MonoidalPreadditive D] [MonoidalLinear R D]
  [Preadditive M] [Linear R M]

omit [Preadditive D] [Linear R D] [MonoidalPreadditive D] [MonoidalLinear R D] in
/-- The literal twisted left actor functor is linear if the old right actor partial functor
at the dual D unit is linear. -/
theorem twistedOpposite_left_linear (m : M)
    [(Prod.sectR (LeftRigidCategory.leftDual (𝟙_ D)).leftDual Cᴹᵒᵖ ⋙
      actionRight (D × Cᴹᵒᵖ) m).Linear R] :
    letI := twistedOpposite C D M
    letI := productFirstLeftAction C Dᴹᵒᵖ Mᵒᵖ
    (actionRight C (op m)).Linear R := by
  let : MonoidalLeftAction (C × Dᴹᵒᵖ) Mᵒᵖ := twistedOpposite C D M
  let : MonoidalLeftAction C Mᵒᵖ := productFirstLeftAction C Dᴹᵒᵖ Mᵒᵖ
  let B := Prod.sectR (LeftRigidCategory.leftDual (𝟙_ D)).leftDual Cᴹᵒᵖ ⋙
    actionRight (D × Cᴹᵒᵖ) m
  constructor
  intro X Y f r
  have map_eq (g : X ⟶ Y) := twistedOpposite_left_map C D M g m
  rw [map_eq, map_eq, leftMate_smul]
  change (B.map (r • (ᘁf).mop)).op = (r • B.map (ᘁf).mop).op
  rw [Functor.map_smul]

omit [Preadditive C] [Linear R C] [MonoidalPreadditive C] [MonoidalLinear R C] in
/-- The literal twisted right actor functor is linear if the old left actor partial functor
at the dual C unit is linear. -/
theorem twistedOpposite_right_linear (m : M)
    [(Prod.sectL D (mop (LeftRigidCategory.leftDual (𝟙_ C)).leftDual) ⋙
      actionRight (D × Cᴹᵒᵖ) m).Linear R] :
    letI := twistedOpposite C D M
    letI := productSecondRightAction C D Mᵒᵖ
    (MonoidalRightAction.actionLeft D (op m)).Linear R := by
  let : MonoidalLeftAction (C × Dᴹᵒᵖ) Mᵒᵖ := twistedOpposite C D M
  let : MonoidalRightAction D Mᵒᵖ := productSecondRightAction C D Mᵒᵖ
  let B := Prod.sectL D (mop (LeftRigidCategory.leftDual (𝟙_ C)).leftDual) ⋙
    actionRight (D × Cᴹᵒᵖ) m
  constructor
  intro X Y f r
  have map_eq (g : X ⟶ Y) := twistedOpposite_right_map C D M g m
  rw [map_eq, map_eq, leftMate_smul]
  change (B.map (r • (ᘁf))).op = (r • B.map (ᘁf)).op
  rw [Functor.map_smul]

end Linear

end CategoryTheory.MonoidalCategory.MonoidalLeftAction
