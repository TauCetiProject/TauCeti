/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplexCategory.Augmented
public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving
public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Freely adjoining a bottom vertex to a finite ordinal

Adjoining a new least vertex gives a functor from the augmented simplex category
to the category of bottom-preserving simplex maps. It is left adjoint to the
forgetful functor. The hom equivalence restricts a bottom-preserving map to the
old vertices; its inverse extends an arbitrary monotone map by sending the new
bottom vertex to zero.

The unit inserts a bottom vertex, and the counit identifies the new bottom with
the old one. Thus this adjunction is a concrete finite-ordinal model of the
generating adjunction of the walking adjunction. In particular, repeated
application of its monad to the empty ordinal gives the ordinals of every finite
cardinality, including zero.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory of
  monads*, Advances in Mathematics **286** (2016), §3.3.
-/

public section

open CategoryTheory Simplicial
open SimplexCategory

namespace TauCeti.AugmentedSimplexCategory

open _root_.AugmentedSimplexCategory TauCeti.SimplexCategory

/-- Freely adjoin a bottom vertex to a finite ordinal. Its body is exposed so
the cardinalities indexing the underlying order maps compute. -/
@[expose]
def adjoinBot : AugmentedSimplexCategory ⥤ BotPreserving where
  obj X := BotPreserving.mk X.card
  map f := BotPreserving.homMk (Hom.mk {
    toFun := Fin.cases 0 (fun i ↦ (toOrderHom f i).succ)
    monotone' := by
      intro i j hij
      induction i using Fin.cases with
      | zero => exact Fin.zero_le _
      | succ i =>
        induction j using Fin.cases with
        | zero => exact (Fin.succ_ne_zero i (le_antisymm hij (Fin.zero_le _))).elim
        | succ j => exact Fin.succ_le_succ_iff.mpr ((toOrderHom f).monotone
            (Fin.succ_le_succ_iff.mp hij)) }) rfl
  map_id X := by
    apply BotPreserving.hom_ext'
    ext i : 2
    induction i using Fin.cases <;> simp [toOrderHom_id]
  map_comp f g := by
    apply BotPreserving.hom_ext'
    ext i : 2
    induction i using Fin.cases <;> simp [toOrderHom_comp]

@[simp]
theorem _root_.AugmentedSimplexCategory.adjoinBot_obj (X : AugmentedSimplexCategory) :
    adjoinBot.obj X = BotPreserving.mk X.card := (rfl)

/-- Adjoining a bottom vertex bijects augmented ordinals with nonempty pointed ordinals. -/
theorem adjoinBot_obj_bijective : Function.Bijective adjoinBot.obj := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun Z : BotPreserving ↦ ofCard Z.obj.len, ?_, ?_⟩
  · intro X
    simpa only [adjoinBot_obj] using ofCard_card X
  · rintro ⟨⟨n⟩⟩
    exact congrArg BotPreserving.mk (card_ofCard n)

@[simp]
theorem adjoinBot_map_succ {X Y : AugmentedSimplexCategory} (f : X ⟶ Y)
    (i : Fin X.card) :
    (adjoinBot.map f).hom.toOrderHom i.succ = (toOrderHom f i).succ := (rfl)

/-- Adjoining a bottom vertex shifts the index of a nonempty coface by one. -/
@[simp]
theorem adjoinBot_map_δ {n : ℕ} (i : Fin (n + 2)) :
    adjoinBot.map (X := .of ⦋n⦌) (Y := .of ⦋n + 1⦌) (SimplexCategory.δ i) =
      BotPreserving.δ i := by
  apply BotPreserving.hom_ext'
  ext j : 2
  induction j using Fin.cases with
  | zero =>
    exact (BotPreserving.hom_toOrderHom_zero _).trans
      (BotPreserving.hom_toOrderHom_zero (BotPreserving.δ i)).symm
  | succ j =>
    refine (adjoinBot_map_succ (X := .of ⦋n⦌) (Y := .of ⦋n + 1⦌)
      (SimplexCategory.δ i) j).trans ?_
    rw [BotPreserving.δ_hom]
    -- `δ` acts on vertices by `Fin.succAbove` after unwrapping `WithInitial.down`.
    have h₁ : toOrderHom (X := .of ⦋n⦌) (Y := .of ⦋n + 1⦌) (SimplexCategory.δ i) j =
        i.succAbove j := by
      rw [toOrderHom_of]; rfl
    have h₂ : (SimplexCategory.δ i.succ).toOrderHom j.succ = i.succ.succAbove j.succ := rfl
    exact (congrArg Fin.succ h₁).trans ((Fin.succ_succAbove_succ i j).symm.trans h₂.symm)

/-- Adjoining a bottom vertex shifts the index of a nonempty codegeneracy by one. -/
@[simp]
theorem adjoinBot_map_σ {n : ℕ} (i : Fin (n + 1)) :
    adjoinBot.map (X := .of ⦋n + 1⦌) (Y := .of ⦋n⦌) (SimplexCategory.σ i) =
      BotPreserving.σ i.succ := by
  apply BotPreserving.hom_ext'
  ext j : 2
  induction j using Fin.cases with
  | zero =>
    exact (BotPreserving.hom_toOrderHom_zero _).trans
      (BotPreserving.hom_toOrderHom_zero (BotPreserving.σ i.succ)).symm
  | succ j =>
    refine (adjoinBot_map_succ (X := .of ⦋n + 1⦌) (Y := .of ⦋n⦌)
      (SimplexCategory.σ i) j).trans ?_
    rw [BotPreserving.σ_hom]
    -- `σ` acts on vertices by `Fin.predAbove` after unwrapping `WithInitial.down`.
    have h₁ : toOrderHom (X := .of ⦋n + 1⦌) (Y := .of ⦋n⦌) (SimplexCategory.σ i) j =
        i.predAbove j := by
      rw [toOrderHom_of]; rfl
    have h₂ : (SimplexCategory.σ i.succ).toOrderHom j.succ = i.succ.predAbove j.succ := rfl
    exact (congrArg Fin.succ h₁).trans ((Fin.succ_predAbove_succ i j).symm.trans h₂.symm)

/-- Forget the condition that a simplex map preserves its least vertex. Its body is
exposed so underlying ordinals compute in dependent morphism types. -/
@[expose]
def forgetBot : BotPreserving ⥤ AugmentedSimplexCategory :=
  wideSubcategoryInclusion _ ⋙ inclusion

/-- Forgetting bottom preservation does not identify distinct maps. -/
instance : forgetBot.Faithful :=
  inferInstanceAs (wideSubcategoryInclusion _ ⋙ inclusion).Faithful

@[simp]
theorem forgetBot_obj (X : BotPreserving) : forgetBot.obj X = .of X.obj := (rfl)

@[simp]
theorem forgetBot_map_toOrderHom {X Y : BotPreserving} (f : X ⟶ Y) :
    toOrderHom (forgetBot.map f) = f.hom.toOrderHom :=
  toOrderHom_inclusion_map f.hom

/-- Forgetting bottom preservation sends a restricted coface to the shifted simplex coface. -/
@[simp]
theorem forgetBot_map_δ {n : ℕ} (i : Fin (n + 1)) :
    forgetBot.map (BotPreserving.δ i) = inclusion.map (SimplexCategory.δ i.succ) :=
  congrArg inclusion.map (BotPreserving.δ_hom i)

/-- Forgetting bottom preservation sends a restricted codegeneracy to the simplex codegeneracy. -/
@[simp]
theorem forgetBot_map_σ {n : ℕ} (i : Fin (n + 1)) :
    forgetBot.map (BotPreserving.σ i) = inclusion.map (SimplexCategory.σ i) :=
  congrArg inclusion.map (BotPreserving.σ_hom i)

/-- Adjoining and then forgetting a bottom vertex shifts a coface by one. -/
theorem adjoinBot_forgetBot_map_δ {n : ℕ} (i : Fin (n + 2)) :
    (adjoinBot ⋙ forgetBot).map (X := .of ⦋n⦌) (Y := .of ⦋n + 1⦌)
      (SimplexCategory.δ i) = inclusion.map (SimplexCategory.δ i.succ) := by
  dsimp only [Functor.comp_map]
  rw [adjoinBot_map_δ]
  -- Forgetting bottom preservation applies inclusion to the underlying simplex map.
  exact congrArg inclusion.map (BotPreserving.δ_hom i)

/-- Adjoining and then forgetting a bottom vertex shifts a codegeneracy by one. -/
theorem adjoinBot_forgetBot_map_σ {n : ℕ} (i : Fin (n + 1)) :
    (adjoinBot ⋙ forgetBot).map (X := .of ⦋n + 1⦌) (Y := .of ⦋n⦌)
      (SimplexCategory.σ i) = inclusion.map (SimplexCategory.σ i.succ) := by
  dsimp only [Functor.comp_map]
  rw [adjoinBot_map_σ]
  -- Forgetting bottom preservation applies inclusion to the underlying simplex map.
  exact congrArg inclusion.map (BotPreserving.σ_hom i.succ)

private def _root_.AugmentedSimplexCategory.unitApp : (X : AugmentedSimplexCategory) →
    X ⟶ forgetBot.obj (adjoinBot.obj X)
  | .star => WithInitial.starInitial.to _
  | .of X => Hom.mk (Fin.succOrderEmb (X.len + 1)).toOrderHom

private theorem _root_.AugmentedSimplexCategory.unitApp_apply
    (X : AugmentedSimplexCategory) (i : Fin X.card) :
    toOrderHom (unitApp X) i = i.succ := by
  cases X with
  | star => exact i.elim0
  | of X =>
    exact congrArg (fun g ↦ g i) (toOrderHom_of (unitApp (.of X)))

private def counitApp (Y : BotPreserving) : adjoinBot.obj (forgetBot.obj Y) ⟶ Y :=
  BotPreserving.σ (n := Y.obj.len) 0

private theorem counitApp_succ (Y : BotPreserving) (i : Fin (Y.obj.len + 1)) :
    (counitApp Y).hom.toOrderHom i.succ = i := by
  dsimp only [counitApp]
  rw [BotPreserving.σ_hom]
  exact Fin.predAbove_zero_succ

/-- The natural inclusion into the ordinal with a new bottom vertex. -/
private def adjoinBotUnit : 𝟭 AugmentedSimplexCategory ⟶ adjoinBot ⋙ forgetBot where
  app := unitApp
  naturality {X Y} f := by
    apply _root_.AugmentedSimplexCategory.hom_ext
    ext i : 2
    simp only [Functor.id_map, Functor.comp_map, toOrderHom_comp,
      forgetBot_map_toOrderHom]
    exact (unitApp_apply Y (toOrderHom f i)).trans
      ((adjoinBot_map_succ f i).symm.trans
        (congrArg (adjoinBot.map f).hom.toOrderHom (unitApp_apply X i).symm))

/-- The natural collapse identifying the newly adjoined bottom with the old bottom. -/
private def adjoinBotCounit : forgetBot ⋙ adjoinBot ⟶ 𝟭 BotPreserving where
  app := counitApp
  naturality {X Y} f := by
    apply BotPreserving.hom_ext'
    ext i : 2
    simp only [Functor.comp_map, Functor.id_map, WideSubcategory.comp_def,
      comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
    induction i using Fin.cases with
    | zero => simp only [BotPreserving.hom_toOrderHom_zero]
    | succ i =>
      have h₁ := (adjoinBot_map_succ (forgetBot.map f) i).trans
        (congrArg Fin.succ (congrArg (fun g ↦ g i) (forgetBot_map_toOrderHom f)))
      exact (congrArg (counitApp Y).hom.toOrderHom h₁).trans
        ((counitApp_succ Y (f.hom.toOrderHom i)).trans
          (congrArg f.hom.toOrderHom (counitApp_succ X i).symm))

/-- Freely adjoining a bottom vertex is left adjoint to forgetting it. -/
def adjoinBotAdjunction : adjoinBot ⊣ forgetBot :=
  Adjunction.mkOfUnitCounit {
    unit := adjoinBotUnit
    counit := adjoinBotCounit
    left_triangle := by
      apply NatTrans.ext
      funext X
      simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
        Functor.associator_hom_app, Category.id_comp]
      apply BotPreserving.hom_ext'
      ext i : 2
      simp only [WideSubcategory.comp_def, comp_toOrderHom, OrderHom.comp_coe,
        Function.comp_apply]
      induction i using Fin.cases with
      | zero =>
        exact (BotPreserving.hom_toOrderHom_zero _).trans
          (BotPreserving.hom_toOrderHom_zero _).symm
      | succ i =>
        dsimp only [adjoinBotUnit, adjoinBotCounit]
        have h₁ := (adjoinBot_map_succ (unitApp X) i).trans
          (congrArg Fin.succ (unitApp_apply X i))
        exact (congrArg (counitApp (adjoinBot.obj X)).hom.toOrderHom h₁).trans
          (counitApp_succ (adjoinBot.obj X) i.succ)
    right_triangle := by
      apply NatTrans.ext
      funext X
      simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
        Functor.associator_inv_app, Category.id_comp]
      apply _root_.AugmentedSimplexCategory.hom_ext
      ext i : 2
      simp only [toOrderHom_comp, forgetBot_map_toOrderHom]
      dsimp only [adjoinBotUnit, adjoinBotCounit]
      exact (congrArg (counitApp X).hom.toOrderHom (unitApp_apply (forgetBot.obj X) i)).trans
        ((counitApp_succ X i).trans
          (congrArg (fun g ↦ g i) (toOrderHom_id (forgetBot.obj X))).symm) }

/-- The unit embeds each old vertex immediately above the new bottom. -/
@[simp]
theorem _root_.AugmentedSimplexCategory.adjoinBotAdjunction_unit_app
    (X : AugmentedSimplexCategory) (i : Fin X.card) :
    toOrderHom (X := X) (Y := forgetBot.obj (adjoinBot.obj X))
      (adjoinBotAdjunction.unit.app X) i = i.succ :=
  unitApp_apply X i

/-- The counit fixes the old vertices, undoing their successor indexing. -/
@[simp]
theorem adjoinBotAdjunction_counit_app_succ (Y : BotPreserving)
    (i : Fin (Y.obj.len + 1)) :
    (adjoinBotAdjunction.counit.app Y).hom.toOrderHom i.succ = i :=
  counitApp_succ Y i

/-- Restriction along the unit simply removes the newly adjoined bottom vertex. -/
@[simp]
theorem _root_.AugmentedSimplexCategory.adjoinBotAdjunction_homEquiv_apply
    (X : AugmentedSimplexCategory)
    (Y : BotPreserving) (f : adjoinBot.obj X ⟶ Y) (i : Fin X.card) :
    toOrderHom (adjoinBotAdjunction.homEquiv X Y f) i = f.hom.toOrderHom i.succ := by
  rw [Adjunction.homEquiv_unit, toOrderHom_comp, forgetBot_map_toOrderHom]
  exact congrArg f.hom.toOrderHom (adjoinBotAdjunction_unit_app X i)

/-- On old vertices the inverse hom equivalence is the original monotone map. -/
@[simp]
theorem _root_.AugmentedSimplexCategory.adjoinBotAdjunction_homEquiv_symm_apply_succ
    (X : AugmentedSimplexCategory)
    (Y : BotPreserving) (f : X ⟶ forgetBot.obj Y) (i : Fin X.card) :
    ((adjoinBotAdjunction.homEquiv X Y).symm f).hom.toOrderHom i.succ = toOrderHom f i := by
  rw [Adjunction.homEquiv_counit, WideSubcategory.comp_def, comp_toOrderHom]
  exact (congrArg (adjoinBotAdjunction.counit.app Y).hom.toOrderHom (adjoinBot_map_succ f i)).trans
    (adjoinBotAdjunction_counit_app_succ Y (toOrderHom f i))

/-- On a nonempty ordinal, the unit is the initial coface. -/
@[simp]
theorem adjoinBotAdjunction_unit_app_of (n : ℕ) :
    adjoinBotAdjunction.unit.app (.of ⦋n⦌) = inclusion.map (SimplexCategory.δ 0) := by
  apply _root_.AugmentedSimplexCategory.hom_ext
  ext i : 2
  refine (adjoinBotAdjunction_unit_app (.of ⦋n⦌) i).trans ?_
  have h : toOrderHom (inclusion.map (SimplexCategory.δ (0 : Fin (n + 2)))) i = i.succ := by
    rw [toOrderHom_inclusion_map]
    exact congrFun Fin.succAbove_zero i
  exact h.symm

/-- Applying the bottom monad to the unit at the empty ordinal gives the final coface. -/
theorem adjoinBot_forgetBot_map_unit_app_star :
    (adjoinBot ⋙ forgetBot).map (adjoinBotAdjunction.unit.app .star) =
      inclusion.map (SimplexCategory.δ (1 : Fin 2)) := by
  apply _root_.AugmentedSimplexCategory.hom_ext
  ext i : 2
  fin_cases i
  simp only [Functor.comp_map, forgetBot_map_toOrderHom]
  have hr : toOrderHom (inclusion.map (SimplexCategory.δ (1 : Fin 2))) (0 : Fin 1) = (0 : Fin 2) :=
    (congrArg (fun g ↦ g (0 : Fin 1)) (toOrderHom_inclusion_map (SimplexCategory.δ (1 : Fin 2))))
  exact (BotPreserving.hom_toOrderHom_zero
    (adjoinBot.map (adjoinBotAdjunction.unit.app .star))).trans hr.symm

/-- The counit is the first degeneracy, identifying the first two vertices. -/
@[simp]
theorem adjoinBotAdjunction_counit_app_mk (n : ℕ) :
    adjoinBotAdjunction.counit.app (BotPreserving.mk n) = BotPreserving.σ 0 := (rfl)

/-- Iterating the monad on the empty ordinal gives the ordinal with `n` elements. -/
@[simp]
theorem iterate_adjoinBot_forgetBot_obj_star (n : ℕ) :
    ((adjoinBot ⋙ forgetBot).obj)^[n] .star = ofCard n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    cases n <;> rfl

/-- The two unit insertions into a one-element ordinal are distinct. -/
theorem adjoinBotAdjunction_unit_app_ne_map_unit :
    adjoinBotAdjunction.unit.app ((adjoinBot ⋙ forgetBot).obj .star) ≠
      (adjoinBot ⋙ forgetBot).map (adjoinBotAdjunction.unit.app .star) := by
  intro h
  have hi := congrArg
    (fun f : (.of ⦋0⦌ : AugmentedSimplexCategory) ⟶ .of ⦋1⦌ ↦ toOrderHom f (0 : Fin 1)) h
  have hl : toOrderHom (adjoinBotAdjunction.unit.app (.of ⦋0⦌)) (0 : Fin 1) = (0 : Fin 1).succ :=
    adjoinBotAdjunction_unit_app (.of ⦋0⦌) (0 : Fin 1)
  have hr : toOrderHom ((adjoinBot ⋙ forgetBot).map (adjoinBotAdjunction.unit.app .star))
      (0 : Fin 1) = (0 : Fin 2) := by
    rw [Functor.comp_map, forgetBot_map_toOrderHom]
    exact BotPreserving.hom_toOrderHom_zero (adjoinBot.map (adjoinBotAdjunction.unit.app .star))
  exact (by decide : (0 : Fin 1).succ ≠ (0 : Fin 2)) (hl.symm.trans (hi.trans hr))

end TauCeti.AugmentedSimplexCategory
