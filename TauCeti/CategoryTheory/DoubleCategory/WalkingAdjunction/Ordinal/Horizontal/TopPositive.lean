/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.TopOrdinal
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.BotAction
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.BotLeft
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.Horizontal
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Generation
public import Mathlib.CategoryTheory.Functor.Currying

/-!
# Horizontal composition of mixed and positive walking-adjunction cells

Prepending the generating left adjoint `f` to a path from `minus` to `plus`
forgets preservation of the greatest vertex in its top-preserving ordinal
interpretation. Consequently, horizontal composition of a mixed cell from
`minus` to `plus` with a positive endomorphism cell is top-preserving ordinal
sum in reversed factor order: the positive ordinal comes first, and the
top-preserving ordinal comes second.

This gives the equality of the full two-variable composition functor together
with both whiskering specializations and explicit boundary transports. Positive
source and target paths may be empty.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.

Reuse Robin Carlier's ordinal sum in Mathlib through its top-preserving
restriction, together with Mathlib's uncurrying of bicategorical composition.
-/

public noncomputable section

namespace TauCeti.WalkingAdjunction

open CategoryTheory CategoryTheory.Bicategory MonoidalCategory Opposite Simplicial
open TauCeti.AugmentedSimplexCategory TauCeti.SimplexCategory
open _root_.AugmentedSimplexCategory _root_.SimplexCategory
open scoped CategoryTheory.Prod

private theorem length_comp_path {a b c : WalkingAdjunction} (p : a ⟶ b) (q : b ⟶ c) :
    (p ≫ q).length = p.length + q.length :=
  Quiver.Path.length_comp p q

private theorem length_id_path (a : WalkingAdjunction) : (𝟙 a : a ⟶ a).length = 0 :=
  (rfl)

private theorem length_fg_loopPow (n : ℕ) : ((f ≫ g).loopPow n).length = 2 * n := by
  dsimp only [CategoryStruct.comp]
  simp [TauCeti.WalkingAdjunction.f, TauCeti.WalkingAdjunction.g, Nat.mul_comm]

private theorem length_gf_loopPow (n : ℕ) : ((g ≫ f).loopPow n).length = 2 * n := by
  dsimp only [CategoryStruct.comp]
  simp [TauCeti.WalkingAdjunction.f, TauCeti.WalkingAdjunction.g, Nat.mul_comm]

private theorem plusOrdinal_map_heq_of_eq {p₁ q₁ p₂ q₂ : plus ⟶ plus}
    {α₁ : p₁ ⟶ q₁} {α₂ : p₂ ⟶ q₂} (hp : p₁ = p₂) (hq : q₁ = q₂) (hα : α₁ ≍ α₂) :
    plusOrdinal.map α₁ ≍ plusOrdinal.map α₂ := by
  subst hp hq
  obtain rfl := eq_of_heq hα
  rfl

private theorem botOrdinal_map_heq_of_eq {p₁ q₁ p₂ q₂ : plus ⟶ minus}
    {α₁ : p₁ ⟶ q₁} {α₂ : p₂ ⟶ q₂} (hp : p₁ = p₂) (hq : q₁ = q₂) (hα : α₁ ≍ α₂) :
    botOrdinal.map α₁ ≍ botOrdinal.map α₂ := by
  subst hp hq
  obtain rfl := eq_of_heq hα
  rfl

/-- Prepending `f` to a path from `minus` to `plus` evaluates to the underlying
augmented ordinal of its top-preserving interpretation. -/
theorem plusOrdinal_obj_f_comp (p : minus ⟶ plus) :
    plusOrdinal.obj (f ≫ p) = inclusion.obj (topOrdinal.obj p).obj := by
  have hp : f ≫ p = (f ≫ g).loopPow (p.length / 2 + 1) := by
    apply WalkingAdjunctionQuiver.length_injective
    have hodd : p.length % 2 = 1 := p.walkingAdjunction_length_mod_two
    rw [length_comp_path, length_f, length_fg_loopPow]
    omega
  rw [hp, plusOrdinal_obj_loopPow, topOrdinal_obj_eq]
  rfl

private theorem plusOrdinal_map_unit_whiskered (a b : ℕ) :
    plusOrdinal.map (((f ≫ g).loopPow (a + 1) ◁ unit) ▷ (f ≫ g).loopPow b) ≍
      inclusion.map (TopPreserving.δ (n := a + b) ⟨b, by omega⟩).hom := by
  have hres : ((plusComonad.resolutionFace (a + b + 1) ⟨b, by omega⟩).app (op (𝟙 plus))).unop ≍
      ((plusComonad.resolutionFace (a + 1 + b) ⟨b, by omega⟩).app (op (𝟙 plus))).unop := by
    have hidx : ∀ {k₁ k₂ : ℕ}, k₁ = k₂ → {i₁ : Fin (k₁ + 1)} → {i₂ : Fin (k₂ + 1)} →
        i₁ ≍ i₂ →
        ((plusComonad.resolutionFace k₁ i₁).app (op (𝟙 plus))).unop ≍
          ((plusComonad.resolutionFace k₂ i₂).app (op (𝟙 plus))).unop := by
      rintro k₁ k₂ rfl i₁ i₂ hi
      obtain rfl := eq_of_heq hi
      rfl
    exact hidx (by omega) ((Fin.heq_ext_iff (by omega)).mpr rfl)
  have hδ : plusSimplex.map (X := .of ⦋a + b⦌) (Y := .of ⦋a + b + 1⦌)
      (_root_.SimplexCategory.δ (n := a + b) ⟨b, by omega⟩) ≍
      ((f ≫ g).loopPow (a + 1) ◁ unit) ▷ (f ≫ g).loopPow b := by
    rw [plusSimplex_map_δ]
    exact hres.trans (resolutionFace_heq_unit (a + 1) b)
  have hmap := plusOrdinal_map_heq_of_eq (by
      apply WalkingAdjunctionQuiver.length_injective
      rw [plusSimplex_obj_of]
      simp only [length_comp_path, length_id_path, length_fg_loopPow]
      omega)
    (by
      apply WalkingAdjunctionQuiver.length_injective
      rw [plusSimplex_obj_of]
      simp only [length_comp_path, length_fg_loopPow, length_f, length_g]
      omega) hδ
  have hid := Functor.congr_hom plusSimplex_comp_plusOrdinal
    (X := .of ⦋a + b⦌) (Y := .of ⦋a + b + 1⦌)
    (_root_.SimplexCategory.δ (n := a + b) ⟨b, by omega⟩)
  refine hmap.symm.trans (HEq.trans (heq_of_eq hid) ?_)
  simp only [Functor.comp_obj, Functor.id_obj, Functor.id_map, TopPreserving.δ_hom,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  have hi : (⟨b, by omega⟩ : Fin (a + b + 2)) = (⟨b, by omega⟩ : Fin (a + b + 1)).castSucc :=
    Fin.ext rfl
  rw [hi]
  rfl

private theorem botOrdinal_map_whiskerLeft_counit_cast (d : ℕ) :
    adjoinBot.map (plusOrdinal.obj ((f ≫ g).loopPow (d + 1)) ◁
        forgetBot.map (botOrdinal.map (f ◁ counit))) ≍
      adjoinBot.map (inclusion.map (tensorHomOf (𝟙 ⦋d⦌) (SimplexCategory.σ (0 : Fin 1)))) := by
  have hfg : forgetBot.map (botOrdinal.map (f ◁ counit)) ≍
      inclusion.map (SimplexCategory.σ (0 : Fin 1)) := by
    rw [botOrdinal_map_whiskerLeft_counit]
    exact heq_of_eq (congrArg inclusion.map (BotPreserving.σ_hom (0 : Fin 1)))
  have hleft : ∀ {A₁ B₁ : AugmentedSimplexCategory} {α₁ : A₁ ⟶ B₁}
      {α₂ : (.of ⦋1⦌ : AugmentedSimplexCategory) ⟶ .of ⦋0⦌},
      A₁ = .of ⦋1⦌ → B₁ = .of ⦋0⦌ → α₁ ≍ α₂ →
      adjoinBot.map (plusOrdinal.obj ((f ≫ g).loopPow (d + 1)) ◁ α₁) ≍
        adjoinBot.map ((.of ⦋d⦌ : AugmentedSimplexCategory) ◁ α₂) := by
    rintro A₁ B₁ α₁ α₂ rfl rfl hα
    obtain rfl := eq_of_heq hα
    rw [plusOrdinal_obj_loopPow, ofCard_succ]
  exact hleft rfl rfl hfg

private theorem botOrdinal_map_whiskerLeft_counit_whiskerRight_succ_succ (d : ℕ) :
    adjoinBot.map (plusOrdinal.obj ((f ≫ g).loopPow (d + 1)) ◁
        forgetBot.map (botOrdinal.map (f ◁ counit))) ≍
      BotPreserving.σ (n := d + 1 + 1) ⟨d + 1 + 1, by omega⟩ := by
  refine (botOrdinal_map_whiskerLeft_counit_cast d).trans ?_
  have hval : ∀ {X₁ Y₁ X₂ Y₂ : BotPreserving} (hX : X₁ = X₂) (_ : Y₁ = Y₂)
      {α₁ : X₁ ⟶ Y₁} {α₂ : X₂ ⟶ Y₂}, (∀ i : Fin (X₁.obj.len + 1), (α₁.hom.toOrderHom i).val =
          (α₂.hom.toOrderHom (i.cast (congrArg (fun X : BotPreserving ↦ X.obj.len + 1) hX))).val) →
      α₁ ≍ α₂ := by
    rintro X₁ Y₁ X₂ Y₂ rfl rfl α₁ α₂ h
    exact heq_of_eq (BotPreserving.hom_ext' (OrderHom.ext _ _ (funext fun i ↦ Fin.ext (h i))))
  refine hval (by apply WideSubcategory.ext; simp [Nat.add_assoc])
    (by apply WideSubcategory.ext; simp [Nat.add_assoc]) fun i ↦ ?_
  have hσ : ∀ {n : ℕ} (k : Fin (n + 1)) (x : Fin (n + 2)),
      ((SimplexCategory.σ k).toOrderHom x).val = if k.val < x.val then x.val - 1 else x.val :=
    fun k x ↦ by rw [SimplexCategory.toOrderHom_σ_apply, Fin.predAbove]
                 split_ifs with h <;> simp [Fin.lt_def] at h ⊢ <;> omega
  induction i using Fin.cases with
  | zero => erw [BotPreserving.hom_toOrderHom_zero, BotPreserving.hom_toOrderHom_zero]; rfl
  | succ i =>
    -- Unfold the wide-category wrapper on adjoinBot's codomain.
    erw [adjoinBot_map_succ, BotPreserving.σ_hom, toOrderHom_inclusion_map]
    have hi_lt : i.val < d + 3 := by have := i.isLt; simp [card_of] at this; omega
    rcases lt_or_ge i.val (d + 1) with hi | hi
    · let j : Fin (d + 1) := ⟨i.val, hi⟩
      have hj := congrArg Fin.val
        (tensorHomOf_apply_castAdd (𝟙 ⦋d⦌) (SimplexCategory.σ (0 : Fin 1)) j)
      have hstep : ((tensorHomOf (𝟙 ⦋d⦌) (SimplexCategory.σ (0 : Fin 1))).toOrderHom i).val =
          (Fin.castAdd 1 (_root_.SimplexCategory.Hom.toOrderHom (𝟙 ⦋d⦌) j)).val :=
        (congrArg (fun k ↦ ((tensorHomOf _ _).toOrderHom k).val) (Fin.ext rfl :
          (i : Fin ((tensorObjOf ⦋d⦌ ⦋0 + 1⦌).len + 1)) = (j.castAdd 2).cast
            (Nat.succ_add d (⦋0 + 1⦌.len + 1)))).trans (by simpa using hj)
      refine (congrArg Nat.succ hstep).trans ?_; erw [hσ]
      simp only [Fin.val_castAdd, SimplexCategory.id_toOrderHom, OrderHom.id_coe,
        id_eq, Fin.val_cast, Fin.val_succ, j]; split_ifs <;> omega
    · let j : Fin 2 := ⟨i.val - (d + 1), by omega⟩
      have hj := congrArg Fin.val
        (tensorHomOf_apply_natAdd (𝟙 ⦋d⦌) (SimplexCategory.σ (0 : Fin 1)) j)
      have hstep : ((tensorHomOf (𝟙 ⦋d⦌) (SimplexCategory.σ (0 : Fin 1))).toOrderHom i).val =
          (Fin.natAdd (⦋d⦌.len + 1) ((SimplexCategory.σ (0 : Fin 1)).toOrderHom j)).val :=
        (congrArg (fun k ↦ ((tensorHomOf _ _).toOrderHom k).val) (Fin.ext (by simp [j]; omega) :
          (i : Fin ((tensorObjOf ⦋d⦌ ⦋0 + 1⦌).len + 1)) = (j.natAdd (⦋d⦌.len + 1)).cast
            (Nat.succ_add d (⦋0 + 1⦌.len + 1)))).trans (by simpa using hj)
      refine (congrArg Nat.succ hstep).trans ?_
      simp only [Fin.val_natAdd, SimplexCategory.len_mk, j]; erw [hσ, hσ]
      simp only [Fin.val_cast, Fin.val_succ]; split_ifs <;> omega

private theorem botOrdinal_map_whiskerLeft_counit_whiskerRight_succ (c : ℕ) :
    botOrdinal.map ((f ◁ counit) ▷ (g ≫ f).loopPow (c + 1)) ≍
      BotPreserving.σ (n := c + 1) ⟨c + 1, by omega⟩ := by
  have hg : (g ≫ f).loopPow (c + 1) = g ≫ ((f ≫ g).loopPow c ≫ f) := by
    apply WalkingAdjunctionQuiver.length_injective
    rw [length_gf_loopPow, length_comp_path, length_comp_path, length_fg_loopPow,
      length_f, length_g]
    omega
  have hbot : botOrdinal.map ((f ◁ counit) ▷ (g ≫ f).loopPow (c + 1)) ≍
      botOrdinal.map ((f ◁ counit) ▷ (g ≫ ((f ≫ g).loopPow c ≫ f))) := by
    congr 1 <;> rw [hg]
  refine hbot.trans ?_
  rw [botOrdinal_map_whiskerRight_g_comp_comp_f]
  simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  cases c with
  | zero =>
    have hfg : forgetBot.map (botOrdinal.map (f ◁ counit)) ≍
        inclusion.map (SimplexCategory.σ (0 : Fin 1)) := by
      rw [botOrdinal_map_whiskerLeft_counit]
      exact heq_of_eq (congrArg inclusion.map (BotPreserving.σ_hom (0 : Fin 1)))
    have hleft : ∀ {A₁ B₁ : AugmentedSimplexCategory} {α₁ : A₁ ⟶ B₁}
        {α₂ : (.of ⦋1⦌ : AugmentedSimplexCategory) ⟶ .of ⦋0⦌},
        A₁ = .of ⦋1⦌ → B₁ = .of ⦋0⦌ → α₁ ≍ α₂ →
        adjoinBot.map (plusOrdinal.obj ((f ≫ g).loopPow 0) ◁ α₁) ≍ adjoinBot.map α₂ := by
      rintro A₁ B₁ α₁ α₂ rfl rfl hα
      obtain rfl := eq_of_heq hα
      rw [plusOrdinal_obj_loopPow, ofCard_zero]
      rfl
    refine (hleft rfl rfl hfg).trans ?_
    refine heq_of_eq (BotPreserving.hom_ext' (OrderHom.ext _ _ (funext fun i ↦ ?_)))
    induction i using Fin.cases with
    | zero =>
      -- Both sides preserve 0 after adjoining the bottom vertex.
      erw [BotPreserving.hom_toOrderHom_zero, BotPreserving.hom_toOrderHom_zero]
    | succ i =>
      -- Unfold the wide-category wrapper on adjoinBot's codomain.
      erw [adjoinBot_map_succ, BotPreserving.σ_hom, SimplexCategory.toOrderHom_σ_apply,
        toOrderHom_inclusion_map, SimplexCategory.toOrderHom_σ_apply]
      fin_cases i <;> rfl
  | succ d => exact botOrdinal_map_whiskerLeft_counit_whiskerRight_succ_succ d

private theorem botOrdinal_map_whiskerLeft_counit_whiskerRight (b : ℕ) :
    botOrdinal.map ((f ◁ counit) ▷ (g ≫ f).loopPow b) ≍
      BotPreserving.σ (n := b) ⟨b, by omega⟩ := by
  cases b with
  | zero =>
    have h0 : (g ≫ f).loopPow 0 = 𝟙 minus := Quiver.Path.loopPow_zero _
    have hp : ∀ {r : minus ⟶ minus}, r = 𝟙 minus →
        botOrdinal.map ((f ◁ counit) ▷ r) ≍ botOrdinal.map (f ◁ counit) := by
      rintro r rfl
      rw [Bicategory.whiskerRight_id]
      simp only [Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
        Functor.map_comp, eqToHom_map, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
      rfl
    refine (hp h0).trans ?_
    rw [botOrdinal_map_whiskerLeft_counit]
    congr 2
  | succ c => exact botOrdinal_map_whiskerLeft_counit_whiskerRight_succ c

private theorem botOrdinal_map_counit_ordinalSum_succ (b d : ℕ) :
    BotPreserving.ordinalSum.map (BotPreserving.σ (n := b) ⟨b, by omega⟩ ×ₘ
        𝟙 (plusOrdinal.obj ((f ≫ g).loopPow (d + 1)))) ≍
      BotPreserving.σ (n := d + 1 + b) ⟨b, by omega⟩ := by
  have hval : ∀ {X₁ Y₁ X₂ Y₂ : BotPreserving} (hX : X₁ = X₂) (_ : Y₁ = Y₂)
      {α₁ : X₁ ⟶ Y₁} {α₂ : X₂ ⟶ Y₂}, (∀ i : Fin (X₁.obj.len + 1), (α₁.hom.toOrderHom i).val =
          (α₂.hom.toOrderHom (i.cast (congrArg (fun X : BotPreserving ↦ X.obj.len + 1) hX))).val) →
      α₁ ≍ α₂ := by
    rintro X₁ Y₁ X₂ Y₂ rfl rfl α₁ α₂ h
    exact heq_of_eq (BotPreserving.hom_ext' (OrderHom.ext _ _ (funext fun i ↦ Fin.ext (h i))))
  have heq_len : ∀ {X Y : BotPreserving}, X.obj.len = Y.obj.len → X = Y :=
    fun h ↦ WideSubcategory.ext (_root_.SimplexCategory.ext h)
  have hσ : ∀ {n : ℕ} (k : Fin (n + 1)) (x : Fin (n + 2)),
      ((SimplexCategory.σ k).toOrderHom x).val = if k.val < x.val then x.val - 1 else x.val := by
    intro n k x; rw [SimplexCategory.toOrderHom_σ_apply, Fin.predAbove]
    split_ifs with h <;> simp [Fin.lt_def] at h ⊢ <;> omega
  rw [plusOrdinal_obj_loopPow, ofCard_succ]
  refine hval (heq_len (by simp [Nat.add_assoc]; omega))
    (heq_len (by simp [Nat.add_assoc]; omega)) fun i ↦ ?_
  rw [BotPreserving.ordinalSum_map_hom]; dsimp only; rw [ordinalSumRight_map_of]
  simp only [WithInitial.down_id, BotPreserving.σ_hom]
  have hi_lt : i.val < b + d + 3 := by have := i.isLt; simp [Nat.add_assoc] at this; omega
  rcases lt_or_ge i.val (b + 2) with hi | hi
  · let j : Fin (b + 2) := ⟨i.val, hi⟩
    have hstep : ((tensorHomOf (SimplexCategory.σ (n := b) ⟨b, by omega⟩) (𝟙 ⦋d⦌)).toOrderHom
        (i.cast rfl)).val = (Fin.cast (Nat.succ_add ⦋b⦌.len (⦋d⦌.len + 1)) (Fin.castAdd
          (⦋d⦌.len + 1) ((SimplexCategory.σ (n := b) ⟨b, by omega⟩).toOrderHom j))).val :=
      (congrArg (fun k ↦ ((tensorHomOf _ _).toOrderHom k).val) (Fin.ext rfl :
        i.cast rfl = (j.castAdd (⦋d⦌.len + 1)).cast
          (Nat.succ_add ⦋b + 1⦌.len (⦋d⦌.len + 1)))).trans (by simp)
    -- Evaluate σ on both sides after stripping Fin casts.
    erw [hstep]; simp only [Fin.val_cast, Fin.val_castAdd]; erw [hσ, hσ]
    simp only [Fin.val_cast, j]
  · let j : Fin (d + 1) := ⟨i.val - (b + 2), by omega⟩
    have hstep : ((tensorHomOf (SimplexCategory.σ (n := b) ⟨b, by omega⟩) (𝟙 ⦋d⦌)).toOrderHom
        (i.cast rfl)).val = (Fin.cast (Nat.succ_add ⦋b⦌.len (⦋d⦌.len + 1))
          (Fin.natAdd (⦋b⦌.len + 1) (_root_.SimplexCategory.Hom.toOrderHom (𝟙 ⦋d⦌) j))).val :=
      (congrArg (fun k ↦ ((tensorHomOf _ _).toOrderHom k).val) (Fin.ext (by simp [j]; omega) :
        i.cast rfl = (j.natAdd (⦋b + 1⦌.len + 1)).cast
          (Nat.succ_add ⦋b + 1⦌.len (⦋d⦌.len + 1)))).trans (by simp)
    -- Evaluate σ on the right-hand side after stripping Fin casts.
    erw [hstep]; simp only [Fin.val_cast, Fin.val_natAdd, SimplexCategory.id_toOrderHom,
      OrderHom.id_coe, id_eq, SimplexCategory.len_mk, j]; erw [hσ]
    simp only [Fin.val_cast]; split_ifs <;> omega

private theorem botOrdinal_map_counit_ordinalSum (a b : ℕ) :
    BotPreserving.ordinalSum.map
        (BotPreserving.σ (n := b) ⟨b, by omega⟩ ×ₘ 𝟙 (plusOrdinal.obj ((f ≫ g).loopPow a))) ≍
      BotPreserving.σ (n := a + b) ⟨b, by omega⟩ := by
  have hval : ∀ {X₁ Y₁ X₂ Y₂ : BotPreserving} (hX : X₁ = X₂) (_ : Y₁ = Y₂)
      {α₁ : X₁ ⟶ Y₁} {α₂ : X₂ ⟶ Y₂},
      (∀ i : Fin (X₁.obj.len + 1), (α₁.hom.toOrderHom i).val =
          (α₂.hom.toOrderHom (i.cast (congrArg (fun X : BotPreserving ↦ X.obj.len + 1) hX))).val) →
      α₁ ≍ α₂ := by
    rintro X₁ Y₁ X₂ Y₂ rfl rfl α₁ α₂ h
    exact heq_of_eq (BotPreserving.hom_ext' (OrderHom.ext _ _ (funext fun i ↦ Fin.ext (h i))))
  have heq_len : ∀ {X Y : BotPreserving}, X.obj.len = Y.obj.len → X = Y := by
    intro X Y h; apply WideSubcategory.ext; exact _root_.SimplexCategory.ext h
  cases a with
  | zero =>
    have hσ : ∀ {n : ℕ} (k : Fin (n + 1)) (x : Fin (n + 2)),
        ((SimplexCategory.σ k).toOrderHom x).val = if k.val < x.val then x.val - 1 else x.val := by
      intro n k x; rw [SimplexCategory.toOrderHom_σ_apply, Fin.predAbove]
      split_ifs with h <;> simp [Fin.lt_def] at h ⊢ <;> omega
    rw [plusOrdinal_obj_loopPow, ofCard_zero]
    refine hval (heq_len (by simp)) (heq_len (by simp)) fun i ↦ ?_
    rw [BotPreserving.ordinalSum_map_hom]; dsimp only
    rw [ordinalSumRight_map_star]
    -- Evaluate σ on both sides across the BotPreserving.ordinalSum star transport.
    erw [BotPreserving.σ_hom, BotPreserving.σ_hom, hσ, hσ]
    simp only [Fin.val_cast]
  | succ d => exact botOrdinal_map_counit_ordinalSum_succ b d

private theorem botOrdinal_map_counit_whiskered (a b : ℕ) :
    botOrdinal.map ((((f ≫ g).loopPow a ≫ f) ◁ counit) ▷ (g ≫ f).loopPow b) ≍
      BotPreserving.σ (n := a + b) ⟨b, by omega⟩ := by
  have hcell : ((((f ≫ g).loopPow a ≫ f) ◁ counit) ▷ (g ≫ f).loopPow b) ≍
      ((f ≫ g).loopPow a ◁ ((f ◁ counit) ▷ (g ≫ f).loopPow b)) := by
    rw [Bicategory.comp_whiskerLeft]
    simp only [Bicategory.comp_whiskerRight, Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
      Bicategory.eqToHom_whiskerRight, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
    rw [Bicategory.whisker_assoc]
    simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
      eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
    rfl
  have hmap := botOrdinal_map_heq_of_eq (by
      apply WalkingAdjunctionQuiver.length_injective
      simp only [length_comp_path, length_fg_loopPow, length_gf_loopPow, length_f, length_g]
      omega)
    (by
      apply WalkingAdjunctionQuiver.length_injective
      simp only [length_comp_path, length_id_path, length_fg_loopPow, length_gf_loopPow, length_f]
      omega) hcell
  refine hmap.trans ?_
  rw [botOrdinal_map_whiskerLeft]
  -- Unfold the WalkingAdjunction hom wrapper across eqToHom.
  erw [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  have hprod : ∀ {X₁ X₂ : BotPreserving} {Y : AugmentedSimplexCategory}
      {α₁ : X₁ ⟶ X₂} {α₂ : BotPreserving.mk (b + 1) ⟶ BotPreserving.mk b},
      X₁ = BotPreserving.mk (b + 1) → X₂ = BotPreserving.mk b → α₁ ≍ α₂ →
      BotPreserving.ordinalSum.map (α₁ ×ₘ 𝟙 Y) ≍
        BotPreserving.ordinalSum.map (α₂ ×ₘ 𝟙 Y) := by
    rintro X₁ X₂ Y α₁ α₂ rfl rfl hα
    obtain rfl := eq_of_heq hα
    rfl
  have hsrc : botOrdinal.obj ((f ≫ g ≫ f) ≫ (g ≫ f).loopPow b) = BotPreserving.mk (b + 1) := by
    rw [botOrdinal_obj_eq]; congr 1
    simp only [length_comp_path, length_gf_loopPow, length_f, length_g]; omega
  have htgt : botOrdinal.obj ((f ≫ 𝟙 minus) ≫ (g ≫ f).loopPow b) = BotPreserving.mk b := by
    rw [botOrdinal_obj_eq]; congr 1
    simp only [length_comp_path, length_id_path, length_gf_loopPow, length_f]; omega
  refine (hprod hsrc htgt (botOrdinal_map_whiskerLeft_counit_whiskerRight b)).trans ?_
  exact botOrdinal_map_counit_ordinalSum a b

private theorem plusOrdinal_map_counit_whiskerRight_loopPow_succ (d : ℕ) :
    MonoidalCategory.whiskerRight (inclusion.map (SimplexCategory.σ (0 : Fin 1)))
        (plusOrdinal.obj ((f ≫ g).loopPow (d + 1))) ≍
      inclusion.map (SimplexCategory.σ (n := d + 1) ⟨0, by omega⟩) := by
  have hval : ∀ {A₁ B₁ A₂ B₂ : AugmentedSimplexCategory} (hA : A₁ = A₂) (_ : B₁ = B₂)
      {α₁ : A₁ ⟶ B₁} {α₂ : A₂ ⟶ B₂}, (∀ i : Fin A₁.card,
        (toOrderHom α₁ i).val = (toOrderHom α₂ (i.cast (congrArg card hA))).val) → α₁ ≍ α₂ := by
    rintro A₁ B₁ A₂ B₂ rfl rfl α₁ α₂ h
    exact heq_of_eq (_root_.AugmentedSimplexCategory.hom_ext
      (OrderHom.ext _ _ (funext fun i ↦ Fin.ext (h i))))
  have heq_card : ∀ {A B : AugmentedSimplexCategory}, A.card = B.card → A = B :=
    fun {A B} h ↦ by rw [← ofCard_card A, ← ofCard_card B, h]
  have hσ : ∀ {n : ℕ} (k : Fin (n + 1)) (x : Fin (n + 2)),
      ((SimplexCategory.σ k).toOrderHom x).val = if k.val < x.val then x.val - 1 else x.val := by
    intro n k x; rw [SimplexCategory.toOrderHom_σ_apply, Fin.predAbove]
    split_ifs with h <;> simp [Fin.lt_def] at h ⊢ <;> omega
  rw [plusOrdinal_obj_loopPow, ofCard_succ]
  have hwh : MonoidalCategory.whiskerRight
      (inclusion.map (SimplexCategory.σ (0 : Fin 1))) (.of ⦋d⦌) =
      inclusion.map (tensorHomOf (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋d⦌)) := rfl
  rw [hwh]; refine hval (heq_card (by simp; omega)) (heq_card (by simp)) fun i ↦ ?_
  simp only [toOrderHom_inclusion_map]
  have hi_lt : i.val < d + 3 := by have := i.isLt; simp [card_of] at this; omega
  rcases lt_or_ge i.val 2 with hi | hi
  · let j : Fin 2 := ⟨i.val, hi⟩
    have hstep : ((tensorHomOf (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋d⦌)).toOrderHom
        (i.cast rfl)).val = (Fin.cast (Nat.succ_add ⦋0⦌.len (⦋d⦌.len + 1)) (Fin.castAdd
          (⦋d⦌.len + 1) ((SimplexCategory.σ (0 : Fin 1)).toOrderHom j))).val :=
      (congrArg (fun k ↦ ((tensorHomOf _ _).toOrderHom k).val) (Fin.ext rfl : i.cast rfl =
        (j.castAdd (⦋d⦌.len + 1)).cast (Nat.succ_add ⦋0 + 1⦌.len (⦋d⦌.len + 1)))).trans (by simp)
    -- Evaluate σ on both sides after stripping Fin casts.
    erw [hstep]; simp only [Fin.val_cast, Fin.val_castAdd, j]; erw [hσ, hσ]
    simp only [Fin.val_cast]; split_ifs <;> omega
  · let j : Fin (d + 1) := ⟨i.val - 2, by omega⟩
    have hstep : ((tensorHomOf (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋d⦌)).toOrderHom
        (i.cast rfl)).val = (Fin.cast (Nat.succ_add ⦋0⦌.len (⦋d⦌.len + 1)) (Fin.natAdd
          (⦋0⦌.len + 1) (_root_.SimplexCategory.Hom.toOrderHom (𝟙 ⦋d⦌) j))).val :=
      (congrArg (fun k ↦ ((tensorHomOf _ _).toOrderHom k).val) (Fin.ext (by simp [j]; omega) :
        i.cast rfl = (j.natAdd (⦋0 + 1⦌.len + 1)).cast
          (Nat.succ_add ⦋0 + 1⦌.len (⦋d⦌.len + 1)))).trans (by simp)
    -- Evaluate σ on the right-hand side after stripping Fin casts.
    erw [hstep]; simp only [Fin.val_cast, Fin.val_natAdd, SimplexCategory.id_toOrderHom,
      OrderHom.id_coe, id_eq, j]; erw [hσ]; simp only [Fin.val_cast]; split_ifs <;> omega

private theorem plusOrdinal_map_counit_whiskerRight_loopPow (a : ℕ) :
    MonoidalCategory.whiskerRight (inclusion.map (SimplexCategory.σ (0 : Fin 1)))
        (plusOrdinal.obj ((f ≫ g).loopPow a)) ≍
      inclusion.map (SimplexCategory.σ (n := a) ⟨0, by omega⟩) := by
  cases a with
  | zero => rw [plusOrdinal_obj_loopPow]; rfl
  | succ d => exact plusOrdinal_map_counit_whiskerRight_loopPow_succ d

private theorem plusOrdinal_map_counit_whiskerLeft_loopPow_succ (a c : ℕ) :
    (plusOrdinal.obj ((f ≫ g).loopPow (c + 1))) ◁
        inclusion.map (SimplexCategory.σ (n := a) ⟨0, by omega⟩) ≍
      inclusion.map (TopPreserving.σ (n := a + (c + 1)) ⟨c + 1, by omega⟩).hom := by
  have hval : ∀ {A₁ B₁ A₂ B₂ : AugmentedSimplexCategory} (hA : A₁ = A₂) (_ : B₁ = B₂)
      {α₁ : A₁ ⟶ B₁} {α₂ : A₂ ⟶ B₂}, (∀ i : Fin A₁.card,
        (toOrderHom α₁ i).val = (toOrderHom α₂ (i.cast (congrArg card hA))).val) → α₁ ≍ α₂ := by
    rintro A₁ B₁ A₂ B₂ rfl rfl α₁ α₂ h
    exact heq_of_eq (_root_.AugmentedSimplexCategory.hom_ext
      (OrderHom.ext _ _ (funext fun i ↦ Fin.ext (h i))))
  have heq_card : ∀ {A B : AugmentedSimplexCategory}, A.card = B.card → A = B :=
    fun {A B} h ↦ by rw [← ofCard_card A, ← ofCard_card B, h]
  have hσ : ∀ {n : ℕ} (k : Fin (n + 1)) (x : Fin (n + 2)),
      ((SimplexCategory.σ k).toOrderHom x).val = if k.val < x.val then x.val - 1 else x.val := by
    intro n k x; rw [SimplexCategory.toOrderHom_σ_apply, Fin.predAbove]
    split_ifs with h <;> simp [Fin.lt_def] at h ⊢ <;> omega
  rw [plusOrdinal_obj_loopPow, ofCard_succ, TopPreserving.σ_hom]
  have hwh : (.of ⦋c⦌ : AugmentedSimplexCategory) ◁
      inclusion.map (SimplexCategory.σ (n := a) ⟨0, by omega⟩) =
      inclusion.map (tensorHomOf (𝟙 ⦋c⦌) (SimplexCategory.σ (n := a) ⟨0, by omega⟩)) := rfl
  rw [hwh]; refine hval (heq_card (by simp; omega)) (heq_card (by simp; omega)) fun i ↦ ?_
  simp only [toOrderHom_inclusion_map]
  have hi_lt : i.val < c + a + 3 := by have := i.isLt; simp [card_of] at this; omega
  rcases lt_or_ge i.val (c + 1) with hi | hi
  · let j : Fin (c + 1) := ⟨i.val, hi⟩
    have hstep : ((tensorHomOf (𝟙 ⦋c⦌) (SimplexCategory.σ (n := a) ⟨0, by omega⟩)).toOrderHom
        (i.cast rfl)).val = (Fin.cast (Nat.succ_add ⦋c⦌.len (⦋a⦌.len + 1))
          (Fin.castAdd (⦋a⦌.len + 1) (_root_.SimplexCategory.Hom.toOrderHom (𝟙 ⦋c⦌) j))).val :=
      (congrArg (fun k ↦ ((tensorHomOf _ _).toOrderHom k).val) (Fin.ext rfl : i.cast rfl =
        (j.castAdd (⦋a + 1⦌.len + 1)).cast (Nat.succ_add ⦋c⦌.len (⦋a + 1⦌.len + 1)))).trans
        (by simp)
    -- Evaluate σ on the right-hand side after stripping Fin casts.
    erw [hstep]; simp only [Fin.val_cast, Fin.val_castAdd, SimplexCategory.id_toOrderHom,
      OrderHom.id_coe, id_eq, j]; erw [hσ]; simp only [Fin.val_cast]; split_ifs <;> omega
  · let j : Fin (a + 2) := ⟨i.val - (c + 1), by omega⟩
    have hstep : ((tensorHomOf (𝟙 ⦋c⦌) (SimplexCategory.σ (n := a) ⟨0, by omega⟩)).toOrderHom
        (i.cast rfl)).val = (Fin.cast (Nat.succ_add ⦋c⦌.len (⦋a⦌.len + 1)) (Fin.natAdd
          (⦋c⦌.len + 1) ((SimplexCategory.σ (n := a) ⟨0, by omega⟩).toOrderHom j))).val :=
      (congrArg (fun k ↦ ((tensorHomOf _ _).toOrderHom k).val) (Fin.ext (by simp [j]; omega) :
        i.cast rfl = (j.natAdd (⦋c⦌.len + 1)).cast
          (Nat.succ_add ⦋c⦌.len (⦋a + 1⦌.len + 1)))).trans (by simp)
    -- Evaluate σ on both sides after stripping Fin casts.
    erw [hstep]; simp only [Fin.val_cast, Fin.val_natAdd, SimplexCategory.len_mk, j]
    erw [hσ, hσ]; simp only [Fin.val_cast]; split_ifs <;> omega

private theorem plusOrdinal_map_counit_whiskerLeft_loopPow (a b : ℕ) :
    (plusOrdinal.obj ((f ≫ g).loopPow b)) ◁
        inclusion.map (SimplexCategory.σ (n := a) ⟨0, by omega⟩) ≍
      inclusion.map (TopPreserving.σ (n := a + b) ⟨b, by omega⟩).hom := by
  cases b with
  | zero =>
    rw [plusOrdinal_obj_loopPow, ofCard_zero, TopPreserving.σ_hom]
    have hwh : (WithInitial.star : AugmentedSimplexCategory) ◁
        inclusion.map (SimplexCategory.σ (n := a) ⟨0, by omega⟩) =
        inclusion.map (SimplexCategory.σ (n := a) ⟨0, by omega⟩) := rfl
    rw [hwh]
    have heq_a : ∀ {k₁ k₂ : ℕ}, k₁ = k₂ →
        inclusion.map (SimplexCategory.σ (n := k₁) ⟨0, by omega⟩) ≍
          inclusion.map (SimplexCategory.σ (n := k₂) ⟨0, by omega⟩) := by
      rintro k₁ k₂ rfl; rfl
    exact heq_a (Nat.add_zero a).symm
  | succ c => exact plusOrdinal_map_counit_whiskerLeft_loopPow_succ a c

private theorem plusOrdinal_map_counit_whiskered (a b : ℕ) :
    plusOrdinal.map ((((f ≫ g).loopPow a ≫ f) ◁ counit) ▷ (g ≫ (f ≫ g).loopPow b)) ≍
      inclusion.map (TopPreserving.σ (n := a + b) ⟨b, by omega⟩).hom := by
  have heq_card : ∀ {A B : AugmentedSimplexCategory}, A.card = B.card → A = B := by
    intro A B h; rw [← ofCard_card A, ← ofCard_card B, h]
  have hcell : ((((f ≫ g).loopPow a ≫ f) ◁ counit) ▷ (g ≫ (f ≫ g).loopPow b)) ≍
      (((f ≫ g).loopPow a ◁ ((f ◁ counit) ▷ g)) ▷ (f ≫ g).loopPow b) := by
    rw [Bicategory.comp_whiskerLeft]
    simp only [Bicategory.comp_whiskerRight, Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
      Bicategory.eqToHom_whiskerRight, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
    rw [Bicategory.whiskerRight_comp]
    simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
      eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
    rw [Bicategory.whisker_assoc]
    simp only [Bicategory.comp_whiskerRight, Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
      Bicategory.eqToHom_whiskerRight, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
    rfl
  have hmap := plusOrdinal_map_heq_of_eq (by
      apply WalkingAdjunctionQuiver.length_injective
      simp only [length_comp_path, length_fg_loopPow, length_f, length_g]; omega)
    (by
      apply WalkingAdjunctionQuiver.length_injective
      simp only [length_comp_path, length_id_path, length_fg_loopPow, length_f, length_g]; omega)
    hcell
  refine hmap.trans ?_
  rw [plusOrdinal_map_whiskerRight, plusOrdinal_map_whiskerLeft]
  simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_eqToHom,
    Category.assoc, eqToHom_trans, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  rw [plusOrdinal_map_counit]
  have hleft : ∀ {X A₁ B₁ A₂ B₂ : AugmentedSimplexCategory}
      {α₁ : A₁ ⟶ B₁} {α₂ : A₂ ⟶ B₂},
      A₁ = A₂ → B₁ = B₂ → α₁ ≍ α₂ → (X ◁ α₁) ≍ (X ◁ α₂) := by
    rintro X A₁ B₁ A₂ B₂ α₁ α₂ rfl rfl hα
    obtain rfl := eq_of_heq hα
    rfl
  have houter := hleft (X := plusOrdinal.obj ((f ≫ g).loopPow b))
    (heq_card (by simp [card_tensorObj, plusOrdinal_obj_loopPow, card_ofCard]; omega))
    (heq_card (by simp [card_tensorObj, plusOrdinal_obj_loopPow, card_ofCard]; omega))
    (plusOrdinal_map_counit_whiskerRight_loopPow a)
  exact houter.trans (plusOrdinal_map_counit_whiskerLeft_loopPow a b)

private theorem botOrdinal_map_unit_ordinalSum_succ (b d : ℕ) :
    BotPreserving.ordinalSum.map (𝟙 (BotPreserving.mk b) ×ₘ
        inr (plusOrdinal.obj (f ≫ g)) (plusOrdinal.obj ((f ≫ g).loopPow (d + 1)))) ≍
      BotPreserving.δ (n := d + 1 + b) ⟨b, by omega⟩ := by
  have hval : ∀ {X₁ Y₁ X₂ Y₂ : BotPreserving} (hX : X₁ = X₂) (_ : Y₁ = Y₂)
      {α₁ : X₁ ⟶ Y₁} {α₂ : X₂ ⟶ Y₂}, (∀ i : Fin (X₁.obj.len + 1), (α₁.hom.toOrderHom i).val =
          (α₂.hom.toOrderHom (i.cast (congrArg (fun X : BotPreserving ↦ X.obj.len + 1) hX))).val) →
      α₁ ≍ α₂ := by
    rintro X₁ Y₁ X₂ Y₂ rfl rfl α₁ α₂ h
    exact heq_of_eq (BotPreserving.hom_ext' (OrderHom.ext _ _ (funext fun i ↦ Fin.ext (h i))))
  have heq_len : ∀ {X Y : BotPreserving}, X.obj.len = Y.obj.len → X = Y :=
    fun h ↦ WideSubcategory.ext (_root_.SimplexCategory.ext h)
  have hδ : ∀ {n : ℕ} (k : Fin (n + 2)) (x : Fin (n + 1)),
      ((SimplexCategory.δ k).toOrderHom x).val = if x.val < k.val then x.val else x.val + 1 := by
    intro n k x; rw [SimplexCategory.toOrderHom_δ_apply, Fin.succAbove]
    split_ifs with h <;> simp [Fin.lt_def] at h ⊢ <;> omega
  have hfg : plusOrdinal.obj (f ≫ g) = ofCard 1 := by simpa using plusOrdinal_obj_loopPow 1
  rw [plusOrdinal_obj_loopPow, hfg, ofCard_succ 0, ofCard_succ d]
  refine hval (heq_len (by simp [Nat.add_assoc]; omega))
    (heq_len (by simp [Nat.add_assoc]; omega)) fun i ↦ ?_
  rw [BotPreserving.ordinalSum_map_hom]; dsimp only
  have hid : ((𝟙 (BotPreserving.mk b) : BotPreserving.mk b ⟶ BotPreserving.mk b)).hom = 𝟙 ⦋b⦌ := rfl
  have hdown : WithInitial.down (inr (.of ⦋0⦌) (.of ⦋d⦌)) = inr' ⦋0⦌ ⦋d⦌ := by
    apply _root_.SimplexCategory.Hom.ext; ext k; rw [inr'_eval]
  rw [hid]; erw [ordinalSumRight_map_of]; rw [hdown]; simp only [BotPreserving.δ_hom]
  have hi_lt : i.val < b + d + 2 := by have := i.isLt; simp [Nat.add_assoc] at this; omega
  rcases lt_or_ge i.val (b + 1) with hi | hi
  · let j : Fin (b + 1) := ⟨i.val, hi⟩
    have hstep : ((tensorHomOf (𝟙 ⦋b⦌) (inr' ⦋0⦌ ⦋d⦌)).toOrderHom i).val =
        (Fin.castAdd ((tensorObjOf ⦋0⦌ ⦋d⦌).len + 1)
          (_root_.SimplexCategory.Hom.toOrderHom (𝟙 ⦋b⦌) j)).val :=
      (congrArg (fun k ↦ ((tensorHomOf _ _).toOrderHom k).val) (Fin.ext rfl :
        (i : Fin ((tensorObjOf ⦋b⦌ ⦋d⦌).len + 1)) = (j.castAdd (⦋d⦌.len + 1)).cast
          (Nat.succ_add ⦋b⦌.len (⦋d⦌.len + 1)))).trans (by simp)
    erw [hstep, hδ]; simp only [Fin.val_castAdd, SimplexCategory.id_toOrderHom, OrderHom.id_coe,
      id_eq, Fin.val_cast, Fin.val_succ, j]; split_ifs <;> omega
  · let j : Fin (d + 1) := ⟨i.val - (b + 1), by omega⟩
    have hstep : ((tensorHomOf (𝟙 ⦋b⦌) (inr' ⦋0⦌ ⦋d⦌)).toOrderHom i).val =
        (Fin.natAdd (⦋b⦌.len + 1) ((inr' ⦋0⦌ ⦋d⦌).toOrderHom j)).val :=
      (congrArg (fun k ↦ ((tensorHomOf _ _).toOrderHom k).val) (Fin.ext (by simp [j]; omega) :
        (i : Fin ((tensorObjOf ⦋b⦌ ⦋d⦌).len + 1)) = (j.natAdd (⦋b⦌.len + 1)).cast
          (Nat.succ_add ⦋b⦌.len (⦋d⦌.len + 1)))).trans (by simp)
    erw [hstep, inr'_eval, hδ]; simp only [Fin.val_natAdd, Fin.val_cast, SimplexCategory.len_mk,
      Fin.val_succ, j]; split_ifs <;> omega

private theorem botOrdinal_map_unit_ordinalSum (a b : ℕ) :
    BotPreserving.ordinalSum.map
        (𝟙 (BotPreserving.mk b) ×ₘ
          inr (plusOrdinal.obj (f ≫ g)) (plusOrdinal.obj ((f ≫ g).loopPow a))) ≍
      BotPreserving.δ (n := a + b) ⟨b, by omega⟩ := by
  have hval : ∀ {X₁ Y₁ X₂ Y₂ : BotPreserving} (hX : X₁ = X₂) (_ : Y₁ = Y₂)
      {α₁ : X₁ ⟶ Y₁} {α₂ : X₂ ⟶ Y₂}, (∀ i : Fin (X₁.obj.len + 1), (α₁.hom.toOrderHom i).val =
          (α₂.hom.toOrderHom (i.cast (congrArg (fun X : BotPreserving ↦ X.obj.len + 1) hX))).val) →
      α₁ ≍ α₂ := by
    rintro X₁ Y₁ X₂ Y₂ rfl rfl α₁ α₂ h
    exact heq_of_eq (BotPreserving.hom_ext' (OrderHom.ext _ _ (funext fun i ↦ Fin.ext (h i))))
  have heq_len : ∀ {X Y : BotPreserving}, X.obj.len = Y.obj.len → X = Y :=
    fun h ↦ WideSubcategory.ext (_root_.SimplexCategory.ext h)
  have hδ : ∀ {n : ℕ} (k : Fin (n + 2)) (x : Fin (n + 1)),
      ((SimplexCategory.δ k).toOrderHom x).val = if x.val < k.val then x.val else x.val + 1 := by
    intro n k x; rw [SimplexCategory.toOrderHom_δ_apply, Fin.succAbove]
    split_ifs with h <;> simp [Fin.lt_def] at h ⊢ <;> omega
  cases a with
  | zero =>
    have hfg : plusOrdinal.obj (f ≫ g) = ofCard 1 := by simpa using plusOrdinal_obj_loopPow 1
    rw [plusOrdinal_obj_loopPow, hfg, ofCard_zero, ofCard_succ 0]
    refine hval (heq_len (by simp)) (heq_len (by simp)) fun i ↦ ?_
    rw [BotPreserving.ordinalSum_map_hom]; dsimp only
    -- Unfold the WideSubcategory identity wrapper on BotPreserving.mk b.
    erw [ordinalSumRight_map_fromStar]
    have hid : ((𝟙 (BotPreserving.mk b) : BotPreserving.mk b ⟶ BotPreserving.mk b)).hom = 𝟙 ⦋b⦌ :=
      rfl
    rw [hid, Category.id_comp]
    simp only [BotPreserving.δ_hom]
    -- Evaluate inl' and δ numerically on Fin (b + 1).
    have hi_lt : i.val < b + 1 := by have := i.isLt; simp at this; omega
    erw [inl'_eval, hδ]
    simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_succ]
    split_ifs; omega
  | succ d => exact botOrdinal_map_unit_ordinalSum_succ b d

private theorem botOrdinal_map_unit_whiskered (a b : ℕ) :
    botOrdinal.map (((f ≫ g).loopPow a ◁ unit) ▷ ((f ≫ g).loopPow b ≫ f)) ≍
      BotPreserving.δ (n := a + b) ⟨b, by omega⟩ := by
  rw [botOrdinal_map_whiskerRight, plusOrdinal_map_whiskerLeft_from_id]
  simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  have h1 : ∀ {X₁ : BotPreserving} {Y₁ Y₂ : AugmentedSimplexCategory}
      {α₁ : Y₁ ⟶ Y₂},
      X₁ = BotPreserving.mk b → Y₁ = plusOrdinal.obj ((f ≫ g).loopPow a) →
      Y₂ = plusOrdinal.obj (f ≫ g) ⊗ plusOrdinal.obj ((f ≫ g).loopPow a) →
      α₁ ≍ inr (plusOrdinal.obj (f ≫ g)) (plusOrdinal.obj ((f ≫ g).loopPow a)) →
      BotPreserving.ordinalSum.map (𝟙 X₁ ×ₘ α₁) ≍
        BotPreserving.ordinalSum.map
          (𝟙 (BotPreserving.mk b) ×ₘ
            inr (plusOrdinal.obj (f ≫ g)) (plusOrdinal.obj ((f ≫ g).loopPow a))) := by
    rintro X₁ Y₁ Y₂ α₁ rfl rfl rfl hα
    obtain rfl := eq_of_heq hα
    rfl
  have hinr : eqToHom (congrArg plusOrdinal.obj (Strict.comp_id ((f ≫ g).loopPow a))) ≫
      inr (plusOrdinal.obj (f ≫ g)) (plusOrdinal.obj ((f ≫ g).loopPow a)) ≫
        eqToHom (plusOrdinal_obj_comp ((f ≫ g).loopPow a) (f ≫ g)).symm ≍
      inr (plusOrdinal.obj (f ≫ g)) (plusOrdinal.obj ((f ≫ g).loopPow a)) := by
    simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
    rfl
  refine (h1 (botOrdinal_obj_loopPow_comp_f b) rfl
    (plusOrdinal_obj_comp ((f ≫ g).loopPow a) (f ≫ g)) hinr).trans ?_
  exact botOrdinal_map_unit_ordinalSum a b

private theorem precomp_f_unit_lhs (a b : ℕ) :
    plusOrdinal.map (f ◁ ((((g ≫ f).loopPow a ≫ g) ◁ unit) ▷ (f ≫ g).loopPow b)) ≍
      plusOrdinal.map (((f ≫ g).loopPow (a + 1) ◁ unit) ▷ (f ≫ g).loopPow b) := by
  have hfl : f ≫ ((g ≫ f).loopPow a ≫ g) = (f ≫ g).loopPow (a + 1) := by
    apply WalkingAdjunctionQuiver.length_injective
    rw [length_comp_path, length_comp_path, length_gf_loopPow, length_fg_loopPow,
      length_f, length_g]
    omega
  have h1 : f ◁ ((((g ≫ f).loopPow a ≫ g) ◁ unit) ▷ (f ≫ g).loopPow b) ≍
      ((f ≫ ((g ≫ f).loopPow a ≫ g)) ◁ unit) ▷ (f ≫ g).loopPow b := by
    rw [Bicategory.whisker_assoc_symm]
    simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
      eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
    rw [Bicategory.comp_whiskerLeft_symm]
    simp only [Bicategory.comp_whiskerRight, Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
      Bicategory.eqToHom_whiskerRight, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
    rfl
  have h2 : ∀ {u : plus ⟶ plus}, f ≫ ((g ≫ f).loopPow a ≫ g) = u →
      ((f ≫ ((g ≫ f).loopPow a ≫ g)) ◁ unit) ▷ (f ≫ g).loopPow b ≍
        (u ◁ unit) ▷ (f ≫ g).loopPow b := by
    rintro u rfl; rfl
  refine plusOrdinal_map_heq_of_eq (by
      apply WalkingAdjunctionQuiver.length_injective
      simp only [length_comp_path, length_id_path, length_gf_loopPow,
        length_fg_loopPow, length_f, length_g]; omega)
    (by
      apply WalkingAdjunctionQuiver.length_injective
      simp only [length_comp_path, length_gf_loopPow, length_fg_loopPow,
        length_f, length_g]; omega) (h1.trans (h2 hfl))

private theorem precomp_f_unit_dual (a b : ℕ) :
    botOrdinal.map (dualCell ((((g ≫ f).loopPow a ≫ g) ◁ unit) ▷ (f ≫ g).loopPow b)) ≍
      BotPreserving.σ (n := a + b) ⟨b, by omega⟩ := by
  have hdual : dualCell ((((g ≫ f).loopPow a ≫ g) ◁ unit) ▷ (f ≫ g).loopPow b) ≍
      (((f ≫ g).loopPow a ≫ f) ◁ counit) ▷ (g ≫ f).loopPow b := by
    erw [dualCell_whiskerRight, dualCell_whiskerLeft, dualCell_unit]
    simp only [Bicategory.comp_whiskerRight, Bicategory.eqToHom_whiskerRight,
      Category.assoc, eqToHom_trans]
    -- Unfold WalkingAdjunctionQuiver.Obj eqToHom boundaries repeatedly.
    repeat (first | erw [eqToHom_comp_heq_iff] | erw [comp_eqToHom_heq_iff])
    have hsl : swapPath ((g ≫ f).loopPow a ≫ g) = (f ≫ g).loopPow a ≫ f := by
      rw [swapPath_comp, swapPath_loopPow, swapPath_comp, swapPath_g, swapPath_f]; rfl
    have hsr : swapPath ((f ≫ g).loopPow b) = (g ≫ f).loopPow b := by
      rw [swapPath_loopPow, swapPath_comp, swapPath_f, swapPath_g]; rfl
    have hlr : ∀ {l₁ l₂ : plus ⟶ minus} {r₁ r₂ : minus ⟶ minus},
        l₁ = l₂ → r₁ = r₂ → (l₁ ◁ counit) ▷ r₁ ≍ (l₂ ◁ counit) ▷ r₂ := by
      rintro l₁ l₂ r₁ r₂ rfl rfl; rfl
    exact hlr hsl hsr
  refine (botOrdinal_map_heq_of_eq ?_ ?_ hdual).trans (botOrdinal_map_counit_whiskered a b) <;>
    · apply WalkingAdjunctionQuiver.length_injective
      -- Unfold swapPath and loopPow lengths across the WalkingAdjunctionQuiver.Obj wrapper.
      erw [length_swapPath]
      repeat (first | erw [length_comp_path] | erw [length_fg_loopPow] |
        erw [length_gf_loopPow] | erw [length_f] | erw [length_id_path])

private theorem precomp_f_unit_rhs (a b : ℕ) :
    inclusion.map (topOrdinal.map ((((g ≫ f).loopPow a ≫ g) ◁ unit) ▷ (f ≫ g).loopPow b)).hom ≍
      inclusion.map (TopPreserving.δ (n := a + b) ⟨b, by omega⟩).hom := by
  rw [topOrdinal_map]
  have htop : (botPreservingToTopPreservingOp.map
      (botOrdinal.map (dualCell ((((g ≫ f).loopPow a ≫ g) ◁ unit) ▷ (f ≫ g).loopPow b)))).unop ≍
      TopPreserving.δ (n := a + b) ⟨b, by omega⟩ := by
    have hcongr : ∀ {X₁ Y₁ X₂ Y₂ : BotPreserving} {α₁ : X₁ ⟶ Y₁} {α₂ : X₂ ⟶ Y₂},
        X₁ = X₂ → Y₁ = Y₂ → α₁ ≍ α₂ →
        (botPreservingToTopPreservingOp.map α₁).unop ≍
          (botPreservingToTopPreservingOp.map α₂).unop := by
      rintro X₁ Y₁ X₂ Y₂ α₁ α₂ rfl rfl hα; obtain rfl := eq_of_heq hα; rfl
    refine (hcongr ?_ ?_ (precomp_f_unit_dual a b)).trans
      (by rw [botPreservingToTopPreservingOp_map_σ]; rfl) <;>
      · -- Expose the botOrdinal object wrapper across the swapped endpoints.
        erw [botOrdinal_obj_eq, length_swapPath]
        repeat (first | erw [length_comp_path] | erw [length_fg_loopPow] |
          erw [length_gf_loopPow] | erw [length_f] | erw [length_id_path])
        congr 1; omega
  have hinc : ∀ {X₁ Y₁ X₂ Y₂ : TopPreserving} {α₁ : X₁ ⟶ Y₁} {α₂ : X₂ ⟶ Y₂},
      X₁ = X₂ → Y₁ = Y₂ → α₁ ≍ α₂ → inclusion.map α₁.hom ≍ inclusion.map α₂.hom := by
    rintro X₁ Y₁ X₂ Y₂ α₁ α₂ rfl rfl hα; obtain rfl := eq_of_heq hα; rfl
  exact hinc (by
      rw [topOrdinal_obj_eq]; congr 1
      simp only [length_comp_path, length_fg_loopPow, length_gf_loopPow,
        length_g, length_id_path]; omega)
    (by
      rw [topOrdinal_obj_eq]; congr 1
      simp only [length_comp_path, length_fg_loopPow, length_gf_loopPow,
        length_f, length_g]; omega) htop

private theorem precomp_f_unit_mem (l : minus ⟶ plus) (r : plus ⟶ plus) :
    plusOrdinal.map (f ◁ ((l ◁ unit) ▷ r)) ≍
      inclusion.map (topOrdinal.map ((l ◁ unit) ▷ r)).hom := by
  obtain ⟨a, rfl⟩ : ∃ a, l = (g ≫ f).loopPow a ≫ g :=
    ⟨(topOrdinal.obj l).obj.len, (loopPow_comp_g_topOrdinal_obj l).symm⟩
  obtain ⟨b, rfl⟩ : ∃ b, r = (f ≫ g).loopPow b :=
    ⟨(plusOrdinal.obj r).card, by
      rw [← plusSimplex_obj_ofCard _, ofCard_card, plusSimplex_obj_plusOrdinal_obj]⟩
  exact (precomp_f_unit_lhs a b).trans
    ((plusOrdinal_map_unit_whiskered a b).trans (precomp_f_unit_rhs a b).symm)

private theorem precomp_f_counit_lhs (a b : ℕ) :
    plusOrdinal.map (f ◁ (((g ≫ f).loopPow a ◁ counit) ▷ ((g ≫ f).loopPow b ≫ g))) ≍
      plusOrdinal.map ((((f ≫ g).loopPow a ≫ f) ◁ counit) ▷ (g ≫ (f ≫ g).loopPow b)) := by
  have hr' : (g ≫ f).loopPow b ≫ g = g ≫ (f ≫ g).loopPow b := by
    apply WalkingAdjunctionQuiver.length_injective
    rw [length_comp_path, length_comp_path, length_gf_loopPow, length_fg_loopPow, length_g]
    omega
  have hfl : f ≫ (g ≫ f).loopPow a = (f ≫ g).loopPow a ≫ f := by
    apply WalkingAdjunctionQuiver.length_injective
    rw [length_comp_path, length_comp_path, length_gf_loopPow, length_fg_loopPow, length_f]
    omega
  have h1 : f ◁ (((g ≫ f).loopPow a ◁ counit) ▷ ((g ≫ f).loopPow b ≫ g)) ≍
      ((f ≫ (g ≫ f).loopPow a) ◁ counit) ▷ ((g ≫ f).loopPow b ≫ g) := by
    rw [Bicategory.whisker_assoc_symm]
    simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
      eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
    rw [Bicategory.comp_whiskerLeft_symm]
    simp only [Bicategory.comp_whiskerRight, Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
      Bicategory.eqToHom_whiskerRight, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
    rfl
  have h2 : ∀ {u : plus ⟶ minus}, f ≫ (g ≫ f).loopPow a = u →
      ∀ {v : minus ⟶ plus}, (g ≫ f).loopPow b ≫ g = v →
      ((f ≫ (g ≫ f).loopPow a) ◁ counit) ▷ ((g ≫ f).loopPow b ≫ g) ≍ (u ◁ counit) ▷ v := by
    rintro u rfl v rfl; rfl
  refine plusOrdinal_map_heq_of_eq (by
      apply WalkingAdjunctionQuiver.length_injective
      simp only [length_comp_path, length_gf_loopPow, length_fg_loopPow, length_f, length_g]
      omega)
    (by
      apply WalkingAdjunctionQuiver.length_injective
      simp only [length_comp_path, length_id_path, length_gf_loopPow,
        length_fg_loopPow, length_f, length_g]; omega) (h1.trans (h2 hfl hr'))

private theorem precomp_f_counit_dual (a b : ℕ) :
    botOrdinal.map
        (dualCell (((g ≫ f).loopPow a ◁ counit) ▷ ((g ≫ f).loopPow b ≫ g))) ≍
      BotPreserving.δ (n := a + b) ⟨b, by omega⟩ := by
  have hdual : dualCell (((g ≫ f).loopPow a ◁ counit) ▷ ((g ≫ f).loopPow b ≫ g)) ≍
      ((f ≫ g).loopPow a ◁ unit) ▷ ((f ≫ g).loopPow b ≫ f) := by
    erw [dualCell_whiskerRight, dualCell_whiskerLeft, dualCell_counit]
    simp only [Bicategory.comp_whiskerRight, Bicategory.eqToHom_whiskerRight,
      Category.assoc, eqToHom_trans]
    -- Unfold WalkingAdjunctionQuiver.Obj eqToHom boundaries repeatedly.
    repeat (first | erw [eqToHom_comp_heq_iff] | erw [comp_eqToHom_heq_iff])
    have hsl : swapPath ((g ≫ f).loopPow a) = (f ≫ g).loopPow a := by
      rw [swapPath_loopPow, swapPath_comp, swapPath_g, swapPath_f]; rfl
    have hsr : swapPath ((g ≫ f).loopPow b ≫ g) = (f ≫ g).loopPow b ≫ f := by
      rw [swapPath_comp, swapPath_loopPow, swapPath_comp, swapPath_g, swapPath_f]; rfl
    have hlr : ∀ {l₁ l₂ : plus ⟶ plus} {r₁ r₂ : plus ⟶ minus},
        l₁ = l₂ → r₁ = r₂ → (l₁ ◁ unit) ▷ r₁ ≍ (l₂ ◁ unit) ▷ r₂ := by
      rintro l₁ l₂ r₁ r₂ rfl rfl; rfl
    exact hlr hsl hsr
  refine (botOrdinal_map_heq_of_eq ?_ ?_ hdual).trans (botOrdinal_map_unit_whiskered a b) <;>
    · apply WalkingAdjunctionQuiver.length_injective
      -- Unfold swapPath and loopPow lengths across the WalkingAdjunctionQuiver.Obj wrapper.
      erw [length_swapPath]
      repeat (first | erw [length_comp_path] | erw [length_fg_loopPow] |
        erw [length_gf_loopPow] | erw [length_f] | erw [length_id_path])

private theorem precomp_f_counit_rhs (a b : ℕ) :
    inclusion.map (topOrdinal.map
        (((g ≫ f).loopPow a ◁ counit) ▷ ((g ≫ f).loopPow b ≫ g))).hom ≍
      inclusion.map (TopPreserving.σ (n := a + b) ⟨b, by omega⟩).hom := by
  rw [topOrdinal_map]
  have htop : (botPreservingToTopPreservingOp.map (botOrdinal.map
      (dualCell (((g ≫ f).loopPow a ◁ counit) ▷ ((g ≫ f).loopPow b ≫ g))))).unop ≍
      TopPreserving.σ (n := a + b) ⟨b, by omega⟩ := by
    have hcongr : ∀ {X₁ Y₁ X₂ Y₂ : BotPreserving} {α₁ : X₁ ⟶ Y₁} {α₂ : X₂ ⟶ Y₂},
        X₁ = X₂ → Y₁ = Y₂ → α₁ ≍ α₂ →
        (botPreservingToTopPreservingOp.map α₁).unop ≍
          (botPreservingToTopPreservingOp.map α₂).unop := by
      rintro X₁ Y₁ X₂ Y₂ α₁ α₂ rfl rfl hα; obtain rfl := eq_of_heq hα; rfl
    refine (hcongr ?_ ?_ (precomp_f_counit_dual a b)).trans
      (by rw [botPreservingToTopPreservingOp_map_δ]; rfl) <;>
      · -- Expose the botOrdinal object wrapper across the swapped endpoints.
        erw [botOrdinal_obj_eq, length_swapPath]
        simp only [length_comp_path, length_gf_loopPow, length_f, length_g, length_id_path]
        congr 1; omega
  have hinc : ∀ {X₁ Y₁ X₂ Y₂ : TopPreserving} {α₁ : X₁ ⟶ Y₁} {α₂ : X₂ ⟶ Y₂},
      X₁ = X₂ → Y₁ = Y₂ → α₁ ≍ α₂ → inclusion.map α₁.hom ≍ inclusion.map α₂.hom := by
    rintro X₁ Y₁ X₂ Y₂ α₁ α₂ rfl rfl hα; obtain rfl := eq_of_heq hα; rfl
  exact hinc (by
      rw [topOrdinal_obj_eq]; congr 1
      simp only [length_comp_path, length_gf_loopPow, length_f, length_g]; omega)
    (by
      rw [topOrdinal_obj_eq]; congr 1
      simp only [length_comp_path, length_gf_loopPow, length_g, length_id_path]; omega) htop

private theorem precomp_f_counit_mem (l : minus ⟶ minus) (r : minus ⟶ plus) :
    plusOrdinal.map (f ◁ ((l ◁ counit) ▷ r)) ≍
      inclusion.map (topOrdinal.map ((l ◁ counit) ▷ r)).hom := by
  obtain ⟨a, rfl⟩ : ∃ a, l = (g ≫ f).loopPow a := by
    refine ⟨l.length / 2, WalkingAdjunctionQuiver.length_injective _ _ ?_⟩
    have hev : l.length % 2 = 0 := l.walkingAdjunction_length_mod_two
    rw [length_gf_loopPow]; omega
  obtain ⟨b, rfl⟩ : ∃ b, r = (g ≫ f).loopPow b ≫ g :=
    ⟨(topOrdinal.obj r).obj.len, (loopPow_comp_g_topOrdinal_obj r).symm⟩
  exact (precomp_f_counit_lhs a b).trans
    ((plusOrdinal_map_counit_whiskered a b).trans (precomp_f_counit_rhs a b).symm)

/-- Prepending `f` to a mixed cell from `minus` to `plus` forgets preservation
of the greatest vertex. -/
theorem precomp_f_comp_plusOrdinal :
    precomp plus f ⋙ plusOrdinal =
      topOrdinal ⋙ wideSubcategoryInclusion preservesTop ⋙ inclusion := by
  refine CategoryTheory.Functor.ext plusOrdinal_obj_f_comp ?_
  let W : MorphismProperty (minus ⟶ plus) := fun _ _ α ↦
    plusOrdinal.map (f ◁ α) ≍ inclusion.map (topOrdinal.map α).hom
  have hmult : W.IsMultiplicative := {
    id_mem p := by
      dsimp only [W]
      rw [Bicategory.whiskerLeft_id, plusOrdinal.map_id, topOrdinal.map_id, WideSubcategory.id_def,
        inclusion.map_id]
      congr 1
      exact plusOrdinal_obj_f_comp p
    comp_mem α β hα hβ := by
      dsimp only [W] at hα hβ ⊢
      rw [Bicategory.whiskerLeft_comp, plusOrdinal.map_comp, topOrdinal.map_comp,
        WideSubcategory.comp_def, inclusion.map_comp]
      exact heq_comp (plusOrdinal_obj_f_comp _) (plusOrdinal_obj_f_comp _)
        (plusOrdinal_obj_f_comp _) hα hβ }
  have htop : W = ⊤ :=
    MorphismProperty.eq_top_of_walkingAdjunction_generators W precomp_f_unit_mem
      precomp_f_counit_mem
  intro p q α
  have hα : W α := W.of_eq_top htop α
  exact (conj_eqToHom_iff_heq _ _ (plusOrdinal_obj_f_comp p)
    (plusOrdinal_obj_f_comp q)).mpr hα

/-- Left whiskering a mixed cell from `minus` to `plus` by `f` forgets preservation
of the greatest vertex, with explicit boundary transports. -/
theorem plusOrdinal_map_whiskerLeft_f {p q : minus ⟶ plus} (α : p ⟶ q) :
    plusOrdinal.map (f ◁ α) =
      eqToHom (plusOrdinal_obj_f_comp p) ≫
        inclusion.map (topOrdinal.map α).hom ≫
          eqToHom (plusOrdinal_obj_f_comp q).symm :=
  Functor.congr_hom precomp_f_comp_plusOrdinal α

/-- Concatenating a mixed path from `minus` to `plus` with a positive endopath
gives their top-preserving ordinal sum, with the positive factor first. -/
theorem topOrdinal_obj_comp_plus (p : minus ⟶ plus) (r : plus ⟶ plus) :
    topOrdinal.obj (p ≫ r) =
      TopPreserving.ordinalSum.obj (plusOrdinal.obj r, topOrdinal.obj p) := by
  apply WideSubcategory.ext
  apply WithInitial.of.inj
  calc
    inclusion.obj (topOrdinal.obj (p ≫ r)).obj = plusOrdinal.obj (f ≫ (p ≫ r)) :=
      (plusOrdinal_obj_f_comp (p ≫ r)).symm
    _ = plusOrdinal.obj ((f ≫ p) ≫ r) := by rw [Strict.assoc]
    _ = plusOrdinal.obj r ⊗ plusOrdinal.obj (f ≫ p) := plusOrdinal_obj_comp _ _
    _ = plusOrdinal.obj r ⊗ inclusion.obj (topOrdinal.obj p).obj := by
      rw [plusOrdinal_obj_f_comp]
    _ = inclusion.obj (TopPreserving.ordinalSum.obj (plusOrdinal.obj r, topOrdinal.obj p)).obj :=
      (inclusion_obj_ordinalSumLeftObj _ _).symm

/-- Horizontal pasting of a mixed cell from `minus` to `plus` with a positive
endomorphism cell is top-preserving ordinal sum, with reversed factors. Positive
source and target paths may be empty. -/
theorem topOrdinal_map_whiskerRight_comp_whiskerLeft_plus
    {p q : minus ⟶ plus} {r s : plus ⟶ plus} (α : p ⟶ q) (β : r ⟶ s) :
    topOrdinal.map (α ▷ r ≫ q ◁ β) =
      eqToHom (topOrdinal_obj_comp_plus p r) ≫
        TopPreserving.ordinalSum.map (plusOrdinal.map β ×ₘ topOrdinal.map α) ≫
          eqToHom (topOrdinal_obj_comp_plus q s).symm := by
  let incl : TopPreserving ⥤ AugmentedSimplexCategory :=
    wideSubcategoryInclusion preservesTop ⋙ inclusion
  have : incl.Faithful := inferInstanceAs (wideSubcategoryInclusion _ ⋙ inclusion).Faithful
  apply incl.map_injective
  conv_rhs => simp only [Functor.map_comp, eqToHom_map]
  simp only [incl, Functor.comp_map, wideSubcategoryInclusion.map,
    TopPreserving.ordinalSum_map_hom]
  -- Reduce the WideSubcategory wrappers in TopPreserving.ordinalSum to
  -- inclusion_map_ordinalSumLeft.
  erw [inclusion_map_ordinalSumLeft]
  have hcell : eqToHom (Strict.assoc f p r).symm ≫ ((f ◁ α) ▷ r ≫ (f ≫ q) ◁ β) ≫
      eqToHom (Strict.assoc f q s) = f ◁ (α ▷ r ≫ q ◁ β) := by
    rw [Bicategory.whiskerLeft_comp, Bicategory.whisker_assoc, Bicategory.comp_whiskerLeft]
    simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, Category.assoc,
      eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]
  have hf := congrArg plusOrdinal.map hcell.symm
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map] at hf
  rw [plusOrdinal_map_whiskerLeft_f, plusOrdinal_map_whiskerRight_comp_whiskerLeft,
    plusOrdinal_map_whiskerLeft_f] at hf
  apply eq_of_heq
  -- Reassociate and strip eqToHom transports across the WideSubcategory wrapper.
  repeat erw [Category.assoc]
  repeat (first | erw [eqToHom_trans] | erw [heq_eqToHom_comp_iff] | erw [heq_comp_eqToHom_iff])
  have hh := heq_of_eq hf
  simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff, heq_eqToHom_comp_iff,
    heq_comp_eqToHom_iff] at hh
  refine hh.trans ?_
  have hten : ∀ {A₁ A₂ B C : AugmentedSimplexCategory} {g₁ : A₁ ⟶ A₂} {g₂ : B ⟶ C}
      (hA : A₁ = B) (hB : A₂ = C), g₁ ≍ eqToHom hA ≫ g₂ ≫ eqToHom hB.symm →
      (plusOrdinal.map β ⊗ₘ g₁) ≍ (plusOrdinal.map β ⊗ₘ g₂) := by
    rintro A₁ A₂ B C g₁ g₂ rfl rfl h
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
    obtain rfl := eq_of_heq h
    rfl
  exact hten (plusOrdinal_obj_f_comp p) (plusOrdinal_obj_f_comp q) HEq.rfl

/-- Right whiskering a mixed cell from `minus` to `plus` by a positive endopath
prepends the positive ordinal block to the top-preserving ordinal map. -/
theorem topOrdinal_map_whiskerRight_plus {p q : minus ⟶ plus}
    (α : p ⟶ q) (r : plus ⟶ plus) :
    topOrdinal.map (α ▷ r) =
      eqToHom (topOrdinal_obj_comp_plus p r) ≫
        TopPreserving.ordinalSum.map (𝟙 (plusOrdinal.obj r) ×ₘ topOrdinal.map α) ≫
          eqToHom (topOrdinal_obj_comp_plus q r).symm := by
  have h := topOrdinal_map_whiskerRight_comp_whiskerLeft_plus α (𝟙 r)
  simpa only [Bicategory.whiskerLeft_id, Category.comp_id, plusOrdinal.map_id] using h

/-- Left whiskering a positive cell by a mixed path from `minus` to `plus`
applies the positive ordinal map on the first block and fixes the second block. -/
theorem topOrdinal_map_whiskerLeft_plus (r : minus ⟶ plus)
    {p q : plus ⟶ plus} (α : p ⟶ q) :
    topOrdinal.map (r ◁ α) =
      eqToHom (topOrdinal_obj_comp_plus r p) ≫
        TopPreserving.ordinalSum.map (plusOrdinal.map α ×ₘ 𝟙 (topOrdinal.obj r)) ≫
          eqToHom (topOrdinal_obj_comp_plus r q).symm := by
  have h := topOrdinal_map_whiskerRight_comp_whiskerLeft_plus (𝟙 r) α
  simpa only [Bicategory.id_whiskerRight, Category.id_comp, topOrdinal.map_id] using h

/-- The two-variable horizontal composition functor `hom(-,+) × hom(+,+) → hom(-,+)`
is intertwined with top-preserving ordinal sum, with reversed factors. -/
theorem uncurry_precomposing_comp_topOrdinal_plus :
    Functor.uncurry.obj (precomposing minus plus plus) ⋙ topOrdinal =
      (topOrdinal.prod plusOrdinal) ⋙
        CategoryTheory.Prod.swap _ _ ⋙ TopPreserving.ordinalSum := by
  refine CategoryTheory.Functor.ext (fun X ↦ topOrdinal_obj_comp_plus X.1 X.2) ?_
  intro X Y α
  exact topOrdinal_map_whiskerRight_comp_whiskerLeft_plus α.1 α.2

/-- Postcomposition by a positive endopath is intertwined with top-preserving
ordinal sum by its positive ordinal on the left. -/
theorem postcomp_comp_topOrdinal_plus (r : plus ⟶ plus) :
    postcomp minus r ⋙ topOrdinal =
      ((Functor.const (minus ⟶ plus)).obj (plusOrdinal.obj r)).prod' topOrdinal ⋙
        TopPreserving.ordinalSum := by
  refine CategoryTheory.Functor.ext (fun p ↦ topOrdinal_obj_comp_plus p r) ?_
  intro p q α
  exact topOrdinal_map_whiskerRight_plus α r

/-- Precomposition by a mixed path from `minus` to `plus` is intertwined with
top-preserving ordinal sum by its top-preserving ordinal on the right. -/
theorem precomp_comp_topOrdinal_plus (r : minus ⟶ plus) :
    precomp plus r ⋙ topOrdinal =
      plusOrdinal.prod' ((Functor.const (plus ⟶ plus)).obj (topOrdinal.obj r)) ⋙
        TopPreserving.ordinalSum := by
  refine CategoryTheory.Functor.ext (fun p ↦ topOrdinal_obj_comp_plus r p) ?_
  intro p q α
  exact topOrdinal_map_whiskerLeft_plus r α

end TauCeti.WalkingAdjunction
