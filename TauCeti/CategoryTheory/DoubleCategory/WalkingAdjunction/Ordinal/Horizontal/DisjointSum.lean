/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.Gluing
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.Negative
public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving.DisjointSum.Duality
public import Mathlib.CategoryTheory.Functor.Currying
import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Generation
import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Faithful
import TauCeti.CategoryTheory.Bicategory.Basic
import TauCeti.CategoryTheory.Bicategory.Strict.Basic
import TauCeti.CategoryTheory.EqToHom

/-!
# Mixed-to-negative horizontal composition as disjoint ordinal sum

Horizontal composition of a mixed cell from `minus` to `plus` with a mixed cell from
`plus` to `minus` into the negative endomorphism category `minus ⟶ minus` corresponds under
`minusOrdinal ⋙ cut` to disjoint ordinal sum `botTopOrdinalSum`, with the factor order
reversed so the bottom-preserving ordinal comes first and the top-preserving ordinal comes second.
Equivalently, under `minusOrdinal`, it corresponds to `botTopOrdinalSum ⋙ uncut`.

Right whiskering reduces by cell reversal to mixed right whiskering (`Ordinal/Gluing.lean`)
and cut duality (`DisjointSum/Duality.lean`). Left whiskering reduces by `WalkingAdjunction`
generator induction to doubly whiskered unit and counit cells.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.

Reuse Robin Carlier's ordinal sum in Mathlib through `botTopOrdinalSum`, the finite-order
cut duality `cutIsoCat`, and generator induction for walking-adjunction hom-categories.
-/

public noncomputable section

namespace TauCeti.WalkingAdjunction

open CategoryTheory CategoryTheory.Bicategory Opposite Simplicial
open TauCeti.SimplexCategory TauCeti.AugmentedSimplexCategory _root_.AugmentedSimplexCategory
open scoped CategoryTheory.Prod

private theorem dualCell_heq {X₁ X₂ Y₁ Y₂ : WalkingAdjunction}
    {p₁ q₁ : X₁ ⟶ Y₁} {p₂ q₂ : X₂ ⟶ Y₂} {α : p₁ ⟶ q₁} {β : p₂ ⟶ q₂}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) (hp : p₁ ≍ p₂) (hq : q₁ ≍ q₂) (h : α ≍ β) :
    dualCell α ≍ dualCell β := by
  subst hX hY
  obtain rfl := eq_of_heq hp
  obtain rfl := eq_of_heq hq
  obtain rfl := eq_of_heq h
  rfl

private theorem prod_heq {C D : Type*} [Category C] [Category D]
    {X₁ X₂ : C} {Y₁ Y₂ : D} {X₁' X₂' : C} {Y₁' Y₂' : D}
    {f₁ : X₁ ⟶ X₁'} {g₁ : Y₁ ⟶ Y₁'} {f₂ : X₂ ⟶ X₂'} {g₂ : Y₂ ⟶ Y₂'}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) (hX' : X₁' = X₂') (hY' : Y₁' = Y₂')
    (hf : f₁ ≍ f₂) (hg : g₁ ≍ g₂) :
    (f₁ ×ₘ g₁) ≍ (f₂ ×ₘ g₂) := by
  subst hX hY hX' hY'
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  rfl

private theorem endpointPreserving_δ_heq {m₁ m₂ : ℕ} (hm : m₁ = m₂) (i : ℕ)
    (hi₁ : i < m₁ + 1) (hi₂ : i < m₂ + 1) :
    EndpointPreserving.δ (n := m₁) ⟨i, hi₁⟩ ≍ EndpointPreserving.δ (n := m₂) ⟨i, hi₂⟩ := by
  subst hm; rfl

private theorem endpointPreserving_σ_heq {m₁ m₂ : ℕ} (hm : m₁ = m₂) (i : ℕ)
    (hi₁ : i < m₁ + 1) (hi₂ : i < m₂ + 1) :
    EndpointPreserving.σ (n := m₁) ⟨i, hi₁⟩ ≍ EndpointPreserving.σ (n := m₂) ⟨i, hi₂⟩ := by
  subst hm; rfl

private theorem botTopOrdinalSum_map_bot_id_heq {r s : plus ⟶ minus} {α : r ⟶ s}
    {n₁ n₂ : ℕ} {β : BotPreserving.mk n₁ ⟶ BotPreserving.mk n₂} (k : ℕ)
    (hr : botOrdinal.obj r = BotPreserving.mk n₁)
    (hs : botOrdinal.obj s = BotPreserving.mk n₂)
    (hα : botOrdinal.map α ≍ β) :
    botTopOrdinalSum.map
        (botOrdinal.map α ×ₘ 𝟙 (topOrdinal.obj ((g ≫ f).loopPow k ≫ g))) ≍
      botTopOrdinalSum.map
        (X := (BotPreserving.mk n₁, TopPreserving.mk k))
        (Y := (BotPreserving.mk n₂, TopPreserving.mk k))
        (β, 𝟙 (TopPreserving.mk k)) :=
  botTopOrdinalSum.map_heq
    (Prod.ext hr (topOrdinal_obj_loopPow_comp_g k))
    (Prod.ext hs (topOrdinal_obj_loopPow_comp_g k))
    (prod_heq hr (topOrdinal_obj_loopPow_comp_g k) hs (topOrdinal_obj_loopPow_comp_g k)
      hα (congr_arg_heq (fun X ↦ 𝟙 X) (topOrdinal_obj_loopPow_comp_g k)))

private theorem cut_op_map_heq {A₁ A₂ B₁ B₂ : AugmentedSimplexCategory}
    {f : A₁ ⟶ B₁} {g : A₂ ⟶ B₂} (hA : A₁ = A₂) (hB : B₁ = B₂) (h : f ≍ g) :
    cut.map f.op ≍ cut.map g.op := by
  subst hA hB
  obtain rfl := eq_of_heq h
  rfl

private theorem cut_map_inclusion_σ {m : ℕ} (i : Fin (m + 1)) :
    cut.map (inclusion.map (_root_.SimplexCategory.σ (n := m) i)).op =
      EndpointPreserving.δ i := by
  have h := Functor.congr_hom inclusion_op_comp_cut (_root_.SimplexCategory.σ (n := m) i).op
  simpa using h.trans (II.toEndpointPreserving_map_σ_op i)

private theorem cut_map_inclusion_δ {m : ℕ} (i : Fin (m + 2)) :
    cut.map (inclusion.map (_root_.SimplexCategory.δ (n := m) i)).op =
      EndpointPreserving.σ i := by
  have h := Functor.congr_hom inclusion_op_comp_cut (_root_.SimplexCategory.δ (n := m) i).op
  simpa using h.trans (II.toEndpointPreserving_map_δ_op i)

private theorem normalPath_plus_plus_eq (n : ℕ) :
    WalkingAdjunctionQuiver.normalPath .plus .plus n = (f ≫ g).loopPow n := by
  rw [WalkingAdjunctionQuiver.normalPath_plus_plus]
  induction n with
  | zero => simp [Quiver.Path.loopPow_zero]
  | succ n ih => rw [WalkingAdjunctionQuiver.plusLoop_succ, Quiver.Path.loopPow_succ, ih]; rfl

private theorem normalPath_minus_minus_eq (n : ℕ) :
    WalkingAdjunctionQuiver.normalPath .minus .minus n = (g ≫ f).loopPow n := by
  rw [WalkingAdjunctionQuiver.normalPath_minus_minus]
  induction n with
  | zero => simp [Quiver.Path.loopPow_zero]
  | succ n ih => rw [WalkingAdjunctionQuiver.minusLoop_succ, Quiver.Path.loopPow_succ, ih]; rfl

private theorem swapPath_eq_of_length_plus {p : minus ⟶ minus} {q : plus ⟶ plus}
    (h : Quiver.Path.length p = Quiver.Path.length q) :
    swapPath p = q :=
  WalkingAdjunctionQuiver.length_injective _ _ ((length_swapPath p).trans h)

private theorem path_heq_of_length {a b : WalkingAdjunction} {p q : a ⟶ b}
    (h : Quiver.Path.length p = Quiver.Path.length q) :
    p ≍ q :=
  heq_of_eq (WalkingAdjunctionQuiver.length_injective _ _ h)

private theorem plusOrdinal_obj_swapPath_eq {q : minus ⟶ minus} {n : ℕ}
    (hq : Quiver.Path.length q = 2 * (n + 1)) :
    plusOrdinal.obj (swapPath q) = inclusion.obj ⦋n⦌ := by
  have hp : swapPath q = (f ≫ g).loopPow (n + 1) :=
    swapPath_eq_of_length_plus (by rw [hq, length_fg_loopPow])
  -- `swap_minus = plus` aligns `swapPath q` with the positive domain.
  erw [hp, plusOrdinal_obj_loopPow]
  rfl

private theorem cut_op_plusOrdinal_dual_heq {p₁ p₂ q₁ q₂ : minus ⟶ minus}
    {α : p₁ ⟶ p₂} {β : q₁ ⟶ q₂} {p₁' p₂' : plus ⟶ plus} {α' : p₁' ⟶ p₂'}
    {n₁ n₂ : ℕ} {m : _root_.SimplexCategory.mk n₁ ⟶ _root_.SimplexCategory.mk n₂}
    (hp₁ : Quiver.Path.length p₁ = 2 * (n₂ + 1))
    (hp₂ : Quiver.Path.length p₂ = 2 * (n₁ + 1))
    (hq₁ : Quiver.Path.length p₁ = Quiver.Path.length q₁)
    (hq₂ : Quiver.Path.length p₂ = Quiver.Path.length q₂)
    (hqp₁ : Quiver.Path.length q₂ = Quiver.Path.length p₁')
    (hqp₂ : Quiver.Path.length q₁ = Quiver.Path.length p₂')
    (hcell : α ≍ β) (hdual : dualCell β ≍ α')
    (hplus : plusOrdinal.map α' ≍ inclusion.map m) :
    cut.map (plusOrdinal.map (dualCell α)).op ≍ cut.map (inclusion.map m).op :=
  cut_op_map_heq (plusOrdinal_obj_swapPath_eq hp₂) (plusOrdinal_obj_swapPath_eq hp₁)
    ((plusOrdinal.map_heq (swapPath_eq_of_length_plus (hq₂.trans hqp₁))
      (swapPath_eq_of_length_plus (hq₁.trans hqp₂))
      ((dualCell_heq rfl rfl (path_heq_of_length hq₁) (path_heq_of_length hq₂)
        hcell).trans hdual)).trans hplus)

/-- Postcomposition by a mixed path from `plus` to `minus` is intertwined with disjoint
ordinal sum by its bottom-preserving ordinal on the left. -/
theorem postcomp_comp_minusOrdinal_cut (r : plus ⟶ minus) :
    postcomp minus r ⋙ minusOrdinal ⋙ cut =
      ((Functor.const (minus ⟶ plus)).obj (botOrdinal.obj r)).prod' topOrdinal ⋙
        botTopOrdinalSum := by
  have htop : topOrdinal.obj (swapPath r) = ⟨(botOrdinal.obj r).obj⟩ := by
    apply WideSubcategory.ext
    -- `swap plus = minus` and `swap minus = plus` hold definitionally.
    erw [topOrdinal_obj_eq, botOrdinal_obj_eq, length_swapPath]
  have hpost : postcomp (swap minus) (swapPath r) =
      postcomp plus (swapPath r : minus ⟶ plus) := rfl
  have hgluing : (postcomp plus (swapPath r : minus ⟶ plus) ⋙ plusOrdinal).op =
      (botOrdinal ⋙
        ((Functor.const BotPreserving).obj (topOrdinal.obj (swapPath r))).prod' (𝟭 _) ⋙
          EndpointGluing.functor ⋙ inclusion).op :=
    congrArg Functor.op (postcomp_comp_plusOrdinal_mixed (swapPath r))
  calc
    postcomp minus r ⋙ minusOrdinal ⋙ cut
      = (postcomp minus r ⋙ dualHom minus minus) ⋙ plusOrdinal.op ⋙ cut := rfl
    _ = dualHom minus plus ⋙
          (postcomp plus (swapPath r : minus ⟶ plus) ⋙ plusOrdinal).op ⋙ cut := by
          rw [postcomp_comp_dualHom, hpost]; rfl
    _ = dualHom minus plus ⋙ botOrdinal.op ⋙
          (((Functor.const BotPreserving).obj (topOrdinal.obj (swapPath r))).prod' (𝟭 _)).op ⋙
            EndpointGluing.functor.op ⋙ inclusion.op ⋙ cut := by
          rw [hgluing]; rfl
    _ = (dualHom minus plus ⋙ botOrdinal.op ⋙
          (((Functor.const BotPreserving).obj (topOrdinal.obj (swapPath r))).prod' (𝟭 _)).op ⋙
            (prodOpEquiv TopPreserving BotPreserving).functor ⋙
              topPreservingOpToBotPreserving.prod botPreservingToTopPreservingOp.leftOp) ⋙
          botTopOrdinalSum := by
          rw [endpointGluing_op_comp_cut]; rfl
    _ = ((Functor.const (minus ⟶ plus)).obj (botOrdinal.obj r)).prod' topOrdinal ⋙
          botTopOrdinalSum := by
          congr 1
          rw [htop]
          refine CategoryTheory.Functor.hext (fun _ ↦ rfl) fun p q α ↦ heq_of_eq ?_
          apply Prod.ext
          · exact topPreservingOpToBotPreserving.map_id _
          · rfl

/-- Under `minusOrdinal ⋙ cut`, the composite `p ≫ r` of mixed paths is the disjoint ordinal sum
of `botOrdinal.obj r` followed by `topOrdinal.obj p`. -/
theorem cut_minusOrdinal_obj_comp (p : minus ⟶ plus) (r : plus ⟶ minus) :
    cut.obj (minusOrdinal.obj (p ≫ r)) =
      botTopOrdinalSum.obj (botOrdinal.obj r, topOrdinal.obj p) :=
  Functor.congr_obj (postcomp_comp_minusOrdinal_cut r) p

/-- Right whiskering a mixed cell from `minus` to `plus` by a mixed path from `plus` to
`minus` fixes the bottom-preserving factor and acts on the top-preserving factor in
disjoint ordinal sum. -/
theorem cut_minusOrdinal_map_whiskerRight {p q : minus ⟶ plus}
    (α : p ⟶ q) (r : plus ⟶ minus) :
    cut.map (minusOrdinal.map (α ▷ r)) =
      eqToHom (cut_minusOrdinal_obj_comp p r) ≫
        botTopOrdinalSum.map (𝟙 (botOrdinal.obj r) ×ₘ topOrdinal.map α) ≫
          eqToHom (cut_minusOrdinal_obj_comp q r).symm :=
  Functor.congr_hom (postcomp_comp_minusOrdinal_cut r) α

private theorem cut_minusOrdinal_precomp_unit_mem
    (p : minus ⟶ plus) (l : plus ⟶ plus) (r : plus ⟶ minus) :
    cut.map (minusOrdinal.map (p ◁ ((l ◁ unit) ▷ r))) ≍
      botTopOrdinalSum.map (botOrdinal.map ((l ◁ unit) ▷ r) ×ₘ 𝟙 (topOrdinal.obj p)) := by
  obtain ⟨k, rfl⟩ : ∃ k, p = (g ≫ f).loopPow k ≫ g :=
    ⟨(topOrdinal.obj p).obj.len, (loopPow_comp_g_topOrdinal_obj p).symm⟩
  obtain ⟨a, rfl⟩ : ∃ a, l = (f ≫ g).loopPow a :=
    ⟨l.length / 2,
      ((normalPath_plus_plus_eq _).symm.trans l.walkingAdjunction_normalPath_length_div_two).symm⟩
  obtain ⟨b, rfl⟩ : ∃ b, r = (f ≫ g).loopPow b ≫ f :=
    ⟨(botOrdinal.obj r).obj.len, (loopPow_comp_f_botOrdinal_obj r).symm⟩
  have hcell : ((g ≫ f).loopPow k ≫ g) ◁ (((f ≫ g).loopPow a ◁ unit) ▷ ((f ≫ g).loopPow b ≫ f)) ≍
      (((g ≫ f).loopPow (k + a) ≫ g) ◁ unit) ▷ ((f ≫ g).loopPow b ≫ f) :=
    (Bicategory.whiskerLeft_whiskerLeft_whiskerRight_heq _ _ _ _).trans
      (Bicategory.whiskerLeft_whiskerRight_heq (gf_loopPow_comp_g_comp_fg_loopPow k a)
        rfl rfl HEq.rfl rfl)
  have hdual : dualCell ((((g ≫ f).loopPow (k + a) ≫ g) ◁ unit) ▷ ((f ≫ g).loopPow b ≫ f)) ≍
      (((f ≫ g).loopPow (k + a) ≫ f) ◁ counit) ▷ (g ≫ (f ≫ g).loopPow b) :=
    (dualCell_whiskerLeft_whiskerRight_heq _ _ _).trans
      (Bicategory.whiskerLeft_whiskerRight_heq (by simp [swap]) rfl rfl
        (heq_of_eq dualCell_unit) (by simp [swap, gf_loopPow_comp_g]))
  have hlhs := (cut_op_plusOrdinal_dual_heq (n₁ := k + a + b + 1) (n₂ := k + a + b)
    (by
      simp only [length_comp, length_id, length_gf_loopPow, length_fg_loopPow, length_f, length_g]
      omega)
    (by simp only [length_comp, length_gf_loopPow, length_fg_loopPow, length_f, length_g]; omega)
    (by
      simp only [length_comp, length_id, length_gf_loopPow, length_fg_loopPow, length_f, length_g]
      omega)
    (by simp only [length_comp, length_gf_loopPow, length_fg_loopPow, length_f, length_g]; omega)
    (by simp only [length_comp, length_gf_loopPow, length_fg_loopPow, length_f, length_g]; omega)
    (by
      simp only [length_comp, length_id, length_gf_loopPow, length_fg_loopPow, length_f, length_g]
      omega)
    hcell hdual (plusOrdinal_map_counit_whiskered (k + a) b)).trans
    (heq_of_eq (cut_map_inclusion_σ (m := k + a + b) ⟨b, by omega⟩))
  have hrhs :
      botTopOrdinalSum.map (botOrdinal.map (((f ≫ g).loopPow a ◁ unit) ▷
          ((f ≫ g).loopPow b ≫ f)) ×ₘ 𝟙 (topOrdinal.obj ((g ≫ f).loopPow k ≫ g))) ≍
        EndpointPreserving.δ (n := a + b + k) ⟨b, by omega⟩ :=
    (botTopOrdinalSum_map_bot_id_heq k
      (by rw [Strict.comp_id, fg_loopPow_comp_fg_loopPow_comp_f, botOrdinal_obj_loopPow_comp_f])
      (by
        rw [loopPow_comp_self, fg_loopPow_comp_fg_loopPow_comp_f, botOrdinal_obj_loopPow_comp_f]
        exact congrArg BotPreserving.mk (by omega))
      (botOrdinal_map_unit_whiskered a b)).trans
      -- `erw` unfolds `botTopOrdinalSum.obj` to `EndpointPreserving.mk`.
      ((heq_of_eq (botTopOrdinalSum_map_δ_id (n := a + b) (k := k) ⟨b, by omega⟩)).trans
        (by erw [comp_eqToHom_heq_iff]))
  exact hlhs.trans ((endpointPreserving_δ_heq (by omega) b (by omega) (by omega)).trans hrhs.symm)

private theorem cut_minusOrdinal_precomp_counit_lhs (k a b : ℕ) :
    cut.map (minusOrdinal.map
      (((g ≫ f).loopPow k ≫ g) ◁ ((((f ≫ g).loopPow a ≫ f) ◁ counit) ▷
        (g ≫ f).loopPow b))) ≍
      EndpointPreserving.σ (n := k + a + b + 1) ⟨b, by omega⟩ := by
  have hcell : ((g ≫ f).loopPow k ≫ g) ◁ ((((f ≫ g).loopPow a ≫ f) ◁ counit) ▷ (g ≫ f).loopPow b) ≍
      ((g ≫ f).loopPow (k + a + 1) ◁ counit) ▷ (g ≫ f).loopPow b :=
    (Bicategory.whiskerLeft_whiskerLeft_whiskerRight_heq _ _ _ _).trans
      (Bicategory.whiskerLeft_whiskerRight_heq
        (by
          have h := WalkingAdjunctionQuiver.normalPath_comp .minus .plus .minus k a
          rwa [WalkingAdjunctionQuiver.normalPath_minus_plus,
            WalkingAdjunctionQuiver.normalPath_plus_minus,
            ← WalkingAdjunctionQuiver.normalPath_minus_minus, normalPath_minus_minus_eq,
            ← WalkingAdjunctionQuiver.normalPath_plus_plus, normalPath_plus_plus_eq,
            normalPath_minus_minus_eq] at h)
        rfl rfl HEq.rfl rfl)
  have hdual : dualCell (((g ≫ f).loopPow (k + a + 1) ◁ counit) ▷ (g ≫ f).loopPow b) ≍
      ((f ≫ g).loopPow (k + a + 1) ◁ unit) ▷ (f ≫ g).loopPow b :=
    (dualCell_whiskerLeft_whiskerRight_heq _ _ _).trans <|
      Bicategory.whiskerLeft_whiskerRight_heq
        (by rw [← normalPath_minus_minus_eq, ← normalPath_plus_plus_eq]
            exact swapPath_normalPath .minus .minus _)
        rfl rfl (heq_of_eq dualCell_counit)
        (by rw [← normalPath_minus_minus_eq, ← normalPath_plus_plus_eq]
            exact swapPath_normalPath .minus .minus _)
  exact (cut_op_plusOrdinal_dual_heq (n₁ := k + a + b) (n₂ := k + a + b + 1)
    (by simp only [length_comp, length_gf_loopPow, length_fg_loopPow, length_f, length_g]; omega)
    (by
      simp only [length_comp, length_id, length_gf_loopPow, length_fg_loopPow, length_f, length_g]
      omega)
    (by simp only [length_comp, length_gf_loopPow, length_fg_loopPow, length_f, length_g]; omega)
    (by
      simp only [length_comp, length_id, length_gf_loopPow, length_fg_loopPow, length_f, length_g]
      omega)
    (by simp only [length_comp, length_id, length_gf_loopPow, length_fg_loopPow])
    (by simp only [length_comp, length_gf_loopPow, length_fg_loopPow, length_f, length_g])
    hcell hdual (plusOrdinal_map_unit_whiskered (n := k + a + 1) (m := b)
      (k := k + a + b) (by omega))).trans
    (heq_of_eq (cut_map_inclusion_δ (m := k + a + b) ⟨b, by omega⟩))

private theorem cut_minusOrdinal_precomp_counit_mem
    (p : minus ⟶ plus) (l : plus ⟶ minus) (r : minus ⟶ minus) :
    cut.map (minusOrdinal.map (p ◁ ((l ◁ counit) ▷ r))) ≍
      botTopOrdinalSum.map (botOrdinal.map ((l ◁ counit) ▷ r) ×ₘ 𝟙 (topOrdinal.obj p)) := by
  obtain ⟨k, rfl⟩ : ∃ k, p = (g ≫ f).loopPow k ≫ g :=
    ⟨(topOrdinal.obj p).obj.len, (loopPow_comp_g_topOrdinal_obj p).symm⟩
  obtain ⟨a, rfl⟩ : ∃ a, l = (f ≫ g).loopPow a ≫ f :=
    ⟨(botOrdinal.obj l).obj.len, (loopPow_comp_f_botOrdinal_obj l).symm⟩
  obtain ⟨b, rfl⟩ : ∃ b, r = (g ≫ f).loopPow b :=
    ⟨r.length / 2,
      ((normalPath_minus_minus_eq _).symm.trans r.walkingAdjunction_normalPath_length_div_two).symm⟩
  have hrhs :
      botTopOrdinalSum.map (botOrdinal.map ((((f ≫ g).loopPow a ≫ f) ◁ counit) ▷
          (g ≫ f).loopPow b) ×ₘ 𝟙 (topOrdinal.obj ((g ≫ f).loopPow k ≫ g))) ≍
        EndpointPreserving.σ (n := a + b + k + 1) ⟨b, by omega⟩ :=
    (botTopOrdinalSum_map_bot_id_heq k
      (by rw [fg_loopPow_comp_f_comp_gf, fg_loopPow_comp_f_comp_gf_loopPow,
            botOrdinal_obj_loopPow_comp_f]; exact congrArg BotPreserving.mk (by omega))
      (by rw [Strict.comp_id, fg_loopPow_comp_f_comp_gf_loopPow, botOrdinal_obj_loopPow_comp_f])
      (botOrdinal_map_counit_whiskered a b)).trans
      -- `erw` unfolds `botTopOrdinalSum.obj` to `EndpointPreserving.mk`.
      ((heq_of_eq (botTopOrdinalSum_map_σ_id (n := a + b) (k := k) ⟨b, by omega⟩)).trans
        (by erw [eqToHom_comp_heq_iff]))
  exact (cut_minusOrdinal_precomp_counit_lhs k a b).trans
    ((endpointPreserving_σ_heq (by omega) b (by omega) (by omega)).trans hrhs.symm)

/-- Precomposing by a mixed path from `minus` to `plus` intertwines `minusOrdinal ⋙ cut`
with disjoint ordinal sum by its top-preserving ordinal on the right. -/
theorem precomp_comp_minusOrdinal_cut (p : minus ⟶ plus) :
    precomp minus p ⋙ minusOrdinal ⋙ cut =
      botOrdinal.prod' ((Functor.const (plus ⟶ minus)).obj (topOrdinal.obj p)) ⋙
        botTopOrdinalSum := by
  refine CategoryTheory.Functor.ext (fun r ↦ cut_minusOrdinal_obj_comp p r) ?_
  let W : MorphismProperty (plus ⟶ minus) := fun _ _ β ↦
    cut.map (minusOrdinal.map (p ◁ β)) ≍
      botTopOrdinalSum.map (botOrdinal.map β ×ₘ 𝟙 (topOrdinal.obj p))
  have hmult : W.IsMultiplicative := {
    id_mem r := by
      dsimp only [W]
      rw [Bicategory.whiskerLeft_id, minusOrdinal.map_id, cut.map_id, botOrdinal.map_id,
        ← prod_id, botTopOrdinalSum.map_id]
      exact congr_arg_heq (fun X ↦ 𝟙 X) (cut_minusOrdinal_obj_comp p r)
    comp_mem β γ hβ hγ := by
      dsimp only [W] at hβ hγ ⊢
      have hprod : (botOrdinal.map β ×ₘ 𝟙 (topOrdinal.obj p)) ≫
          (botOrdinal.map γ ×ₘ 𝟙 (topOrdinal.obj p)) =
          botOrdinal.map (β ≫ γ) ×ₘ 𝟙 (topOrdinal.obj p) := by
        simp only [prod_comp, Category.id_comp, botOrdinal.map_comp]
      rw [Bicategory.whiskerLeft_comp, minusOrdinal.map_comp, cut.map_comp, ← hprod,
        botTopOrdinalSum.map_comp]
      exact heq_comp (cut_minusOrdinal_obj_comp p _) (cut_minusOrdinal_obj_comp p _)
        (cut_minusOrdinal_obj_comp p _) hβ hγ }
  have htop : W = ⊤ :=
    MorphismProperty.eq_top_of_walkingAdjunction_generators W
      (cut_minusOrdinal_precomp_unit_mem p) (cut_minusOrdinal_precomp_counit_mem p)
  intro r s β
  exact (conj_eqToHom_iff_heq _ _ (cut_minusOrdinal_obj_comp p r)
    (cut_minusOrdinal_obj_comp p s)).mpr (W.of_eq_top htop β)

/-- Left whiskering a mixed cell from `plus` to `minus` by a mixed path from `minus` to
`plus` acts on the bottom-preserving factor and fixes the top-preserving factor in disjoint
ordinal sum. -/
theorem cut_minusOrdinal_map_whiskerLeft (p : minus ⟶ plus)
    {r s : plus ⟶ minus} (β : r ⟶ s) :
    cut.map (minusOrdinal.map (p ◁ β)) =
      eqToHom (cut_minusOrdinal_obj_comp p r) ≫
        botTopOrdinalSum.map (botOrdinal.map β ×ₘ 𝟙 (topOrdinal.obj p)) ≫
          eqToHom (cut_minusOrdinal_obj_comp p s).symm :=
  Functor.congr_hom (precomp_comp_minusOrdinal_cut p) β

/-- Horizontal pasting of a mixed cell from `minus` to `plus` with a mixed cell from
`plus` to `minus` is disjoint ordinal sum in reversed factor order under `minusOrdinal ⋙ cut`. -/
theorem cut_minusOrdinal_map_whiskerRight_comp_whiskerLeft
    {p q : minus ⟶ plus} {r s : plus ⟶ minus} (α : p ⟶ q) (β : r ⟶ s) :
    cut.map (minusOrdinal.map (α ▷ r ≫ q ◁ β)) =
      eqToHom (cut_minusOrdinal_obj_comp p r) ≫
        botTopOrdinalSum.map (botOrdinal.map β ×ₘ topOrdinal.map α) ≫
          eqToHom (cut_minusOrdinal_obj_comp q s).symm := by
  rw [minusOrdinal.map_comp, cut.map_comp, cut_minusOrdinal_map_whiskerRight,
    cut_minusOrdinal_map_whiskerLeft]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Functor.map_comp_assoc]
  simp

/-- The two-variable horizontal composition functor `hom(-,+) × hom(+,-) ⥤ hom(-,-)` is
intertwined with disjoint ordinal sum into the interval model `EndpointPreserving`, with
reversed factors. -/
theorem uncurry_precomposing_comp_minusOrdinal_cut :
    Functor.uncurry.obj (precomposing minus plus minus) ⋙ minusOrdinal ⋙ cut =
      (topOrdinal.prod botOrdinal) ⋙
        CategoryTheory.Prod.swap _ _ ⋙ botTopOrdinalSum := by
  refine CategoryTheory.Functor.ext (fun X ↦ cut_minusOrdinal_obj_comp X.1 X.2) ?_
  intro X Y α
  exact cut_minusOrdinal_map_whiskerRight_comp_whiskerLeft α.1 α.2

/-- The two-variable horizontal composition functor `hom(-,+) × hom(+,-) ⥤ hom(-,-)` is
intertwined with `botTopOrdinalSum ⋙ uncut` into `AugmentedSimplexCategoryᵒᵖ`, with
reversed factors. -/
theorem uncurry_precomposing_comp_minusOrdinal_mixed :
    Functor.uncurry.obj (precomposing minus plus minus) ⋙ minusOrdinal =
      (topOrdinal.prod botOrdinal) ⋙
        CategoryTheory.Prod.swap _ _ ⋙ botTopOrdinalSum ⋙ uncut := by
  calc
    Functor.uncurry.obj (precomposing minus plus minus) ⋙ minusOrdinal
      = Functor.uncurry.obj (precomposing minus plus minus) ⋙ minusOrdinal ⋙ (cut ⋙ uncut) := by
          rw [cut_comp_uncut, Functor.comp_id]
    _ = (Functor.uncurry.obj (precomposing minus plus minus) ⋙ minusOrdinal ⋙ cut) ⋙ uncut :=
          rfl
    _ = ((topOrdinal.prod botOrdinal) ⋙ CategoryTheory.Prod.swap _ _ ⋙ botTopOrdinalSum) ⋙
          uncut := by
          rw [uncurry_precomposing_comp_minusOrdinal_cut]
    _ = (topOrdinal.prod botOrdinal) ⋙
          CategoryTheory.Prod.swap _ _ ⋙ botTopOrdinalSum ⋙ uncut := rfl

/-- Concatenating mixed paths from `minus` to `plus` and from `plus` to `minus` gives
`uncut` of the disjoint ordinal sum in reversed factor order. -/
theorem minusOrdinal_obj_mixed_comp (p : minus ⟶ plus) (r : plus ⟶ minus) :
    minusOrdinal.obj (p ≫ r) =
      uncut.obj (botTopOrdinalSum.obj (botOrdinal.obj r, topOrdinal.obj p)) :=
  Functor.congr_obj uncurry_precomposing_comp_minusOrdinal_mixed (p, r)

/-- Horizontal pasting of mixed cells from `minus` to `plus` and from `plus` to `minus`
is `uncut` of disjoint ordinal sum in reversed factor order. -/
theorem minusOrdinal_map_whiskerRight_comp_whiskerLeft_mixed
    {p q : minus ⟶ plus} {r s : plus ⟶ minus} (α : p ⟶ q) (β : r ⟶ s) :
    minusOrdinal.map (α ▷ r ≫ q ◁ β) =
      eqToHom (minusOrdinal_obj_mixed_comp p r) ≫
        uncut.map (botTopOrdinalSum.map (botOrdinal.map β ×ₘ topOrdinal.map α)) ≫
          eqToHom (minusOrdinal_obj_mixed_comp q s).symm :=
  Functor.congr_hom uncurry_precomposing_comp_minusOrdinal_mixed
    (X := (p, r)) (Y := (q, s)) (α ×ₘ β)

end TauCeti.WalkingAdjunction
