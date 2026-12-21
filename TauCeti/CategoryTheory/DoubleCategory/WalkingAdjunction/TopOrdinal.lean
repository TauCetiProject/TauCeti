/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.BotOrdinal
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Duality
public import TauCeti.AlgebraicTopology.SimplexCategory.TopBotDuality
import TauCeti.CategoryTheory.EqToHom
import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Faithful
import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Generation
import TauCeti.CategoryTheory.Bicategory.Basic
import TauCeti.CategoryTheory.Bicategory.Strict.Basic

/-!
# Top-preserving ordinal maps from mixed walking-adjunction cells

`topOrdinal` interprets paths from `minus` to `plus` and their cells in the
category of top-preserving simplex maps. The path `(gf)ⁿg` gives `[n]`,
bijectively on objects. Reverse cells to use the bottom-preserving interpretation,
then take right adjoints of its monotone maps. Both reversals are contravariant,
so their composite is covariant.

The map formula identifies the underlying finite-order adjoint on every cell.
The unit whiskered on the left by `g` sends the sole vertex to the greatest vertex, and the
counit whiskered on the right by `g` collapses the two-vertex ordinal. These
maps compose to the identity on the one-vertex ordinal. Moreover, prepending `f` to a
path or cell from `minus` to `plus` forgets preservation of the greatest vertex
(`precomp_f_comp_plusOrdinal` and `plusOrdinal_map_whiskerLeft_f`).

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.

Reuse the cell-reversal isomorphism and the finite-order adjoint duality,
rather than constructing a second finite-ordinal model of the generating adjunction.
-/

public noncomputable section

namespace TauCeti.WalkingAdjunction

open CategoryTheory Bicategory Opposite Simplicial
open TauCeti.SimplexCategory

/-- Interpret negative-to-positive paths and cells as top-preserving ordinal maps.
The object map computes to index the interpreted generating cells. -/
-- Keep the object and map formulas computational across module boundaries;
-- `dualHom` is not exposed, so its composite does not preserve these reductions.
@[expose]
def topOrdinal : (minus ⟶ plus) ⥤ TopPreserving where
  obj p := ⟨(botOrdinal.obj (swapPath p)).obj⟩
  map α := (botPreservingToTopPreservingOp.map (botOrdinal.map (dualCell α))).unop
  map_id p := by
    refine (congrArg (fun α : swapPath p ⟶ swapPath p ↦
      (botPreservingToTopPreservingOp.map (botOrdinal.map α)).unop) (dualCell_id p)).trans ?_
    refine (congrArg (fun α : botOrdinal.obj (swapPath p) ⟶ botOrdinal.obj (swapPath p) ↦
      (botPreservingToTopPreservingOp.map α).unop) (botOrdinal.map_id (swapPath p))).trans ?_
    refine (congrArg Quiver.Hom.unop
      (botPreservingToTopPreservingOp.map_id (botOrdinal.obj (swapPath p)))).trans ?_
    exact unop_id
  map_comp {p₁ p₂ p₃} α β := by
    refine (congrArg (fun γ : swapPath p₃ ⟶ swapPath p₁ ↦
      (botPreservingToTopPreservingOp.map (botOrdinal.map γ)).unop) (dualCell_comp α β)).trans ?_
    refine (congrArg (fun γ : botOrdinal.obj (swapPath p₃) ⟶ botOrdinal.obj (swapPath p₁) ↦
      (botPreservingToTopPreservingOp.map γ).unop)
      (botOrdinal.map_comp (dualCell β) (dualCell α))).trans ?_
    refine (congrArg Quiver.Hom.unop
      (botPreservingToTopPreservingOp.map_comp
        (botOrdinal.map (dualCell β)) (botOrdinal.map (dualCell α)))).trans ?_
    exact unop_comp

/-- The top ordinal has the same vertices as the bottom ordinal of the exchanged path. -/
theorem topOrdinal_obj (p : minus ⟶ plus) :
    topOrdinal.obj p = ⟨(botOrdinal.obj (swapPath p)).obj⟩ := (rfl)

/-- A top-preserving interpreted cell is the right adjoint of its reversed bottom map. -/
theorem topOrdinal_map {p q : minus ⟶ plus} (α : p ⟶ q) :
    topOrdinal.map α =
      (botPreservingToTopPreservingOp.map (botOrdinal.map (dualCell α))).unop := (rfl)

/-- Taking left adjoints of the top interpretation recovers the reversed bottom map. -/
@[simp]
theorem topPreservingOpToBotPreserving_map_topOrdinal_map
    {p q : minus ⟶ plus} (α : p ⟶ q) :
    topPreservingOpToBotPreserving.map (topOrdinal.map α).op =
      botOrdinal.map (dualCell α) := by
  rw [topOrdinal_map]
  have hop := Quiver.Hom.op_unop (botPreservingToTopPreservingOp.map (botOrdinal.map (dualCell α)))
  refine (congrArg topPreservingOpToBotPreserving.map hop).trans ?_
  apply eq_of_heq
  exact (Functor.hcongr_hom
    botPreservingToTopPreservingOp_comp_topPreservingOpToBotPreserving
    (botOrdinal.map (dualCell α)))

/-- The dimension of the top ordinal counts alternating pairs in the mixed path. -/
theorem topOrdinal_obj_eq (p : minus ⟶ plus) :
    topOrdinal.obj p = TopPreserving.mk (p.length / 2) := by
  rw [topOrdinal_obj]
  exact (congrArg (fun X : BotPreserving ↦ (⟨X.obj⟩ : TopPreserving))
    (botOrdinal_obj_eq (swapPath p))).trans
    (congrArg (fun n ↦ TopPreserving.mk (n / 2)) (length_swapPath p))

/-- Exchanging a positive-to-negative path turns its bottom ordinal into the
top ordinal with the same vertices, as in finite-order adjoint duality. -/
@[simp]
theorem topOrdinal_obj_swapPath (r : plus ⟶ minus) :
    topOrdinal.obj (swapPath r) =
      (botPreservingToTopPreservingOp.obj (botOrdinal.obj r)).unop := by
  have h : topOrdinal.obj (swapPath r) = TopPreserving.mk ((swapPath r).length / 2) :=
    topOrdinal_obj_eq (swapPath r)
  rw [h, length_swapPath, botOrdinal_obj_eq, botPreservingToTopPreservingOp_obj, unop_op]

/-- Taking left adjoints of the top ordinal recovers the bottom ordinal of the
exchanged path. -/
theorem topPreservingOpToBotPreserving_obj_topOrdinal_obj (p : minus ⟶ plus) :
    topPreservingOpToBotPreserving.obj (op (topOrdinal.obj p)) =
      botOrdinal.obj (swapPath p) := by
  simp only [topPreservingOpToBotPreserving_obj, topOrdinal_obj]

/-- Taking left adjoints of the top interpretation is the opposite bottom
interpretation after cell reversal. -/
theorem topOrdinal_comp_topPreservingOpToBotPreserving :
    topOrdinal ⋙ topPreservingOpToBotPreserving.rightOp =
      dualHom minus plus ⋙ botOrdinal.op := by
  refine CategoryTheory.Functor.hext ?_ fun _ _ α ↦
    heq_of_eq (congrArg Quiver.Hom.op (topPreservingOpToBotPreserving_map_topOrdinal_map α))
  intro p
  exact congrArg op (topPreservingOpToBotPreserving_obj_topOrdinal_obj p)

/-- The path with `n` negative alternating pairs followed by `g` gives `[n]`. -/
@[simp]
theorem topOrdinal_obj_loopPow_comp_g (n : ℕ) :
    topOrdinal.obj ((g ≫ f).loopPow n ≫ g) = TopPreserving.mk n := by
  rw [topOrdinal_obj_eq]
  congr 1
  rw [length_loopPow_comp_g]
  omega

/-- The generating right adjoint gives the one-vertex ordinal. -/
@[simp]
theorem topOrdinal_obj_g : topOrdinal.obj g = TopPreserving.mk 0 := by
  have h0 : (g ≫ f).loopPow 0 ≫ g = g := by
    rw [Quiver.Path.loopPow_zero]
    exact Strict.id_comp g
  exact (congrArg topOrdinal.obj h0).symm.trans (topOrdinal_obj_loopPow_comp_g 0)

/-- A right adjoint followed by a positive endopath has the ordinal of cuts
of the positive ordinal: one more vertex, including for an empty endopath. -/
@[simp]
theorem topOrdinal_obj_g_comp (r : plus ⟶ plus) :
    topOrdinal.obj (g ≫ r) = TopPreserving.mk (plusOrdinal.obj r).card := by
  have hr : (f ≫ g).loopPow (plusOrdinal.obj r).card = r := by
    rw [← plusSimplex_obj_ofCard, AugmentedSimplexCategory.ofCard_card,
      plusSimplex_obj_plusOrdinal_obj]
  conv_lhs => rw [← hr]
  rw [← gf_loopPow_comp_g, topOrdinal_obj_loopPow_comp_g]

/-- Interpreting the alternating path indexed by a top ordinal recovers that ordinal. -/
theorem topOrdinal_obj_loopPow_comp_g_obj (X : TopPreserving) :
    topOrdinal.obj ((g ≫ f).loopPow X.obj.len ≫ g) = X := by
  rw [topOrdinal_obj_loopPow_comp_g]

/-- The alternating path indexed by the interpreted ordinal is the original mixed path. -/
@[simp]
theorem loopPow_comp_g_topOrdinal_obj (p : minus ⟶ plus) :
    (g ≫ f).loopPow (topOrdinal.obj p).obj.len ≫ g = p := by
  rw [topOrdinal_obj_eq]
  apply WalkingAdjunctionQuiver.length_injective
  rw [length_loopPow_comp_g]
  have hodd : p.length % 2 = 1 := p.walkingAdjunction_length_mod_two
  dsimp only
  omega

/-- Every path from minus to plus starts with `g` followed by positive loops. -/
theorem eq_g_comp_fg_loopPow (p : minus ⟶ plus) :
    p = g ≫ (f ≫ g).loopPow (topOrdinal.obj p).obj.len := by
  rw [← gf_loopPow_comp_g, loopPow_comp_g_topOrdinal_obj]

/-- Mixed negative-to-positive paths correspond bijectively to nonempty ordinals. -/
theorem topOrdinal_obj_bijective : Function.Bijective topOrdinal.obj :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun X ↦ (g ≫ f).loopPow X.obj.len ≫ g,
      loopPow_comp_g_topOrdinal_obj, topOrdinal_obj_loopPow_comp_g_obj⟩

/-- Prepending `f` to a path from `minus` to `plus` evaluates to the underlying
augmented ordinal of its top-preserving interpretation. -/
theorem plusOrdinal_obj_f_comp (p : minus ⟶ plus) :
    plusOrdinal.obj (f ≫ p) =
      _root_.AugmentedSimplexCategory.inclusion.obj (topOrdinal.obj p).obj := by
  have hp : f ≫ p = (f ≫ g).loopPow (p.length / 2 + 1) := by
    apply WalkingAdjunctionQuiver.length_injective
    have hodd : p.length % 2 = 1 := p.walkingAdjunction_length_mod_two
    rw [length_comp, length_f, length_fg_loopPow]
    omega
  rw [hp, plusOrdinal_obj_loopPow, TauCeti.AugmentedSimplexCategory.ofCard_succ,
    topOrdinal_obj_eq]
  -- `inclusion.obj (TopPreserving.mk _).obj` is definitionally `.of ⦋_⦌`.
  rfl

/-- The unit whiskered by `g` sends the sole vertex of `[0]` to the greatest vertex. -/
@[simp]
theorem topOrdinal_map_whiskerLeft_unit :
    topOrdinal.map (g ◁ unit) = TopPreserving.δ (0 : Fin 1) := by
  apply TopPreserving.hom_ext'
  ext i : 2
  have hlen : (topOrdinal.obj (g ≫ 𝟙 plus)).obj.len = 0 := by
    rw [Strict.comp_id, topOrdinal_obj_g]
  have hi : i = Fin.last (topOrdinal.obj (g ≫ 𝟙 plus)).obj.len :=
    Fin.ext ((Nat.lt_one_iff.mp (lt_of_lt_of_eq i.isLt (congrArg (· + 1) hlen))).trans
      (by rw [Fin.val_last, hlen]))
  subst hi
  exact (TopPreserving.hom_toOrderHom_last _).trans (TopPreserving.hom_toOrderHom_last _).symm

/-- The counit whiskered by `g` collapses the two-vertex ordinal to `[0]`. -/
@[simp]
theorem topOrdinal_map_counit_whiskerRight :
    topOrdinal.map (counit ▷ g) = TopPreserving.σ (0 : Fin 1) := by
  apply TopPreserving.hom_ext'
  ext i : 2
  have hlen : (topOrdinal.obj (𝟙 minus ≫ g)).obj.len = 0 := by
    rw [Strict.id_comp, topOrdinal_obj_g]
  have h1 := ((topOrdinal.map (counit ▷ g)).hom.toOrderHom i).isLt
  have h2 := ((TopPreserving.σ (0 : Fin 1)).hom.toOrderHom i).isLt
  exact Fin.ext ((Nat.lt_one_iff.mp (lt_of_lt_of_eq h1 (congrArg (· + 1) hlen))).trans
    (Nat.lt_one_iff.mp h2).symm)

/-- Under `topOrdinal`, `g ◁ unit` is the map `[0] ⟶ [1]` sending `0` to `1`. -/
theorem topOrdinal_map_whiskerLeft_unit_apply :
    (topOrdinal.map (g ◁ unit)).hom.toOrderHom (0 : Fin 1) = (1 : Fin 2) := by
  rw [topOrdinal_map_whiskerLeft_unit]
  exact TopPreserving.hom_toOrderHom_last _

/-- Composing the interpreted `g ◁ unit` with `counit ▷ g` gives the identity on `[0]`. -/
theorem topOrdinal_map_whiskerLeft_unit_comp_counit_whiskerRight :
    topOrdinal.map (g ◁ unit) ≫ eqToHom (by rw [Strict.assoc]) ≫
        topOrdinal.map (counit ▷ g) =
      𝟙 (TopPreserving.mk 0) := by
  apply TopPreserving.hom_ext'
  ext i : 2
  have hlen : (topOrdinal.obj (𝟙 minus ≫ g)).obj.len = 0 := by
    rw [Strict.id_comp, topOrdinal_obj_g]
  have h1 := ((topOrdinal.map (g ◁ unit) ≫ eqToHom (by rw [Strict.assoc]) ≫
    topOrdinal.map (counit ▷ g)).hom.toOrderHom i).isLt
  have h2 := ((𝟙 (TopPreserving.mk 0) : TopPreserving.mk 0 ⟶ TopPreserving.mk 0).hom.toOrderHom
    i).isLt
  exact Fin.ext ((Nat.lt_one_iff.mp (lt_of_lt_of_eq h1 (congrArg (· + 1) hlen))).trans
    (Nat.lt_one_iff.mp h2).symm)

private theorem topOrdinal_map_heq_of_botOrdinal
    {p q : minus ⟶ plus} (α : p ⟶ q) {X Y : BotPreserving} {β : X ⟶ Y}
    (hX : topOrdinal.obj q = ⟨X.obj⟩) (hY : topOrdinal.obj p = ⟨Y.obj⟩)
    (h : botOrdinal.map (dualCell α) ≍ β) :
    topOrdinal.map α ≍ (botPreservingToTopPreservingOp.map β).unop := by
  have hX' : botOrdinal.obj (swapPath q) = X :=
    WideSubcategory.ext (congrArg (fun Z : TopPreserving ↦ Z.obj) hX)
  have hY' : botOrdinal.obj (swapPath p) = Y :=
    WideSubcategory.ext (congrArg (fun Z : TopPreserving ↦ Z.obj) hY)
  subst hX' hY'
  obtain rfl := eq_of_heq h
  exact heq_of_eq (topOrdinal_map α)

/-- The source ordinal of a doubly whiskered unit. -/
theorem topOrdinal_obj_unit_whiskered_src (a b : ℕ) :
    topOrdinal.obj ((((g ≫ f).loopPow a ≫ g) ≫ 𝟙 plus) ≫ (f ≫ g).loopPow b) =
      TopPreserving.mk (a + b) := by
  simp only [Strict.comp_id, gf_loopPow_comp_g_comp_fg_loopPow, topOrdinal_obj_loopPow_comp_g]

/-- The target ordinal of a doubly whiskered unit. -/
theorem topOrdinal_obj_unit_whiskered_tgt (a b : ℕ) :
    topOrdinal.obj ((((g ≫ f).loopPow a ≫ g) ≫ (f ≫ g)) ≫ (f ≫ g).loopPow b) =
      TopPreserving.mk (a + b + 1) := by
  simp only [gf_loopPow_comp_g_comp_fg, gf_loopPow_comp_g_comp_fg_loopPow,
    topOrdinal_obj_loopPow_comp_g]
  congr 1; omega

/-- The source ordinal of a doubly whiskered counit. -/
theorem topOrdinal_obj_counit_whiskered_src (a b : ℕ) :
    topOrdinal.obj (((g ≫ f).loopPow a ≫ (g ≫ f)) ≫ ((g ≫ f).loopPow b ≫ g)) =
      TopPreserving.mk (a + b + 1) := by
  simp only [loopPow_comp_self, gf_loopPow_comp_gf_loopPow_comp_g, topOrdinal_obj_loopPow_comp_g]
  congr 1; omega

/-- The target ordinal of a doubly whiskered counit. -/
theorem topOrdinal_obj_counit_whiskered_tgt (a b : ℕ) :
    topOrdinal.obj (((g ≫ f).loopPow a ≫ 𝟙 minus) ≫ ((g ≫ f).loopPow b ≫ g)) =
      TopPreserving.mk (a + b) := by
  simp only [Strict.comp_id, gf_loopPow_comp_gf_loopPow_comp_g, topOrdinal_obj_loopPow_comp_g]

/-- Any doubly whiskered generating unit into `minus ⟶ plus` acts under `topOrdinal`
as the corresponding top-preserving coface map. -/
theorem topOrdinal_map_unit_whiskered (a b : ℕ) :
    topOrdinal.map ((((g ≫ f).loopPow a ≫ g) ◁ unit) ▷ (f ≫ g).loopPow b) ≍
      TopPreserving.δ (n := a + b) ⟨b, by omega⟩ := by
  have hdual : dualCell ((((g ≫ f).loopPow a ≫ g) ◁ unit) ▷ (f ≫ g).loopPow b) ≍
      (((f ≫ g).loopPow a ≫ f) ◁ counit) ▷ (g ≫ f).loopPow b :=
    (dualCell_whiskerLeft_whiskerRight_heq _ _ _).trans <|
      Bicategory.whiskerLeft_whiskerRight_heq (by simp [swap]) rfl rfl (heq_of_eq dualCell_unit)
        (by simp [swap])
  have hsrc : swapPath ((((g ≫ f).loopPow a ≫ g) ≫ (f ≫ g)) ≫ (f ≫ g).loopPow b) =
      (((f ≫ g).loopPow a ≫ f) ≫ (g ≫ f)) ≫ (g ≫ f).loopPow b := by
    simp [swap]
  have htgt : swapPath ((((g ≫ f).loopPow a ≫ g) ≫ 𝟙 plus) ≫ (f ≫ g).loopPow b) =
      (((f ≫ g).loopPow a ≫ f) ≫ 𝟙 minus) ≫ (g ≫ f).loopPow b := by
    simp [swap]
  have hbot := (botOrdinal.map_heq hsrc htgt hdual).trans (botOrdinal_map_counit_whiskered a b)
  refine (topOrdinal_map_heq_of_botOrdinal _ (topOrdinal_obj_unit_whiskered_tgt a b)
    (topOrdinal_obj_unit_whiskered_src a b) hbot).trans ?_
  exact heq_of_eq <|
    (congrArg Quiver.Hom.unop (botPreservingToTopPreservingOp_map_σ _)).trans
      (Quiver.Hom.unop_op _)

/-- Any doubly whiskered generating counit into `minus ⟶ plus` acts under `topOrdinal`
as the corresponding top-preserving codegeneracy map. -/
theorem topOrdinal_map_counit_whiskered (a b : ℕ) :
    topOrdinal.map (((g ≫ f).loopPow a ◁ counit) ▷ ((g ≫ f).loopPow b ≫ g)) ≍
      TopPreserving.σ (n := a + b) ⟨b, by omega⟩ := by
  have hdual : dualCell (((g ≫ f).loopPow a ◁ counit) ▷ ((g ≫ f).loopPow b ≫ g)) ≍
      ((f ≫ g).loopPow a ◁ unit) ▷ ((f ≫ g).loopPow b ≫ f) :=
    (dualCell_whiskerLeft_whiskerRight_heq _ _ _).trans <|
      Bicategory.whiskerLeft_whiskerRight_heq (by simp [swap]) rfl rfl (heq_of_eq dualCell_counit)
        (by simp [swap])
  have hsrc : swapPath (((g ≫ f).loopPow a ≫ 𝟙 minus) ≫ ((g ≫ f).loopPow b ≫ g)) =
      ((f ≫ g).loopPow a ≫ 𝟙 plus) ≫ ((f ≫ g).loopPow b ≫ f) := by
    simp [swap]
  have htgt : swapPath (((g ≫ f).loopPow a ≫ (g ≫ f)) ≫ ((g ≫ f).loopPow b ≫ g)) =
      ((f ≫ g).loopPow a ≫ (f ≫ g)) ≫ ((f ≫ g).loopPow b ≫ f) := by
    simp [swap]
  have hbot := (botOrdinal.map_heq hsrc htgt hdual).trans (botOrdinal_map_unit_whiskered a b)
  refine (topOrdinal_map_heq_of_botOrdinal _ (topOrdinal_obj_counit_whiskered_tgt a b)
    (topOrdinal_obj_counit_whiskered_src a b) hbot).trans ?_
  exact heq_of_eq <|
    (congrArg Quiver.Hom.unop (botPreservingToTopPreservingOp_map_δ _)).trans
      (Quiver.Hom.unop_op _)

private theorem precomp_f_unit_mem (l : minus ⟶ plus) (r : plus ⟶ plus) :
    plusOrdinal.map (f ◁ ((l ◁ unit) ▷ r)) ≍
      _root_.AugmentedSimplexCategory.inclusion.map (topOrdinal.map ((l ◁ unit) ▷ r)).hom := by
  obtain ⟨a, rfl⟩ : ∃ a, l = (g ≫ f).loopPow a ≫ g :=
    ⟨(topOrdinal.obj l).obj.len, (loopPow_comp_g_topOrdinal_obj l).symm⟩
  obtain ⟨b, rfl⟩ : ∃ b, r = (f ≫ g).loopPow b :=
    ⟨(plusOrdinal.obj r).card, by
      rw [← plusSimplex_obj_ofCard _, _root_.AugmentedSimplexCategory.ofCard_card,
        plusSimplex_obj_plusOrdinal_obj]⟩
  have hcell : f ◁ ((((g ≫ f).loopPow a ≫ g) ◁ unit) ▷ (f ≫ g).loopPow b) ≍
      ((f ≫ g).loopPow (a + 1) ◁ unit) ▷ (f ≫ g).loopPow b :=
    (Bicategory.whiskerLeft_whiskerLeft_whiskerRight_heq _ _ _ _).trans
      (Bicategory.whiskerLeft_whiskerRight_heq (f_comp_gf_loopPow_comp_g a) rfl rfl HEq.rfl rfl)
  have hlhs := (plusOrdinal.map_heq
    (by rw [Strict.comp_id, Strict.comp_id, ← Strict.assoc, f_comp_gf_loopPow_comp_g])
    (by rw [← Strict.assoc, ← Strict.assoc, f_comp_gf_loopPow_comp_g]) hcell).trans
    (plusOrdinal_map_unit_whiskered (n := a + 1) (m := b) (k := a + b) (by omega))
  have hrhs := (wideSubcategoryInclusion preservesTop ⋙
      _root_.AugmentedSimplexCategory.inclusion).map_heq
    (topOrdinal_obj_unit_whiskered_src a b)
    (topOrdinal_obj_unit_whiskered_tgt a b)
    (topOrdinal_map_unit_whiskered a b)
  have hδ : _root_.AugmentedSimplexCategory.inclusion.map
        (_root_.SimplexCategory.δ (n := a + b) ⟨b, by omega⟩) ≍
      (wideSubcategoryInclusion preservesTop ⋙
        _root_.AugmentedSimplexCategory.inclusion).map
          (TopPreserving.δ (n := a + b) ⟨b, by omega⟩) :=
    heq_of_eq (by
      simp only [Functor.comp_map, wideSubcategoryInclusion.obj, wideSubcategoryInclusion.map,
        TopPreserving.δ_hom, Fin.castSucc_mk])
  exact hlhs.trans (hδ.trans hrhs.symm)

private theorem precomp_f_counit_mem (l : minus ⟶ minus) (r : minus ⟶ plus) :
    plusOrdinal.map (f ◁ ((l ◁ counit) ▷ r)) ≍
      _root_.AugmentedSimplexCategory.inclusion.map (topOrdinal.map ((l ◁ counit) ▷ r)).hom := by
  obtain ⟨a, rfl⟩ : ∃ a, l = (g ≫ f).loopPow a := by
    refine ⟨l.length / 2, WalkingAdjunctionQuiver.length_injective _ _ ?_⟩
    have hev : l.length % 2 = 0 := l.walkingAdjunction_length_mod_two
    rw [length_gf_loopPow]; omega
  obtain ⟨b, rfl⟩ : ∃ b, r = (g ≫ f).loopPow b ≫ g :=
    ⟨(topOrdinal.obj r).obj.len, (loopPow_comp_g_topOrdinal_obj r).symm⟩
  have hcell : f ◁ (((g ≫ f).loopPow a ◁ counit) ▷ ((g ≫ f).loopPow b ≫ g)) ≍
      (((f ≫ g).loopPow a ≫ f) ◁ counit) ▷ (g ≫ (f ≫ g).loopPow b) :=
    (Bicategory.whiskerLeft_whiskerLeft_whiskerRight_heq _ _ _ _).trans
      (Bicategory.whiskerLeft_whiskerRight_heq (f_comp_gf_loopPow a) rfl rfl HEq.rfl
        (gf_loopPow_comp_g b))
  have hlhs := (plusOrdinal.map_heq
    (by
      rw [loopPow_comp_self, gf_loopPow_comp_gf_loopPow_comp_g, f_comp_gf_loopPow_comp_g,
        fg_loopPow_comp_f_comp_gf, fg_loopPow_comp_f_comp_g_comp_fg_loopPow])
    (by
      rw [Strict.comp_id, Strict.comp_id, gf_loopPow_comp_gf_loopPow_comp_g,
        f_comp_gf_loopPow_comp_g, fg_loopPow_comp_f_comp_g_comp_fg_loopPow])
    hcell).trans (plusOrdinal_map_counit_whiskered a b)
  have hrhs := (wideSubcategoryInclusion preservesTop ⋙
      _root_.AugmentedSimplexCategory.inclusion).map_heq
    (topOrdinal_obj_counit_whiskered_src a b)
    (topOrdinal_obj_counit_whiskered_tgt a b)
    (topOrdinal_map_counit_whiskered a b)
  have hσ : _root_.AugmentedSimplexCategory.inclusion.map
        (_root_.SimplexCategory.σ (n := a + b) ⟨b, by omega⟩) ≍
      (wideSubcategoryInclusion preservesTop ⋙
        _root_.AugmentedSimplexCategory.inclusion).map
          (TopPreserving.σ (n := a + b) ⟨b, by omega⟩) :=
    heq_of_eq (by
      simp only [Functor.comp_map, wideSubcategoryInclusion.obj, wideSubcategoryInclusion.map,
        TopPreserving.σ_hom])
  exact hlhs.trans (hσ.trans hrhs.symm)

/-- Prepending `f` to a mixed cell from `minus` to `plus` forgets preservation
of the greatest vertex. -/
theorem precomp_f_comp_plusOrdinal :
    precomp plus f ⋙ plusOrdinal =
      topOrdinal ⋙ wideSubcategoryInclusion preservesTop ⋙
        _root_.AugmentedSimplexCategory.inclusion := by
  refine CategoryTheory.Functor.ext plusOrdinal_obj_f_comp ?_
  let W : MorphismProperty (minus ⟶ plus) := fun _ _ α ↦
    plusOrdinal.map (f ◁ α) ≍
      _root_.AugmentedSimplexCategory.inclusion.map (topOrdinal.map α).hom
  have hmult : W.IsMultiplicative := {
    id_mem p := by
      dsimp only [W]
      rw [Bicategory.whiskerLeft_id, plusOrdinal.map_id, topOrdinal.map_id, WideSubcategory.id_def,
        _root_.AugmentedSimplexCategory.inclusion.map_id]
      congr 1
      exact plusOrdinal_obj_f_comp p
    comp_mem α β hα hβ := by
      dsimp only [W] at hα hβ ⊢
      rw [Bicategory.whiskerLeft_comp, plusOrdinal.map_comp, topOrdinal.map_comp,
        WideSubcategory.comp_def, _root_.AugmentedSimplexCategory.inclusion.map_comp]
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
        _root_.AugmentedSimplexCategory.inclusion.map (topOrdinal.map α).hom ≫
          eqToHom (plusOrdinal_obj_f_comp q).symm :=
  Functor.congr_hom precomp_f_comp_plusOrdinal α

end TauCeti.WalkingAdjunction
