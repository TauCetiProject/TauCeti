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
maps compose to the identity on the one-vertex ordinal.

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
    rw [dualCell_id]
    -- Reduce exchanged endpoints before applying functoriality in the bottom model.
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, unop_id]
    -- The unop identity and the TopPreserving identity both reduce to the
    -- underlying simplex identity at the bottom ordinal of swapPath p.
    rfl
  map_comp α β := by
    rw [dualCell_comp]
    -- The bottom maps compose in the opposite order, reversed again by unop.
    erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, unop_comp]
    -- Unop composition and TopPreserving composition both reduce to
    -- composition of the same underlying simplex maps.
    rfl

/-- The top ordinal has the same vertices as the bottom ordinal of the exchanged path. -/
theorem topOrdinal_obj (p : minus ⟶ plus) :
    topOrdinal.obj p = ⟨(botOrdinal.obj (swapPath p)).obj⟩ := (rfl)

/-- A top-preserving interpreted cell is the right adjoint of its reversed bottom map. -/
theorem topOrdinal_map {p q : minus ⟶ plus} (α : p ⟶ q) :
    topOrdinal.map α =
      (botPreservingToTopPreservingOp.map (botOrdinal.map (dualCell α))).unop := (rfl)

/-- The dimension of the top ordinal counts alternating pairs in the mixed path. -/
theorem topOrdinal_obj_eq (p : minus ⟶ plus) :
    topOrdinal.obj p = TopPreserving.mk (p.length / 2) := by
  rw [topOrdinal_obj]
  -- Reduce the exchanged endpoints so the bottom interpretation's formula applies.
  erw [botOrdinal_obj_eq]
  -- The TopPreserving wrapper retains the underlying BotPreserving ordinal.
  exact congrArg (fun n ↦ TopPreserving.mk (n / 2)) (length_swapPath p)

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
  have h := topOrdinal_obj_loopPow_comp_g 0
  -- The free-path identity is the empty path.
  erw [Quiver.Path.loopPow_zero, Category.id_comp] at h
  exact h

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
  -- The source path evaluates to the one-vertex ordinal.
  change Fin 1 at i
  obtain rfl := Fin.eq_zero i
  exact (TopPreserving.hom_toOrderHom_last _).trans
    (TopPreserving.hom_toOrderHom_last _).symm

/-- The counit whiskered by `g` collapses the two-vertex ordinal to `[0]`. -/
@[simp]
theorem topOrdinal_map_counit_whiskerRight :
    topOrdinal.map (counit ▷ g) = TopPreserving.σ (0 : Fin 1) := by
  apply TopPreserving.hom_ext'
  ext i : 2
  -- The target path evaluates to the one-vertex ordinal.
  change (_ : Fin 1) = _
  exact Subsingleton.elim _ _

private theorem topOrdinal_map_heq_of_botOrdinal
    {p q : minus ⟶ plus} (α : p ⟶ q) {X Y : BotPreserving} {β : X ⟶ Y}
    (hX : botOrdinal.obj (swapPath q) = X) (hY : botOrdinal.obj (swapPath p) = Y)
    (h : botOrdinal.map (dualCell α) ≍ β) :
    topOrdinal.map α ≍ (botPreservingToTopPreservingOp.map β).unop := by
  rw [topOrdinal_map]
  have h' : botOrdinal.map (dualCell α) = eqToHom hX ≫ β ≫ eqToHom hY.symm :=
    (conj_eqToHom_iff_heq _ _ hX hY).mpr h
  rw [h']
  simp only [Functor.map_comp, eqToHom_map, unop_comp, eqToHom_unop]
  -- Unfold `botPreservingToTopPreservingOp.obj` to cancel the `eqToHom` transports.
  erw [Category.assoc, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]

private theorem swapPath_eq_of_length_pm {p : minus ⟶ plus} {q : plus ⟶ minus}
    (h : p.length = q.length) : swapPath p = q := by
  apply WalkingAdjunctionQuiver.length_injective
  -- `swapPath p` has endpoints `swap minus ⟶ swap plus` in `WalkingAdjunctionQuiver.Obj`.
  erw [length_swapPath]
  exact h

private theorem botOrdinal_obj_swapPath (p : minus ⟶ plus) :
    botOrdinal.obj (swapPath p) = BotPreserving.mk (p.length / 2) := by
  have h := topOrdinal_obj_eq p
  rw [topOrdinal_obj] at h
  exact WideSubcategory.ext (congrArg (fun X : TopPreserving ↦ X.obj) h)

/-- Any doubly whiskered generating unit into `minus ⟶ plus` acts under `topOrdinal`
as the corresponding top-preserving coface map. -/
theorem topOrdinal_map_unit_whiskered (a b : ℕ) :
    topOrdinal.map ((((g ≫ f).loopPow a ≫ g) ◁ unit) ▷ (f ≫ g).loopPow b) ≍
      TopPreserving.δ (n := a + b) ⟨b, by omega⟩ := by
  have hdual : dualCell ((((g ≫ f).loopPow a ≫ g) ◁ unit) ▷ (f ≫ g).loopPow b) ≍
      (((f ≫ g).loopPow a ≫ f) ◁ counit) ▷ (g ≫ f).loopPow b := by
    -- Unfold `dualCell` across the `WalkingAdjunctionQuiver.Obj` wrapper.
    erw [dualCell_whiskerRight, dualCell_whiskerLeft, dualCell_unit]
    simp only [Bicategory.comp_whiskerRight, Bicategory.eqToHom_whiskerRight,
      Category.assoc, eqToHom_trans]
    -- Unfold `WalkingAdjunctionQuiver.Obj` `eqToHom` boundaries.
    repeat (first | erw [eqToHom_comp_heq_iff] | erw [comp_eqToHom_heq_iff])
    have hsl : swapPath ((g ≫ f).loopPow a ≫ g) = (f ≫ g).loopPow a ≫ f := by
      rw [swapPath_comp, swapPath_loopPow, swapPath_comp, swapPath_g, swapPath_f]; rfl
    have hsr : swapPath ((f ≫ g).loopPow b) = (g ≫ f).loopPow b := by
      rw [swapPath_loopPow, swapPath_comp, swapPath_f, swapPath_g]; rfl
    have hlr : ∀ {l₁ l₂ : plus ⟶ minus} {r₁ r₂ : minus ⟶ minus},
        l₁ = l₂ → r₁ = r₂ → (l₁ ◁ counit) ▷ r₁ ≍ (l₂ ◁ counit) ▷ r₂ := by
      rintro l₁ l₂ r₁ r₂ rfl rfl; rfl
    exact hlr hsl hsr
  have hbot := (botOrdinal.map_heq
    (swapPath_eq_of_length_pm (by
      simp only [length_comp, length_fg_loopPow, length_gf_loopPow, length_f, length_g]))
    (swapPath_eq_of_length_pm (by
      simp only [length_comp, length_fg_loopPow, length_gf_loopPow, length_f, length_g, length_id]))
    hdual).trans (botOrdinal_map_counit_whiskered a b)
  refine (topOrdinal_map_heq_of_botOrdinal _ ?_ ?_ hbot).trans ?_
  · rw [botOrdinal_obj_swapPath]
    congr 1
    simp only [length_comp, length_fg_loopPow, length_gf_loopPow, length_f, length_g]; omega
  · rw [botOrdinal_obj_swapPath]
    congr 1
    simp only [length_comp, length_fg_loopPow, length_gf_loopPow, length_g, length_id]; omega
  · rw [botPreservingToTopPreservingOp_map_σ]; rfl

/-- Any doubly whiskered generating counit into `minus ⟶ plus` acts under `topOrdinal`
as the corresponding top-preserving codegeneracy map. -/
theorem topOrdinal_map_counit_whiskered (a b : ℕ) :
    topOrdinal.map (((g ≫ f).loopPow a ◁ counit) ▷ ((g ≫ f).loopPow b ≫ g)) ≍
      TopPreserving.σ (n := a + b) ⟨b, by omega⟩ := by
  have hdual : dualCell (((g ≫ f).loopPow a ◁ counit) ▷ ((g ≫ f).loopPow b ≫ g)) ≍
      ((f ≫ g).loopPow a ◁ unit) ▷ ((f ≫ g).loopPow b ≫ f) := by
    -- Unfold `dualCell` across the `WalkingAdjunctionQuiver.Obj` wrapper.
    erw [dualCell_whiskerRight, dualCell_whiskerLeft, dualCell_counit]
    simp only [Bicategory.comp_whiskerRight, Bicategory.eqToHom_whiskerRight,
      Category.assoc, eqToHom_trans]
    -- Unfold `WalkingAdjunctionQuiver.Obj` `eqToHom` boundaries.
    repeat (first | erw [eqToHom_comp_heq_iff] | erw [comp_eqToHom_heq_iff])
    have hsl : swapPath ((g ≫ f).loopPow a) = (f ≫ g).loopPow a := by
      rw [swapPath_loopPow, swapPath_comp, swapPath_g, swapPath_f]; rfl
    have hsr : swapPath ((g ≫ f).loopPow b ≫ g) = (f ≫ g).loopPow b ≫ f := by
      rw [swapPath_comp, swapPath_loopPow, swapPath_comp, swapPath_g, swapPath_f]; rfl
    have hlr : ∀ {l₁ l₂ : plus ⟶ plus} {r₁ r₂ : plus ⟶ minus},
        l₁ = l₂ → r₁ = r₂ → (l₁ ◁ unit) ▷ r₁ ≍ (l₂ ◁ unit) ▷ r₂ := by
      rintro l₁ l₂ r₁ r₂ rfl rfl; rfl
    exact hlr hsl hsr
  have hbot := (botOrdinal.map_heq
    (swapPath_eq_of_length_pm (by
      simp only [length_comp, length_fg_loopPow, length_gf_loopPow, length_f, length_g, length_id]))
    (swapPath_eq_of_length_pm (by
      simp only [length_comp, length_fg_loopPow, length_gf_loopPow, length_f, length_g]))
    hdual).trans (botOrdinal_map_unit_whiskered a b)
  refine (topOrdinal_map_heq_of_botOrdinal _ ?_ ?_ hbot).trans ?_
  · rw [botOrdinal_obj_swapPath]
    congr 1
    dsimp only [CategoryStruct.comp, CategoryStruct.id]
    simp [Quiver.Path.length_comp, Quiver.Path.length_loopPow, Quiver.Path.length_nil, f, g]
    omega
  · rw [botOrdinal_obj_swapPath]
    congr 1
    dsimp only [CategoryStruct.comp, CategoryStruct.id]
    simp [Quiver.Path.length_comp, Quiver.Path.length_loopPow, f, g]
    omega
  · rw [botPreservingToTopPreservingOp_map_δ]; rfl

end TauCeti.WalkingAdjunction
