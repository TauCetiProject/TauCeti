/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.MinusSimplex
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.Negative
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Faithful
import TauCeti.CategoryTheory.Bicategory.Basic
import TauCeti.CategoryTheory.EqToHom

/-!
# The concrete inverse of negative simplex realization

The inverse of `minusSimplexIso` is `minusOrdinal`, the interpretation obtained
by reversing cells and evaluating positive paths at the empty ordinal.
Thus the negative hom-category's simplex isomorphism retains the concrete
finite-ordinal interpretation on every cell, as well as on objects.
Both composites are equal to identity functors, including at empty paths and
empty ordinals. In particular, the concrete interpretation is full and faithful.

The comparison reuses the positive realization's inverse laws and the strict
cell-reversal isomorphism `homDuality`; it requires no second normal-form proof.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.
-/

public noncomputable section

namespace TauCeti.WalkingAdjunction

open CategoryTheory CategoryTheory.Bicategory Opposite Simplicial
open TauCeti.AugmentedSimplexCategory _root_.AugmentedSimplexCategory

/-- Concrete negative interpretation recovers every realized opposite simplex
map, including maps with empty ordinal boundaries, as an equality of functors. -/
@[simp]
theorem minusSimplex_comp_minusOrdinal :
    minusSimplex ⋙ minusOrdinal = 𝟭 AugmentedSimplexCategoryᵒᵖ := by
  rw [minusOrdinal]
  -- `swap minus = plus` holds definitionally across `dualHom` and `plusOrdinal.op`.
  erw [← Functor.assoc, minusSimplex_comp_dualHom]
  -- Uses (F ⋙ G).op = F.op ⋙ G.op and (𝟭 _).op = 𝟭 _.
  exact congrArg Functor.op plusSimplex_comp_plusOrdinal

/-- The strict inverse of negative realization is the concrete ordinal
interpretation on arbitrary presented cells, not only on alternating paths. -/
theorem minusSimplexIso_inverse_eq_minusOrdinal :
    minusSimplexIso.inverse = minusOrdinal := by
  apply minusSimplexIso.functor_comp_injective
  rw [← minusSimplexIso.unit_eq]
  simpa only [minusSimplexIso_functor] using minusSimplex_comp_minusOrdinal.symm

/-- Realization after negative ordinal interpretation fixes every negative
endopath and cell, as an equality of functors. -/
@[simp]
theorem minusOrdinal_comp_minusSimplex :
    minusOrdinal ⋙ minusSimplex = 𝟭 (minus ⟶ minus) := by
  rw [← minusSimplexIso_inverse_eq_minusOrdinal, ← minusSimplexIso_functor]
  exact minusSimplexIso.counit_eq

/-- Concrete negative ordinal interpretation is an isomorphism of categories,
so it is full, faithful and bijective on negative endopaths. -/
instance : minusOrdinal.IsIso := by
  rw [← minusSimplexIso_inverse_eq_minusOrdinal]
  exact minusSimplexIso.symm.isIso_functor

/-- The opposite augmented ordinal of a negative endopath has cardinality half its path
length. -/
theorem minusOrdinal_obj_eq (p : minus ⟶ minus) :
    minusOrdinal.obj p = op (ofCard (p.length / 2)) := by
  rw [← card_minusOrdinal_obj p, ofCard_card]

private theorem minusOrdinal_map_heq_of_plusOrdinal
    {p q : minus ⟶ minus} (α : p ⟶ q) {u v : plus ⟶ plus} {β : u ⟶ v}
    {X Y : _root_.AugmentedSimplexCategory} {γ : X ⟶ Y}
    (hpu : swapPath q = u) (hpv : swapPath p = v) (hdual : dualCell α ≍ β)
    (hX : plusOrdinal.obj u = X) (hY : plusOrdinal.obj v = Y)
    (hplus : plusOrdinal.map β ≍ γ) :
    minusOrdinal.map α ≍ γ.op := by
  have hmap := (plusOrdinal.map_heq hpu hpv hdual).trans hplus
  exact Quiver.Hom.op_heq
    ((congrArg plusOrdinal.obj hpu).trans hX)
    ((congrArg plusOrdinal.obj hpv).trans hY) hmap

/-- Any doubly whiskered generating unit into `minus ⟶ minus` acts under `minusOrdinal` as the
opposite of the corresponding simplex codegeneracy map. -/
theorem minusOrdinal_map_unit_whiskered (a b : ℕ) :
    minusOrdinal.map ((((g ≫ f).loopPow a ≫ g) ◁ unit) ▷ (f ≫ (g ≫ f).loopPow b)) ≍
      (_root_.AugmentedSimplexCategory.inclusion.map
        (_root_.SimplexCategory.σ (n := a + b) ⟨b, by omega⟩)).op := by
  refine minusOrdinal_map_heq_of_plusOrdinal _ ?_ ?_ ?_ ?_ ?_ (plusOrdinal_map_counit_whiskered a b)
  · simp [swap]
  · simp [swap]
  · exact (dualCell_whiskerLeft_whiskerRight_heq _ _ _).trans
      (Bicategory.whiskerLeft_whiskerRight_heq (by simp [swap]) rfl rfl
        (heq_of_eq dualCell_unit) (by simp [swap]))
  · rw [fg_loopPow_comp_f_comp_gf, fg_loopPow_comp_f_comp_g_comp_fg_loopPow,
      plusOrdinal_obj_loopPow]
    exact (congrArg ofCard (by omega)).trans (ofCard_succ _)
  · rw [Strict.comp_id, fg_loopPow_comp_f_comp_g_comp_fg_loopPow, plusOrdinal_obj_loopPow]
    exact ofCard_succ _

/-- The doubly whiskered counit on empty paths maps under `minusOrdinal` to the opposite of
`∅ → [0]`. -/
theorem minusOrdinal_map_counit_whiskered_zero :
    minusOrdinal.map (((𝟙 minus) ◁ counit) ▷ 𝟙 minus) ≍
      (WithInitial.starInitial.to (.of ⦋0⦌)).op := by
  refine minusOrdinal_map_heq_of_plusOrdinal _ ?_ ?_ ?_ ?_ ?_ plusOrdinal_map_unit_whiskered_zero
  · rw [Strict.comp_id, Strict.comp_id]
    rfl
  · simp [swap]
  · exact (dualCell_whiskerLeft_whiskerRight_heq _ _ _).trans
      (Bicategory.whiskerLeft_whiskerRight_heq rfl rfl rfl (heq_of_eq dualCell_counit) rfl)
  · simp only [Strict.comp_id, plusOrdinal_obj_id]
  · rw [Strict.id_comp, Strict.comp_id, ← Quiver.Path.loopPow_one (f ≫ g),
      plusOrdinal_obj_loopPow, ofCard_succ]

/-- Any doubly whiskered generating counit into `minus ⟶ minus` with positive total loop count
acts under `minusOrdinal` as the opposite of the corresponding simplex coface map. -/
theorem minusOrdinal_map_counit_whiskered {a b k : ℕ} (h : a + b = k + 1) :
    minusOrdinal.map (((g ≫ f).loopPow a ◁ counit) ▷ (g ≫ f).loopPow b) ≍
      (_root_.AugmentedSimplexCategory.inclusion.map
        (_root_.SimplexCategory.δ (n := k) ⟨b, by omega⟩)).op := by
  refine minusOrdinal_map_heq_of_plusOrdinal _ ?_ ?_ ?_ ?_ ?_ (plusOrdinal_map_unit_whiskered h)
  · simp [swap]
  · simp [swap]
  · exact (dualCell_whiskerLeft_whiskerRight_heq _ _ _).trans
      (Bicategory.whiskerLeft_whiskerRight_heq (by simp [swap]) rfl rfl
        (heq_of_eq dualCell_counit) (by simp [swap]))
  · rw [Strict.comp_id, loopPow_comp_loopPow, plusOrdinal_obj_loopPow]
    exact (congrArg ofCard h).trans (ofCard_succ _)
  · rw [loopPow_comp_self, loopPow_comp_loopPow, plusOrdinal_obj_loopPow]
    exact (congrArg ofCard (by omega)).trans (ofCard_succ _)

end TauCeti.WalkingAdjunction
