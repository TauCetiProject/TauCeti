/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.BotOrdinal
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Duality
public import TauCeti.AlgebraicTopology.SimplexCategory.TopBotDuality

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

/-- Taking left adjoints of the top interpretation recovers the reversed bottom map. -/
@[simp]
theorem topPreservingOpToBotPreserving_map_topOrdinal_map
    {p q : minus ⟶ plus} (α : p ⟶ q) :
    topPreservingOpToBotPreserving.map (topOrdinal.map α).op =
      botOrdinal.map (dualCell α) := by
  rw [topOrdinal_map]
  -- Normalize the exchanged endpoints before cancelling opposite/unop.
  erw [Quiver.Hom.op_unop]
  apply eq_of_heq
  exact (Functor.hcongr_hom
    botPreservingToTopPreservingOp_comp_topPreservingOpToBotPreserving
    (botOrdinal.map (dualCell α)))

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

/-- A right adjoint followed by a positive endopath has the ordinal of cuts
of the positive ordinal: one more vertex, including for an empty endopath. -/
@[simp]
theorem topOrdinal_obj_g_comp (r : plus ⟶ plus) :
    topOrdinal.obj (g ≫ r) = TopPreserving.mk (plusOrdinal.obj r).card := by
  have hr : (f ≫ g).loopPow (plusOrdinal.obj r).card = r := by
    rw [← plusSimplex_obj_ofCard, AugmentedSimplexCategory.ofCard_card,
      plusSimplex_obj_plusOrdinal_obj]
  have he : g ≫ (f ≫ g).loopPow (plusOrdinal.obj r).card =
      (g ≫ f).loopPow (plusOrdinal.obj r).card ≫ g := by
    apply WalkingAdjunctionQuiver.length_injective
    -- Named endpoints hide the free-path composition in the length rules.
    erw [length_loopPow_comp_g, Quiver.Path.length_comp, length_g,
      Quiver.Path.length_loopPow, Quiver.Path.length_comp, length_f]
    omega
  conv_lhs => rw [← hr]
  rw [he, topOrdinal_obj_loopPow_comp_g]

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

end TauCeti.WalkingAdjunction
