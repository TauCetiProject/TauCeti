/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.Gluing.Negative
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.Mixed.Left
public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving.DisjointSum.Duality

/-!
# Mixed-to-negative horizontal composition as disjoint ordinal sum

Horizontal composition of a negative-to-positive cell and a positive-to-negative
cell in the walking adjunction is identified with both opposite endpoint gluing
and the disjoint ordinal sum `botTopOrdinalSum`, in reversed factor order. Under
the cut duality `cut : Δ₊ᵒᵖ ⥤ Δ_∂`, the composite `minusOrdinal ⋙ cut` sends
two-variable horizontal composition `hom(-,+) × hom(+,-) ⥤ hom(-,-)` to
`botTopOrdinalSum` applied to the bottom-preserving ordinal of the second factor
and the top-preserving ordinal of the first factor. Undoing cuts via `uncut`
recovers the full two-variable formula for `minusOrdinal`.

The comparisons are proved as equalities of full two-variable functors,
together with their object formulas, arbitrary-cell pasting formulas with
explicit boundary transports, and one-variable whiskering, postcomposition,
and precomposition specializations.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.

Reuse the mixed left- and right-whiskering comparisons, the cut/gluing duality,
and Robin Carlier's ordinal sum in Mathlib.
-/

public noncomputable section

namespace TauCeti.WalkingAdjunction

open CategoryTheory Bicategory Opposite
open TauCeti.SimplexCategory TauCeti.AugmentedSimplexCategory
open scoped CategoryTheory.Prod

/-- Left whiskering a positive-to-negative cell by a negative-to-positive path
agrees with opposite endpoint gluing after finite-order adjoint duality. -/
theorem precomp_comp_minusOrdinal_mixed_eq_gluing (r : minus ⟶ plus) :
    precomp minus r ⋙ minusOrdinal =
      botOrdinal ⋙ botPreservingToTopPreservingOp ⋙
        ((𝟭 TopPreserving).prod'
            ((Functor.const TopPreserving).obj
              (topPreservingOpToBotPreserving.obj (op (topOrdinal.obj r)))) ⋙
          EndpointGluing.functor ⋙ _root_.AugmentedSimplexCategory.inclusion).op := by
  rw [precomp_comp_minusOrdinal_mixed r]
  have hobj : adjoinBot.obj (ofCard (topOrdinal.obj r).obj.len) =
      topPreservingOpToBotPreserving.obj (op (topOrdinal.obj r)) := by
    apply WideSubcategory.ext
    apply _root_.SimplexCategory.ext
    simp [_root_.AugmentedSimplexCategory.adjoinBot_obj, card_ofCard]
  have htensor :
      (MonoidalCategory.tensorRight (ofCard (topOrdinal.obj r).obj.len)).op =
        MonoidalCategory.tensorRight (op (ofCard (topOrdinal.obj r).obj.len)) :=
    CategoryTheory.Functor.ext
      (fun X ↦ by
        simp only [Functor.op_obj, Functor.flip_obj_obj, MonoidalCategory.curriedTensor_obj_obj,
          op_tensorObj, op_unop])
      (fun X Y f ↦ by
        simp only [Functor.op_obj, Functor.flip_obj_obj, MonoidalCategory.curriedTensor_obj_obj,
          op_tensorObj, op_unop, Functor.op_map, Functor.flip_obj_map,
          MonoidalCategory.curriedTensor_map_app, op_whiskerRight, Quiver.Hom.op_unop,
          eqToHom_refl, Category.comp_id, Category.id_comp])
  have hgluing := congrArg Functor.op <|
    _root_.AugmentedSimplexCategory.wideSubcategoryInclusion_preservesTop_comp_tensorRight_eq_gluing
      (ofCard (topOrdinal.obj r).obj.len)
  rw [hobj] at hgluing
  rw [← htensor, ← hgluing]
  -- `(F ⋙ G).op` is definitionally `F.op ⋙ G.op`.
  rfl

/-- Left whiskering a positive-to-negative cell by a negative-to-positive path
takes right adjoints and glues to the dual top ordinal before taking opposites. -/
theorem minusOrdinal_map_whiskerLeft_mixed_eq_gluing (r : minus ⟶ plus)
    {p q : plus ⟶ minus} (β : p ⟶ q) :
    minusOrdinal.map (r ◁ β) =
      eqToHom (minusOrdinal_obj_mixed_comp r p) ≫
        (_root_.AugmentedSimplexCategory.inclusion.map (EndpointGluing.functor.map
          ((botPreservingToTopPreservingOp.map (botOrdinal.map β)).unop,
            𝟙 (topPreservingOpToBotPreserving.obj (op (topOrdinal.obj r)))))).op ≫
          eqToHom (minusOrdinal_obj_mixed_comp r q).symm :=
  Functor.congr_hom (precomp_comp_minusOrdinal_mixed_eq_gluing r) β

/-- Horizontal pasting of mixed cells into negative endopaths is opposite endpoint
gluing after applying the two finite-order adjoint dualities, in reversed factor
order. Both cells and all four mixed boundary paths are arbitrary. -/
theorem minusOrdinal_map_whiskerRight_comp_whiskerLeft_mixed_eq_gluing
    {p q : minus ⟶ plus} {r s : plus ⟶ minus} (α : p ⟶ q) (β : r ⟶ s) :
    minusOrdinal.map (α ▷ r ≫ q ◁ β) =
      eqToHom (minusOrdinal_obj_mixed_comp p r) ≫
        (_root_.AugmentedSimplexCategory.inclusion.map (EndpointGluing.functor.map
          ((botPreservingToTopPreservingOp.map (botOrdinal.map β)).unop,
            topPreservingOpToBotPreserving.map (topOrdinal.map α).op))).op ≫
          eqToHom (minusOrdinal_obj_mixed_comp q s).symm := by
  rw [Functor.map_comp, minusOrdinal_map_whiskerRight_mixed,
    minusOrdinal_map_whiskerLeft_mixed_eq_gluing]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← op_comp_assoc, ← Functor.map_comp, ← Functor.map_comp]
  simp only [prod_comp, Category.id_comp, Category.comp_id]

/-- The two-variable horizontal composition functor `hom(-,+) × hom(+,-) ⥤ hom(-,-)`
agrees under `minusOrdinal` with opposite endpoint gluing after finite-order
adjoint duality, in reversed factor order. -/
theorem uncurry_precomposing_comp_minusOrdinal_mixed_eq_gluing :
    Functor.uncurry.obj (precomposing minus plus minus) ⋙ minusOrdinal =
      (topOrdinal.prod botOrdinal) ⋙ CategoryTheory.Prod.swap _ _ ⋙
        botPreservingToTopPreservingOp.prod topPreservingOpToBotPreserving.rightOp ⋙
          (prodOpEquiv TopPreserving BotPreserving).inverse ⋙
            EndpointGluing.functor.op ⋙ _root_.AugmentedSimplexCategory.inclusion.op := by
  refine CategoryTheory.Functor.ext (fun X ↦ minusOrdinal_obj_mixed_comp X.1 X.2) ?_
  intro X Y α
  exact minusOrdinal_map_whiskerRight_comp_whiskerLeft_mixed_eq_gluing α.1 α.2

/-- Under `minusOrdinal ⋙ cut`, two-variable horizontal composition
`hom(-,+) × hom(+,-) ⥤ hom(-,-)` agrees with the disjoint ordinal sum
`botTopOrdinalSum`, in reversed factor order. -/
theorem uncurry_precomposing_comp_minusOrdinal_comp_cut :
    Functor.uncurry.obj (precomposing minus plus minus) ⋙ minusOrdinal ⋙ cut =
      (topOrdinal.prod botOrdinal) ⋙
        CategoryTheory.Prod.swap _ _ ⋙ botTopOrdinalSum := by
  rw [← Functor.assoc, uncurry_precomposing_comp_minusOrdinal_mixed_eq_gluing]
  simp only [Functor.assoc]
  rw [EndpointGluing.op_comp_inclusion_op_comp_cut]
  refine CategoryTheory.Functor.hext (fun _ ↦ rfl) ?_
  rintro ⟨p₁, r₁⟩ ⟨p₂, r₂⟩ ⟨α, β⟩
  refine heq_of_eq (congrArg botTopOrdinalSum.map (Prod.ext ?_ ?_))
  · -- Unfold `prodOpEquiv`, `Prod.swap`, and `Functor.prod` to cancel the adjoint pair.
    change topPreservingOpToBotPreserving.map
      (botPreservingToTopPreservingOp.map (botOrdinal.map β)) = botOrdinal.map β
    have h : topPreservingOpToBotPreserving.map
        (botPreservingToTopPreservingOp.map (botOrdinal.map β)) =
        eqToHom rfl ≫ botOrdinal.map β ≫ eqToHom rfl :=
      Functor.congr_hom botPreservingToTopPreservingOp_comp_topPreservingOpToBotPreserving
        (botOrdinal.map β)
    simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using h
  · -- Unfold `prodOpEquiv`, `Prod.swap`, and `Functor.prod` to cancel the adjoint pair.
    change (botPreservingToTopPreservingOp.map
      (topPreservingOpToBotPreserving.map (topOrdinal.map α).op)).unop = topOrdinal.map α
    exact botPreservingToTopPreservingOp_map_topPreservingOpToBotPreserving_map_unop
      (topOrdinal.map α)

/-- Taking cuts of `minusOrdinal` on concatenated mixed paths gives the disjoint
ordinal sum of the bottom-preserving and top-preserving ordinals, in reversed order. -/
-- Left non-`@[simp]` because `minusOrdinal_obj_mixed_comp` and `cut_obj` already rewrite the LHS.
theorem cut_obj_minusOrdinal_obj_mixed_comp (p : minus ⟶ plus) (r : plus ⟶ minus) :
    cut.obj (minusOrdinal.obj (p ≫ r)) =
      botTopOrdinalSum.obj (botOrdinal.obj r, topOrdinal.obj p) :=
  Functor.congr_obj uncurry_precomposing_comp_minusOrdinal_comp_cut (p, r)

/-- Taking cuts of `minusOrdinal` on horizontal pasting of mixed cells gives
`botTopOrdinalSum.map` in reversed factor order, with explicit boundary transports. -/
theorem cut_map_minusOrdinal_map_whiskerRight_comp_whiskerLeft_mixed
    {p q : minus ⟶ plus} {r s : plus ⟶ minus} (α : p ⟶ q) (β : r ⟶ s) :
    cut.map (minusOrdinal.map (α ▷ r ≫ q ◁ β)) =
      eqToHom (cut_obj_minusOrdinal_obj_mixed_comp p r) ≫
        botTopOrdinalSum.map (botOrdinal.map β, topOrdinal.map α) ≫
          eqToHom (cut_obj_minusOrdinal_obj_mixed_comp q s).symm :=
  Functor.congr_hom uncurry_precomposing_comp_minusOrdinal_comp_cut
    (X := (p, r)) (Y := (q, s)) (α, β)

/-- Under `cut ∘ minusOrdinal`, right whiskering a negative-to-positive cell by a
positive-to-negative path acts on the top-preserving factor of `botTopOrdinalSum`. -/
theorem cut_map_minusOrdinal_map_whiskerRight_mixed
    {p q : minus ⟶ plus} (α : p ⟶ q) (r : plus ⟶ minus) :
    cut.map (minusOrdinal.map (α ▷ r)) =
      eqToHom (cut_obj_minusOrdinal_obj_mixed_comp p r) ≫
        botTopOrdinalSum.map (𝟙 (botOrdinal.obj r), topOrdinal.map α) ≫
          eqToHom (cut_obj_minusOrdinal_obj_mixed_comp q r).symm := by
  have h := cut_map_minusOrdinal_map_whiskerRight_comp_whiskerLeft_mixed α (𝟙 r)
  simp only [whiskerLeft_id, Category.comp_id, botOrdinal.map_id] at h
  exact h

/-- Under `cut ∘ minusOrdinal`, left whiskering a positive-to-negative cell by a
negative-to-positive path acts on the bottom-preserving factor of `botTopOrdinalSum`. -/
theorem cut_map_minusOrdinal_map_whiskerLeft_mixed (p : minus ⟶ plus)
    {r s : plus ⟶ minus} (β : r ⟶ s) :
    cut.map (minusOrdinal.map (p ◁ β)) =
      eqToHom (cut_obj_minusOrdinal_obj_mixed_comp p r) ≫
        botTopOrdinalSum.map (botOrdinal.map β, 𝟙 (topOrdinal.obj p)) ≫
          eqToHom (cut_obj_minusOrdinal_obj_mixed_comp p s).symm := by
  have h := cut_map_minusOrdinal_map_whiskerRight_comp_whiskerLeft_mixed (𝟙 p) β
  simp only [id_whiskerRight, Category.id_comp, topOrdinal.map_id] at h
  exact h

/-- Postcomposition by a positive-to-negative path agrees under `minusOrdinal ⋙ cut`
with fixing the bottom-preserving factor in `botTopOrdinalSum`. -/
theorem postcomp_comp_minusOrdinal_comp_cut_mixed (r : plus ⟶ minus) :
    postcomp minus r ⋙ minusOrdinal ⋙ cut =
      ((Functor.const (minus ⟶ plus)).obj (botOrdinal.obj r)).prod' topOrdinal ⋙
        botTopOrdinalSum :=
  CategoryTheory.Functor.ext (fun p ↦ cut_obj_minusOrdinal_obj_mixed_comp p r)
    (fun _ _ α ↦ cut_map_minusOrdinal_map_whiskerRight_mixed α r)

/-- Precomposition by a negative-to-positive path agrees under `minusOrdinal ⋙ cut`
with fixing the top-preserving factor in `botTopOrdinalSum`. -/
theorem precomp_comp_minusOrdinal_comp_cut_mixed (p : minus ⟶ plus) :
    precomp minus p ⋙ minusOrdinal ⋙ cut =
      botOrdinal.prod' ((Functor.const (plus ⟶ minus)).obj (topOrdinal.obj p)) ⋙
        botTopOrdinalSum :=
  CategoryTheory.Functor.ext (fun r ↦ cut_obj_minusOrdinal_obj_mixed_comp p r)
    (fun _ _ β ↦ cut_map_minusOrdinal_map_whiskerLeft_mixed p β)

/-- Undoing cuts identifies two-variable mixed-to-negative horizontal composition
under `minusOrdinal` with `botTopOrdinalSum ⋙ uncut`, in reversed factor order. -/
theorem uncurry_precomposing_comp_minusOrdinal_mixed_eq_uncut :
    Functor.uncurry.obj (precomposing minus plus minus) ⋙ minusOrdinal =
      (topOrdinal.prod botOrdinal) ⋙
        CategoryTheory.Prod.swap _ _ ⋙ botTopOrdinalSum ⋙ uncut := by
  have h := congrArg (· ⋙ uncut) uncurry_precomposing_comp_minusOrdinal_comp_cut
  simpa only [Functor.assoc, cut_comp_uncut, Functor.comp_id] using h

/-- Interpreting concatenated mixed paths via `minusOrdinal` equals undoing cuts on
the disjoint ordinal sum of their bottom-preserving and top-preserving ordinals. -/
-- Left non-`@[simp]` because `minusOrdinal_obj_mixed_comp` already rewrites the LHS.
theorem minusOrdinal_obj_mixed_comp_eq_uncut (p : minus ⟶ plus) (r : plus ⟶ minus) :
    minusOrdinal.obj (p ≫ r) =
      uncut.obj (botTopOrdinalSum.obj (botOrdinal.obj r, topOrdinal.obj p)) :=
  Functor.congr_obj uncurry_precomposing_comp_minusOrdinal_mixed_eq_uncut (p, r)

/-- Interpreting horizontal pasting of mixed cells via `minusOrdinal` equals undoing
cuts on `botTopOrdinalSum.map`, with explicit boundary transports. -/
theorem minusOrdinal_map_whiskerRight_comp_whiskerLeft_mixed_eq_uncut
    {p q : minus ⟶ plus} {r s : plus ⟶ minus} (α : p ⟶ q) (β : r ⟶ s) :
    minusOrdinal.map (α ▷ r ≫ q ◁ β) =
      eqToHom (minusOrdinal_obj_mixed_comp_eq_uncut p r) ≫
        uncut.map (botTopOrdinalSum.map (botOrdinal.map β, topOrdinal.map α)) ≫
          eqToHom (minusOrdinal_obj_mixed_comp_eq_uncut q s).symm :=
  Functor.congr_hom uncurry_precomposing_comp_minusOrdinal_mixed_eq_uncut
    (X := (p, r)) (Y := (q, s)) (α, β)

end TauCeti.WalkingAdjunction
