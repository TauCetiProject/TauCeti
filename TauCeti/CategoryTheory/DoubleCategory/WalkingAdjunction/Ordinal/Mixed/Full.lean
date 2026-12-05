/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.TopOrdinal
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Faithful

/-!
# Fullness of the mixed ordinal interpretations

Both mixed hom-categories of the walking adjunction map fully onto their ordinal models:
every bottom-preserving map between interpreted ordinals is the image of a cell between paths
from `plus` to `minus`, and every top-preserving map is the image of a cell between paths
from `minus` to `plus`.

For the bottom-preserving interpretation, write a map `adjoinBot X ⟶ Y` as its adjoint
transpose `X ⟶ forgetBot Y`, followed by the counit. The transpose comes from a positive cell,
because the positive ordinal interpretation is an isomorphism of categories, and whiskering by
`f` adjoins a bottom vertex to it. The counit comes from whiskering the generating counit on
the left. The top-preserving case follows by cell reversal and finite-order duality, both of
which are isomorphisms of categories. This supplies the fullness half of the simplex
descriptions of the mixed hom-categories; faithfulness is not asserted here.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.
-/

public noncomputable section

namespace TauCeti.WalkingAdjunction

open CategoryTheory Bicategory Opposite
open TauCeti.AugmentedSimplexCategory TauCeti.SimplexCategory

/-- The bottom-preserving maps that are images of mixed cells, after identifying their
endpoints with interpreted paths. -/
private def realized : MorphismProperty BotPreserving := fun X Y φ ↦
  ∃ (p q : plus ⟶ minus) (α : p ⟶ q) (hp : botOrdinal.obj p = X) (hq : botOrdinal.obj q = Y),
    φ = eqToHom hp.symm ≫ botOrdinal.map α ≫ eqToHom hq

private theorem realized_of_heq {p q : plus ⟶ minus} (α : p ⟶ q) {X Y : BotPreserving}
    {φ : X ⟶ Y} (hp : botOrdinal.obj p = X) (hq : botOrdinal.obj q = Y)
    (h : HEq (botOrdinal.map α) φ) : realized φ := by
  subst hp hq
  exact ⟨p, q, α, rfl, rfl, by simpa using (eq_of_heq h).symm⟩

private theorem realized_comp {X Y Z : BotPreserving} {φ : X ⟶ Y} {ψ : Y ⟶ Z}
    (hφ : realized φ) (hψ : realized ψ) : realized (φ ≫ ψ) := by
  obtain ⟨p, q, α, rfl, rfl, rfl⟩ := hφ
  obtain ⟨q', r, β, hq', rfl, rfl⟩ := hψ
  obtain rfl := botOrdinal_obj_bijective.1 hq'
  exact ⟨p, r, α ≫ β, rfl, rfl, by simp⟩

/-- Adjoining a bottom vertex to any augmented simplex map gives a realized map: the map
comes from a positive cell, and whiskering it by `f` adjoins the bottom vertex. -/
private theorem realized_adjoinBot_map {X Y : AugmentedSimplexCategory} (ψ : X ⟶ Y) :
    realized (adjoinBot.map ψ) := by
  obtain ⟨p, rfl⟩ := plusOrdinal.bijective_obj.2 X
  obtain ⟨q, rfl⟩ := plusOrdinal.bijective_obj.2 Y
  obtain ⟨β, rfl⟩ := plusOrdinal.map_surjective ψ
  refine realized_of_heq (β ▷ f) (botOrdinal_obj_comp_f p) (botOrdinal_obj_comp_f q) ?_
  rw [botOrdinal_map_whiskerRight_f]
  simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff, HEq.rfl]

/-- Every component of the counit of the bottom-vertex adjunction is realized, by the
generating counit whiskered on the left. -/
private theorem realized_counit_app (Y : BotPreserving) :
    realized (adjoinBotAdjunction.counit.app Y) := by
  obtain ⟨q, rfl⟩ := botOrdinal_obj_bijective.2 Y
  refine realized_of_heq (q ◁ counit) (botOrdinal_obj_comp_g_comp_f q)
    (congrArg botOrdinal.obj (Category.comp_id q)) ?_
  rw [botOrdinal_map_whiskerLeft_counit_eq_counit_app]
  simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff, HEq.rfl]

/-- Every bottom-preserving map is realized: it is the image under `adjoinBot` of its adjoint
transpose, followed by a counit component. -/
private theorem realized_of_hom {X Y : BotPreserving} (φ : X ⟶ Y) : realized φ := by
  obtain ⟨X, rfl⟩ := adjoinBot_obj_bijective.2 X
  rw [← (adjoinBotAdjunction.homEquiv X Y).symm_apply_apply φ, Adjunction.homEquiv_counit]
  exact realized_comp (realized_adjoinBot_map _) (realized_counit_app Y)

/-- Every bottom-preserving map between interpreted mixed paths is the image of a cell. -/
instance : botOrdinal.Full where
  map_surjective {p q} φ := by
    obtain ⟨p', q', α, hp, hq, h⟩ := realized_of_hom φ
    obtain rfl := botOrdinal_obj_bijective.1 hp
    obtain rfl := botOrdinal_obj_bijective.1 hq
    exact ⟨α, by simpa using h.symm⟩

/-- Every top-preserving map between interpreted mixed paths is the image of a cell: reverse
it to a bottom-preserving map, realize that by a reversed cell, and reverse the cell. -/
instance : topOrdinal.Full where
  map_surjective {p q} φ := by
    -- `φ.op` is a map out of `botPreservingToTopPreservingOp.obj (botOrdinal.obj (swapPath q))`
    -- because `topOrdinal_obj` and `botPreservingToTopPreservingOp_obj` both hold by `rfl`.
    obtain ⟨ψ, hψ⟩ := botPreservingToTopPreservingOp.map_surjective
      (X := botOrdinal.obj (swapPath q)) (Y := botOrdinal.obj (swapPath p)) φ.op
    obtain ⟨γ, rfl⟩ := botOrdinal.map_surjective ψ
    -- Likewise `γ.op` is a map between `dualHom` objects by `dualHom_obj`, which holds by `rfl`.
    obtain ⟨α, hα⟩ := (dualHom minus plus).map_surjective (X := p) (Y := q) γ.op
    have hαγ : dualCell α = γ := by
      rw [dualHom_map] at hα
      -- The endpoint transports of `dualHom_map` are along `dualHom_obj`, which holds by `rfl`,
      -- but their endpoints differ from `γ.op`'s by unfolding `swap`, so `simp` cannot match.
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at hα
      exact Quiver.Hom.op_inj hα
    refine ⟨α, ?_⟩
    rw [topOrdinal_map, hαγ]
    -- The goal is the `unop` of the left side of `hψ`, with endpoints as in the first comment.
    exact congrArg Quiver.Hom.unop hψ

end TauCeti.WalkingAdjunction
