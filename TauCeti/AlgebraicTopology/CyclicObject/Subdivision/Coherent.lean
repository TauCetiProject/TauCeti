/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CyclicObject.Subdivision.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.ULift
public import TauCeti.CategoryTheory.Functor.Currying

/-!
# Coherent deck action on edgewise subdivision

For a quasicategory `C`, a cyclic diagram in `C` is a map `N(Λᵒᵖ) ⟶ C`. The subdivision
functor `Λ_r ⥤ Λ` gives an `r`-cyclic diagram by restriction. Retain its deck action by
extending the index to `B(ℤ/r) × Λ_rᵒᵖ`. The nerve of this product records all strings of
group elements together with the arrows in the cover. Thus restriction along its nerve
encodes the action including its higher coherences.

`TauCeti.CyclicCover.subdivisionWithAction` is natural in the target and acts on the full
internal hom of simplicial sets. Forgetting the action and restricting to simplicial indices
recovers ordinary edgewise subdivision. The projection `Λ_r ⥤ Λ` induces diagrams with
trivial deck action. The formulas work for arbitrary simplicial sets since
restriction requires no horn fillers. As in the split simplicial object construction in
*Quantum topology in Lean*, we lift the nerves of the small indexing categories to the
universe of the target.

## References

* T. Nikolaus and P. Scholze, *On topological cyclic homology*, Appendix B, the subdivision
  functor in Proposition B.19.
* *Quantum topology in Lean*, formal-math-library/quantum-topology, revision 4934c65,
  `library/Canon/InfinityCat/SplitSimplicialObject.lean`, `InfinityCat.SimplicialObjectIn`
  and `InfinityCat.IsSplitSimplicialObject` for simplicial diagrams and restriction by nerves.
-/

public section

universe u v

open CategoryTheory MonoidalClosed SSet

namespace TauCeti.CyclicCover

variable (r : ℕ)

/-- The action on contravariant indices. The group component acts by the corresponding
number of positive deck translations, taken in the opposite category. -/
@[expose]
def deckAction :
    SingleObj (Multiplicative (ZMod r)) × (CyclicCover r)ᵒᵖ ⥤ (CyclicCover r)ᵒᵖ :=
  Functor.uncurry.obj ((Action.functorCategoryEquivalence _ _).functor.obj (indexAction r))

/-- The action fixes objects of the cover. -/
@[simp]
lemma deckAction_obj (x : SingleObj (Multiplicative (ZMod r)) × (CyclicCover r)ᵒᵖ) :
    (deckAction r).obj x = x.2 := rfl

/-- An arrow with group component `k` acts by `k` deck translations followed by the
arrow in the opposite cover. -/
@[simp]
lemma deckAction_map {x y : SingleObj (Multiplicative (ZMod r)) × (CyclicCover r)ᵒᵖ}
    (f : x ⟶ y) :
    (deckAction r).map f =
      ((deckZMod r (Multiplicative.toAdd f.1)).app x.2.unop).op ≫ f.2 := rfl

/-- Postcomposing the action on indices produces the uncurried action on an ordinary
diagram. This identifies the indexing functor used for the coherent action. -/
lemma deckAction_comp {C : Type*} [Category C] (X : (CyclicCover r)ᵒᵖ ⥤ C) :
    deckAction r ⋙ X = Functor.uncurry.obj
      ((Action.functorCategoryEquivalence _ _).functor.obj ((withDeckAction r).obj X)) := by
  refine CategoryTheory.Functor.hext (fun _ ↦ rfl) fun x y f ↦ heq_of_eq ?_
  exact X.map_comp ((deckZMod r (Multiplicative.toAdd f.1)).app x.2.unop).op f.2

/-- The projection from the cover kills the action on the entire product category. -/
lemma deckAction_comp_projection_op :
    deckAction r ⋙ (projection r).op =
      CategoryTheory.Prod.snd _ _ ⋙ (projection r).op := by
  refine CategoryTheory.Functor.hext (fun _ ↦ rfl) fun x y f ↦ heq_of_eq ?_
  simp

/-- The coherent deck action on diagrams pulled back along the projection is trivial:
the resulting functor factors through restriction along the second projection. -/
lemma pre_projection_comp_pre_deckAction :
    pre (SSet.uliftFunctor.{u}.map (nerveMap (projection r).op)) ≫
        pre (SSet.uliftFunctor.map (nerveMap (deckAction r))) =
      pre (SSet.uliftFunctor.map (nerveMap (projection r).op)) ≫
        pre (SSet.uliftFunctor.map (nerveMap
          (CategoryTheory.Prod.snd (SingleObj (Multiplicative (ZMod r))) _))) := by
  rw [← pre_map, ← Functor.map_comp, ← Functor.nerveMap_comp, deckAction_comp_projection_op,
    Functor.nerveMap_comp, Functor.map_comp, pre_map]

variable [NeZero r]

/-- Coherent edgewise subdivision with its deck action. The component at a quasicategory
`C` sends a cyclic diagram in `C` to a `B(ℤ/r) × Λ_rᵒᵖ`-diagram in `C`. -/
@[expose]
noncomputable def subdivisionWithAction :
    ihom (SSet.uliftFunctor.{u}.obj (nerve CyclicCategoryᵒᵖ)) ⟶
      ihom (SSet.uliftFunctor.obj (nerve
        (SingleObj (Multiplicative (ZMod r)) × (CyclicCover r)ᵒᵖ))) :=
  pre (SSet.uliftFunctor.map (nerveMap (deckAction r ⋙ (subdivision r).op)))

/-- Coherent subdivision restricts a cyclic diagram along the deck action followed by the
subdivision functor. -/
@[simp]
lemma subdivisionWithAction_app_app_ihomObj₀Equiv_symm {C : SSet.{u}}
    (X : SSet.uliftFunctor.{u}.obj (nerve CyclicCategoryᵒᵖ) ⟶ C) :
    ((subdivisionWithAction r).app C).app _ ((ihomObj₀Equiv _ _).symm X) =
      (ihomObj₀Equiv _ _).symm
        (SSet.uliftFunctor.map (nerveMap (deckAction r ⋙ (subdivision r).op)) ≫ X) := by
  rw [subdivisionWithAction, pre_app_app_ihomObj₀Equiv_symm]

/-- On ordinary cyclic objects in any category, coherent subdivision agrees with
the nerve of ordinary subdivision with its deck action. We move the small indices
and the target to the common universe of objects and morphisms. -/
lemma subdivisionWithAction_nerveMap {C : Type u} [Category.{v} C] (X : ConnesCyclicObject C) :
    ((subdivisionWithAction.{max u v} r).app (nerve (AsSmall.{0} C))).app _
        ((ihomObj₀Equiv _ _).symm ((nerve.asSmallIso CyclicCategoryᵒᵖ).inv ≫
          nerveMap (AsSmall.down ⋙ X ⋙ AsSmall.up))) =
      (ihomObj₀Equiv _ _).symm ((nerve.asSmallIso _).inv ≫
        nerveMap (AsSmall.down ⋙ Functor.uncurry.obj
          ((Action.functorCategoryEquivalence _ _).functor.obj
            ((withDeckAction r).obj ((ConnesCyclicObject.subdivision r).obj X))) ⋙
          AsSmall.up)) := by
  rw [subdivisionWithAction_app_app_ihomObj₀Equiv_symm]
  have h := deckAction_comp r ((ConnesCyclicObject.subdivision r).obj X)
  rw [← h]
  apply congrArg (ihomObj₀Equiv _ _).symm
  rw [Iso.eq_inv_comp, ← nerve.asSmallIso_hom_naturality_assoc, Iso.hom_inv_id_assoc,
    ← Functor.nerveMap_comp]
  -- The lift and descent between the deck action and X cancel on objects and arrows.
  rfl

/-- Forgetting the deck action gives subdivision by restriction along `Λ_r ⥤ Λ`. -/
lemma subdivisionWithAction_forget :
    subdivisionWithAction.{u} r ≫ pre (SSet.uliftFunctor.map (nerveMap
        (CategoryTheory.Prod.sectR (SingleObj.star (Multiplicative (ZMod r))) _))) =
      pre (SSet.uliftFunctor.map (nerveMap (subdivision r).op)) := by
  have h : CategoryTheory.Prod.sectR (SingleObj.star (Multiplicative (ZMod r))) _ ⋙
      deckAction r = 𝟭 (CyclicCover r)ᵒᵖ :=
    CategoryTheory.Functor.const_obj_prod'_comp_uncurry_obj
      ((Action.functorCategoryEquivalence _ _).functor.obj (indexAction r))
      (SingleObj.star _) (𝟭 _)
  rw [subdivisionWithAction, ← pre_map, ← Functor.map_comp, ← Functor.nerveMap_comp,
    ← Functor.assoc, h, Functor.id_comp]

/-- On underlying simplicial diagrams, subdivision with its action forgotten is
precomposition with the ordinal sum of `r` copies, naturally in the target. -/
lemma subdivisionWithAction_restrict :
    subdivisionWithAction.{u} r ≫ pre (SSet.uliftFunctor.map (nerveMap
        ((fromSimplex r).op ⋙
          CategoryTheory.Prod.sectR (SingleObj.star (Multiplicative (ZMod r))) _))) =
      pre (SSet.uliftFunctor.map (nerveMap CyclicCategory.fromSimplex.op)) ≫
        pre (SSet.uliftFunctor.map (nerveMap (simplexSubdivision r).op)) := by
  rw [Functor.nerveMap_comp, Functor.map_comp, pre_map, ← Category.assoc,
    subdivisionWithAction_forget, ← pre_map, ← Functor.map_comp, ← Functor.nerveMap_comp,
    ← pre_map, ← Functor.map_comp, ← Functor.nerveMap_comp]
  have h : (fromSimplex r).op ⋙ (subdivision r).op =
      (simplexSubdivision r).op ⋙ CyclicCategory.fromSimplex.op :=
    congrArg CategoryTheory.Functor.op (fromSimplex_comp_subdivision r)
  rw [h]

end TauCeti.CyclicCover
