/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Simplex
public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving.Adjunction
public import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty

/-!
# Adjoining a vertex and whiskering realized simplex maps

Adjoining a bottom vertex to a finite ordinal corresponds to appending the pair
`f,g` to its realized path in the walking adjunction. This holds for arbitrary
augmented simplex maps, including maps from the empty ordinal. The comparison
is an equality of functors, so it respects composition as well as individual
cofaces and codegeneracies. Its cell formula retains the equality transports
between the two descriptions of each boundary path.

Thus whiskering a realized simplex map by `f` and then `g` agrees with realizing
its bottom-vertex extension.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.

The proof uses the comonad resolution of `plusComonad` and simplex morphism
induction due to Joël Riou.
-/

public noncomputable section

namespace TauCeti.WalkingAdjunction

open CategoryTheory Bicategory Opposite Simplicial
open TauCeti.AugmentedSimplexCategory _root_.AugmentedSimplexCategory

/-- Adding a bottom vertex appends one generating adjoint pair to the realized path. -/
theorem plusSimplex_obj_adjoinBot (X : AugmentedSimplexCategory) :
    plusSimplex.obj ((adjoinBot ⋙ forgetBot).obj X) = (plusSimplex.obj X ≫ f) ≫ g := by
  apply WalkingAdjunctionQuiver.length_injective
  rw [length_plusSimplex_obj]
  -- The object map of the bottom-vertex adjunction is the nonempty ordinal of length X.card.
  simp only [Functor.comp_obj, adjoinBot_obj, forgetBot_obj, card_of,
    TauCeti.SimplexCategory.BotPreserving.mk]
  -- Composition in the path bicategory is concatenation; expose it for path lengths.
  dsimp only [CategoryStruct.comp]
  rw [Quiver.Path.length_comp, Quiver.Path.length_comp, length_plusSimplex_obj, length_f, length_g]
  omega

private def whiskeringProperty : MorphismProperty AugmentedSimplexCategory := fun _ _ α ↦
  (((adjoinBot ⋙ forgetBot) ⋙ plusSimplex).map α) ≍
    (((plusSimplex ⋙ Bicategory.postcomp plus f) ⋙ Bicategory.postcomp plus g).map α)

private instance : whiskeringProperty.IsMultiplicative where
  id_mem X := by
    dsimp only [whiskeringProperty]
    -- The two identity cells have equal, but definitionally different, path boundaries.
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    congr 1
    exact plusSimplex_obj_adjoinBot X
  comp_mem α β hα hβ := by
    dsimp only [whiskeringProperty] at *
    rw [Functor.map_comp, Functor.map_comp]
    exact heq_comp (plusSimplex_obj_adjoinBot _) (plusSimplex_obj_adjoinBot _)
      (plusSimplex_obj_adjoinBot _) hα hβ

private theorem whiskeringProperty_nonempty :
    whiskeringProperty.inverseImage inclusion = ⊤ := by
  apply SimplexCategory.morphismProperty_eq_top
  · intro n i
    dsimp only [MorphismProperty.inverseImage, whiskeringProperty, Functor.comp_map]
    -- Extended rewriting identifies the ordinal and resolution-stage boundary wrappers.
    erw [adjoinBot_forgetBot_map_δ, plusSimplex_map_δ,
      CategoryTheory.Comonad.resolutionFace_succ_app, plusComonad_map, plusSimplex_map_δ]
    -- The postcomposition functors act by right whiskering on cells.
    rfl
  · intro n i
    dsimp only [MorphismProperty.inverseImage, whiskeringProperty, Functor.comp_map]
    -- Extended rewriting identifies the ordinal and resolution-stage boundary wrappers.
    erw [adjoinBot_forgetBot_map_σ, plusSimplex_map_σ,
      CategoryTheory.Comonad.resolutionDegeneracy_succ_app, plusComonad_map, plusSimplex_map_σ]
    -- The postcomposition functors act by right whiskering on cells.
    rfl

private theorem whiskeringProperty_initial :
    whiskeringProperty (WithInitial.starInitial.to (inclusion.obj ⦋0⦌)) := by
  dsimp only [whiskeringProperty, Functor.comp_map]
  erw [adjoinBot_forgetBot_map_unit_app_star, plusSimplex_map_δ]
  -- Write the final coface index as a successor to apply the recursive face formula.
  rw [← Fin.succ_zero_eq_one]
  erw [CategoryTheory.Comonad.resolutionFace_succ_app, plusComonad_map]
  -- At stage zero the face is the comonad counit, hence the realized initial unit.
  -- Apply unop to the component equation before whiskering, keeping its endpoints aligned.
  have h := (plusComonad_ε_app (𝟙 plus)).trans plusSimplex_map_unit.symm
  have hzero := congrArg Quiver.Hom.unop
    (CategoryTheory.Comonad.resolutionFace_zero_app plusComonad 0 (op (𝟙 plus)))
  exact heq_of_eq (congrArg (fun α ↦ (α ▷ f) ▷ g) (hzero.trans h))

/-- Realization intertwines adjoining a bottom vertex with postcomposition by `f,g`.
This is equality of functors on the entire augmented simplex category. -/
theorem adjoinBot_forgetBot_comp_plusSimplex :
    (adjoinBot ⋙ forgetBot) ⋙ plusSimplex =
      (plusSimplex ⋙ Bicategory.postcomp plus f) ⋙ Bicategory.postcomp plus g := by
  refine Functor.hext plusSimplex_obj_adjoinBot ?_
  intro X Y α
  cases X with
  | star =>
    cases Y with
    | star =>
      have hα : α = 𝟙 _ := WithInitial.starInitial.hom_ext _ _
      subst hα
      exact whiskeringProperty.id_mem _
    | of Y =>
      have hβ : whiskeringProperty (inclusion.map (SimplexCategory.const ⦋0⦌ Y 0)) :=
        (whiskeringProperty.inverseImage inclusion).of_eq_top whiskeringProperty_nonempty _
      have hα : α = WithInitial.starInitial.to (inclusion.obj ⦋0⦌) ≫
          inclusion.map (SimplexCategory.const ⦋0⦌ Y 0) :=
        WithInitial.starInitial.hom_ext _ _
      rw [hα]
      exact whiskeringProperty.comp_mem _ _ whiskeringProperty_initial hβ
  | of X =>
    cases Y with
    | star => exact (α : PEmpty).elim
    | of Y =>
      exact (whiskeringProperty.inverseImage inclusion).of_eq_top whiskeringProperty_nonempty α

/-- The cell formula for adjoining a bottom vertex, with explicit path-boundary transport. -/
theorem plusSimplex_map_adjoinBot {X Y : AugmentedSimplexCategory} (α : X ⟶ Y) :
    plusSimplex.map ((adjoinBot ⋙ forgetBot).map α) =
      eqToHom (plusSimplex_obj_adjoinBot X) ≫ (plusSimplex.map α ▷ f) ▷ g ≫
        eqToHom (plusSimplex_obj_adjoinBot Y).symm :=
  Functor.congr_hom adjoinBot_forgetBot_comp_plusSimplex α

end TauCeti.WalkingAdjunction
