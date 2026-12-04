/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Monad
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Faithful
public import TauCeti.CategoryTheory.Monad.Kleisli.Map

/-!
# Simplex realization on Kleisli categories

Positive simplex realization identifies the bottom-vertex monad with the monad
of appending the generating adjoint pair. Lift this comparison to an isomorphism
between their Kleisli categories, with strict two-sided inverse laws. This is
the middle comparison between the Kleisli presentations of bottom-preserving
ordinal maps and mixed walking-adjunction cells.

The forward functor realizes the underlying augmented simplex map and transports
its target to the appended pair. Its inverse recovers the augmented ordinal of
old vertices. The free Kleisli functors commute with realization strictly.

Reuse Mathlib's Kleisli construction by Wojciech Nawrocki and Bhavik Mehta and
Fernando Chu's strict category isomorphism API, together with the general
monad-comparison lift `CategoryTheory.Functor.mapKleisli`.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.
-/

public noncomputable section

namespace TauCeti.WalkingAdjunction

open CategoryTheory Bicategory Simplicial
open TauCeti.AugmentedSimplexCategory _root_.AugmentedSimplexCategory

/-- Realization intertwines the bottom-vertex monad and the postcomposition
monad. The comparison consists of the equalities of their free path boundaries. -/
def simplexMonadComparison :
    (adjoinBotAdjunction.toMonad : AugmentedSimplexCategory ⥤ AugmentedSimplexCategory) ⋙
      plusSimplex ≅ plusSimplex ⋙
        ((adjunction.postcomp plus).toMonad : (plus ⟶ plus) ⥤ (plus ⟶ plus)) :=
  eqToIso adjoinBot_forgetBot_comp_plusSimplex

/-- The comparison at an ordinal identifies its realized extension with the
realized path followed by `f,g`. -/
@[simp]
theorem simplexMonadComparison_hom_app (X : AugmentedSimplexCategory) :
    simplexMonadComparison.hom.app X = eqToHom (plusSimplex_obj_adjoinBot X) := by
  exact eqToHom_app adjoinBot_forgetBot_comp_plusSimplex X

/-- The inverse comparison removes the same free path boundary transport. -/
@[simp]
theorem simplexMonadComparison_inv_app (X : AugmentedSimplexCategory) :
    simplexMonadComparison.inv.app X = eqToHom (plusSimplex_obj_adjoinBot X).symm := by
  exact eqToHom_app adjoinBot_forgetBot_comp_plusSimplex.symm X

/-- The comparison respects insertion of the bottom vertex. -/
theorem simplexMonadComparison_unit (X : AugmentedSimplexCategory) :
    plusSimplex.map (adjoinBotAdjunction.toMonad.η.app X) ≫
      simplexMonadComparison.hom.app X =
        (adjunction.postcomp plus).toMonad.η.app (plusSimplex.obj X) := by
  rw [simplexMonadComparison_hom_app]
  exact (comp_eqToHom_iff (plusSimplex_obj_adjoinBot X) _ _).2
    (plusSimplex_map_adjoinBotAdjunction_unit_app X)

/-- The comparison respects collapse of two successive bottom vertices. -/
theorem simplexMonadComparison_mul (X : AugmentedSimplexCategory) :
    plusSimplex.map (adjoinBotAdjunction.toMonad.μ.app X) ≫
      simplexMonadComparison.hom.app X =
        simplexMonadComparison.hom.app (adjoinBotAdjunction.toMonad.obj X) ≫
          (adjunction.postcomp plus).toMonad.map (simplexMonadComparison.hom.app X) ≫
            (adjunction.postcomp plus).toMonad.μ.app (plusSimplex.obj X) := by
  simp only [simplexMonadComparison_hom_app]
  erw [eqToHom_map]
  apply (comp_eqToHom_iff (plusSimplex_obj_adjoinBot X) _ _).2
  -- Normalize the two monad endofunctors to their free path boundaries; otherwise
  -- rewriting cannot identify the dependent composite transports.
  change plusSimplex.map (adjoinBotAdjunction.toMonad.μ.app X) =
    (eqToHom (plusSimplex_obj_adjoinBot ((adjoinBot ⋙ forgetBot).obj X)) ≫
      eqToHom (congrArg (fun p : plus ⟶ plus ↦ (p ≫ f) ≫ g)
        (plusSimplex_obj_adjoinBot X)) ≫
      (adjunction.postcomp plus).toMonad.μ.app (plusSimplex.obj X)) ≫
        eqToHom (plusSimplex_obj_adjoinBot X).symm
  erw [eqToHom_trans_assoc, Category.assoc]
  exact plusSimplex_map_adjoinBotAdjunction_toMonad_μ_app X

/-- Realize Kleisli arrows by realizing their underlying simplex maps and
identifying the target with the path followed by the generating adjoint pair.
The object map computes to index the underlying arrow formulas. -/
@[expose]
def simplexKleisli : Kleisli adjoinBotAdjunction.toMonad ⥤
    Kleisli (adjunction.postcomp plus).toMonad :=
  plusSimplex.mapKleisli _ _ simplexMonadComparison.hom
    simplexMonadComparison_unit simplexMonadComparison_mul

/-- Realization on the Kleisli categories is fully faithful and bijective on objects. -/
instance : simplexKleisli.IsIso :=
  inferInstanceAs (plusSimplex.mapKleisli _ _ simplexMonadComparison.hom
    simplexMonadComparison_unit simplexMonadComparison_mul).IsIso

/-- The two monads have strictly isomorphic Kleisli categories. -/
def simplexKleisliIso : IsoCat (Kleisli adjoinBotAdjunction.toMonad)
    (Kleisli (adjunction.postcomp plus).toMonad) :=
  simplexKleisli.asIsomorphism

@[simp]
theorem simplexKleisliIso_functor : simplexKleisliIso.functor = simplexKleisli := (rfl)

/-- The underlying object of a realized Kleisli object is its positive path. -/
@[simp]
theorem simplexKleisli_obj_of (X : Kleisli adjoinBotAdjunction.toMonad) :
    (simplexKleisli.obj X).of = plusSimplex.obj X.of := (rfl)

/-- A realized Kleisli arrow has the explicit free path target transport. -/
@[simp]
theorem simplexKleisli_map_of {X Y : Kleisli adjoinBotAdjunction.toMonad} (α : X ⟶ Y) :
    (simplexKleisli.map α).of =
      plusSimplex.map α.of ≫ eqToHom (plusSimplex_obj_adjoinBot Y.of) := by
  exact congrArg (plusSimplex.map α.of ≫ ·) (simplexMonadComparison_hom_app Y.of)

/-- The inverse recovers the ordinal of old vertices by interpreting the
underlying positive path. In particular the empty path gives the empty ordinal. -/
@[simp]
theorem simplexKleisliIso_inverse_obj_of
    (X : Kleisli (adjunction.postcomp plus).toMonad) :
    (simplexKleisliIso.inverse.obj X).of = plusOrdinal.obj X.of := by
  apply plusSimplex_obj_bijective.injective
  exact (congrArg Kleisli.of (simplexKleisliIso.objEquiv.apply_symm_apply X)).trans
    (Functor.congr_obj plusOrdinal_comp_plusSimplex X.of).symm

/-- Realizing free Kleisli arrows agrees with forming free arrows after realization. -/
theorem toKleisli_comp_simplexKleisli :
    Kleisli.Adjunction.toKleisli adjoinBotAdjunction.toMonad ⋙ simplexKleisli =
      plusSimplex ⋙ Kleisli.Adjunction.toKleisli (adjunction.postcomp plus).toMonad :=
  plusSimplex.toKleisli_comp_mapKleisli _ _ simplexMonadComparison.hom
    simplexMonadComparison_unit simplexMonadComparison_mul

end TauCeti.WalkingAdjunction
