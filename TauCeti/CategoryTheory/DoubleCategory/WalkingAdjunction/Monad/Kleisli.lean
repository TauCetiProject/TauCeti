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
old vertices. The free and forgetful Kleisli functors commute with realization strictly.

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

/-- Realize Kleisli arrows by realizing their underlying simplex maps and
identifying the target with the path followed by the generating adjoint pair.
The object map computes to index the underlying arrow formulas. -/
@[expose]
def plusSimplexKleisli : Kleisli adjoinBotAdjunction.toMonad ⥤
    Kleisli (adjunction.postcomp plus).toMonad :=
  plusSimplex.mapKleisli _ _ plusSimplexMonadComparison.hom
    plusSimplexMonadComparison_unit plusSimplexMonadComparison_mul

/-- Realization on the Kleisli categories is fully faithful and bijective on objects. -/
instance : plusSimplexKleisli.IsIso :=
  inferInstanceAs (plusSimplex.mapKleisli _ _ plusSimplexMonadComparison.hom
    plusSimplexMonadComparison_unit plusSimplexMonadComparison_mul).IsIso

/-- The two monads have strictly isomorphic Kleisli categories. -/
def plusSimplexKleisliIso : IsoCat (Kleisli adjoinBotAdjunction.toMonad)
    (Kleisli (adjunction.postcomp plus).toMonad) :=
  plusSimplexKleisli.asIsomorphism

@[simp]
theorem plusSimplexKleisliIso_functor : plusSimplexKleisliIso.functor = plusSimplexKleisli := (rfl)

/-- The underlying object of a realized Kleisli object is its positive path. -/
@[simp]
theorem plusSimplexKleisli_obj_of (X : Kleisli adjoinBotAdjunction.toMonad) :
    (plusSimplexKleisli.obj X).of = plusSimplex.obj X.of := (rfl)

/-- A realized Kleisli arrow has the explicit free path target transport. -/
@[simp]
theorem plusSimplexKleisli_map_of {X Y : Kleisli adjoinBotAdjunction.toMonad} (α : X ⟶ Y) :
    (plusSimplexKleisli.map α).of =
      plusSimplex.map α.of ≫ eqToHom (plusSimplex_obj_adjoinBot Y.of) := by
  exact congrArg (plusSimplex.map α.of ≫ ·) (plusSimplexMonadComparison_hom_app Y.of)

/-- The inverse recovers the ordinal of old vertices by interpreting the
underlying positive path. In particular the empty path gives the empty ordinal. -/
@[simp]
theorem plusSimplexKleisliIso_inverse_obj_of
    (X : Kleisli (adjunction.postcomp plus).toMonad) :
    (plusSimplexKleisliIso.inverse.obj X).of = plusOrdinal.obj X.of := by
  apply plusSimplex_obj_bijective.injective
  exact (congrArg Kleisli.of (plusSimplexKleisliIso.objEquiv.apply_symm_apply X)).trans
    (Functor.congr_obj plusOrdinal_comp_plusSimplex X.of).symm

/-- Realizing free Kleisli arrows agrees with forming free arrows after realization. -/
theorem toKleisli_comp_plusSimplexKleisli :
    Kleisli.Adjunction.toKleisli adjoinBotAdjunction.toMonad ⋙ plusSimplexKleisli =
      plusSimplex ⋙ Kleisli.Adjunction.toKleisli (adjunction.postcomp plus).toMonad :=
  plusSimplex.toKleisli_comp_mapKleisli _ _ plusSimplexMonadComparison.hom
    plusSimplexMonadComparison_unit plusSimplexMonadComparison_mul

/-- Realizing Kleisli arrows commutes strictly with the forgetful Kleisli functors. -/
theorem plusSimplexKleisli_comp_fromKleisli :
    plusSimplexKleisli ⋙ Kleisli.Adjunction.fromKleisli (adjunction.postcomp plus).toMonad =
      Kleisli.Adjunction.fromKleisli adjoinBotAdjunction.toMonad ⋙ plusSimplex := by
  refine CategoryTheory.Functor.ext (fun X ↦ (plusSimplex_obj_adjoinBot X.of).symm) ?_
  intro X Y α
  dsimp only [Functor.comp_map, Kleisli.Adjunction.fromKleisli_map]
  have hof : (plusSimplexKleisli.map α).of =
      plusSimplex.map α.of ≫ plusSimplexMonadComparison.hom.app Y.of :=
    Functor.mapKleisli_map_of _ _ _ _ _ _ α
  have hμ : (adjunction.postcomp plus).toMonad.map (plusSimplexMonadComparison.hom.app Y.of) ≫
      (adjunction.postcomp plus).toMonad.μ.app (plusSimplex.obj Y.of) =
      plusSimplexMonadComparison.inv.app (adjoinBotAdjunction.toMonad.obj Y.of) ≫
        plusSimplex.map (adjoinBotAdjunction.toMonad.μ.app Y.of) ≫
        plusSimplexMonadComparison.hom.app Y.of := by
    have hm := congrArg
      (plusSimplexMonadComparison.inv.app (adjoinBotAdjunction.toMonad.obj Y.of) ≫ ·)
      (plusSimplexMonadComparison_mul Y.of)
    simp only [Iso.inv_hom_id_app_assoc] at hm
    exact hm.symm
  have hnat := plusSimplexMonadComparison.inv.naturality α.of
  dsimp only [Functor.comp_map] at hnat
  have hL : (adjunction.postcomp plus).toMonad.map (plusSimplexKleisli.map α).of ≫
      (adjunction.postcomp plus).toMonad.μ.app (plusSimplexKleisli.obj Y).of ≍
      plusSimplexMonadComparison.inv.app X.of ≫
        plusSimplex.map (adjoinBotAdjunction.toMonad.map α.of ≫
          adjoinBotAdjunction.toMonad.μ.app Y.of) ≫
        plusSimplexMonadComparison.hom.app Y.of := by
    have h1 : (adjunction.postcomp plus).toMonad.map (plusSimplexKleisli.map α).of ≫
        (adjunction.postcomp plus).toMonad.μ.app (plusSimplexKleisli.obj Y).of ≍
        (adjunction.postcomp plus).toMonad.map (plusSimplex.map α.of) ≫
          (adjunction.postcomp plus).toMonad.map (plusSimplexMonadComparison.hom.app Y.of) ≫
          (adjunction.postcomp plus).toMonad.μ.app (plusSimplex.obj Y.of) := by
      erw [hof, Functor.map_comp, Category.assoc]
      exact HEq.rfl
    refine h1.trans (heq_of_eq ?_)
    rw [hμ, reassoc_of% hnat, Functor.map_comp, Category.assoc]
  apply eq_of_heq
  refine hL.trans ?_
  rw [plusSimplexMonadComparison_inv_app, plusSimplexMonadComparison_hom_app]
  exact (eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans
    ((comp_eqToHom_heq _ _).symm.trans (eqToHom_comp_heq _ _).symm))

end TauCeti.WalkingAdjunction
