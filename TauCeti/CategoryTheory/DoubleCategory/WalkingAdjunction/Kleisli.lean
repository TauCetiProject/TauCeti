/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Basic
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Postcomp
public import TauCeti.CategoryTheory.Monad.KleisliComparison

/-!
# The mixed hom-category as a Kleisli category

The hom-category from `plus` to `minus` in the walking adjunction is isomorphic
to the Kleisli category of the monad obtained by postcomposition with `f,g`.
Every mixed path ends in a unique final `f`. On cells, the comparison is the
adjunction transpose, so it retains the actual presented cells and their
composition. This reduces a finite-ordinal description of the mixed hom-category
to a comparison of monads on the positive endomorphism category.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.
-/

public noncomputable section

namespace TauCeti.WalkingAdjunction

open CategoryTheory Bicategory

/-- Appending `f` is a bijection from positive endopaths to mixed paths. -/
theorem postcomp_f_obj_bijective : Function.Bijective (postcomp plus f).obj := by
  constructor
  · exact Quiver.Path.comp_injective_left f
  · intro p
    refine ⟨WalkingAdjunctionQuiver.plusLoop (p.length / 2), ?_⟩
    -- Concatenating the singleton f is exactly the final path constructor.
    change (WalkingAdjunctionQuiver.plusLoop (p.length / 2)).cons
      WalkingAdjunctionQuiver.Arrow.f = p
    simpa only [plus, minus, WalkingAdjunctionQuiver.normalPath_plus_minus] using
      p.walkingAdjunction_normalPath_length_div_two

/-- The mixed hom-category is the Kleisli category of appending an adjoint pair.
Both inverse laws are equalities of functors, including on nonidentity cells.
The object map is exposed to retain the path boundaries in the cell formula. -/
@[expose]
def mixedKleisliIso :
    IsoCat (Kleisli (adjunction.postcomp plus).toMonad) (plus ⟶ minus) :=
  (adjunction.postcomp plus).kleisliIso postcomp_f_obj_bijective

@[simp]
theorem mixedKleisliIso_functor :
    mixedKleisliIso.functor = (adjunction.postcomp plus).kleisliComparison :=
  CategoryTheory.Adjunction.kleisliIso_functor _ _

/-- On cells, the comparison is the bicategorical adjunction transpose. -/
theorem mixedKleisliIso_functor_map
    {p q : Kleisli (adjunction.postcomp plus).toMonad} (α : p ⟶ q) :
    mixedKleisliIso.functor.map α = (adjunction.homEquiv₂).symm α.of := by
  apply eq_of_heq
  -- Functor equality changes the dependent cell boundaries; retain them with HEq.
  refine (congr_arg_heq (fun F : Kleisli (adjunction.postcomp plus).toMonad ⥤
    (plus ⟶ minus) ↦ F.map α) mixedKleisliIso_functor).trans ?_
  rw [CategoryTheory.Adjunction.kleisliComparison_map,
    Bicategory.Adjunction.postcomp_homEquiv]
  rfl

/-- The inverse removes the unique final `f` from a mixed path. -/
@[simp]
theorem mixedKleisliIso_inverse_obj_comp_f (p : plus ⟶ plus) :
    mixedKleisliIso.inverse.obj (p ≫ f) = Kleisli.mk _ p := by
  exact (Functor.congr_obj mixedKleisliIso.unit_eq (Kleisli.mk _ p)).symm

/-- In particular the generating left adjoint corresponds to the empty positive path. -/
@[simp]
theorem mixedKleisliIso_inverse_obj_f :
    mixedKleisliIso.inverse.obj f = Kleisli.mk _ (𝟙 plus) := by
  simpa only [Strict.id_comp] using mixedKleisliIso_inverse_obj_comp_f (𝟙 plus)

end TauCeti.WalkingAdjunction
