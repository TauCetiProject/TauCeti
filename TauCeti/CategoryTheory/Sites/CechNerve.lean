/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.AlgebraicTopology.CechNerve
public import Mathlib.CategoryTheory.Sites.Abelian

import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.Algebra.Homology.ShortComplex.FunctorCategory
import TauCeti.AlgebraicTopology.CechNerve
import TauCeti.AlgebraicTopology.ExtraDegeneracy

/-!
# The free sheaves on a Čech nerve form an exact complex

Let `X` be the Čech nerve of a morphism `f` of a category `C`, and let `L` be a functor from sets
to an abelian category, for instance the free module functor. Applying `L` to the sets of morphisms
into the objects `Xₙ` gives a simplicial presheaf `T ↦ L (T ⟶ Xₙ)`. Its alternating face map
complex is exact in positive degrees
(`CategoryTheory.Arrow.exactAt_alternatingFaceMapComplex_cechNerve_uliftYoneda`), because the
morphisms from a fixed object into a Čech nerve have an extra degeneracy. For a Grothendieck
topology for which sheafification is exact, the associated complex of sheaves is therefore exact in
positive degrees as well
(`CategoryTheory.Arrow.exactAt_alternatingFaceMapComplex_cechNerve_presheafToSheaf`).

No covering hypothesis on `f` is needed in positive degrees: it only enters in the identification
of the homology in degree `0`.

For free abelian sheaves on the members of a covering family, and without assuming that fibre
products exist, `CategoryTheory.PreZeroHypercover.exists_shortExact_cechFreeSheafπ` asserts the
existence of a resolution. Here the differential is the alternating sum of the face maps, and the
coefficients may live in a larger universe than the morphisms of `C`.

## References

* The Stacks Project, Cohomology on Sites, Lemma 21.9.4 (tag 03AT).
-/

public section

open CategoryTheory Limits Opposite AlgebraicTopology

universe w v u v' u'

namespace CategoryTheory.Arrow

variable {C : Type u} [Category.{v} C] (f : Arrow C)
  [∀ n : ℕ, HasWidePullback f.right (fun _ : Fin (n + 1) ↦ f.left) fun _ ↦ f.hom]
  {A : Type u'} [Category.{v'} A] [Abelian A] (L : Type (max w v) ⥤ A)

/-- For any functor `L` on sets, the presheaves `T ↦ L (T ⟶ Xₙ)` on the Čech nerve `X` of a
morphism form a complex which is exact in positive degrees. -/
theorem exactAt_alternatingFaceMapComplex_cechNerve_uliftYoneda (n : ℕ) :
    ((alternatingFaceMapComplex (Cᵒᵖ ⥤ A)).obj (f.cechNerve ⋙ uliftYoneda.{w} ⋙
      (Functor.whiskeringRight _ _ _).obj L)).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff, ShortComplex.exact_iff_evaluation]
  intro T
  let X := f.cechNerve ⋙ uliftYoneda.{w} ⋙ (Functor.whiskeringRight _ _ _).obj L
  let F := (evaluation Cᵒᵖ A).obj T
  -- The values at `T` are `L` applied to the morphisms from `T` into the Čech nerve.
  have h : ((alternatingFaceMapComplex A).obj (X ⋙ F)).ExactAt (n + 1) :=
    ((AugmentedCechNerveMapsFrom.extraDegeneracy f T.unop).map
      (uliftFunctor.{w} ⋙ L)).exactAt_succ n
  -- The short complex of the evaluated complex is the evaluation of the short complex.
  exact (HomologicalComplex.exactAt_iff _ _).1 <|
    h.of_iso ((alternatingFaceMapComplexCompMapHomologicalComplexIso F).app X).symm

variable (J : GrothendieckTopology C) [HasSheafify J A]

/-- For any functor `L` on sets, the sheafifications of the presheaves `T ↦ L (T ⟶ Xₙ)` on the
Čech nerve `X` of a morphism form a complex which is exact in positive degrees. -/
theorem exactAt_alternatingFaceMapComplex_cechNerve_presheafToSheaf (n : ℕ) :
    ((alternatingFaceMapComplex (Sheaf J A)).obj (f.cechNerve ⋙ uliftYoneda.{w} ⋙
      (Functor.whiskeringRight _ _ _).obj L ⋙ presheafToSheaf J A)).ExactAt (n + 1) := by
  have := (f.exactAt_alternatingFaceMapComplex_cechNerve_uliftYoneda L n).map
    (presheafToSheaf J A)
  exact this.of_iso ((alternatingFaceMapComplexCompMapHomologicalComplexIso
    (presheafToSheaf J A)).app _)

end CategoryTheory.Arrow
