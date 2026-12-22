/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.Algebra.Category.Ring.Colimits
public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Instances
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.Algebra.Category.ModuleCat.FinitePresentation.Colimit
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic

/-!
# Finitely presented sheaves over filtered colimits of rings

A finitely presented sheaf on the spectrum of a filtered colimit of rings
is pulled back from a finitely presented sheaf over a stage ring.
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open Limits hiding pullback

universe u

namespace CategoryTheory.Functor

/-- A finitely presented sheaf on `Spec (colimit D)` is isomorphic to the pullback of a
finitely presented sheaf on `Spec (D.obj i)` along the spectrum map of the colimit inclusion.
This is the essential-surjectivity assertion of the Stacks Project,
[Lemma 10.127.6, Tag 05N7](https://stacks.math.columbia.edu/tag/05N7), on spectra. -/
theorem exists_finitePresentation_model_of_ring_colimit
    {I : Type u} [Category.{u} I] [IsFiltered I] (D : I ⥤ CommRingCat.{u})
    (M : (Spec (colimit D)).Modules) [M.IsFinitePresentation] :
    ∃ (i : I) (N : (Spec (D.obj i)).Modules), N.IsFinitePresentation ∧
      Nonempty ((pullback (Spec.map (colimit.ι D i))).obj N ≅ M) := by
  have := M.finitePresentation_moduleSpecΓ
  obtain ⟨i, P, hP, ⟨e⟩⟩ :=
    ModuleCat.exists_finitePresentation_model D (moduleSpecΓFunctor.obj M)
  have := hP
  let eM := @asIso _ _ _ _ M.fromTildeΓ (isIso_fromTildeΓ_of_isQuasicoherent M)
  refine ⟨i, tilde P, inferInstance, ⟨?_⟩⟩
  exact (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso (colimit.ι D i)).app P ≪≫
    (tilde.functor (colimit D)).mapIso e ≪≫ eM

end CategoryTheory.Functor
