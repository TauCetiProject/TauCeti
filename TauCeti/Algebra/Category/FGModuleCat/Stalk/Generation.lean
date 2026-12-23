/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.Projective
public import TauCeti.CategoryTheory.Triangulated.Resolution
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.CategoryTheory.ObjectProperty.HasFiniteResolution.Projective
import TauCeti.Algebra.Category.FGModuleCat.Generator.Basic

/-!
# Generation of stalks by the regular module

A projective dimension bound for a finitely generated module over a left Noetherian ring
bounds the level of its stalk in the triangulated envelope of the regular stalk.
-/

public section

namespace FGModuleCat

open CategoryTheory CategoryTheory.ObjectProperty DerivedCategory TauCeti

universe u v

variable {A : Type u} [Ring A] [IsNoetherianRing A]

variable [HasDerivedCategory.{v} (ModuleCat.{u} A)] {n : ℕ}

local notation "stalk" => singleFunctor (ModuleCat A) 0

/-- A projective dimension bound gives a level bound relative to the regular stalk. -/
theorem prop_triangEnvelopeIter_singleFunctor_obj_of_hasProjectiveDimensionLE
    {M : FGModuleCat.{u} A}
    (h : HasProjectiveDimensionLE M n) :
    (singleton ((stalk).obj (ModuleCat.of A A))).triangEnvelopeIter n ((stalk).obj M.obj) := by
  let ι := forget₂ (FGModuleCat.{u} A) (ModuleCat.{u} A)
  let F := ι ⋙ stalk
  have hP : isProjective (FGModuleCat.{u} A) ≤ additiveClosure (of A A) :=
    fun X hX ↦ additiveClosure_of_isGenerator_of_projective _ X
  exact F.prop_triangEnvelopeIter_obj_of_hasFiniteResolutionOfLength
    (fun _ hS ↦ ⟨_, (hS.map_of_exact ι).singleTriangle_distinguished⟩)
    (hP.trans (F.additiveClosure_le_inverseImage_triangEnvelopeIter_zero (of A A)))
    (hasFiniteResolutionOfLength.iff_hasProjectiveDimensionLE.mpr h)

end FGModuleCat
