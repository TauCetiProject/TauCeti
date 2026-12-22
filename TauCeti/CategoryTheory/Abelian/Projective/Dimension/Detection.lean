/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.CategoryTheory.ObjectProperty.HasFiniteResolution.Projective
import TauCeti.CategoryTheory.ObjectProperty.HasFiniteResolution.Length
import TauCeti.CategoryTheory.Preadditive.Projective.Basic

/-!
# Detecting finite projective dimension by Ext

In an abelian category with enough projectives, suppose that `X` has finite
projective dimension. To bound this dimension, it suffices to test Ext against
projectives. The projectives form a retract-closed self-orthogonal class, so the
resolution-length criterion applies to projective resolutions.
-/

public section

namespace CategoryTheory

open Abelian ObjectProperty

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {X : C}

/-- In an abelian category with enough projectives, let `X` have finite
projective dimension. This dimension is at most `n` iff
`Ext X P i` vanishes for every projective `P` and every `i > n`. -/
theorem hasProjectiveDimensionLE_iff_ext_eq_zero_of_projective [EnoughProjectives C]
    (hd : projectiveDimension X < ⊤) (n : ℕ) :
    HasProjectiveDimensionLE X n ↔
      ∀ i : ℕ, n < i → ∀ (P : C) [Projective P], ∀ e : Ext.{w} X P i, e = 0 := by
  have hX : (isProjective C).hasFiniteResolution X := by
    simpa only [hasFiniteResolution_iff, hasFiniteResolutionOfLength.iff_hasProjectiveDimensionLE]
      using (projectiveDimension_ne_top_iff X).mp hd.ne
  have hP : isProjective C ≤ (isProjective C).positiveExtLeftOrthogonal.{w} :=
    fun P h ↦ (isProjective C).positiveExtLeftOrthogonal_of_projective P
  rw [← hasFiniteResolutionOfLength.iff_hasProjectiveDimensionLE,
    hasFiniteResolutionOfLength_iff_forall_extLeftOrthogonal _ hP hX]
  simp only [extLeftOrthogonal_iff]

end CategoryTheory
