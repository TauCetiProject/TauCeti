/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import TauCeti.RingTheory.RingHom.Subintegral.TrivSqZeroExt
public import TauCeti.RingTheory.Seminormal.Basic
import TauCeti.Algebra.DualNumber.Basic

/-!
# A nonbijective subintegral map with seminormal source

The inclusion into the dual numbers over ℚ misses ε. This gives the nonreduced target
example for the seminormal bijectivity criterion.
-/

public section

/-- The dual numbers over ℚ give a nonbijective subintegral map from a seminormal ring
to a nonreduced ring. -/
theorem TauCeti.subintegral_nonreduced_target :
    (TrivSqZeroExt.inlHom ℚ ℚ).IsSubintegral ∧ TauCeti.IsSeminormalRing ℚ ∧
      ¬ Function.Bijective (TrivSqZeroExt.inlHom ℚ ℚ) ∧ ¬ IsReduced (DualNumber ℚ) :=
  ⟨TrivSqZeroExt.isSubintegral_inlHom ℚ ℚ, inferInstance,
    fun h ↦ TrivSqZeroExt.not_surjective_inl ℚ ℚ
      (by simpa only [TrivSqZeroExt.inlHom_apply, Function.Surjective] using h.surjective),
    DualNumber.not_isReduced⟩
