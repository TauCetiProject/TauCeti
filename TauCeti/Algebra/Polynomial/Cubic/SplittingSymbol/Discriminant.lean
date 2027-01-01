/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import TauCeti.Algebra.Polynomial.Cubic.SplittingSymbol.RepeatedFactor
import TauCeti.Algebra.Polynomial.Cubic.Singularity

/-!
# Splitting symbols of singular binary cubics

Over a perfect field, the discriminant detects whether a nonzero binary cubic has
a repeated factor, equivalently whether its splitting symbol is `(1²1)` or `(1³)`.
This identifies the singular nonzero reductions of integral forms at a prime.
-/

public section

namespace Cubic

variable {K : Type*} [Field K] [PerfectField K] {P : Cubic K}

/-- The singular nonzero binary cubics over a perfect field have precisely the
splitting symbols `(1²1)` and `(1³)`. -/
theorem discr_eq_zero_iff_splittingSymbol (hP : P ≠ 0) :
    P.discr = 0 ↔ P.splittingSymbol = {(1, 2), (1, 1)} ∨ P.splittingSymbol = {(1, 3)} := by
  rw [← exists_smul_a_eq_zero_and_smul_b_eq_zero_iff hP]
  constructor
  · intro h
    obtain ⟨g, hg⟩ := discr_eq_zero_iff_exists_specialLinearGroup_smul.mp h
    exact ⟨_, hg⟩
  · rintro ⟨g, ha, hb⟩
    rw [← zero_dvd_iff] at ha hb ⊢
    exact dvd_discr_of_dvd_smul_a_of_dvd_smul_b ha hb

end Cubic
