/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.HermitianBundle.Degree.Det.Dual
public import TauCeti.NumberTheory.NumberField.HermitianBundle.Degree.Det.Prod

/-!
# The Arakelov degree and slope of a hermitian vector bundle: checks

* Over `ℚ`, the orthogonal sum of the trivial lines with generator norms `e^{-a}` and `e^{-b}` has
  degree `a + b` and slope `(a + b) / 2`, and its dual has slope `-(a + b) / 2`.
* Rescaling every norm of `Ō_K ⊕ Ō_K` by `e^{-c}` adds `2 [K : ℚ] c` to the degree, twice the
  change for a line, while rescaling the zero bundle leaves its degree `0`.
-/

public section

open NumberField TauCeti HermitianBundle

namespace TauCeti.HermitianBundleDegreeChecks

/-- Over `ℚ`, the trivial line with generator norm `e^{-a}` has degree `a`. -/
theorem degree_trivial_rat_rescale (a : ℝ) : ((trivial ℚ).rescale a).degree = a := by
  simp

/-- Over `ℚ`, the orthogonal sum of the trivial lines with generator norms `e^{-a}` and `e^{-b}`
has degree `a + b`. -/
example (a b : ℝ) : (((trivial ℚ).rescale a).prod ((trivial ℚ).rescale b)).degree = a + b := by
  rw [degree_prod, degree_trivial_rat_rescale, degree_trivial_rat_rescale]

/-- Over `ℚ`, the orthogonal sum of the trivial lines with generator norms `e^{-a}` and `e^{-b}`
has rank two. -/
theorem rank_prod_trivial_rat_rescale (a b : ℝ) :
    (((trivial ℚ).rescale a).prod ((trivial ℚ).rescale b)).rank = 2 := by
  rw [HermitianBundle.rank_prod, rank_rescale, rank_rescale, rank_trivial]

/-- Over `ℚ`, the orthogonal sum of the trivial lines with generator norms `e^{-a}` and `e^{-b}`,
of rank two, has slope `(a + b) / 2`, and its dual has slope `-(a + b) / 2`. -/
example (a b : ℝ) :
    (((trivial ℚ).rescale a).prod ((trivial ℚ).rescale b)).slope
        ((rank_prod_trivial_rat_rescale a b).trans_ne two_ne_zero) = (a + b) / 2 ∧
      (((trivial ℚ).rescale a).prod ((trivial ℚ).rescale b)).dual.slope
        ((rank_dual _).trans_ne ((rank_prod_trivial_rat_rescale a b).trans_ne two_ne_zero)) =
        -((a + b) / 2) := by
  have h : (((trivial ℚ).rescale a).prod ((trivial ℚ).rescale b)).slope
      ((rank_prod_trivial_rat_rescale a b).trans_ne two_ne_zero) = (a + b) / 2 := by
    rw [slope_def, degree_prod, degree_trivial_rat_rescale, degree_trivial_rat_rescale,
      rank_prod_trivial_rat_rescale]
    norm_num
  exact ⟨h, by rw [slope_dual _ ((rank_prod_trivial_rat_rescale a b).trans_ne two_ne_zero), h]⟩

/-- Rescaling every norm of `Ō_K ⊕ Ō_K` by `e^{-c}` adds `2 [K : ℚ] c` to its degree `0`. -/
example {K : Type*} [Field K] [NumberField K] (c : ℝ) :
    (((trivial K).prod (trivial K)).rescale c).degree = 2 * Module.finrank ℚ K * c := by
  simp only [degree_rescale, degree_prod, degree_trivial, HermitianBundle.rank_prod, rank_trivial]
  norm_num

/-- Rescaling the zero bundle leaves its degree `0`. -/
example {K : Type*} [Field K] [NumberField K] (c : ℝ) : ((zero K).rescale c).degree = 0 := by
  simp

end TauCeti.HermitianBundleDegreeChecks
