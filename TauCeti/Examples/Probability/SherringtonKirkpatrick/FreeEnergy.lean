/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.SherringtonKirkpatrick.FreeEnergy

/-!
# The free energy of the Sherrington–Kirkpatrick model without external field

Without external field the free energy of the Sherrington–Kirkpatrick model at inverse temperature
`β` lies between `log 2` and `log 2 + β ^ 2 / 4`, for every number of sites `N ≥ 1`. At `β = 0` the
two bounds agree, and the free energy is the entropy `log 2` of one free spin.

## Main results

* `TauCeti.Examples.SherringtonKirkpatrick.freeEnergy_mem_Icc`: the two bounds.
* `TauCeti.Examples.SherringtonKirkpatrick.freeEnergy_zero`: the case `β = 0`.
-/

public section

open MeasureTheory TauCeti.SherringtonKirkpatrick

namespace TauCeti.Examples.SherringtonKirkpatrick

/-- Without external field, the free energy of the Sherrington–Kirkpatrick model on `N ≥ 1` sites
at inverse temperature `β` is at least `log 2` and at most `log 2 + β ^ 2 / 4`. -/
theorem freeEnergy_mem_Icc (β : ℝ) {N : ℕ} (hN : N ≠ 0) :
    freeEnergy (.sherringtonKirkpatrick β) (.dirac 0) N ∈
      Set.Icc (Real.log 2) (Real.log 2 + β ^ 2 / 4) := by
  have h1 := le_freeEnergy (.sherringtonKirkpatrick β) (κ := .dirac 0)
    (integrable_dirac (by simp)) hN
  have h2 := freeEnergy_le (.sherringtonKirkpatrick β) (.dirac 0) N
  simp only [integral_dirac, Real.cosh_zero, Real.log_one, add_zero,
    Mixture.covarianceFunction_sherringtonKirkpatrick, one_pow, mul_one] at h1 h2
  exact ⟨h1, h2.trans_eq (by ring)⟩

/-- At infinite temperature and without external field, the free energy is `log 2`. -/
theorem freeEnergy_zero {N : ℕ} (hN : N ≠ 0) :
    freeEnergy (.sherringtonKirkpatrick 0) (.dirac 0) N = Real.log 2 := by
  simpa using freeEnergy_mem_Icc 0 hN

end TauCeti.Examples.SherringtonKirkpatrick
