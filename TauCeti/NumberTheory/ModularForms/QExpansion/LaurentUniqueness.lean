/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent

/-!
# Uniqueness of lower-supported eventual Laurent expansions

An eventual Laurent expansion in `Function.Periodic.qParam h` near `i∞`, whose coefficients vanish
below `-k`, has exactly the coefficients of `laurentQExpansion h f`. This scalar uniqueness result
identifies the coefficients used in cusp expansions, including semisimple gauge expansions.
-/

public noncomputable section
open Filter Function Set UpperHalfPlane
open scoped Topology
namespace TauCeti.UpperHalfPlane
/-- If `f` eventually near `i∞` equals the Laurent sum with coefficients `c`, and `c` vanishes
below `-k`, then `c n` is the `n`-th coefficient of `laurentQExpansion h f`.

The coefficient comparison adapts Mathlib's `UpperHalfPlane.qExpansion_coeff_unique`
(`Mathlib/NumberTheory/ModularForms/QExpansion.lean`), using eventual convergence and a
finite shift to account for the negative exponents. -/
theorem laurentQExpansion_coeff_unique_of_eventually {f : ℍ → ℂ} {h : ℝ} (hh : 0 < h)
    {k : ℕ} {c : ℤ → ℂ} (hc : ∀ n < -(k : ℤ), c n = 0)
    (hsum : ∀ᶠ τ : ℍ in atImInfty,
      HasSum (fun n : ℤ ↦ c n * Function.Periodic.qParam h τ ^ n) (f τ))
    (n : ℤ) : c n = (TauCeti.UpperHalfPlane.laurentQExpansion h f).coeff n := by
  have hnat : ∀ᶠ τ : ℍ in atImInfty,
      HasSum (fun m : ℕ ↦ c ((m : ℤ) - k) • Function.Periodic.qParam h τ ^ m)
        (Function.Periodic.qParam h τ ^ k * f τ) := by
    filter_upwards [hsum] with τ hs
    have hs' := (TauCeti.hasSum_int_iff_natCast_sub fun n hn ↦ by rw [hc n hn, zero_mul]).mp hs
    simpa only [smul_eq_mul, zpow_natCast, mul_comm] using
      (TauCeti.hasSum_mul_zpow_natCast_sub_iff
        (Function.Periodic.qParam_ne_zero τ) (k : ℤ)).mp hs'
  have hp := hasFPowerSeriesAt_cuspFunction_of_eventually hh hnat
  have hcoeff (m : ℕ) : c ((m : ℤ) - k) =
      (UpperHalfPlane.qExpansion h
        (fun τ ↦ Function.Periodic.qParam h τ ^ k * f τ)).coeff m := by
    simpa only [FormalMultilinearSeries.coeff_ofScalars] using
      congr(FormalMultilinearSeries.coeff
        $(hp.eq_formalMultilinearSeries
          (UpperHalfPlane.hasFPowerSeriesAt_cuspFunction hp.analyticAt)) m)
  rw [laurentQExpansion_eq_of_analyticAt_qParam_pow_mul
    hh hp.analyticAt, HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
  by_cases hn : n < -(k : ℤ)
  · rw [hc n hn, ite_eq_left (show n - -(k : ℤ) < 0 by omega)]
  · have hm : (((n - -(k : ℤ)).natAbs : ℤ) - k) = n := by omega
    rw [ite_eq_right (show ¬n - -(k : ℤ) < 0 by omega)]
    simpa only [hm] using
      hcoeff (n - -(k : ℤ)).natAbs

end TauCeti.UpperHalfPlane
