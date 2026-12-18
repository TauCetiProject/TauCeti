/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
public import TauCeti.Analysis.Complex.UpperHalfPlane.CuspCoordinate
public import TauCeti.Analysis.Complex.UpperHalfPlane.Topology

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
/-- This reconstruction adapts Mathlib's `hasFPowerSeriesOnBall_update` and
`hasFPowerSeriesOnBall_cuspFunction` from `Mathlib/NumberTheory/ModularForms/QExpansion.lean`:
it uses the same update at zero and continuity argument, but starts from eventual convergence at
`atImInfty`. The coefficient-identification step below likewise adapts `qExpansion_coeff_unique`.
-/
private theorem hasFPowerSeriesAt_cuspFunction_of_eventually {f : ℍ → ℂ} {c : ℕ → ℂ}
    {h : ℝ} (hh : 0 < h)
    (hf : ∀ᶠ τ : ℍ in atImInfty,
      HasSum (fun m ↦ c m • Function.Periodic.qParam h τ ^ m) (f τ)) :
    HasFPowerSeriesAt (cuspFunction h f) (.ofScalars ℂ c) 0 := by
  let g := update (cuspFunction h f) 0 (c 0)
  have hpunct : ∀ᶠ q : ℂ in 𝓝[≠] 0,
      HasSum (fun m ↦ c m • q ^ m) (cuspFunction h f q) := by
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (Metric.ball_mem_nhds 0 one_pos),
      (tendsto_comap_im_ofComplex.comp (Function.Periodic.invQParam_tendsto hh)).eventually hf]
      with q hq hqball hsum
    have hqnorm : ‖q‖ < 1 := by simpa [Metric.mem_ball] using hqball
    have hqim := Function.Periodic.im_invQParam_pos_of_norm_lt_one hh hqnorm (by simpa using hq)
    have hcusp := Function.Periodic.cuspFunction_eq_of_ne_zero h (f ∘ ofComplex) hq
    have hcusp' : cuspFunction h f q = f (ofComplex (Function.Periodic.invQParam h q)) := by
      simpa [UpperHalfPlane.cuspFunction] using hcusp
    rw [hcusp']
    simpa [UpperHalfPlane.ofComplex_apply_of_im_pos hqim,
      Function.Periodic.qParam_right_inv hh.ne' (by simpa using hq)] using hsum
  have hg : HasFPowerSeriesAt g (.ofScalars ℂ c) 0 := by
    rw [hasFPowerSeriesAt_iff]
    rw [eventually_nhdsWithin_iff] at hpunct
    filter_upwards [hpunct] with q hq
    by_cases hq0 : q = 0
    · subst q
      simpa +contextual [g, zero_pow_eq] using hasSum_ite_eq 0 (c 0)
    · simpa [g, update_of_ne hq0, mul_comm] using hq hq0
  have heq : g =ᶠ[𝓝[≠] 0] cuspFunction h f := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact update_of_ne hq _ _
  exact hg.congr
    (TauCeti.UpperHalfPlane.cuspFunction_eventuallyEq_nhds_of_continuousAt
      heq.symm hg.continuousAt).symm

/-- If `f` eventually near `i∞` equals the Laurent sum with coefficients `c`, and `c` vanishes
below `-k`, then `c n` is the `n`-th coefficient of `laurentQExpansion h f`. -/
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
    simpa [UpperHalfPlane.qExpansion_coeff, div_eq_mul_inv, mul_comm] using
      congr(FormalMultilinearSeries.coeff
        $(hp.eq_formalMultilinearSeries hp.analyticAt.hasFPowerSeriesAt) m)
  rw [ TauCeti.UpperHalfPlane.laurentQExpansion_eq_of_analyticAt_qParam_pow_mul
    hh hp.analyticAt, HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
  by_cases hn : n < -(k : ℤ)
  · rw [hc n hn, ite_eq_left (show n - -(k : ℤ) < 0 by omega)]
  · have hm : (((n - -(k : ℤ)).natAbs : ℤ) - k) = n := by omega
    rw [ite_eq_right (show ¬n - -(k : ℤ) < 0 by omega)]
    simpa only [hm] using
      hcoeff (n - -(k : ℤ)).natAbs

end TauCeti.UpperHalfPlane
