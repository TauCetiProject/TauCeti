/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Remainder
import TauCeti.Analysis.LaplaceTransform.TauberianRate
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Poles
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.TauberianInputs

/-!
# Logarithmic decay of the signed prime remainder

`eventually_abs_primeRemainder_le_log_rpow` bounds the signed prime remainder by any
inverse power of the logarithm. This controls the terms at the larger cutoff in a
two-cutoff prime sum. The transform `hasLaplace_primeRemainderTransform` in its divided-difference
form, the logarithmic Lipschitz bound and `eventually_analyticAt_and_norm_logDerivMean_div_le`
supply the inputs to
`LipschitzOnWith.eventually_norm_le_inv_pow_of_laplace_dslope`.

The signed application is `New.eventually_abs_primeRemainder_le` in
`grh/src/New/Reduction/Zeros/PrimeNumberTheorem.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, revision `72fead1`).
-/

public section

open Filter
open scoped Nat

namespace TauCeti.OneSidedBound

/-- For an odd prime `d` coprime to the nonzero modulus `q`, the absolute signed prime
remainder is at most `(log y) ^ (-B)` for sufficiently large real cutoffs `y`, for every
real exponent `B`. -/
theorem eventually_abs_primeRemainder_le_log_rpow (d q : ℕ) [Fact d.Prime] [NeZero q]
    (hd : d ≠ 2) (hq : q.Coprime d) (B : ℝ) :
    ∀ᶠ y : ℝ in atTop, |primeRemainder d q y| ≤ Real.log y ^ (-B) := by
  have hLap (s : ℂ) (hs : 2 < s.re) :
      HasLaplace (fun u ↦ (primeRemainder d q (Real.exp u) : ℂ)) (s - 1)
        (dslope (fun z ↦ logDerivMean d q z / z) 1 s) := by
    have hre : 1 < s.re := by linarith
    simpa only [primeRemainderTransform_eq_dslope d q hre.le] using
      (hasLaplace_primeRemainderTransform d q hd hq hre)
  have hF : ∀ᶠ l : ℝ in atTop, ∀ s : ℂ, 1 - 1 / l ^ 26 ≤ s.re → ‖s‖ ≤ Real.exp l →
      DifferentiableAt ℂ (fun z ↦ logDerivMean d q z / z) s ∧
        ‖logDerivMean d q s / s‖ ≤ l ^ 26 := by
    exact (eventually_analyticAt_and_norm_logDerivMean_div_le d q).mono fun _ hl s hs hn ↦
      let ⟨ha, hnorm⟩ := hl s hs hn
      ⟨ha.differentiableAt, hnorm⟩
  have hdecay : ∀ᶠ u : ℝ in atTop,
      |primeRemainder d q (Real.exp u)| ≤ (u ^ ⌈B⌉₊)⁻¹ := by
    have hf := (Complex.isometry_ofReal.lipschitzWith_iff 26).mpr
      (lipschitzWith_primeRemainder_exp d q)
    have hL (s : ℂ) (hs : 2 < s.re) :
        (logDerivMean d q s / s - logDerivMean d q 1 / 1) / (s - 1) =
          ∫ v in Set.Ioi (0 : ℝ), Complex.exp (-(s - 1) * v) •
            (primeRemainder d q (Real.exp v) : ℂ) := by
      have hne : s ≠ 1 := by
        rintro rfl
        norm_num at hs
      simpa only [dslope_of_ne _ hne, slope_def_field] using (hLap s hs).integral_eq.symm
    simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs] using
      hf.lipschitzOnWith.eventually_norm_le_inv_pow_of_laplace_dslope hL hF ⌈B⌉₊
  filter_upwards [Real.tendsto_log_atTop.eventually hdecay,
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ), eventually_gt_atTop (0 : ℝ)]
    with y hy hlog hy₀
  rw [Real.exp_log hy₀, ← Real.rpow_natCast, ← Real.rpow_neg (zero_le_one.trans hlog)] at hy
  exact hy.trans (Real.rpow_le_rpow_of_exponent_le hlog (neg_le_neg (Nat.le_ceil B)))

end TauCeti.OneSidedBound
