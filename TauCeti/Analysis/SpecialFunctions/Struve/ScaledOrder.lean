/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.ComplexI
public import TauCeti.Analysis.SpecialFunctions.Struve.Basic
import TauCeti.Analysis.Complex.Sector.RealPart
import TauCeti.Analysis.SpecialFunctions.Bessel.PoissonI
import TauCeti.Analysis.SpecialFunctions.Bessel.ScaledPoisson
import TauCeti.Analysis.SpecialFunctions.Struve.KM

/-!
# The modified Struve function when the argument is a multiple of a large order

For fixed `λ > 0`, `𝐋_ν(λν) ∼ I_ν(λν)` as `ν → ∞` in a closed sector `|arg ν| ≤ π/2 − δ`, `δ > 0`
(DLMF 11.6.9).

By Poisson's integrals, with `w = ν − 1/2`,

`I_ν(λν) = C ∫_{-1}^1 (1 − t²)^w e^{λνt} dt`,
`𝐋_ν(λν) − I_ν(λν) = −2C ∫_0^1 (1 − t²)^w e^{−λνt} dt`

with the same factor `C`. The second integral is at most `1` in modulus. The integrand of the first
is `e^{w g(t)} e^{λt/2}` with `g(t) = λt + log (1 − t²)`, which has a single maximum on `(−1, 1)`,
at the `a ∈ (0, 1)` with `λ(1 − a²) = 2a`, and `g(a) > 0`. By Laplace's method the first integral
is a nonzero constant times `w^{-1/2} e^{w g(a)}`, up to a factor tending to `1`, so it tends to
`∞`.

## Main results

* `Complex.struveL_isEquivalent_besselI`: `𝐋_ν(λν) ∼ I_ν(λν)`.

## References

* *NIST Digital Library of Mathematical Functions*, §11.6(iii), <https://dlmf.nist.gov/11.6.iii>.

The proof is adapted from B. Braams, `lean-DLMF`, <https://github.com/bjbraams/lean-DLMF>, file
`DLMF/Struve/Asymptotics/ScaledPoisson.lean`.
-/

public section

open Asymptotics Bornology Filter MeasureTheory Set

open scoped Real Topology

namespace Complex

/-- The small integral is at most `1` in modulus. -/
private theorem norm_integral_exp_neg_le {lam : ℝ} (hlam : 0 ≤ lam) {ν : ℂ} (hν : 1 / 2 ≤ ν.re) :
    ‖∫ t in (0 : ℝ)..1, exp (-(lam * ν * t)) * (1 - (t : ℂ) ^ 2) ^ (ν - 1 / 2)‖ ≤ 1 := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const_ae (C := 1) ?_).trans (by simp)
  filter_upwards [Measure.ae_ne volume 1] with t ht1 ht
  rw [uIoc_of_le zero_le_one] at ht
  have hb : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2.lt_of_ne ht1]
  have hb' : (1 - (t : ℂ) ^ 2) = ((1 - t ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [norm_mul, hb', norm_cpow_eq_rpow_re_of_pos hb, norm_exp]
  have h1 : Real.exp (-(lam * ν * t)).re ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_re, re_mul_ofReal, re_ofReal_mul]
    have := ht.1
    have : 0 ≤ ν.re := by linarith
    exact neg_nonpos.2 (by positivity)
  exact (mul_le_of_le_one_left (by positivity) h1).trans
    (Real.rpow_le_one hb.le (by nlinarith) (by simpa using hν))

/-- **`𝐋_ν(λν) ∼ I_ν(λν)`** (DLMF 11.6.9): for fixed `λ > 0` and `δ > 0`, as `ν → ∞` in the sector
`|arg ν| ≤ π/2 − δ`. -/
theorem struveL_isEquivalent_besselI {lam : ℝ} (hlam : 0 < lam) {δ : ℝ} (hδ : 0 < δ) :
    (fun ν ↦ struveL ν (lam * ν)) ~[cobounded ℂ ⊓ 𝓟 {ν | |arg ν| ≤ π / 2 - δ}]
      fun ν ↦ besselI ν (lam * ν) := by
  have hA := tendsto_integral_cosh_cobounded hlam hδ
  have hre := TauCeti.tendsto_re_cobounded_inf_principal_abs_arg_le (sub_lt_self (π / 2) hδ)
  have hν := hre.eventually_ge_atTop (1 / 2)
  have hB : (fun ν : ℂ ↦
      -(∫ t in (0 : ℝ)..1, exp (-(lam * ν * t)) * (1 - (t : ℂ) ^ 2) ^ (ν - 1 / 2))) =O[
      cobounded ℂ ⊓ 𝓟 {ν | |arg ν| ≤ π / 2 - δ}] fun _ ↦ (1 : ℂ) := by
    refine IsBigO.of_bound' (hν.mono fun ν h ↦ ?_)
    simpa only [norm_neg, norm_one] using norm_integral_exp_neg_le hlam.le h
  have h := hB.trans_isLittleO ((isLittleO_const_id_cobounded (1 : ℂ)).comp_tendsto hA)
  let C := fun ν : ℂ ↦ 2 * (lam * ν / 2) ^ ν * ((√π : ℂ) * Gamma (ν + 1 / 2))⁻¹
  refine ((isBigO_refl C _).mul_isLittleO h).congr' ?_ ?_
  · filter_upwards [hν] with ν hν
    rw [Pi.sub_apply, ← struveM_def, struveM_eq_integral (by linarith)]
    simp only [C, mul_neg, neg_mul]
  · filter_upwards [hν] with ν hν
    exact (besselI_eq_integral (by linarith) _).symm

end Complex
