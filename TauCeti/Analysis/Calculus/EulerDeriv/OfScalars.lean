/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.EulerDeriv.Shifted
public import TauCeti.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Euler differentiation of scalar power series

Euler iterates multiply scalar coefficients by powers of their indices. Shifted iterates
multiply them by powers of the shifted indices, and complex powers intertwine the two
operators on the slit disc. The complex-power product derivative is shared with
`TauCeti.Analysis.ODE.Complex.RegularSingularPoint`.
-/

public noncomputable section

open Complex Filter Finset FormalMultilinearSeries Topology TauCeti
open scoped BigOperators ENNReal NNReal

/-- Applying the Euler derivative `q d/dq` repeatedly multiplies the `n`th coefficient by
`n^d`, on the same convergence disc. -/
theorem HasFPowerSeriesOnBall.eulerDeriv_iterate_ofScalars {f : ℂ → ℂ} {c : ℕ → ℂ}
    {r : ℝ≥0∞} (hf : HasFPowerSeriesOnBall f (ofScalars ℂ c) 0 r) (d : ℕ) :
    HasFPowerSeriesOnBall ((TauCeti.eulerDeriv^[d]) f)
      (ofScalars ℂ fun n ↦ (n : ℂ) ^ d * c n) 0 r := by
  induction d with
  | zero => simpa using hf
  | succ d ih =>
    let c' : ℕ → ℂ := fun n ↦ (n : ℂ) ^ (d + 1) * c n
    have hsum (z : ℂ) (hz : ‖z‖ₑ < r) :
        HasSum (fun n : ℕ ↦ c' n * z ^ n)
          (z * deriv ((TauCeti.eulerDeriv^[d]) f) z) := by
      simpa only [c', pow_succ, mul_assoc, mul_left_comm] using
        ih.hasSum_mul_deriv_ofScalars hz
    have hrad : r ≤ (ofScalars ℂ c').radius := by
      apply FormalMultilinearSeries.le_radius_ofScalars_of_summable c'
      intro z _hz0 hz
      exact (hsum z hz).summable
    have hp := hasFPowerSeriesOnBall_tsum_mul_pow c' ih.r_pos hrad
    apply hp.congr
    intro z hz
    rw [Function.iterate_succ_apply', TauCeti.eulerDeriv_apply, smul_eq_mul]
    exact (hsum z (by simpa [eDist_eq_eNorm_sub] using hz)).tsum_eq

/-- The shifted Euler iterate `(α + θ)^d` multiplies the `n`th scalar coefficient by
`(α+n)^d`. -/
theorem HasFPowerSeriesOnBall.shiftedIteratedEulerDeriv_ofScalars {f : ℂ → ℂ} {c : ℕ → ℂ}
    {r : ℝ≥0∞} (hf : HasFPowerSeriesOnBall f (ofScalars ℂ c) 0 r) (α : ℂ) (d : ℕ) :
    HasFPowerSeriesOnBall (shiftedIteratedEulerDeriv α d f)
      (ofScalars ℂ fun n ↦ (α + n) ^ d * c n) 0 r := by
  induction d with
  | zero => simpa only [shiftedIteratedEulerDeriv_zero, pow_zero, one_mul] using hf
  | succ d ih =>
    have hθ := HasFPowerSeriesOnBall.eulerDeriv_iterate_ofScalars ih 1
    have h := ih.const_smul (c := α) |>.add hθ
    convert h using 1
    · ext q
      simp [shiftedIteratedEulerDeriv_succ, TauCeti.eulerDeriv_apply, smul_eq_mul]
    · rw [← FormalMultilinearSeries.ofScalars_smul,
        ← FormalMultilinearSeries.ofScalars_add]
      congr 1
      funext n
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_succ]
      ring

namespace HasFPowerSeriesOnBall

open TauCeti

/-- The derivative of a complex power times a holomorphic function, on the slit disc where the
chosen logarithm branch defines that power. -/
theorem hasDerivAt_cpow_mul {a q : ℂ} {f : ℂ → ℂ}
    {p : FormalMultilinearSeries ℂ ℂ ℂ} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f p 0 r) (hqS : q ∈ slitPlane) (hqr : ‖q‖ₑ < r) :
    HasDerivAt (fun z ↦ z.cpow a * f z)
      (a * q.cpow (a - 1) * f q + q.cpow a * deriv f q) q := by
  have hfd := (hf.differentiableOn.differentiableAt
    (Metric.isOpen_eball.mem_nhds (mem_eball_zero_iff.mpr hqr))).hasDerivAt
  simpa using ((hasDerivAt_id' q).cpow_const (c := a) hqS).fun_mul hfd

/-- Euler iteration through the Frobenius power: on the slit disc, `θ^d(q^a h)` is
`q^a (a+θ)^d h`. -/
theorem eulerDeriv_iterate_cpow_mul_eq_cpow_mul_shifted {a q : ℂ} {f : ℂ → ℂ}
    {c : ℕ → ℂ} {r : ℝ≥0∞} (hf : HasFPowerSeriesOnBall f (ofScalars ℂ c) 0 r)
    (hqS : q ∈ slitPlane) (hqr : ‖q‖ₑ < r) (d : ℕ) :
    (TauCeti.eulerDeriv^[d]) (fun z ↦ z.cpow a * f z) q =
      q.cpow a * shiftedIteratedEulerDeriv a d f q := by
  have hshift (e : ℕ) : HasFPowerSeriesOnBall (shiftedIteratedEulerDeriv a e f)
      (ofScalars ℂ fun n ↦ (a + n) ^ e * c n) 0 r :=
    HasFPowerSeriesOnBall.shiftedIteratedEulerDeriv_ofScalars hf a e
  induction d generalizing q with
  | zero => simp
  | succ d ih =>
    have hOpen : IsOpen (slitPlane ∩ Metric.eball (0 : ℂ) r) :=
      isOpen_slitPlane.inter Metric.isOpen_eball
    have hqOpen : q ∈ slitPlane ∩ Metric.eball (0 : ℂ) r :=
      ⟨hqS, mem_eball_zero_iff.mpr hqr⟩
    have hlocal : (TauCeti.eulerDeriv^[d]) (fun z ↦ z.cpow a * f z) =ᶠ[𝓝 q]
        fun z ↦ z.cpow a * shiftedIteratedEulerDeriv a d f z :=
      Filter.eventually_of_mem (hOpen.mem_nhds hqOpen) fun z hz ↦
        ih hz.1 (mem_eball_zero_iff.mp hz.2)
    simp only [Function.iterate_succ_apply', TauCeti.eulerDeriv_apply, smul_eq_mul,
      shiftedIteratedEulerDeriv_succ]
    rw [hlocal.deriv_eq, ((hshift d).hasDerivAt_cpow_mul hqS hqr).deriv]
    have hq0 : q ≠ 0 := slitPlane_ne_zero hqS
    have hpow : q.cpow a = q * q.cpow (a - 1) := by
      calc
        q.cpow a = q.cpow (1 + (a - 1)) := by congr 1; ring
        _ = q.cpow 1 * q.cpow (a - 1) := Complex.cpow_add 1 (a - 1) hq0
        _ = q * q.cpow (a - 1) :=
          congrArg (fun z : ℂ ↦ z * q.cpow (a - 1)) (Complex.cpow_one q)
    rw [hpow]
    ring

end HasFPowerSeriesOnBall
