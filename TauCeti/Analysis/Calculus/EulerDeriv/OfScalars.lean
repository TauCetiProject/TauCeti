/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.EulerDeriv.Shifted
public import TauCeti.Analysis.Analytic.OfScalars
public import TauCeti.Analysis.SpecialFunctions.Pow.Complex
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

/-! ### The operators `ϑ + c` on power series and analytic functions -/

/-- The operator `ϑ + s` on a power series: if `f(z) = ∑ cₙ zⁿ` on the ball of radius `r` about
`0`, then `(ϑ + s) f(z) = ∑ (s + n) cₙ zⁿ` there. -/
theorem _root_.HasFPowerSeriesOnBall.shiftedEulerOp
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {f : 𝕜 → 𝕜} {c : ℕ → 𝕜} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f (ofScalars 𝕜 c) 0 r) (s : 𝕜) :
    HasFPowerSeriesOnBall (TauCeti.shiftedEulerOp s f)
      (ofScalars 𝕜 fun n => (s + n) * c n) 0 r := by
  have hs {y : 𝕜} (hy : ‖y‖ₑ < r) :
      HasSum (fun n : ℕ => (s + n) * c n * y ^ n) (TauCeti.shiftedEulerOp s f y) := by
    rw [TauCeti.shiftedEulerOp_apply]
    refine ((hf.hasSum_mul_deriv_ofScalars hy).add
      ((hf.hasSum_ofScalars hy).mul_left s)).congr_fun fun n => ?_
    ring
  refine ⟨ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ ?_, hf.r_pos,
    fun {y} hy ↦ ?_⟩
  · apply (ofScalars 𝕜 fun n ↦ (s + n) * c n).le_radius_of_summable
    simp only [ofScalars_norm, norm_mul]
    have h0 := (ofScalars 𝕜 c).summable_norm_mul_pow (hρ.trans_le hf.r_le)
    simp only [ofScalars_norm] at h0
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
      ((h0.mul_left ‖s‖).add
        (summable_pow_mul_norm_mul_pow_of_lt_radius c 1 (hρ.trans_le hf.r_le)))
    simp only [pow_one]
    calc
      ‖s + (n : 𝕜)‖ * ‖c n‖ * (ρ : ℝ) ^ n
          ≤ (‖s‖ + (n : ℝ)) * ‖c n‖ * (ρ : ℝ) ^ n := by
            gcongr
            exact (norm_add_le _ _).trans
              (add_le_add le_rfl (by simpa using (Nat.norm_cast_le (α := 𝕜) n)))
      _ = _ := by ring
  · simpa only [ofScalars_apply_eq, smul_eq_mul, zero_add] using
      hs (mem_eball_zero_iff.mp hy)

/-- The operator `(ϑ + s₁) ⋯ (ϑ + s_k)` on a power series: it multiplies the `n`-th coefficient by
`(s₁ + n) ⋯ (s_k + n)`. -/
theorem _root_.HasFPowerSeriesOnBall.foldr_shiftedEulerOp
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {f : 𝕜 → 𝕜} {c : ℕ → 𝕜} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f (ofScalars 𝕜 c) 0 r) (l : List 𝕜) :
    HasFPowerSeriesOnBall (l.foldr TauCeti.shiftedEulerOp f)
      (ofScalars 𝕜 fun n => (l.map (· + (n : 𝕜))).prod * c n) 0 r := by
  induction l with
  | nil => simpa using hf
  | cons s l ih => simpa only [List.foldr_cons, List.map_cons, List.prod_cons, mul_assoc] using
      ih.shiftedEulerOp s


/-- The shifted Euler iterate multiplies the `n`th scalar coefficient by `(α+n)^d`. -/
theorem HasFPowerSeriesOnBall.iterate_shiftedEulerOp_ofScalars
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {f : 𝕜 → 𝕜} {c : ℕ → 𝕜} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f (ofScalars 𝕜 c) 0 r) (α : 𝕜) (d : ℕ) :
    HasFPowerSeriesOnBall ((TauCeti.shiftedEulerOp α)^[d] f)
      (ofScalars 𝕜 fun n ↦ (α + n) ^ d * c n) 0 r := by
  induction d with
  | zero => simpa using hf
  | succ d ih =>
      simpa only [Function.iterate_succ_apply',
        pow_succ, mul_assoc, mul_comm, mul_left_comm] using ih.shiftedEulerOp α

/-- Applying the Euler derivative repeatedly multiplies the `n`th coefficient by `n^d`,
on the same convergence disc. This is the zero-shift specialization. -/
theorem HasFPowerSeriesOnBall.eulerDeriv_iterate_ofScalars
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {f : 𝕜 → 𝕜} {c : ℕ → 𝕜} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f (ofScalars 𝕜 c) 0 r) (d : ℕ) :
    HasFPowerSeriesOnBall ((TauCeti.eulerDeriv^[d]) f)
      (ofScalars 𝕜 fun n ↦ (n : 𝕜) ^ d * c n) 0 r := by
  simpa only [TauCeti.shiftedEulerOp_zero, zero_add] using
    hf.iterate_shiftedEulerOp_ofScalars 0 d

namespace HasFPowerSeriesOnBall

open TauCeti

/-- The derivative of a complex power times a holomorphic function, on the slit disc where the
chosen logarithm branch defines that power. -/
theorem hasDerivAt_cpow_mul {a q : ℂ} {f : ℂ → ℂ}
    {p : FormalMultilinearSeries ℂ ℂ ℂ} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f p 0 r) (hqS : q ∈ slitPlane) (hqr : ‖q‖ₑ < r) :
    HasDerivAt (fun z ↦ z ^ a * f z)
      (a * q ^ (a - 1) * f q + q ^ a * deriv f q) q := by
  have hfd := (hf.differentiableOn.differentiableAt
    (Metric.isOpen_eball.mem_nhds (mem_eball_zero_iff.mpr hqr))).hasDerivAt
  simpa using ((hasDerivAt_id' q).cpow_const (c := a) hqS).fun_mul hfd

/-- Euler iteration through the Frobenius power: on the slit disc, `θ^d(q^a h)` is
`q^a (a+θ)^d h`. -/
theorem eulerDeriv_iterate_cpow_mul_eq_cpow_mul_shifted {a q : ℂ} {f : ℂ → ℂ}
    {c : ℕ → ℂ} {r : ℝ≥0∞} (hf : HasFPowerSeriesOnBall f (ofScalars ℂ c) 0 r)
    (hqS : q ∈ slitPlane) (hqr : ‖q‖ₑ < r) (d : ℕ) :
    (TauCeti.eulerDeriv^[d]) (fun z ↦ z ^ a * f z) q =
      q ^ a * ((TauCeti.shiftedEulerOp a)^[d]) f q := by
  have hshift (e : ℕ) : HasFPowerSeriesOnBall (((TauCeti.shiftedEulerOp a)^[e]) f)
      (ofScalars ℂ fun n ↦ (a + n) ^ e * c n) 0 r :=
    HasFPowerSeriesOnBall.iterate_shiftedEulerOp_ofScalars hf a e
  induction d generalizing q with
  | zero => simp
  | succ d ih =>
    have hOpen : IsOpen (slitPlane ∩ Metric.eball (0 : ℂ) r) :=
      isOpen_slitPlane.inter Metric.isOpen_eball
    have hqOpen : q ∈ slitPlane ∩ Metric.eball (0 : ℂ) r :=
      ⟨hqS, mem_eball_zero_iff.mpr hqr⟩
    have hlocal : (TauCeti.eulerDeriv^[d]) (fun z ↦ z ^ a * f z) =ᶠ[𝓝 q]
        fun z ↦ z ^ a * ((TauCeti.shiftedEulerOp a)^[d]) f z :=
      Filter.eventually_of_mem (hOpen.mem_nhds hqOpen) fun z hz ↦
        ih hz.1 (mem_eball_zero_iff.mp hz.2)
    simp only [Function.iterate_succ_apply', TauCeti.eulerDeriv_apply, smul_eq_mul,
      Function.iterate_succ_apply', TauCeti.shiftedEulerOp_apply]
    rw [hlocal.deriv_eq, ((hshift d).hasDerivAt_cpow_mul hqS hqr).deriv]
    have hq0 : q ≠ 0 := slitPlane_ne_zero hqS
    have hpow : q ^ a = q * q ^ (a - 1) := (Complex.mul_cpow_sub_one hq0 a).symm
    rw [hpow]
    ring

end HasFPowerSeriesOnBall
