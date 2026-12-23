/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Process.Filtration
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Martingale.Difference.Hilbert

/-!
# The noise term of the averaged stochastic approximation iterate

In averaged stochastic approximation the noise `ξ i` enters `t` times the averaged error through
a deterministic gain matrix `B^t_i`, and the averaged error is compared with
`-A⁻¹ t^(-1/2) ∑_{i < t} ξ i`, the term whose limit law is Gaussian. Their difference contains the
noise term `t^(-1/2) ∑_{i < t} (B^t_i - A⁻¹) ξ i`, and this file shows that such terms tend to `0`
in probability once the gains approach `A⁻¹` in Cesàro mean.

Let `ξ i` be martingale differences for a filtration `ℱ` (each `ξ i` is `ℱ (i + 1)`-measurable and
square-integrable, with `P[ξ i | ℱ i] = 0`) whose second moments are bounded by `C`, and let
`L t i` be deterministic continuous linear maps into a Hilbert space. Transformed by deterministic
maps the `ξ i` stay martingale differences, so they are orthogonal in `L²` and

`‖t^(-1/2) ∑_{i < t} L t i (ξ i)‖₂² ≤ C t⁻¹ ∑_{i < t} ‖L t i‖²`.

Hence `t^(-1/2) ∑_{i < t} L t i (ξ i) → 0` in probability as soon as
`t⁻¹ ∑_{i < t} ‖L t i‖² → 0` (`TauCeti.tendstoInMeasure_inv_sqrt_smul_sum_range_apply`). For
uniformly bounded maps this follows from `t⁻¹ ∑_{i < t} ‖L t i‖ → 0`, which is the form used for
matrices acting on `EuclideanSpace ℝ n` with the `L²` operator norm
(`TauCeti.tendstoInMeasure_inv_sqrt_smul_sum_range_toEuclideanLin`). Without the bound on the
second moments the conclusion fails: for `L t i = 2^(-(t - i))` and independent
`ξ i ~ N(0, i + 1)` the noise term is a centred Gaussian whose variance tends to `1 / 3`.

## Main results

* `TauCeti.tendstoInMeasure_inv_sqrt_smul_sum_range_apply`: the noise term tends to `0` in
  probability when `t⁻¹ ∑_{i < t} ‖L t i‖² → 0`.
* `TauCeti.tendstoInMeasure_inv_sqrt_smul_sum_range_toEuclideanLin`: the same for uniformly bounded
  matrices whose norms tend to `0` in Cesàro mean.

## References

* B. T. Polyak and A. B. Juditsky, *Acceleration of stochastic approximation by averaging*,
  SIAM J. Control Optim. **30** (1992), 838–855.
* J. Cutler, M. Díaz and D. Drusvyatskiy, *Stochastic approximation with decision-dependent
  distributions: asymptotic normality and optimality*, arXiv:2207.04173, Appendix B, proof of
  Theorem B.1.
-/

public section

open Filter Finset MeasureTheory
open scoped Topology ENNReal Matrix.Norms.L2Operator

namespace TauCeti

variable {Ω E F : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {ℱ : Filtration ℕ m₀} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {ξ : ℕ → Ω → E}

/-- Let `ξ i` be square-integrable martingale differences for `ℱ` with bounded second moments, and
let `L t i` be continuous linear maps into a Hilbert space with
`t⁻¹ ∑_{i < t} ‖L t i‖² → 0`. Then `t^(-1/2) ∑_{i < t} L t i (ξ i)` tends to `0` in
probability. -/
theorem tendstoInMeasure_inv_sqrt_smul_sum_range_apply [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] (hξ : ∀ t, StronglyMeasurable[ℱ (t + 1)] (ξ t))
    (hξ₂ : ∀ t, MemLp (ξ t) 2 P) (hc : ∀ t, P[ξ t | ℱ t] =ᵐ[P] 0)
    (hbdd : ∃ C, ∀ t, ∫ ω, ‖ξ t ω‖ ^ 2 ∂P ≤ C) {L : ℕ → ℕ → E →L[ℝ] F}
    (hL : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ * ∑ i ∈ range t, ‖L t i‖ ^ 2) atTop (𝓝 0)) :
    TendstoInMeasure P (fun (t : ℕ) ω ↦ (√t)⁻¹ • ∑ i ∈ range t, L t i (ξ i ω)) atTop 0 := by
  obtain ⟨C, hC⟩ := hbdd
  have hσ (i : ℕ) : eLpNorm (ξ i) 2 P ^ 2 ≤ ENNReal.ofReal C := by
    rw [(hξ₂ i).eLpNorm_two_eq_ofReal_sqrt_integral, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hC i)
  -- The squared `L²` norm of the noise term is at most `C t⁻¹ ∑_{i < t} ‖L t i‖²`.
  have hbound (t : ℕ) : eLpNorm (fun ω ↦ (√t)⁻¹ • ∑ i ∈ range t, L t i (ξ i ω)) 2 P ^ 2 ≤
      ENNReal.ofReal C * ENNReal.ofReal ((t : ℝ)⁻¹ * ∑ i ∈ range t, ‖L t i‖ ^ 2) := by
    have hinv : ‖(√(t : ℝ))⁻¹‖ₑ ^ 2 = ENNReal.ofReal (t : ℝ)⁻¹ := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_inv,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt t.cast_nonneg]
    have hsum : ∑ i ∈ range t, ‖L t i‖ₑ ^ 2 = ENNReal.ofReal (∑ i ∈ range t, ‖L t i‖ ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
      simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    calc eLpNorm (fun ω ↦ (√t)⁻¹ • ∑ i ∈ range t, L t i (ξ i ω)) 2 P ^ 2
        = ‖(√(t : ℝ))⁻¹‖ₑ ^ 2 * eLpNorm (fun ω ↦ ∑ i ∈ range t, L t i (ξ i ω)) 2 P ^ 2 := by
          rw [← mul_pow, ← eLpNorm_const_smul, Pi.smul_def]
      _ ≤ ‖(√(t : ℝ))⁻¹‖ₑ ^ 2 * ∑ i ∈ range t, ‖L t i‖ₑ ^ 2 * ENNReal.ofReal C := by
          grw [TauCeti.MeasureTheory.eLpNorm_sum_range_apply_sq_le ℝ hξ
            (fun i ↦ (hξ₂ i).integrable one_le_two) hξ₂ hc (L t) t]
          gcongr with i
          exact hσ i
      _ = _ := by
          rw [← sum_mul, hinv, hsum, ← mul_assoc,
            ← ENNReal.ofReal_mul (inv_nonneg.2 t.cast_nonneg), mul_comm]
  have hsq : Tendsto (fun t : ℕ ↦
      eLpNorm (fun ω ↦ (√t)⁻¹ • ∑ i ∈ range t, L t i (ξ i ω)) 2 P ^ 2) atTop (𝓝 0) := by
    have hlim := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) (ENNReal.tendsto_ofReal hL)
      (Or.inr ENNReal.ofReal_ne_top)
    rw [ENNReal.ofReal_zero, mul_zero] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ zero_le) hbound
  refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero ?_
  have h := hsq.ennrpow_const ((2 : ℕ)⁻¹ : ℝ)
  simp_rw [ENNReal.pow_rpow_inv_natCast two_ne_zero] at h
  simpa using h

/-- Let `ξ i` be square-integrable martingale differences in `EuclideanSpace ℝ n` with bounded
second moments, and let `M t i` be matrices, uniformly bounded in the `L²` operator norm for
`i < t`, with `t⁻¹ ∑_{i < t} ‖M t i‖ → 0`. Then `t^(-1/2) ∑_{i < t} M t i (ξ i)` tends to `0` in
probability. -/
theorem tendstoInMeasure_inv_sqrt_smul_sum_range_toEuclideanLin {n : Type*} [Fintype n]
    [DecidableEq n] {ξ : ℕ → Ω → EuclideanSpace ℝ n}
    (hξ : ∀ t, StronglyMeasurable[ℱ (t + 1)] (ξ t)) (hξ₂ : ∀ t, MemLp (ξ t) 2 P)
    (hc : ∀ t, P[ξ t | ℱ t] =ᵐ[P] 0) (hbdd : ∃ C, ∀ t, ∫ ω, ‖ξ t ω‖ ^ 2 ∂P ≤ C)
    {M : ℕ → ℕ → Matrix n n ℝ} (hM : ∃ C, ∀ t, ∀ i < t, ‖M t i‖ ≤ C)
    (hcesaro : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ * ∑ i ∈ range t, ‖M t i‖) atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun (t : ℕ) ω ↦ (√t)⁻¹ • ∑ i ∈ range t, Matrix.toEuclideanLin (M t i) (ξ i ω)) atTop 0 := by
  obtain ⟨C, hC⟩ := hM
  have hsq : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ * ∑ i ∈ range t, ‖M t i‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun t ↦ mul_nonneg (inv_nonneg.2 t.cast_nonneg)
      (sum_nonneg fun _ _ ↦ sq_nonneg _)) (fun t ↦ ?_) (by simpa using hcesaro.const_mul C)
    rw [mul_left_comm C, mul_sum _ _ C]
    gcongr with i hi
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hC t i (mem_range.1 hi)) (norm_nonneg _)
  have happly (A : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
      Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A x = Matrix.toEuclideanLin A x :=
    LinearMap.congr_fun (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin A) x
  have h := tendstoInMeasure_inv_sqrt_smul_sum_range_apply hξ hξ₂ hc hbdd
    (L := fun t i ↦ Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) (M t i))
    (by simpa only [Matrix.l2_opNorm_toEuclideanCLM] using hsq)
  simp only [happly] at h
  exact h

end TauCeti
