/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import TauCeti.Probability.Process.QuadraticVariation
public import TauCeti.Probability.RandomMatrices.MatrixBrownian.Basic
import TauCeti.Probability.BrownianMotion.QuadraticVariation.Directional
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Covariance

/-!
# The bracket formula for matrix Brownian motion

Let `H` be real symmetric (`β = 1`) or complex Hermitian (`β = 2`) matrix Brownian motion of size
`n`, `TauCeti.Probability.matrixBrownian`, driven by independent pre-Brownian coordinates. For
complex matrices `X` and `Y` the real linear functionals `Re tr (X H)` and `Re tr (Y H)` are real
linear combinations of the coordinates, so their cross-increment sums along partitions of `[a, b]`
with vanishing mesh converge in probability to a constant multiple of `b - a`. This is the bracket
formula of Anderson–Guionnet–Zeitouni, Definition 4.3.1,
`[tr (X H), tr (Y H)]_t = (2 / (β n)) Re tr (X Y) t` for `X` and `Y` in the real space of real
symmetric (`β = 1`) or complex Hermitian (`β = 2`) matrices, which says that `H` is standard
Brownian motion for the inner product `(β n / 2) Re tr (X Y)` on that space. It is stated here
through the limits of cross-increment sums (`TauCeti.Probability.covariationSum`), not through a
bracket process; the start of `H` does not enter.

## Main results

* `TauCeti.Probability.tendstoInMeasure_covariationSum_re_trace_mul_matrixBrownian`: for every
  `β` and all complex `X`, `Y`, the limit is the sum over the coordinate directions
  `E ab = gaussianEnsemble β n (Pi.single ab 1)` of `Re tr (X E ab) * Re tr (Y E ab)`, times
  `b - a`. The identities of `GaussianEnsemble/Covariance.lean` evaluate this sum.
* `TauCeti.Probability.tendstoInMeasure_covariationSum_re_trace_mul_matrixBrownian_of_ne_one`:
  for `β ≠ 1` and Hermitian `Y` the limit is `n⁻¹ Re tr (X Y) (b - a)`.
* `TauCeti.Probability.tendstoInMeasure_covariationSum_re_trace_mul_matrixBrownian_one`: for
  `β = 1` and real symmetric `Y` (Hermitian and symmetric) the limit is
  `(2 / n) Re tr (X Y) (b - a)`.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), Definition 4.3.1.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal Topology

namespace TauCeti

namespace Probability

variable {Ω : Type*} {β n : ℕ} {H₀ : Matrix (Fin n) (Fin n) ℂ} {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ}

/-- `Re tr (X H)` along matrix Brownian motion is its value at the start plus the real linear
combination of the coordinates with the coefficients `Re tr (X E ab)`. -/
private theorem re_trace_mul_matrixBrownian (X : Matrix (Fin n) (Fin n) ℂ) (t : ℝ≥0) (ω : Ω) :
    (X * matrixBrownian β n H₀ B t ω).trace.re = (X * H₀).trace.re +
      ∑ ab, (X * gaussianEnsemble β n (Pi.single ab 1)).trace.re * B ab t ω := by
  -- `gaussianEnsemble_eq_sum_smul_single` mentions `gaussianEnsemble` on both sides, so it is
  -- used once by `rw`; the rest is linearity.
  rw [matrixBrownian_def, gaussianEnsemble_eq_sum_smul_single]
  simp only [mul_add, trace_add, Complex.add_re, Finset.mul_sum, trace_sum, Complex.re_sum,
    mul_smul_comm, trace_smul, Complex.smul_re, smul_eq_mul, mul_comm]

variable [MeasurableSpace Ω] {P : Measure Ω} {ι : Type*} {l : Filter ι} {N : ι → ℕ}
    {grid : ∀ k, Fin (N k + 1) → ℝ≥0} {a b : ℝ≥0} {δ : ι → ℝ}

/-- **The bracket of linear functionals of matrix Brownian motion.** With independent pre-Brownian
coordinates, for all complex matrices `X` and `Y` the cross-increment sums of `Re tr (X H)` and
`Re tr (Y H)` along nondecreasing grids from `a` to `b` with vanishing mesh converge in
probability to `∑ ab, Re tr (X E ab) * Re tr (Y E ab)` times `b - a`, where
`E ab = gaussianEnsemble β n (Pi.single ab 1)` are the coordinate directions. -/
theorem tendstoInMeasure_covariationSum_re_trace_mul_matrixBrownian
    (hB : ∀ ij, IsPreBrownianReal (B ij) P) (hindep : iIndepFun (fun ij ω t ↦ B ij t ω) P)
    (X Y : Matrix (Fin n) (Fin n) ℂ) (ht : ∀ k, Monotone (grid k)) (ha : ∀ k, grid k 0 = a)
    (hb : ∀ k, grid k (Fin.last (N k)) = b)
    (hmesh : ∀ k (i : Fin (N k)), (grid k i.succ : ℝ) - grid k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    TendstoInMeasure P (fun k ↦ covariationSum
      (fun t ω ↦ (X * matrixBrownian β n H₀ B t ω).trace.re)
      (fun t ω ↦ (Y * matrixBrownian β n H₀ B t ω).trace.re) (grid k)) l
      (fun _ ↦ (∑ ab, (X * gaussianEnsemble β n (Pi.single ab 1)).trace.re *
        (Y * gaussianEnsemble β n (Pi.single ab 1)).trace.re) * ((b : ℝ) - a)) := by
  -- The constant start cancels in every increment.
  have hcov (k : ι) : covariationSum (fun t ω ↦ (X * matrixBrownian β n H₀ B t ω).trace.re)
      (fun t ω ↦ (Y * matrixBrownian β n H₀ B t ω).trace.re) (grid k) =
        covariationSum
          (fun t ω ↦ ∑ ab, (X * gaussianEnsemble β n (Pi.single ab 1)).trace.re * B ab t ω)
          (fun t ω ↦ ∑ ab, (Y * gaussianEnsemble β n (Pi.single ab 1)).trace.re * B ab t ω)
          (grid k) := by
    funext ω
    simp only [covariationSum_def, re_trace_mul_matrixBrownian, add_sub_add_left_eq_sub]
  simp_rw [hcov]
  exact (IsPreBrownianVector.mk hB hindep).tendstoInMeasure_covariationSum_sum_mul _ _ ht ha hb
    hmesh hδ

/-- **The bracket formula for complex Hermitian matrix Brownian motion.** For `β ≠ 1`, independent
pre-Brownian coordinates, a complex matrix `X` and a Hermitian matrix `Y`, the cross-increment
sums of `Re tr (X H)` and `Re tr (Y H)` along nondecreasing grids from `a` to `b` with vanishing
mesh converge in probability to `n⁻¹ Re tr (X Y) (b - a)`. At `β = 2` the coefficient `n⁻¹` is
`2 / (β n)`. -/
theorem tendstoInMeasure_covariationSum_re_trace_mul_matrixBrownian_of_ne_one (hβ : β ≠ 1)
    (hB : ∀ ij, IsPreBrownianReal (B ij) P) (hindep : iIndepFun (fun ij ω t ↦ B ij t ω) P)
    (X : Matrix (Fin n) (Fin n) ℂ) {Y : Matrix (Fin n) (Fin n) ℂ} (hY : Y.IsHermitian)
    (ht : ∀ k, Monotone (grid k)) (ha : ∀ k, grid k 0 = a)
    (hb : ∀ k, grid k (Fin.last (N k)) = b)
    (hmesh : ∀ k (i : Fin (N k)), (grid k i.succ : ℝ) - grid k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    TendstoInMeasure P (fun k ↦ covariationSum
      (fun t ω ↦ (X * matrixBrownian β n H₀ B t ω).trace.re)
      (fun t ω ↦ (Y * matrixBrownian β n H₀ B t ω).trace.re) (grid k)) l
      (fun _ ↦ (n : ℝ)⁻¹ * (X * Y).trace.re * ((b : ℝ) - a)) := by
  have h := tendstoInMeasure_covariationSum_re_trace_mul_matrixBrownian (β := β) (H₀ := H₀) hB
    hindep X Y ht ha hb hmesh hδ
  have hlim : (2 * n : ℝ)⁻¹ * ((X * Y).trace + (X * Yᴴ).trace).re =
      (n : ℝ)⁻¹ * (X * Y).trace.re := by
    rw [hY.eq, Complex.add_re]
    ring
  rwa [sum_re_trace_mul_gaussianEnsemble_single_mul_re_trace_mul_of_ne_one hβ, hlim] at h

/-- **The bracket formula for real symmetric matrix Brownian motion.** For `β = 1`, independent
pre-Brownian coordinates, a complex matrix `X` and a real symmetric matrix `Y` (Hermitian and
symmetric), the cross-increment sums of `Re tr (X H)` and `Re tr (Y H)` along nondecreasing grids
from `a` to `b` with vanishing mesh converge in probability to `(2 / n) Re tr (X Y) (b - a)`. The
coefficient `2 / n` is `2 / (β n)`. -/
theorem tendstoInMeasure_covariationSum_re_trace_mul_matrixBrownian_one
    (hB : ∀ ij, IsPreBrownianReal (B ij) P) (hindep : iIndepFun (fun ij ω t ↦ B ij t ω) P)
    (X : Matrix (Fin n) (Fin n) ℂ) {Y : Matrix (Fin n) (Fin n) ℂ} (hY : Y.IsHermitian)
    (hY' : Y.IsSymm) (ht : ∀ k, Monotone (grid k)) (ha : ∀ k, grid k 0 = a)
    (hb : ∀ k, grid k (Fin.last (N k)) = b)
    (hmesh : ∀ k (i : Fin (N k)), (grid k i.succ : ℝ) - grid k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    TendstoInMeasure P (fun k ↦ covariationSum
      (fun t ω ↦ (X * matrixBrownian 1 n H₀ B t ω).trace.re)
      (fun t ω ↦ (Y * matrixBrownian 1 n H₀ B t ω).trace.re) (grid k)) l
      (fun _ ↦ (2 / n : ℝ) * (X * Y).trace.re * ((b : ℝ) - a)) := by
  have h := tendstoInMeasure_covariationSum_re_trace_mul_matrixBrownian (β := 1) (H₀ := H₀) hB
    hindep X Y ht ha hb hmesh hδ
  have hlim : (2 * n : ℝ)⁻¹ *
      ((X * Y).trace + (X * Yᵀ).trace + (X * Yᴴ).trace + (X * Yᴴᵀ).trace).re =
        (2 / n : ℝ) * (X * Y).trace.re := by
    rw [hY.eq, hY'.eq]
    simp only [Complex.add_re]
    ring
  rwa [sum_re_trace_mul_gaussianEnsemble_one_single_mul_re_trace_mul, hlim] at h

end Probability

end TauCeti
