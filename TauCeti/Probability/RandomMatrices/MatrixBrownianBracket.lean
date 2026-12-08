/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.QuadraticVariation.Directional
public import TauCeti.Probability.RandomMatrices.MatrixBrownian
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Covariance

/-!
# The bracket formula of matrix Brownian motion

Let `H` be matrix Brownian motion of size `n`, real symmetric (`β = 1`) or complex Hermitian
(`β = 2`), driven by independent pre-Brownian coordinates. For matrices `X` and `Y` the real
processes `Re tr (X H(t))` and `Re tr (Y H(t))` have the quadratic covariation

  `[Re tr (X H), Re tr (Y H)]_t = (2 / (β n)) Re tr (X Y) t`

when `Y` is Hermitian (`β = 2`) or real symmetric (`β = 1`); this is the normalization of
Anderson–Guionnet–Zeitouni, Definition 4.3.1, in which matrix Brownian motion is standard
Brownian motion for the inner product `(β n / 2) Re tr (X Y)`.

The quadratic covariation is stated as a limit of sums over partitions: the cross-increment sums
`TauCeti.Probability.covariationSum` of the two processes along nondecreasing grids from `a` to
`b` with mesh tending to `0` converge in probability to `(2 / (β n)) Re tr (X Y) (b - a)`. The
proof writes `Re tr (X H(t))` as a constant plus the projection of the vector pre-Brownian motion
of the coordinates onto the vector of the values `Re tr (X E ab)` on the coordinate directions
`E ab` of the Gaussian ensemble, and evaluates the inner product of two such vectors by the
covariance identities of the ensemble.

## Main results

* `TauCeti.Probability.re_trace_mul_matrixBrownian`: `Re tr (X H(t))` as a constant plus a
  linear combination of the coordinates.
* `TauCeti.Probability.tendstoInMeasure_covariationSum_re_trace_mul_matrixBrownian`: the limit
  of the cross-increment sums for all complex matrices `X` and `Y` and every `β`, as a sum over
  the coordinate directions.
* `TauCeti.Probability.tendstoInMeasure_covariationSum_re_trace_mul_matrixBrownian_of_ne_one`:
  the bracket formula for `β ≠ 1` and Hermitian `Y`.
* `TauCeti.Probability.tendstoInMeasure_covariationSum_re_trace_mul_matrixBrownian_one`: the
  bracket formula for `β = 1` and real symmetric `Y`.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), Definition 4.3.1.
* T. Tao, *Topics in Random Matrix Theory*, Graduate Studies in Mathematics 132, AMS (2012),
  §3.1.
-/

public section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal RealInnerProductSpace Topology

namespace TauCeti

namespace Probability

variable {Ω : Type*} {β n : ℕ} {H₀ : Matrix (Fin n) (Fin n) ℂ} {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ}

/-- The real part of the trace of `X` times matrix Brownian motion is its value at the start
plus the combination of the coordinates `B ab` with the coefficients `Re tr (X E ab)`, for the
coordinate directions `E ab = gaussianEnsemble β n (Pi.single ab 1)`. -/
theorem re_trace_mul_matrixBrownian (X : Matrix (Fin n) (Fin n) ℂ) (t : ℝ≥0) (ω : Ω) :
    (X * matrixBrownian β n H₀ B t ω).trace.re = (X * H₀).trace.re +
      ∑ ab, (X * gaussianEnsemble β n (Pi.single ab 1)).trace.re * B ab t ω := by
  rw [matrixBrownian_def, gaussianEnsemble_eq_sum_smul_single, Matrix.mul_add, trace_add,
    Complex.add_re, Matrix.mul_sum, trace_sum, Complex.re_sum]
  refine congrArg _ (Finset.sum_congr rfl fun ab _ ↦ ?_)
  rw [Matrix.mul_smul, trace_smul, Complex.smul_re, smul_eq_mul, mul_comm]

variable [MeasurableSpace Ω] {P : Measure Ω} {ι : Type*} {l : Filter ι} {N : ι → ℕ}
  {grid : ∀ k, Fin (N k + 1) → ℝ≥0} {a b : ℝ≥0} {δ : ι → ℝ}

/-- **The bracket of two traces of matrix Brownian motion, as a sum over the coordinate
directions.** With independent pre-Brownian coordinates, the cross-increment sums of
`Re tr (X H)` and `Re tr (Y H)` along nondecreasing grids from `a` to `b` with mesh tending to
`0` converge in probability to `(b - a)` times the sum over the coordinate directions
`E ab = gaussianEnsemble β n (Pi.single ab 1)` of `Re tr (X E ab) * Re tr (Y E ab)`. -/
theorem tendstoInMeasure_covariationSum_re_trace_mul_matrixBrownian
    (hB : IsPreBrownianVector B P) (X Y : Matrix (Fin n) (Fin n) ℂ)
    (ht : ∀ k, Monotone (grid k)) (ha : ∀ k, grid k 0 = a)
    (hb : ∀ k, grid k (Fin.last (N k)) = b)
    (hmesh : ∀ k (i : Fin (N k)), (grid k i.succ : ℝ) - grid k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    TendstoInMeasure P (fun k ↦ covariationSum
      (fun t ω ↦ (X * matrixBrownian β n H₀ B t ω).trace.re)
      (fun t ω ↦ (Y * matrixBrownian β n H₀ B t ω).trace.re) (grid k)) l
      (fun _ ↦ (∑ ab, (X * gaussianEnsemble β n (Pi.single ab 1)).trace.re *
        (Y * gaussianEnsemble β n (Pi.single ab 1)).trace.re) * ((b : ℝ) - a)) := by
  -- The coordinates form a pre-Brownian motion `W` in the Euclidean space of arrays.
  let e := EuclideanSpace.basisFun (Fin n × Fin n) ℝ
  have hW := hB.isPreBrownian_sum_smul e
  -- `Re tr (X H)` is a constant plus the projection of `W` onto the vector `u X`.
  let u (Z : Matrix (Fin n) (Fin n) ℂ) : EuclideanSpace ℝ (Fin n × Fin n) :=
    ∑ ab, (Z * gaussianEnsemble β n (Pi.single ab 1)).trace.re • e ab
  have hinner (Z : Matrix (Fin n) (Fin n) ℂ) (t : ℝ≥0) (ω : Ω) :
      ⟪u Z, ∑ ab, B ab t ω • e ab⟫ =
        ∑ ab, (Z * gaussianEnsemble β n (Pi.single ab 1)).trace.re * B ab t ω := by
    rw [e.orthonormal.inner_sum]
    simp only [conj_trivial]
  have hsum (k : ι) : covariationSum (fun t ω ↦ (X * matrixBrownian β n H₀ B t ω).trace.re)
      (fun t ω ↦ (Y * matrixBrownian β n H₀ B t ω).trace.re) (grid k) =
      covariationSum (fun t ω ↦ ⟪u X, ∑ ab, B ab t ω • e ab⟫)
        (fun t ω ↦ ⟪u Y, ∑ ab, B ab t ω • e ab⟫) (grid k) := by
    funext ω
    simp only [covariationSum_def, re_trace_mul_matrixBrownian, hinner, add_sub_add_left_eq_sub]
  have huv : ⟪u X, u Y⟫ = ∑ ab, (X * gaussianEnsemble β n (Pi.single ab 1)).trace.re *
      (Y * gaussianEnsemble β n (Pi.single ab 1)).trace.re := by
    rw [e.orthonormal.inner_sum]
    simp only [conj_trivial]
  simp only [hsum, ← huv]
  exact hW.tendstoInMeasure_covariationSum_inner (u X) (u Y) ht ha hb hmesh hδ

/-- **The bracket formula of complex Hermitian matrix Brownian motion.** For `β ≠ 1`, with
independent pre-Brownian coordinates, a complex matrix `X` and a Hermitian matrix `Y`, the
cross-increment sums of `Re tr (X H)` and `Re tr (Y H)` along nondecreasing grids from `a` to `b`
with mesh tending to `0` converge in probability to `n⁻¹ Re tr (X Y) (b - a)`, which is
`(2 / (β n)) Re tr (X Y) (b - a)` at `β = 2`. -/
theorem tendstoInMeasure_covariationSum_re_trace_mul_matrixBrownian_of_ne_one (hβ : β ≠ 1)
    (hB : IsPreBrownianVector B P) (X : Matrix (Fin n) (Fin n) ℂ)
    {Y : Matrix (Fin n) (Fin n) ℂ} (hY : Y.IsHermitian)
    (ht : ∀ k, Monotone (grid k)) (ha : ∀ k, grid k 0 = a)
    (hb : ∀ k, grid k (Fin.last (N k)) = b)
    (hmesh : ∀ k (i : Fin (N k)), (grid k i.succ : ℝ) - grid k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    TendstoInMeasure P (fun k ↦ covariationSum
      (fun t ω ↦ (X * matrixBrownian β n H₀ B t ω).trace.re)
      (fun t ω ↦ (Y * matrixBrownian β n H₀ B t ω).trace.re) (grid k)) l
      (fun _ ↦ (n : ℝ)⁻¹ * (X * Y).trace.re * ((b : ℝ) - a)) := by
  rw [← sum_re_trace_mul_gaussianEnsemble_single_mul_re_trace_mul_of_ne_one_of_isHermitian hβ X hY]
  exact tendstoInMeasure_covariationSum_re_trace_mul_matrixBrownian hB X Y ht ha hb hmesh hδ

/-- **The bracket formula of real symmetric matrix Brownian motion.** For `β = 1`, with
independent pre-Brownian coordinates, a complex matrix `X` and a matrix `Y` that is Hermitian and
symmetric, that is real symmetric, the cross-increment sums of `Re tr (X H)` and `Re tr (Y H)`
along nondecreasing grids from `a` to `b` with mesh tending to `0` converge in probability to
`(2 / n) Re tr (X Y) (b - a)`. -/
theorem tendstoInMeasure_covariationSum_re_trace_mul_matrixBrownian_one
    (hB : IsPreBrownianVector B P) (X : Matrix (Fin n) (Fin n) ℂ)
    {Y : Matrix (Fin n) (Fin n) ℂ} (hY : Y.IsHermitian) (hYt : Y.IsSymm)
    (ht : ∀ k, Monotone (grid k)) (ha : ∀ k, grid k 0 = a)
    (hb : ∀ k, grid k (Fin.last (N k)) = b)
    (hmesh : ∀ k (i : Fin (N k)), (grid k i.succ : ℝ) - grid k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    TendstoInMeasure P (fun k ↦ covariationSum
      (fun t ω ↦ (X * matrixBrownian 1 n H₀ B t ω).trace.re)
      (fun t ω ↦ (Y * matrixBrownian 1 n H₀ B t ω).trace.re) (grid k)) l
      (fun _ ↦ 2 * (n : ℝ)⁻¹ * (X * Y).trace.re * ((b : ℝ) - a)) := by
  rw [← sum_re_trace_mul_gaussianEnsemble_one_single_mul_re_trace_mul_of_isHermitian_of_isSymm
    X hY hYt]
  exact tendstoInMeasure_covariationSum_re_trace_mul_matrixBrownian hB X Y ht ha hb hmesh hδ

end Probability

end TauCeti
