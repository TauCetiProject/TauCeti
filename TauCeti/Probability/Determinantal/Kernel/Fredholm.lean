/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Matrix.DeterminantBound.Hadamard
import TauCeti.Analysis.RCLike.Basic
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.SpecificLimits.SqrtFactorial
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.MeasurableSpace.Embedding
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Determinantal.Kernel.Matrix
import TauCeti.Topology.UniformSpace.UniformConvergence.Bounded

/-!
# Fredholm determinants of bounded kernels

For a kernel `K : S → S → 𝕜` and a measure `μ` on `S`, the Fredholm determinant `det(I - K)` is
defined here as Fredholm's series `∑ₙ (-1)ⁿ / n! ∫_{Sⁿ} det [K (xᵢ, xⱼ)] dμⁿ`
(`TauCeti.fredholmDet`). Gap probabilities of determinantal point processes are Fredholm
determinants: for a σ-finite reference measure `μ`, an almost everywhere positive semidefinite
kernel and a measurable window `A` with compact closure on which the diagonal `K (x, x)` has
finite integral, the probability that `A` holds no point is the series of the kernel with
respect to `μ.restrict A` (`TauCeti.IsDeterminantal.measureReal_count_eq_zero_eq_fredholmDet`).
The bulk and edge scaling limits of random matrix theory are proved by passing to the limit in
such determinants.

The series uses the values of `K` on the diagonals `xᵢ = xⱼ`, which may be null sets, so it is a
function of the kernel and not of its integral operator on `L²(μ)`. For Lebesgue measure on
`[0, 1]`, the kernel `1_{x = y}` defines the zero operator, whose determinant is `1`, while each of
its kernel determinants is `1` almost everywhere and its series is `e⁻¹`. For suitable kernels,
for instance continuous positive semidefinite kernels on a compact metric space with a finite
Borel measure (by Mercer's theorem), the series is the determinant of the trace-class integral
operator; that identification is not made here.

When `μ` is finite and carried by a set `s` on which `K` is bounded by `c`, Hadamard's inequality
bounds the `n`-th kernel determinant by `(√n * c) ^ n`, so the `n`-th term of the series has norm
at most `(√n * c * μ(S)) ^ n / n!`. Since `nⁿ / n! ≤ eⁿ`, these bounds are at most
`(e * c * μ(S) / √n) ^ n`, which are summable, so the series converges to `fredholmDet K μ`
(`TauCeti.hasSum_fredholmDet`, through `Real.summable_pow_mul_sqrt_mul_pow_div_factorial`).
The same domination gives the continuity of the Fredholm determinant: if measurable kernels `Kᵢ`
are uniformly bounded on `s` and converge pointwise on `s` to `K`, then the integrals of their
kernel determinants over any set of tuples converge
(`TauCeti.tendsto_setIntegral_det_submatrix`), and `det(I - Kᵢ) → det(I - K)`
(`TauCeti.tendsto_fredholmDet`), in particular under uniform convergence on `s`
(`TendstoUniformlyOn.tendsto_fredholmDet`). Quantitatively, the Fredholm
determinant is Lipschitz in the sup norm of the kernel on `s`
(`TauCeti.norm_fredholmDet_sub_le`).

Only the kernel determinants at points of a set carrying `μ` enter, so the Fredholm determinant
depends only on the values of the kernel there, and a gauge change `h x * K x y * (h y)⁻¹` leaves
it unchanged. A rank-one kernel `Matrix.vecMulVec φ ψ`, that is `φ x * ψ y`, has vanishing kernel
determinants of every size `n ≥ 2`, and its Fredholm determinant is `1 - ∫ φ ψ dμ`
(`TauCeti.fredholmDet_vecMulVec`). For `K = λ φ ⊗ conj φ` with `‖φ‖₂ = 1` this is `1 - λ`, which
is negative for `λ > 1` and so is the void probability of no point process: if `λ > 1` and `φ`
vanishes outside a bounded window, this positive semidefinite rank-one kernel is the kernel of no
determinantal point process. On measurable windows `B j` on which `‖φ‖²` is integrable, the kernel
`-r φ(x) conj(φ(y)) g(y)`, `g = ∑ⱼ (z j - 1) 1_{B j}`, has Fredholm determinant
`1 + ∑ⱼ (r ∫_{B j} ‖φ‖² dμ) (z j - 1)` with respect to `μ` restricted to `⋃ⱼ B j`
(`TauCeti.fredholmDet_neg_mul_mul_conj_mul_sum_indicator`).

A density `f ≥ 0` of the reference measure moves into the kernel: the Fredholm determinant of `K`
with respect to `f μ` is that of `√(f x) K(x, y) √(f y)` with respect to `μ`
(`TauCeti.fredholmDet_withDensity`). In particular, restricting `μ` to a set `A` cuts the kernel
off to `1_A(x) K(x, y) 1_A(y)` (`TauCeti.fredholmDet_restrict_eq_indicator`). This removes the
finiteness of `μ` from the convergence and continuity results above, at the price of a weight: if
`‖K x y‖ ≤ c w(x) w(y)` on a set carrying a σ-finite `μ`, with `∫ w² dμ < ∞`, then
`K x y / (w x w y)` is bounded by `|c|` and has the same Fredholm series with respect to the
finite measure `w² μ`. So the Fredholm series of `K` converges
(`TauCeti.hasSum_fredholmDet_of_norm_le_mul`) and, along countably generated filters, the Fredholm
determinant is continuous under weighted domination (`TauCeti.tendsto_fredholmDet_of_norm_le_mul`).
Through the cut-off kernels, it is also continuous in the domain: if sets `Aᵢ` converge to `A`
pointwise almost everywhere along a countably generated filter, the Fredholm determinants on
`L²(Aᵢ)` converge to that on `L²(A)` (`TauCeti.tendsto_fredholmDet_restrict_of_norm_le_mul`).
This covers kernels on half-lines such as the Airy kernel, and finite-rank kernels
`∑ₖ φₖ(x) conj(φₖ(y))` with square-integrable `φₖ`, for the weight `w(x) = K(x, x) ^ (1/2)`.

## Main definitions

* `TauCeti.fredholmDet K μ`: Fredholm's series `det(I - K)` of the kernel `K` with respect to `μ`.

## Main results

* `TauCeti.fredholmDet_restrict`, `TauCeti.hasSum_fredholmDet_restrict`: the Fredholm determinant
  on a set `A` as the series of the integrals over `Aⁿ`.
* `TauCeti.integral_det_submatrix_fin_zero`, `TauCeti.norm_integral_det_submatrix_le`: the
  `0`-th term of the series, and Hadamard's bound for its terms.
* `TauCeti.integrable_det_submatrix`, `TauCeti.norm_setIntegral_det_submatrix_le`: the kernel
  determinants of a bounded measurable kernel are integrable, and Hadamard's bound for their
  integrals over any set of tuples.
* `TauCeti.hasSum_fredholmDet`, `TauCeti.norm_fredholmDet_le`: convergence of the series for a
  finite measure and a bounded kernel, and the resulting bound.
* `TauCeti.norm_fredholmDet_sub_le`: the Lipschitz bound in the sup norm of the kernel.
* `TauCeti.tendsto_setIntegral_det_submatrix`: convergence of the integrals of the kernel
  determinants under dominated pointwise convergence of the kernels.
* `TauCeti.tendsto_fredholmDet`, `TendstoUniformlyOn.tendsto_fredholmDet`: continuity under
  dominated pointwise convergence and under uniform convergence of the kernels.
* `TauCeti.fredholmDet_congr`, `TauCeti.fredholmDet_gauge`: the Fredholm determinant depends only
  on the kernel on a set carrying the measure, and is invariant under gauge changes.
* `TauCeti.fredholmDet_zero`, `TauCeti.fredholmDet_zero_measure`,
  `TauCeti.fredholmDet_vecMulVec`: the zero kernel, the zero measure and rank-one kernels.
* `TauCeti.fredholmDet_neg_mul_mul_conj_mul_sum_indicator`: rank-one kernels `r φ(x) conj(φ(y))`
  multiplied by a step function on windows.
* `TauCeti.integral_det_submatrix_equiv`: the integrated kernel determinants over the points indexed
  by a finite type depend only on the number of points.
* `TauCeti.fredholmDet_map`: change of variables.
* `TauCeti.integral_det_submatrix_withDensity`, `TauCeti.fredholmDet_withDensity`,
  `TauCeti.fredholmDet_smul_measure`, `TauCeti.fredholmDet_restrict_eq_indicator`: change of
  reference measure, scalings of it, and restriction as a cut-off of the kernel.
* `TauCeti.fredholmDet_restrict_smul`: dilations of the set, for an additive Haar measure.
* `TauCeti.hasSum_fredholmDet_of_norm_le_mul`, `TauCeti.tendsto_fredholmDet_of_norm_le_mul`:
  convergence of the series and continuity under a weighted bound, for σ-finite measures and
  countably generated filters.
* `TauCeti.tendsto_fredholmDet_restrict_of_norm_le_mul`: continuity in the domain under a weighted
  bound, for sets converging pointwise almost everywhere along a countably generated filter.

## References

* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, (3.1.6) and §3.4.1.
-/

public section

noncomputable section

open MeasureTheory Matrix Set Function Filter Topology
open scoped Pointwise

namespace TauCeti

variable {S 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace S]

/-- The **Fredholm determinant** `det(I - K)` of a kernel `K` with respect to a measure `μ`,
defined as Fredholm's series `∑ₙ (-1)ⁿ / n! ∫_{Sⁿ} det [K (xᵢ, xⱼ)] dμⁿ`. The series converges
when `μ` is finite and `K` is bounded on a set carrying `μ`
(`TauCeti.hasSum_fredholmDet`); the Fredholm determinant on a set `A` is
`fredholmDet K (μ.restrict A)`, the series of the integrals over `Aⁿ`
(`TauCeti.fredholmDet_restrict`). The series depends on the values of `K` on the diagonals, so it
is not determined by the integral operator of `K` on `L²(μ)`; for suitable kernels, for instance
continuous positive semidefinite kernels on a compact metric space with a finite Borel measure, it
is the determinant of that operator. -/
def fredholmDet (K : S → S → 𝕜) (μ : Measure S) : 𝕜 :=
  ∑' n : ℕ, (-1) ^ n / n.factorial *
    ∫ x : Fin n → S, ((Matrix.of K).submatrix x x).det ∂(Measure.pi fun _ ↦ μ)

theorem fredholmDet_def (K : S → S → 𝕜) (μ : Measure S) :
    fredholmDet K μ = ∑' n : ℕ, (-1) ^ n / n.factorial *
      ∫ x : Fin n → S, ((Matrix.of K).submatrix x x).det ∂(Measure.pi fun _ ↦ μ) :=
  (rfl)

/-- **The Fredholm determinant on a set.** With respect to `μ` restricted to `A`, Fredholm's
series is `∑ₙ (-1)ⁿ / n! ∫_{Aⁿ} det [K (xᵢ, xⱼ)] dμⁿ`. -/
theorem fredholmDet_restrict (K : S → S → 𝕜) (μ : Measure S) [SigmaFinite μ] (A : Set S) :
    fredholmDet K (μ.restrict A) = ∑' n : ℕ, (-1) ^ n / n.factorial *
      ∫ x in univ.pi fun _ : Fin n ↦ A, ((Matrix.of K).submatrix x x).det
        ∂(Measure.pi fun _ ↦ μ) := by
  simp only [fredholmDet_def, Measure.restrict_pi_pi]

private theorem summable_sqrt_mul_pow_div_factorial (a : ℝ) :
    Summable fun n : ℕ ↦ (√(n : ℝ) * a) ^ n / n.factorial := by
  simpa using Real.summable_pow_mul_sqrt_mul_pow_div_factorial 0 a

/-- The `0`-th term of the Fredholm series: the integral of the empty kernel determinant is `1`. -/
theorem integral_det_submatrix_fin_zero (K : S → S → 𝕜) (μ : Measure S) :
    ∫ x : Fin 0 → S, ((Matrix.of K).submatrix x x).det ∂(Measure.pi fun _ ↦ μ) = 1 := by
  rw [Measure.pi_of_empty]
  simp

/-- **Reindexing integrated kernel determinants.** The integral of a kernel determinant over the
points indexed by a finite type depends only on the number of points. -/
theorem integral_det_submatrix_equiv {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (e : ι ≃ κ) (K : S → S → 𝕜) (μ : Measure S) [SigmaFinite μ] :
    ∫ x : ι → S, ((Matrix.of K).submatrix x x).det ∂(Measure.pi fun _ ↦ μ) =
      ∫ x : κ → S, ((Matrix.of K).submatrix x x).det ∂(Measure.pi fun _ ↦ μ) := by
  rw [← (measurePreserving_piCongrLeft (fun _ : κ ↦ μ) e).integral_comp'
    fun x ↦ ((Matrix.of K).submatrix x x).det]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  beta_reduce
  rw [← Matrix.det_submatrix_equiv_self e]
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.of_apply, MeasurableEquiv.coe_piCongrLeft]
  rw [Equiv.piCongrLeft_apply_apply (fun _ ↦ S) e x i,
    Equiv.piCongrLeft_apply_apply (fun _ ↦ S) e x j]

variable {K : S → S → 𝕜} {μ : Measure S} {s : Set S} {c : ℝ}

/-- If `μ` is carried by `s` and `‖K x y‖ ≤ c` on `s × s`, then by Hadamard's inequality
`‖det [K (xᵢ, xⱼ)]‖ ≤ (√n * c) ^ n` for `μⁿ`-almost every `x`. -/
theorem ae_norm_det_submatrix_le (hs : ∀ᵐ x ∂μ, x ∈ s)
    (hK : ∀ x ∈ s, ∀ y ∈ s, ‖K x y‖ ≤ c) (n : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ μ),
      ‖((Matrix.of K).submatrix x x).det‖ ≤ (√(n : ℝ) * c) ^ n :=
  (Measure.ae_pi_of_ae (μ := fun _ : Fin n ↦ μ) fun _ ↦ hs).mono fun x hx ↦ by
    simpa using norm_det_le_sqrt_card_mul_pow (A := (Matrix.of K).submatrix x x)
      fun i j ↦ hK _ (hx i) _ (hx j)

/-- If the finite measure `μ` is carried by `s` and the measurable kernel `K` is bounded on
`s × s`, the kernel determinants `det [K (xᵢ, xⱼ)]` are integrable with respect to `μⁿ`. -/
theorem integrable_det_submatrix [IsFiniteMeasure μ] (hKm : Measurable (uncurry K))
    (hs : ∀ᵐ x ∂μ, x ∈ s) (hK : ∀ x ∈ s, ∀ y ∈ s, ‖K x y‖ ≤ c) (n : ℕ) :
    Integrable (fun x : Fin n → S ↦ ((Matrix.of K).submatrix x x).det)
      (Measure.pi fun _ ↦ μ) :=
  Integrable.of_bound (measurable_det_submatrix hKm).aestronglyMeasurable _
    (ae_norm_det_submatrix_le hs hK n)

/-- **Hadamard's bound for integrals of kernel determinants.** If the finite measure `μ` is
carried by `s` and `‖K x y‖ ≤ c` on `s × s`, then for every set `A` of `n`-tuples
`‖∫_A det [K (xᵢ, xⱼ)] dμⁿ‖ ≤ (√n * c) ^ n * μ(S) ^ n`. -/
theorem norm_setIntegral_det_submatrix_le [IsFiniteMeasure μ] (hs : ∀ᵐ x ∂μ, x ∈ s)
    (hK : ∀ x ∈ s, ∀ y ∈ s, ‖K x y‖ ≤ c) {n : ℕ} (A : Set (Fin n → S)) :
    ‖∫ x in A, ((Matrix.of K).submatrix x x).det ∂(Measure.pi fun _ ↦ μ)‖ ≤
      (√(n : ℝ) * c) ^ n * μ.real univ ^ n := by
  have hpi : (Measure.pi fun _ : Fin n ↦ μ).real univ = μ.real univ ^ n := by
    simp [measureReal_def, Measure.pi_univ]
  rw [← hpi]
  refine (norm_integral_le_of_norm_le_const
    (ae_restrict_of_ae (ae_norm_det_submatrix_le hs hK n))).trans ?_
  rw [measureReal_restrict_apply_univ]
  rcases le_or_gt 0 ((√(n : ℝ) * c) ^ n) with hc | hc
  · exact mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ A)) hc
  -- A negative bound on the norms of the determinants forces `μⁿ = 0`.
  have h0 : Measure.pi (fun _ : Fin n ↦ μ) = 0 := by
    rw [← ae_eq_bot, ← eventually_false_iff_eq_bot]
    exact (ae_norm_det_submatrix_le hs hK n).mono fun x hx ↦
      ((norm_nonneg _).trans hx).not_gt hc
  simp [h0]

/-- **Hadamard's bound for the Fredholm terms.** If the finite measure `μ` is carried by `s` and
`‖K x y‖ ≤ c` on `s × s`, then `‖∫_{Sⁿ} det [K (xᵢ, xⱼ)] dμⁿ‖ ≤ (√n * c) ^ n * μ(S) ^ n`. -/
theorem norm_integral_det_submatrix_le [IsFiniteMeasure μ] (hs : ∀ᵐ x ∂μ, x ∈ s)
    (hK : ∀ x ∈ s, ∀ y ∈ s, ‖K x y‖ ≤ c) (n : ℕ) :
    ‖∫ x : Fin n → S, ((Matrix.of K).submatrix x x).det ∂(Measure.pi fun _ ↦ μ)‖ ≤
      (√(n : ℝ) * c) ^ n * μ.real univ ^ n := by
  simpa using norm_setIntegral_det_submatrix_le hs hK (n := n) univ

/-- The `n`-th term of the Fredholm series is at most `(√n * (c * μ(S))) ^ n / n!`. -/
private theorem norm_fredholm_term_le [IsFiniteMeasure μ] (hs : ∀ᵐ x ∂μ, x ∈ s)
    (hK : ∀ x ∈ s, ∀ y ∈ s, ‖K x y‖ ≤ c) (n : ℕ) :
    ‖(-1 : 𝕜) ^ n / n.factorial *
        ∫ x : Fin n → S, ((Matrix.of K).submatrix x x).det ∂(Measure.pi fun _ ↦ μ)‖ ≤
      (√(n : ℝ) * (c * μ.real univ)) ^ n / n.factorial := by
  simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, RCLike.norm_natCast,
    one_div_mul_eq_div]
  gcongr
  exact (norm_integral_det_submatrix_le hs hK n).trans_eq (by ring)

/-- **Convergence of the Fredholm series.** If the finite measure `μ` is carried by a set `s` on
which `K` is bounded, the Fredholm series of `K` converges to `fredholmDet K μ`. -/
theorem hasSum_fredholmDet [IsFiniteMeasure μ] (hs : ∀ᵐ x ∂μ, x ∈ s)
    (hK : ∀ x ∈ s, ∀ y ∈ s, ‖K x y‖ ≤ c) :
    HasSum (fun n : ℕ ↦ (-1 : 𝕜) ^ n / n.factorial *
      ∫ x : Fin n → S, ((Matrix.of K).submatrix x x).det ∂(Measure.pi fun _ ↦ μ))
      (fredholmDet K μ) :=
  ((summable_sqrt_mul_pow_div_factorial (c * μ.real univ)).of_norm_bounded
    (norm_fredholm_term_le hs hK)).hasSum

/-- **Convergence of the Fredholm series on a set.** If `μ` restricted to `A` is finite and
carried by a set `s` on which `K` is bounded, the series of the integrals over `Aⁿ` converges to
`fredholmDet K (μ.restrict A)`. -/
theorem hasSum_fredholmDet_restrict [SigmaFinite μ] {A : Set S} [IsFiniteMeasure (μ.restrict A)]
    (hs : ∀ᵐ x ∂μ.restrict A, x ∈ s) (hK : ∀ x ∈ s, ∀ y ∈ s, ‖K x y‖ ≤ c) :
    HasSum (fun n : ℕ ↦ (-1 : 𝕜) ^ n / n.factorial *
      ∫ x in univ.pi fun _ : Fin n ↦ A, ((Matrix.of K).submatrix x x).det
        ∂(Measure.pi fun _ ↦ μ))
      (fredholmDet K (μ.restrict A)) := by
  simpa only [Measure.restrict_pi_pi] using hasSum_fredholmDet hs hK

/-- **Hadamard's bound for the Fredholm determinant.** If the finite measure `μ` is carried by `s`
and `‖K x y‖ ≤ c` on `s × s`, then `‖det(I - K)‖ ≤ ∑ₙ (√n * c * μ(S)) ^ n / n!`. -/
theorem norm_fredholmDet_le [IsFiniteMeasure μ] (hs : ∀ᵐ x ∂μ, x ∈ s)
    (hK : ∀ x ∈ s, ∀ y ∈ s, ‖K x y‖ ≤ c) :
    ‖fredholmDet K μ‖ ≤ ∑' n : ℕ, (√(n : ℝ) * (c * μ.real univ)) ^ n / n.factorial :=
  tsum_of_norm_bounded (summable_sqrt_mul_pow_div_factorial _).hasSum
    (norm_fredholm_term_le hs hK)

/-- The Lipschitz constants of the Fredholm series are summable: by `√n ≤ √n * (|c| + 1)`, the
`n`-th one is at most `n * (√n * ((|c| + 1) * m)) ^ n / n!`. -/
private theorem summable_lipschitz_const (c : ℝ) {m : ℝ} (hm : 0 ≤ m) :
    Summable fun n : ℕ ↦ n * (√(n : ℝ) * c) ^ (n - 1) * √(n : ℝ) * m ^ n / n.factorial := by
  refine (Real.summable_pow_mul_sqrt_mul_pow_div_factorial 1 ((|c| + 1) * m)).of_norm_bounded
    fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hsq : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
  simp only [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, Nat.abs_cast, abs_of_nonneg hsq,
    abs_of_nonneg hm, pow_one]
  gcongr ?_ / _
  calc (n : ℝ) * (√(n : ℝ) * |c|) ^ (n - 1) * √(n : ℝ) * m ^ n
      ≤ n * (√(n : ℝ) * (|c| + 1)) ^ (n - 1) * (√(n : ℝ) * (|c| + 1)) * m ^ n := by
        gcongr
        · linarith
        · exact le_mul_of_one_le_right hsq (by linarith [abs_nonneg c])
    _ = n * (√(n : ℝ) * ((|c| + 1) * m)) ^ n := by
        rw [mul_assoc (n : ℝ), ← pow_succ, Nat.sub_add_cancel hn, mul_assoc, ← mul_pow]
        ring

/-- The `n`-th terms of the Fredholm series of two kernels that are bounded by `c` on `s × s` and
differ there by at most `ε` differ by at most `n * (√n * c) ^ (n - 1) * √n * μ(S) ^ n / n! * ε`. -/
private theorem norm_fredholm_term_sub_le [IsFiniteMeasure μ] {L : S → S → 𝕜}
    (hKm : Measurable (uncurry K)) (hLm : Measurable (uncurry L)) (hs : ∀ᵐ x ∂μ, x ∈ s)
    (hK : ∀ x ∈ s, ∀ y ∈ s, ‖K x y‖ ≤ c) (hL : ∀ x ∈ s, ∀ y ∈ s, ‖L x y‖ ≤ c) {ε : ℝ}
    (hKL : ∀ x ∈ s, ∀ y ∈ s, ‖K x y - L x y‖ ≤ ε) (n : ℕ) :
    ‖(-1 : 𝕜) ^ n / n.factorial *
        ∫ x : Fin n → S, ((Matrix.of K).submatrix x x).det ∂(Measure.pi fun _ ↦ μ) -
      (-1 : 𝕜) ^ n / n.factorial *
        ∫ x : Fin n → S, ((Matrix.of L).submatrix x x).det ∂(Measure.pi fun _ ↦ μ)‖ ≤
      n * (√(n : ℝ) * c) ^ (n - 1) * √(n : ℝ) * μ.real univ ^ n / n.factorial * ε := by
  rw [← mul_sub, ← integral_sub (integrable_det_submatrix hKm hs hK n)
    (integrable_det_submatrix hLm hs hL n), norm_mul, norm_div,
    norm_pow, norm_neg, norm_one, one_pow, RCLike.norm_natCast]
  -- The determinants differ by at most `n * (√n * c) ^ (n - 1) * (√n * ε)` on `sⁿ`.
  have hbound : ‖∫ x, (((Matrix.of K).submatrix x x).det -
      ((Matrix.of L).submatrix x x).det) ∂(Measure.pi fun _ : Fin n ↦ μ)‖ ≤
      n * (√(n : ℝ) * c) ^ (n - 1) * (√(n : ℝ) * ε) * μ.real univ ^ n := by
    refine (norm_integral_le_of_norm_le_const (C := n * (√(n : ℝ) * c) ^ (n - 1) *
      (√(n : ℝ) * ε)) ((Measure.ae_pi_of_ae (μ := fun _ : Fin n ↦ μ) fun _ ↦ hs).mono
        fun x hx ↦ ?_)).trans_eq (by simp [measureReal_def, Measure.pi_univ])
    simpa using norm_det_sub_det_le_sqrt_card (A := (Matrix.of K).submatrix x x)
      (B := (Matrix.of L).submatrix x x) (fun i j ↦ hK _ (hx i) _ (hx j))
      (fun i j ↦ hL _ (hx i) _ (hx j)) (fun i j ↦ hKL _ (hx i) _ (hx j))
  calc 1 / (n.factorial : ℝ) * ‖∫ x, (((Matrix.of K).submatrix x x).det -
        ((Matrix.of L).submatrix x x).det) ∂(Measure.pi fun _ ↦ μ)‖
      ≤ 1 / n.factorial * (n * (√(n : ℝ) * c) ^ (n - 1) * (√(n : ℝ) * ε) *
        μ.real univ ^ n) := by gcongr
    _ = _ := by ring

/-- **The Fredholm determinant is Lipschitz in the kernel** (AGZ §3.4.1). If the finite
measure `μ` is carried by `s`, the measurable kernels `K` and `L` are bounded by `c` on `s × s`
and differ there by at most `ε`, then
`‖det(I - K) - det(I - L)‖ ≤ (∑ₙ n * (√n * c) ^ (n - 1) * √n * μ(S) ^ n / n!) * ε`; the series
converges. -/
theorem norm_fredholmDet_sub_le [IsFiniteMeasure μ] {L : S → S → 𝕜}
    (hKm : Measurable (uncurry K)) (hLm : Measurable (uncurry L)) (hs : ∀ᵐ x ∂μ, x ∈ s)
    (hK : ∀ x ∈ s, ∀ y ∈ s, ‖K x y‖ ≤ c) (hL : ∀ x ∈ s, ∀ y ∈ s, ‖L x y‖ ≤ c) {ε : ℝ}
    (hKL : ∀ x ∈ s, ∀ y ∈ s, ‖K x y - L x y‖ ≤ ε) :
    ‖fredholmDet K μ - fredholmDet L μ‖ ≤
      (∑' n : ℕ, n * (√(n : ℝ) * c) ^ (n - 1) * √(n : ℝ) * μ.real univ ^ n / n.factorial) *
        ε := by
  rw [fredholmDet_def, fredholmDet_def,
    ← (hasSum_fredholmDet hs hK).summable.tsum_sub (hasSum_fredholmDet hs hL).summable,
    ← tsum_mul_right]
  exact tsum_of_norm_bounded ((summable_lipschitz_const c measureReal_nonneg).mul_right ε).hasSum
    (norm_fredholm_term_sub_le hKm hLm hs hK hL hKL)

/-- **Dominated convergence for integrals of kernel determinants.** Let the finite measure `μ` be
carried by `s`, and let measurable kernels `Kᵢ` be eventually bounded by `c` on `s × s` and
converge pointwise on `s × s` to `K`. Then for every set `A` of `n`-tuples,
`∫_A det [Kᵢ (xₐ, x_b)] dμⁿ → ∫_A det [K (xₐ, x_b)] dμⁿ`. -/
theorem tendsto_setIntegral_det_submatrix {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    [IsFiniteMeasure μ] {Kᵢ : ι → S → S → 𝕜} (hs : ∀ᵐ x ∂μ, x ∈ s)
    (hm : ∀ᶠ i in l, Measurable (uncurry (Kᵢ i)))
    (hb : ∀ᶠ i in l, ∀ x ∈ s, ∀ y ∈ s, ‖Kᵢ i x y‖ ≤ c)
    (hlim : ∀ x ∈ s, ∀ y ∈ s, Tendsto (fun i ↦ Kᵢ i x y) l (𝓝 (K x y))) {n : ℕ}
    (A : Set (Fin n → S)) :
    Tendsto (fun i ↦ ∫ x in A, ((Matrix.of (Kᵢ i)).submatrix x x).det ∂(Measure.pi fun _ ↦ μ))
      l (𝓝 (∫ x in A, ((Matrix.of K).submatrix x x).det ∂(Measure.pi fun _ ↦ μ))) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (√(n : ℝ) * c) ^ n)
    (hm.mono fun i hi ↦ (measurable_det_submatrix hi).aestronglyMeasurable)
    (hb.mono fun i hi ↦ ae_restrict_of_ae (ae_norm_det_submatrix_le hs hi n)) (integrable_const _)
    (ae_restrict_of_ae ((Measure.ae_pi_of_ae (μ := fun _ : Fin n ↦ μ) fun _ ↦ hs).mono
      fun x hx ↦ ?_))
  refine (continuous_id.matrix_det.tendsto _).comp ?_
  exact tendsto_pi_nhds.2 fun a ↦ tendsto_pi_nhds.2 fun b ↦ hlim _ (hx a) _ (hx b)

/-- **Continuity of the Fredholm determinant under dominated convergence.** Let the finite
measure `μ` be carried by `s`, and let measurable kernels `Kᵢ` be eventually bounded by `c` on
`s × s` and converge pointwise on `s × s` to `K`. Then `det(I - Kᵢ) → det(I - K)`. -/
theorem tendsto_fredholmDet {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    [IsFiniteMeasure μ] {Kᵢ : ι → S → S → 𝕜} (hs : ∀ᵐ x ∂μ, x ∈ s)
    (hm : ∀ᶠ i in l, Measurable (uncurry (Kᵢ i)))
    (hb : ∀ᶠ i in l, ∀ x ∈ s, ∀ y ∈ s, ‖Kᵢ i x y‖ ≤ c)
    (hlim : ∀ x ∈ s, ∀ y ∈ s, Tendsto (fun i ↦ Kᵢ i x y) l (𝓝 (K x y))) :
    Tendsto (fun i ↦ fredholmDet (Kᵢ i) μ) l (𝓝 (fredholmDet K μ)) := by
  refine tendsto_tsum_of_dominated_convergence
    (summable_sqrt_mul_pow_div_factorial (c * μ.real univ)) (fun n ↦ ?_)
    (hb.mono fun i hi n ↦ norm_fredholm_term_le hs hi n)
  simpa only [Measure.restrict_univ] using
    (tendsto_setIntegral_det_submatrix hs hm hb hlim (n := n) univ).const_mul _

/-- **Continuity of the Fredholm determinant under uniform convergence.** If the finite measure
`μ` is carried by `s`, `K` is bounded on `s × s`, and measurable kernels `Kᵢ` converge to `K`
uniformly on `s × s`, then `det(I - Kᵢ) → det(I - K)`. -/
theorem _root_.TendstoUniformlyOn.tendsto_fredholmDet {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] [IsFiniteMeasure μ] {Kᵢ : ι → S → S → 𝕜}
    (h : TendstoUniformlyOn (fun i ↦ uncurry (Kᵢ i)) (uncurry K) l (s ×ˢ s))
    (hs : ∀ᵐ x ∂μ, x ∈ s) (hK : ∀ x ∈ s, ∀ y ∈ s, ‖K x y‖ ≤ c)
    (hm : ∀ᶠ i in l, Measurable (uncurry (Kᵢ i))) :
    Tendsto (fun i ↦ fredholmDet (Kᵢ i) μ) l (𝓝 (fredholmDet K μ)) := by
  refine TauCeti.tendsto_fredholmDet (c := c + 1) hs hm ?_
    fun x hx y hy ↦ h.tendsto_at (mk_mem_prod hx hy)
  exact (h.eventually_forall_norm_le_add_one fun _ hq ↦ hK _ hq.1 _ hq.2).mono
    fun i hi x hx y hy ↦ hi (x, y) (mk_mem_prod hx hy)

/-- **Gauge invariance.** A gauge change `h x * K x y * (h y)⁻¹` by a nowhere-vanishing `h` leaves
the Fredholm determinant unchanged. -/
theorem fredholmDet_gauge (K : S → S → 𝕜) {h : S → 𝕜} (hh : ∀ y, h y ≠ 0) (μ : Measure S) :
    fredholmDet (fun y z ↦ h y * K y z * (h z)⁻¹) μ = fredholmDet K μ := by
  simp only [fredholmDet_def, det_submatrix_gauge K hh]

/-- The Fredholm determinant depends only on the values of the kernel on a set carrying the
measure. -/
theorem fredholmDet_congr {L : S → S → 𝕜} (hs : ∀ᵐ x ∂μ, x ∈ s)
    (hKL : ∀ x ∈ s, ∀ y ∈ s, K x y = L x y) : fredholmDet K μ = fredholmDet L μ := by
  simp only [fredholmDet_def]
  refine tsum_congr fun n ↦ congrArg _ (integral_congr_ae
    ((Measure.ae_pi_of_ae (μ := fun _ : Fin n ↦ μ) fun _ ↦ hs).mono fun x hx ↦ ?_))
  simp only
  congr 1
  ext i j
  exact hKL _ (hx i) _ (hx j)

/-- The Fredholm determinant with respect to the zero measure is `1`. -/
@[simp]
theorem fredholmDet_zero_measure (K : S → S → 𝕜) : fredholmDet K (0 : Measure S) = 1 := by
  rw [fredholmDet_def, tsum_eq_single 0 fun n hn ↦ ?_]
  · rw [integral_det_submatrix_fin_zero]
    simp
  · have : (Measure.pi fun _ : Fin n ↦ (0 : Measure S)) = 0 := by
      rw [← Measure.measure_univ_eq_zero, Measure.pi_univ]
      simp [hn]
    simp [this]

/-- **Rank-one kernels.** The rank-one matrix `Matrix.vecMulVec φ ψ`, read as the kernel
`(x, y) ↦ φ x * ψ y`, has vanishing kernel determinants of every size `n ≥ 2`, so its Fredholm
determinant is `1 - ∫ φ ψ dμ`. -/
theorem fredholmDet_vecMulVec (φ ψ : S → 𝕜) (μ : Measure S) :
    fredholmDet (fun x y ↦ vecMulVec φ ψ x y) μ = 1 - ∫ x, φ x * ψ x ∂μ := by
  have hdet (n : ℕ) (hn : 2 ≤ n) (x : Fin n → S) :
      ((Matrix.of fun x y ↦ vecMulVec φ ψ x y).submatrix x x).det = 0 := by
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
    have : (Matrix.of fun x y ↦ vecMulVec φ ψ x y).submatrix x x =
        vecMulVec (φ ∘ x) (ψ ∘ x) := by
      ext i j
      simp [vecMulVec_apply]
    rw [this, det_vecMulVec]
  rw [fredholmDet_def, tsum_eq_sum (s := Finset.range 2) fun n hn ↦ ?_]
  · have h1 : ∫ x : Fin 1 → S, ((Matrix.of fun x y ↦ vecMulVec φ ψ x y).submatrix x x).det
        ∂(Measure.pi fun _ ↦ μ) = ∫ x, φ x * ψ x ∂μ := by
      rw [← (measurePreserving_piUnique fun _ : Fin 1 ↦ μ).symm.integral_comp
        (MeasurableEquiv.measurableEmbedding _)]
      simp [det_unique, vecMulVec_apply]
    rw [Finset.sum_range_succ, Finset.sum_range_one, integral_det_submatrix_fin_zero, h1]
    simp [sub_eq_add_neg]
  · have h2 : 2 ≤ n := by simp at hn; omega
    simp [hdet n h2]

/-- **Fredholm determinants of rank-one kernels on windows.** If `‖φ‖²` is integrable on the
measurable windows `B j`, then for the rank-one kernel `r φ(x) conj(φ(y))` and every `z`,
`det(I + K M_g) = 1 + ∑ⱼ (r ∫_{B j} ‖φ‖² dμ) (z j - 1)`, `g = ∑ⱼ (z j - 1) 1_{B j}`, with respect to
`μ` restricted to `⋃ⱼ B j`. -/
theorem fredholmDet_neg_mul_mul_conj_mul_sum_indicator {m : ℕ} {B : Fin m → Set S} {φ : S → 𝕜}
    (hB : ∀ j, MeasurableSet (B j)) (hφ : ∀ j, IntegrableOn (fun x ↦ ‖φ x‖ ^ 2) (B j) μ) (r : ℝ)
    (z : Fin m → 𝕜) :
    fredholmDet (fun x y ↦ -((r : 𝕜) * (φ x * (starRingEnd 𝕜) (φ y)) *
      ∑ j, (B j).indicator (fun _ ↦ z j - 1) y)) (μ.restrict (⋃ j, B j)) =
      1 + ∑ j, ((r * ∫ x in B j, ‖φ x‖ ^ 2 ∂μ : ℝ) : 𝕜) * (z j - 1) := by
  have hK : (fun x y ↦ -((r : 𝕜) * (φ x * (starRingEnd 𝕜) (φ y)) *
      ∑ j, (B j).indicator (fun _ ↦ z j - 1) y)) = fun x y ↦ Matrix.vecMulVec
        (fun x ↦ (r : 𝕜) * φ x)
        (fun y ↦ -((starRingEnd 𝕜) (φ y) * ∑ j, (B j).indicator (fun _ ↦ z j - 1) y)) x y := by
    funext x y
    rw [Matrix.vecMulVec_apply]
    ring
  -- Pointwise, the integrand of the rank-one formula is a sum over the windows.
  have hpt (x : S) : (r : 𝕜) * φ x *
      -((starRingEnd 𝕜) (φ x) * ∑ j, (B j).indicator (fun _ ↦ z j - 1) x) =
      -∑ j, (B j).indicator (fun x ↦ (r : 𝕜) * (z j - 1) * ((‖φ x‖ ^ 2 : ℝ) : 𝕜)) x := by
    simp only [mul_neg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hx : x ∈ B j
    · rw [indicator_of_mem hx, indicator_of_mem hx, RCLike.ofReal_pow, ← RCLike.mul_conj]
      ring
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero, mul_zero]
  rw [hK, fredholmDet_vecMulVec, sub_eq_add_neg, ← integral_neg]
  simp_rw [hpt, neg_neg]
  rw [integral_finsetSum _ fun j _ ↦
    (IntegrableOn.integrable_indicator (((hφ j).ofReal (𝕜 := 𝕜)).const_mul _) (hB j)).restrict]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [setIntegral_indicator (hB j), inter_eq_right.2 (subset_iUnion B j), integral_const_mul,
    integral_ofReal]
  push_cast
  ring

/-- The Fredholm determinant of the zero kernel is `1`. -/
@[simp]
theorem fredholmDet_zero (μ : Measure S) : fredholmDet (0 : S → S → 𝕜) μ = 1 := by
  have := fredholmDet_vecMulVec (0 : S → 𝕜) 0 μ
  simp only [zero_vecMulVec, Pi.zero_apply, mul_zero, integral_zero, sub_zero] at this
  exact this

/-! ### Change of reference measure and weighted bounds -/

section Weighted

open scoped NNReal ENNReal

/-- **Change of variables in the Fredholm determinant.** The Fredholm determinant of `K` with
respect to the image of `μ` under a measurable embedding `e` is that of `K (e x) (e y)` with respect
to `μ`. In particular `e` can be a measurable equivalence, or the inclusion of a measurable set. -/
theorem fredholmDet_map {T : Type*} [MeasurableSpace T] (K : T → T → 𝕜) (μ : Measure S)
    [SigmaFinite μ] {e : S → T} (he : MeasurableEmbedding e) :
    fredholmDet K (μ.map e) = fredholmDet (fun x y ↦ K (e x) (e y)) μ := by
  -- The proof follows that of `TauCeti.fredholmPfaffian_map`, with determinants for Pfaffians.
  rw [fredholmDet_def, fredholmDet_def]
  refine tsum_congr fun n ↦ congrArg _ ?_
  have := he.sigmaFinite_map (μ := μ)
  have hn : MeasurableEmbedding fun (x : Fin n → S) i ↦ e (x i) :=
    .piMap (fun _ ↦ he) (Set.to_countable _)
  rw [← Measure.pi_map_pi fun _ ↦ he.measurable.aemeasurable, hn.integral_map]
  refine integral_congr_ae (.of_forall fun x ↦ congrArg Matrix.det (Matrix.ext fun i j ↦ ?_))
  simp only [Matrix.submatrix_apply, Matrix.of_apply]

/-- **Change of reference measure for kernel determinants.** For a density `f ≥ 0` and a finite
index type `ι`, the kernel determinants of `K` integrate against `(f μ)^ι` as those of the
weighted kernel `√(f x) * K x y * √(f y)` integrate against `μ^ι`. -/
theorem integral_det_submatrix_withDensity [SigmaFinite μ] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {f : S → ℝ≥0} (hf : AEMeasurable f μ) (K : S → S → 𝕜) :
    ∫ x : ι → S, ((Matrix.of K).submatrix x x).det
        ∂(Measure.pi fun _ ↦ μ.withDensity fun x ↦ (f x : ℝ≥0∞)) =
      ∫ x : ι → S, ((Matrix.of fun y z ↦ ((NNReal.sqrt (f y) : ℝ) : 𝕜) * K y z *
        ((NNReal.sqrt (f z) : ℝ) : 𝕜)).submatrix x x).det ∂(Measure.pi fun _ ↦ μ) := by
  have hm : AEMeasurable (fun x : ι → S ↦ ∏ i, f (x i)) (Measure.pi fun _ ↦ μ) :=
    Finset.aemeasurable_fun_prod _ fun i _ ↦ hf.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_eval (fun _ : ι ↦ μ) i)
  rw [pi_withDensity₀ (fun _ : ι ↦ μ) fun _ ↦ hf.coe_nnreal_ennreal]
  simp_rw [← ENNReal.ofNNReal_finsetProd]
  rw [integral_withDensity_eq_integral_smul₀ hm]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [det_submatrix_sqrt_mul_mul_sqrt, NNReal.smul_def, RCLike.real_smul_eq_coe_mul,
    NNReal.coe_prod, RCLike.ofReal_prod]

/-- **Change of reference measure for Fredholm determinants.** For a density `f ≥ 0`, the
Fredholm determinant of `K` with respect to `f μ` is that of the weighted kernel
`√(f x) * K x y * √(f y)` with respect to `μ`. -/
theorem fredholmDet_withDensity [SigmaFinite μ] {f : S → ℝ≥0} (hf : AEMeasurable f μ)
    (K : S → S → 𝕜) :
    fredholmDet K (μ.withDensity fun x ↦ (f x : ℝ≥0∞)) = fredholmDet
      (fun y z ↦ ((NNReal.sqrt (f y) : ℝ) : 𝕜) * K y z * ((NNReal.sqrt (f z) : ℝ) : 𝕜)) μ := by
  simp only [fredholmDet_def, integral_det_submatrix_withDensity hf]

/-- **Scalings of the reference measure.** The Fredholm determinant of `K` with respect to `r μ` is
that of `r K` with respect to `μ`. -/
theorem fredholmDet_smul_measure (K : S → S → 𝕜) (μ : Measure S) [SigmaFinite μ] (r : ℝ≥0) :
    fredholmDet K (r • μ) = fredholmDet (fun x y ↦ ((r : ℝ) : 𝕜) * K x y) μ := by
  have h := fredholmDet_withDensity (μ := μ) (f := fun _ ↦ r) aemeasurable_const K
  simp only [withDensity_const, mul_right_comm _ (K _ _), ← RCLike.ofReal_mul, ← NNReal.coe_mul,
    NNReal.mul_self_sqrt] at h
  rwa [ENNReal.smul_def]

/-- **Dilations in the Fredholm determinant.** For an additive Haar measure on a space of dimension
`d`, the Fredholm determinant of `K` on the dilated set `h A` is that of the rescaled kernel
`|h| ^ d * K (h x) (h y)` on `A`. -/
theorem fredholmDet_restrict_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (K : E → E → 𝕜) (μ : Measure E)
    [μ.IsAddHaarMeasure] (h : ℝ) (A : Set E) :
    fredholmDet K (μ.restrict (h • A)) = fredholmDet
      (fun x y ↦ ((|h| ^ Module.finrank ℝ E : ℝ) : 𝕜) * K (h • x) (h • y)) (μ.restrict A) := by
  rcases eq_or_ne h 0 with rfl | hh
  · -- On a space with one point the dilation by `0` is the identity; otherwise both sides are `1`.
    rcases subsingleton_or_nontrivial E with hE | hE
    · have hA : (0 : ℝ) • A = A := by
        ext x
        simp only [mem_smul_set, Subsingleton.elim _ x, and_true]
        exact ⟨fun ⟨y, hy⟩ ↦ Subsingleton.elim y x ▸ hy, fun hx ↦ ⟨x, hx⟩⟩
      rw [hA]
      congr 1
      ext x y
      rw [Subsingleton.elim ((0 : ℝ) • x) x, Subsingleton.elim ((0 : ℝ) • y) y]
      simp [Module.finrank_zero_of_subsingleton]
    · have hK : (fun x y : E ↦ ((|(0 : ℝ)| ^ Module.finrank ℝ E : ℝ) : 𝕜) *
          K ((0 : ℝ) • x) ((0 : ℝ) • y)) = 0 := by
        ext x y
        simp [Module.finrank_pos.ne']
      rw [Measure.restrict_eq_zero.2 (measure_mono_null (zero_smul_set_subset A)
        (by rw [← singleton_zero]; exact measure_singleton _)), hK, fredholmDet_zero,
        fredholmDet_zero_measure]
  have he : MeasurableEmbedding (h • · : E → E) := measurableEmbedding_const_smul₀ hh
  have hpre : (h • · : E → E) ⁻¹' (h • A) = A := by rw [preimage_smul₀ hh, inv_smul_smul₀ hh]
  have hμ : μ.restrict (h • A) =
      (‖h‖₊ ^ Module.finrank ℝ E) • (μ.restrict A).map (h • ·) := by
    have hr := he.restrict_map μ (h • A)
    rw [hpre, Measure.map_addHaar_smul μ hh, Measure.restrict_smul] at hr
    have h1 : ((‖h‖₊ ^ Module.finrank ℝ E : ℝ≥0) : ℝ≥0∞) *
        ENNReal.ofReal |(h ^ Module.finrank ℝ E)⁻¹| = 1 := by
      rw [← Real.eNorm_eq_ofReal_abs, ← nnNorm_pow, ← eNorm_eq_nnNorm, ← eNorm_mul,
        mul_inv_cancel₀ (pow_ne_zero _ hh), eNorm_one]
    rw [← hr, ENNReal.smul_def, smul_smul, h1, one_smul]
  have := he.sigmaFinite_map (μ := μ.restrict A)
  rw [hμ, fredholmDet_smul_measure, fredholmDet_map _ _ he]
  simp only [NNReal.coe_pow, coe_nnNorm, Real.norm_eq_abs]

/-- **The Fredholm determinant on a set as a cut-off kernel.** For a measurable set `A`, the
Fredholm determinant of `K` with respect to `μ` restricted to `A` is that of the kernel
`1_A(x) K(x, y) 1_A(y)` with respect to `μ`. -/
theorem fredholmDet_restrict_eq_indicator [SigmaFinite μ] (K : S → S → 𝕜) {A : Set S}
    (hA : MeasurableSet A) :
    fredholmDet K (μ.restrict A) =
      fredholmDet (fun y z ↦ A.indicator 1 y * K y z * A.indicator 1 z) μ := by
  have h : μ.restrict A = μ.withDensity fun x ↦ ((A.indicator 1 x : ℝ≥0) : ℝ≥0∞) := by
    simp only [ENNReal.coe_indicator, Pi.one_apply, ENNReal.coe_one, ← Pi.one_def]
    exact (withDensity_indicator_one hA).symm
  have hsq (y : S) : ((NNReal.sqrt (A.indicator 1 y) : ℝ) : 𝕜) = A.indicator 1 y := by
    simpa only [NNReal.sqrt_one, NNReal.coe_one, RCLike.ofReal_one, ← Pi.one_def] using
      congr_fun (comp_indicator_const (s := A) (1 : ℝ≥0) (fun t ↦ ((NNReal.sqrt t : ℝ) : 𝕜))
        (by simp)) y
  rw [h, fredholmDet_withDensity (measurable_one.indicator hA).aemeasurable]
  simp only [hsq]

variable {w : S → ℝ≥0}

/-- Under a weighted bound `‖K x y‖ ≤ c * w x * w y` on a set carrying `μ`, the kernel
determinants of `K` integrate against `μⁿ` as those of `K x y / (w x * w y)` integrate against
`(w² μ)ⁿ`. -/
private theorem integral_det_submatrix_div_withDensity [SigmaFinite μ] (hw : AEMeasurable w μ)
    (hs : ∀ᵐ x ∂μ, x ∈ s) (hK : ∀ x ∈ s, ∀ y ∈ s, ‖K x y‖ ≤ c * w x * w y) (n : ℕ) :
    ∫ x : Fin n → S, ((Matrix.of fun y z ↦ K y z / (((w y : ℝ) : 𝕜) * ((w z : ℝ) : 𝕜))).submatrix
        x x).det ∂(Measure.pi fun _ ↦ μ.withDensity fun x ↦ ((w x ^ 2 : ℝ≥0) : ℝ≥0∞)) =
      ∫ x : Fin n → S, ((Matrix.of K).submatrix x x).det ∂(Measure.pi fun _ ↦ μ) := by
  rw [integral_det_submatrix_withDensity (hw.pow_const 2)]
  refine integral_congr_ae ((Measure.ae_pi_of_ae (μ := fun _ : Fin n ↦ μ) fun _ ↦ hs).mono
    fun x hx ↦ ?_)
  simp only [NNReal.sqrt_sq]
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.of_apply]
  exact RCLike.mul_div_mul_mul_cancel_of_norm_le (hK _ (hx i) _ (hx j))

/-- Under a weighted bound, the Fredholm determinant of `K` with respect to `μ` is that of
`K x y / (w x * w y)` with respect to `w² μ`. -/
private theorem fredholmDet_div_withDensity [SigmaFinite μ] (hw : AEMeasurable w μ)
    (hs : ∀ᵐ x ∂μ, x ∈ s) (hK : ∀ x ∈ s, ∀ y ∈ s, ‖K x y‖ ≤ c * w x * w y) :
    fredholmDet (fun y z ↦ K y z / (((w y : ℝ) : 𝕜) * ((w z : ℝ) : 𝕜)))
      (μ.withDensity fun x ↦ ((w x ^ 2 : ℝ≥0) : ℝ≥0∞)) = fredholmDet K μ := by
  simp only [fredholmDet_def, integral_det_submatrix_div_withDensity hw hs hK]

/-- **Convergence of the Fredholm series under a weighted bound.** Let `μ` be σ-finite and
carried by `s`, and let `‖K x y‖ ≤ c * w x * w y` on `s × s` for a weight `w ≥ 0` with
`∫ w² dμ < ∞`. Then the Fredholm series of `K` converges to `fredholmDet K μ`, even when `μ` is
infinite. -/
theorem hasSum_fredholmDet_of_norm_le_mul [SigmaFinite μ] (hw : AEMeasurable w μ)
    (hw2 : ∫⁻ x, (w x : ℝ≥0∞) ^ 2 ∂μ ≠ ∞) (hs : ∀ᵐ x ∂μ, x ∈ s)
    (hK : ∀ x ∈ s, ∀ y ∈ s, ‖K x y‖ ≤ c * w x * w y) :
    HasSum (fun n : ℕ ↦ (-1 : 𝕜) ^ n / n.factorial *
      ∫ x : Fin n → S, ((Matrix.of K).submatrix x x).det ∂(Measure.pi fun _ ↦ μ))
      (fredholmDet K μ) := by
  have : IsFiniteMeasure (μ.withDensity fun x ↦ ((w x ^ 2 : ℝ≥0) : ℝ≥0∞)) :=
    isFiniteMeasure_withDensity (by simpa only [ENNReal.coe_pow] using hw2)
  have h := hasSum_fredholmDet (K := fun y z ↦ K y z / (((w y : ℝ) : 𝕜) * ((w z : ℝ) : 𝕜)))
    (μ := μ.withDensity fun x ↦ ((w x ^ 2 : ℝ≥0) : ℝ≥0∞))
    ((withDensity_absolutelyContinuous μ _).ae_le hs) fun x hx y hy ↦
      RCLike.norm_div_mul_le_abs_of_norm_le (hK x hx y hy)
  simpa only [integral_det_submatrix_div_withDensity hw hs hK,
    fredholmDet_div_withDensity hw hs hK] using h

/-- **Continuity of the Fredholm determinant under weighted domination.** Let `μ` be σ-finite
and carried by `s`, let `w ≥ 0` be almost everywhere measurable with `∫ w² dμ < ∞`, and let
measurable kernels `Kᵢ`, indexed along a countably generated filter, satisfy eventually
`‖Kᵢ x y‖ ≤ c * w x * w y` on `s × s` and converge pointwise on `s × s` to `K`. Then
`det(I - Kᵢ) → det(I - K)`. -/
theorem tendsto_fredholmDet_of_norm_le_mul {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    [SigmaFinite μ] {Kᵢ : ι → S → S → 𝕜} (hw : AEMeasurable w μ)
    (hw2 : ∫⁻ x, (w x : ℝ≥0∞) ^ 2 ∂μ ≠ ∞) (hs : ∀ᵐ x ∂μ, x ∈ s)
    (hm : ∀ᶠ i in l, Measurable (uncurry (Kᵢ i)))
    (hb : ∀ᶠ i in l, ∀ x ∈ s, ∀ y ∈ s, ‖Kᵢ i x y‖ ≤ c * w x * w y)
    (hlim : ∀ x ∈ s, ∀ y ∈ s, Tendsto (fun i ↦ Kᵢ i x y) l (𝓝 (K x y))) :
    Tendsto (fun i ↦ fredholmDet (Kᵢ i) μ) l (𝓝 (fredholmDet K μ)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  -- Replace `w` by a measurable modification `w'`, and `s` by the set where the two agree.
  obtain ⟨w', hw'm, hww'⟩ := hw
  have hs' : ∀ᵐ x ∂μ, x ∈ {x | x ∈ s ∧ w x = w' x} := hs.and hww'
  have hb' : ∀ᶠ i in l, ∀ x ∈ {x | x ∈ s ∧ w x = w' x}, ∀ y ∈ {x | x ∈ s ∧ w x = w' x},
      ‖Kᵢ i x y‖ ≤ c * w' x * w' y :=
    hb.mono fun i hi x hx y hy ↦ by
      rw [← hx.2, ← hy.2]
      exact hi x hx.1 y hy.1
  have hK : ∀ x ∈ {x | x ∈ s ∧ w x = w' x}, ∀ y ∈ {x | x ∈ s ∧ w x = w' x},
      ‖K x y‖ ≤ c * w' x * w' y := fun x hx y hy ↦
    le_of_tendsto (hlim x hx.1 y hy.1).norm (hb'.mono fun i hi ↦ hi x hx y hy)
  have hw2' : ∫⁻ x, (w' x : ℝ≥0∞) ^ 2 ∂μ ≠ ∞ := by
    rwa [← lintegral_congr_ae (f := fun x ↦ (w x : ℝ≥0∞) ^ 2) (g := fun x ↦ (w' x : ℝ≥0∞) ^ 2)
      (hww'.mono fun x hx ↦ by simp only [hx])]
  have : IsFiniteMeasure (μ.withDensity fun x ↦ ((w' x ^ 2 : ℝ≥0) : ℝ≥0∞)) :=
    isFiniteMeasure_withDensity (by simpa only [ENNReal.coe_pow] using hw2')
  have hwm : Measurable fun p : S × S ↦ ((w' p.1 : ℝ) : 𝕜) * ((w' p.2 : ℝ) : 𝕜) := by fun_prop
  rw [← fredholmDet_div_withDensity hw'm.aemeasurable hs' hK]
  refine (tendsto_fredholmDet (c := |c|)
    (Kᵢ := fun i y z ↦ Kᵢ i y z / (((w' y : ℝ) : 𝕜) * ((w' z : ℝ) : 𝕜)))
    ((withDensity_absolutelyContinuous μ _).ae_le hs') (hm.mono fun i hi ↦ hi.div hwm)
    (hb'.mono fun i hi x hx y hy ↦ RCLike.norm_div_mul_le_abs_of_norm_le (hi x hx y hy))
    fun x hx y hy ↦ (hlim x hx.1 y hy.1).div_const _).congr'
    (hb'.mono fun i hi ↦ fredholmDet_div_withDensity hw'm.aemeasurable hs' hi)

/-- **Continuity of the Fredholm determinant in the domain.** Let `μ` be σ-finite and carried by
`s`, and let `K` be measurable with `‖K x y‖ ≤ c * w x * w y` on `s × s` for an almost everywhere
measurable weight `w ≥ 0` with `∫ w² dμ < ∞`. If sets `Aᵢ`, measurable for `i` eventually along
a countably generated filter, converge to a measurable set `A` pointwise almost everywhere, in the
sense that for `μ`-almost every `x` eventually `x ∈ Aᵢ ↔ x ∈ A`, then `det(I - K)` on
`L²(Aᵢ, μ)` tends to `det(I - K)` on `L²(A, μ)`. -/
theorem tendsto_fredholmDet_restrict_of_norm_le_mul {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] [SigmaFinite μ] {A : ι → Set S} {A₀ : Set S}
    (hA : ∀ᶠ i in l, MeasurableSet (A i)) (hA₀ : MeasurableSet A₀) (hKm : Measurable (uncurry K))
    (hw : AEMeasurable w μ) (hw2 : ∫⁻ x, (w x : ℝ≥0∞) ^ 2 ∂μ ≠ ∞) (hs : ∀ᵐ x ∂μ, x ∈ s)
    (hK : ∀ x ∈ s, ∀ y ∈ s, ‖K x y‖ ≤ c * w x * w y)
    (hlim : ∀ᵐ x ∂μ, ∀ᶠ i in l, x ∈ A i ↔ x ∈ A₀) :
    Tendsto (fun i ↦ fredholmDet K (μ.restrict (A i))) l (𝓝 (fredholmDet K (μ.restrict A₀))) := by
  rw [fredholmDet_restrict_eq_indicator K hA₀]
  -- Off a null set, the cut-off kernels at `(x, y)` eventually agree with the limit one.
  refine (tendsto_fredholmDet_of_norm_le_mul (c := c)
    (Kᵢ := fun i y z ↦ (A i).indicator 1 y * K y z * (A i).indicator 1 z)
    (s := {x | x ∈ s ∧ ∀ᶠ i in l, x ∈ A i ↔ x ∈ A₀}) hw hw2 (hs.and hlim)
    (hA.mono fun i hAi ↦ ?_) (Eventually.of_forall fun i x hx y hy ↦ ?_)
    fun x hx y hy ↦ tendsto_const_nhds.congr' ?_).congr'
    (hA.mono fun i hAi ↦ (fredholmDet_restrict_eq_indicator K hAi).symm)
  · have hi : Measurable ((A i).indicator (1 : S → 𝕜)) := measurable_one.indicator hAi
    exact ((hi.comp measurable_fst).mul hKm).mul (hi.comp measurable_snd)
  · rw [mul_right_comm, ← indicator_prod_one, ← indicator_mul_const]
    exact (norm_indicator_le_norm_self _ _).trans
      (by simpa only [Pi.one_apply, one_mul] using hK x hx.1 y hy.1)
  · filter_upwards [hx.2, hy.2] with i hxi hyi
    rw [indicator_eq_indicator hxi rfl, indicator_eq_indicator hyi rfl]

end Weighted

end TauCeti
