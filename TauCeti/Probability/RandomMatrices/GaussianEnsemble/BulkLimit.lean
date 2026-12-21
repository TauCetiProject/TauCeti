/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Determinantal.JointCountLaw
public import TauCeti.Probability.Determinantal.Kernel.Fredholm
public import TauCeti.Probability.Determinantal.SineKernel
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.LocalScaling
import TauCeti.Algebra.Order.Ring.Abs
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Bulk
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Oscillator
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.CosSinCombination

/-!
# The bulk scaling limit of the GUE

The GUE of size `N = n + 1`, normalized so that its spectrum fills `[-2, 2]`, has semicircle
density `ρ_sc(E) = √(4 - E²) / (2π)` at a point `E` of the bulk `|E| < 2`. Rescaled about `E` by
`N ρ_sc(E)`, its eigenvalues `N ρ_sc(E) (λ - E)` form a determinantal point process with kernel
`h Kₙ(E + h x, E + h y)`, `h = 2π / (N √(4 - E²))`, where `K_N` is the Hermite kernel
`TauCeti.Probability.hermiteKernel` (see
`TauCeti.Probability.isDeterminantal_ofTuple_mul_sub_orderedEigenvalues_gueMeasure`). This file
proves that these kernels converge to the sine kernel `TauCeti.sineKernel`,
`sin (π (x - y)) / (π (x - y))`, uniformly on compact subsets of `ℝ²`, and deduces the bulk limits
of the local statistics: for every bounded measurable window `A`, the probability that no
rescaled eigenvalue lies in `A` tends to the Fredholm determinant `det (I - K_sine)` on `L²(A)`,
both for the GUE measure and for the GUE matrices `gaussianEnsemble 2 n` built from independent
standard Gaussian coordinates (Anderson–Guionnet–Zeitouni, Theorem 3.1.1 at `E = 0` and
Exercise 3.7.5); and on every finite family of pairwise disjoint bounded measurable windows the
joint law of the numbers of rescaled eigenvalues converges to the joint count law of the sine
kernel, which therefore exists.

The proof uses the Christoffel–Darboux formula through the single Hermite function `ψₙ` and its
derivative (`TauCeti.two_mul_sub_mul_sum_range_succ_hermiteFunction_mul`). With
`Ω = √(N / 2) √(4 - E²)` and `ξ = √(N / 2) E`, the functions `f(t) = Ω^(1/2) ψₙ(ξ + t / Ω)` and
`g = f'` give the rescaled kernel off the diagonal as
`π f(πx) f(πy) / (2Ω²) + (f(πx) g(πy) - g(πx) f(πy)) / (2 (x - y))`. Near `t = 0`, `f` and `g`
are perturbations of `a cos t + b sin t` and `b cos t - a sin t`, `a = f(0)`, `b = g(0)`, and `g'`
of `-(a cos t + b sin t)`, uniformly on compact sets
(`TauCeti.abs_hermiteFunction_add_div_sub_le`, `TauCeti.abs_deriv_hermiteFunction_add_div_sub_le`),
and the trigonometric functions give exactly `(a² + b²) sin (π (x - y)) / (2 (x - y))`. The mean
value inequality bounds the difference quotient uniformly, including near the diagonal. Finally
`a² + b² = Ω ψₙ(ξ)² + ψₙ'(ξ)² / Ω → 2 / π`, the Plancherel–Rotach normalization in the bulk
(`TauCeti.tendsto_mul_hermiteFunction_sq_add_deriv_sq_div`).

## Main results

* `TauCeti.Probability.tendstoLocallyUniformly_hermiteKernel_bulk`: the rescaled Hermite kernels
  converge locally uniformly to the sine kernel.
* `TauCeti.Probability.tendsto_measureReal_gueMeasure_particleCount_bulk_eq_zero`: the bulk gap
  probability of the GUE tends to the Fredholm determinant of the sine kernel.
* `TauCeti.Probability.tendsto_measureReal_forall_eigenvalues_gaussianEnsemble_bulk_notMem`: the
  same limit for the eigenvalues of `gaussianEnsemble 2 (n + 1)` with Gaussian coordinates.
* `TauCeti.Probability.exists_isJointCountLaw_sineKernel_tendsto_gueMeasure`: the joint count
  laws of the rescaled GUE eigenvalues converge to the joint count law of the sine kernel.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*,
  Cambridge University Press (2010), Theorem 3.1.1, Lemma 3.2.7, §3.5 and Exercise 3.7.5.
* A. Soshnikov, *Determinantal random point fields*, Russian Math. Surveys 55 (2000), Theorem 2.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Real Function Matrix selfAdjoint

namespace TauCeti.Probability

variable {E : ℝ}

/-! ### The rescaled Hermite function and its trigonometric approximation -/

/-- The scale `Ω = √((n + 1) / 2) √(4 - E²)` of the size `n + 1` kernel at `E`, in the variable of
the Hermite functions. -/
private def bulkScale (E : ℝ) (n : ℕ) : ℝ := √(((n : ℝ) + 1) / 2) * √(4 - E ^ 2)

/-- The point `ξ = √((n + 1) / 2) E` of the variable of the Hermite functions that corresponds to
`E`. -/
private def bulkCentre (E : ℝ) (n : ℕ) : ℝ := √(((n : ℝ) + 1) / 2) * E

/-- The step `2π / ((n + 1) √(4 - E²))` of the eigenvalue variable per unit of mean spacing. -/
private def bulkStep (E : ℝ) (n : ℕ) : ℝ := 2 * π / ((n + 1) * √(4 - E ^ 2))

/-- The rescaled Hermite function `f(t) = Ω^(1/2) ψₙ(ξ + t / Ω)`. -/
private def bulkFn (E : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  √(bulkScale E n) * hermiteFunction n (bulkCentre E n + t / bulkScale E n)

/-- The derivative `g = f'` of `TauCeti.Probability.bulkFn E n`. -/
private def bulkDeriv (E : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  √(bulkScale E n) * (deriv (hermiteFunction n) (bulkCentre E n + t / bulkScale E n) /
    bulkScale E n)

/-- The coefficient `a = f(0)`. -/
private def bulkA (E : ℝ) (n : ℕ) : ℝ := √(bulkScale E n) * hermiteFunction n (bulkCentre E n)

/-- The coefficient `b = g(0)`. -/
private def bulkB (E : ℝ) (n : ℕ) : ℝ :=
  √(bulkScale E n) * (deriv (hermiteFunction n) (bulkCentre E n) / bulkScale E n)

/-- The size of the perturbation of the rescaled Hermite equation on `[-T, T]`. -/
private def bulkDelta (E : ℝ) (n : ℕ) (T : ℝ) : ℝ :=
  |(2 * n + 1 - bulkCentre E n ^ 2) / bulkScale E n ^ 2 - 1| +
    (2 * |bulkCentre E n| * T * |bulkScale E n| + T ^ 2) / bulkScale E n ^ 4

/-- The error bound `η = δ (|a| + |b|) exp ((1 + δ) T)` of the comparison on `[-T, T]`. -/
private def bulkEta (E : ℝ) (n : ℕ) (T : ℝ) : ℝ :=
  bulkDelta E n T * (|bulkA E n| + |bulkB E n|) * exp ((1 + bulkDelta E n T) * T)

/-- The error bound `η + δ (|a| + |b| + η)` of the comparison of `g'` on `[-T, T]`. -/
private def bulkEta' (E : ℝ) (n : ℕ) (T : ℝ) : ℝ :=
  bulkEta E n T + bulkDelta E n T * (|bulkA E n| + |bulkB E n| + bulkEta E n T)

/-- The trigonometric approximant `F(r) = a cos r + b sin r` of `f`. -/
private def bulkF (E : ℝ) (n : ℕ) (r : ℝ) : ℝ := bulkA E n * cos r + bulkB E n * sin r

/-- The trigonometric approximant `G(r) = b cos r - a sin r` of `g`. -/
private def bulkG (E : ℝ) (n : ℕ) (r : ℝ) : ℝ := bulkB E n * cos r - bulkA E n * sin r

private theorem bulkScale_pos (hE : |E| < 2) (n : ℕ) : 0 < bulkScale E n := by
  have : E ^ 2 < 4 := by nlinarith [abs_nonneg E, sq_abs E]
  exact mul_pos (sqrt_pos.2 (by positivity)) (sqrt_pos.2 (by linarith))

private theorem bulkScale_sq (hE : |E| < 2) (n : ℕ) :
    bulkScale E n ^ 2 = ((n : ℝ) + 1) / 2 * (4 - E ^ 2) := by
  have : E ^ 2 < 4 := by nlinarith [abs_nonneg E, sq_abs E]
  rw [bulkScale, mul_pow, sq_sqrt (by positivity), sq_sqrt (by linarith)]

/-- `2n + 1 - ξ² = Ω² - 1`. -/
private theorem two_mul_add_one_sub_bulkCentre_sq (hE : |E| < 2) (n : ℕ) :
    2 * (n : ℝ) + 1 - bulkCentre E n ^ 2 = bulkScale E n ^ 2 - 1 := by
  rw [bulkScale_sq hE, bulkCentre, mul_pow, sq_sqrt (by positivity)]
  ring

/-- `√((n + 1) / 2) h = π / Ω` for the step `h`. -/
private theorem sqrt_mul_bulkStep (hE : |E| < 2) (n : ℕ) :
    √(((n : ℝ) + 1) / 2) * bulkStep E n = π / bulkScale E n := by
  have hα : 0 < √(((n : ℝ) + 1) / 2) := sqrt_pos.2 (by positivity)
  have hβ : 0 < √(4 - E ^ 2) := sqrt_pos.2 (by nlinarith [abs_nonneg E, sq_abs E])
  have hα2 : √(((n : ℝ) + 1) / 2) ^ 2 = ((n : ℝ) + 1) / 2 := sq_sqrt (by positivity)
  rw [bulkStep, bulkScale, eq_div_iff (mul_pos hα hβ).ne']
  field_simp
  linear_combination 2 * hα2

private theorem hasDerivAt_bulkFn (E : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (bulkFn E n) (bulkDeriv E n t) t :=
  (hasDerivAt_hermiteFunction_add_div n (bulkCentre E n) (bulkScale E n) t).const_mul _

private theorem hasDerivAt_bulkDeriv (E : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (bulkDeriv E n) (-(1 + ((2 * n + 1 - (bulkCentre E n + t / bulkScale E n) ^ 2) /
      bulkScale E n ^ 2 - 1)) * bulkFn E n t) t := by
  refine ((hasDerivAt_deriv_hermiteFunction_add_div n (bulkCentre E n) (bulkScale E n) t).const_mul
    (√(bulkScale E n))).congr_deriv ?_
  rw [bulkFn]
  ring

private theorem bulkDelta_nonneg (n : ℕ) {T : ℝ} (hT : 0 ≤ T) : 0 ≤ bulkDelta E n T := by
  rw [bulkDelta]
  positivity

/-- The comparison of `f` and `g` with `F` and `G` on `[-T, T]`. -/
private theorem abs_bulk_sub_le (n : ℕ) {T t : ℝ} (ht : t ∈ Icc (-T) T) :
    |bulkFn E n t - bulkF E n t| ≤ bulkEta E n T ∧
      |bulkDeriv E n t - bulkG E n t| ≤ bulkEta E n T := by
  have hT : 0 ≤ T := by linarith [ht.1, ht.2]
  have hδ0 := bulkDelta_nonneg (E := E) n hT
  have hexp : exp ((1 + bulkDelta E n T) * |t|) ≤ exp ((1 + bulkDelta E n T) * T) :=
    exp_le_exp.2 (mul_le_mul_of_nonneg_left (abs_le.2 ⟨ht.1, ht.2⟩) (by linarith))
  have h1 := abs_hermiteFunction_add_div_sub_le (k := n) (c := bulkCentre E n)
    (s := bulkScale E n) ht
  have h2 := abs_deriv_hermiteFunction_add_div_sub_le (k := n) (c := bulkCentre E n)
    (s := bulkScale E n) ht
  rw [← bulkDelta] at h1 h2
  have hss : 0 ≤ √(bulkScale E n) := sqrt_nonneg _
  refine ⟨(abs_mul_sub_mul_le_of_abs_sub_le hss hδ0 hexp h1).trans_eq' ?_,
    (abs_mul_sub_mul_le_of_abs_sub_le hss hδ0 hexp h2).trans_eq' ?_⟩
  · congr 1
    rw [bulkFn, bulkF, bulkA, bulkB]
    ring
  · congr 1
    rw [bulkDeriv, bulkG, bulkA, bulkB]
    ring

private theorem abs_bulkF_le (n : ℕ) (r : ℝ) : |bulkF E n r| ≤ |bulkA E n| + |bulkB E n| := by
  rw [bulkF]
  exact abs_mul_cos_add_mul_sin_le _ _ r

private theorem abs_bulkG_le (n : ℕ) (r : ℝ) : |bulkG E n r| ≤ |bulkA E n| + |bulkB E n| := by
  have h := abs_mul_cos_add_mul_sin_le (bulkB E n) (-bulkA E n) r
  rw [abs_neg, add_comm |bulkB E n|, neg_mul, ← sub_eq_add_neg] at h
  rwa [bulkG]

/-- On `[-T, T]`, `|f| ≤ |a| + |b| + η`. -/
private theorem abs_bulkFn_le (n : ℕ) {T t : ℝ} (ht : t ∈ Icc (-T) T) :
    |bulkFn E n t| ≤ |bulkA E n| + |bulkB E n| + bulkEta E n T :=
  calc |bulkFn E n t| = |bulkF E n t + (bulkFn E n t - bulkF E n t)| := by rw [add_sub_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_bulkF_le n t) (abs_bulk_sub_le n ht).1)

/-- On `[-T, T]`, `|g| ≤ |a| + |b| + η`. -/
private theorem abs_bulkDeriv_le (n : ℕ) {T t : ℝ} (ht : t ∈ Icc (-T) T) :
    |bulkDeriv E n t| ≤ |bulkA E n| + |bulkB E n| + bulkEta E n T :=
  calc |bulkDeriv E n t| = |bulkG E n t + (bulkDeriv E n t - bulkG E n t)| := by
        rw [add_sub_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_bulkG_le n t) (abs_bulk_sub_le n ht).2)

/-- The comparison of `g' = -(1 + ε) f` with `-F` on `[-T, T]`. -/
private theorem abs_bulkDeriv_deriv_add_le (n : ℕ) {T t : ℝ} (ht : t ∈ Icc (-T) T) :
    |-(1 + ((2 * n + 1 - (bulkCentre E n + t / bulkScale E n) ^ 2) / bulkScale E n ^ 2 - 1)) *
      bulkFn E n t + bulkF E n t| ≤ bulkEta' E n T := by
  have hε := abs_two_mul_add_one_sub_add_div_sq_div_sq_sub_one_le (k := n) (c := bulkCentre E n)
    (s := bulkScale E n) ht
  rw [← bulkDelta] at hε
  have h1 := (abs_bulk_sub_le (E := E) n ht).1
  have h2 := abs_bulkFn_le (E := E) n ht
  set ε := (2 * (n : ℝ) + 1 - (bulkCentre E n + t / bulkScale E n) ^ 2) / bulkScale E n ^ 2 - 1
  calc |-(1 + ε) * bulkFn E n t + bulkF E n t| =
        |-(bulkFn E n t - bulkF E n t) - ε * bulkFn E n t| := by
        congr 1
        ring
    _ ≤ |bulkFn E n t - bulkF E n t| + |ε| * |bulkFn E n t| := by
        rw [← abs_mul, ← abs_neg (bulkFn E n t - bulkF E n t)]
        exact abs_sub _ _
    _ ≤ bulkEta' E n T := by
        rw [bulkEta']
        exact add_le_add h1 (mul_le_mul hε h2 (abs_nonneg _)
          (bulkDelta_nonneg n (by linarith [ht.1, ht.2])))

/-! ### The Christoffel–Darboux form of the rescaled kernel -/

/-- At the bulk scaling, `h K_{n+1}(E + h u, E + h v) = (π / Ω) ∑_{k ≤ n} ψₖ(X) ψₖ(Y)` with
`X = ξ + π u / Ω` and `Y = ξ + π v / Ω`. -/
private theorem bulkStep_mul_hermiteKernel_eq_sum (hE : |E| < 2) (n : ℕ) (u v : ℝ) :
    bulkStep E n * hermiteKernel (n + 1) (E + bulkStep E n * u) (E + bulkStep E n * v) =
      π / bulkScale E n * ∑ k ∈ Finset.range (n + 1),
        hermiteFunction k (bulkCentre E n + π * u / bulkScale E n) *
          hermiteFunction k (bulkCentre E n + π * v / bulkScale E n) := by
  have hstep := sqrt_mul_bulkStep hE n
  have harg (z : ℝ) : √(((n + 1 : ℕ) : ℝ) / 2) * (E + bulkStep E n * z) =
      bulkCentre E n + π * z / bulkScale E n := by
    rw [Nat.cast_add_one, mul_add, ← mul_assoc, hstep, bulkCentre]
    ring
  rw [hermiteKernel_eq_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hermiteEnsembleFunction_def, hermiteEnsembleFunction_def, harg, harg]
  have hsq : √(√(((n + 1 : ℕ) : ℝ) / 2)) * √(√(((n + 1 : ℕ) : ℝ) / 2)) =
      √(((n : ℝ) + 1) / 2) := by
    rw [mul_self_sqrt (sqrt_nonneg _), Nat.cast_add_one]
  linear_combination (bulkStep E n * hermiteFunction k (bulkCentre E n + π * u / bulkScale E n) *
    hermiteFunction k (bulkCentre E n + π * v / bulkScale E n)) * hsq +
    hermiteFunction k (bulkCentre E n + π * u / bulkScale E n) *
      hermiteFunction k (bulkCentre E n + π * v / bulkScale E n) * hstep

/-- The **Christoffel–Darboux form of the rescaled Hermite kernel**: off the diagonal,
`h K_{n+1}(E + h u, E + h v)` equals
`π f(πu) f(πv) / (2Ω²) + (f(πu) g(πv) - g(πu) f(πv)) / (2 (u - v))`. -/
private theorem bulk_hermiteKernel_eq (hE : |E| < 2) (n : ℕ) {u v : ℝ} (huv : u ≠ v) :
    bulkStep E n * hermiteKernel (n + 1) (E + bulkStep E n * u) (E + bulkStep E n * v) =
      π / (2 * bulkScale E n ^ 2) * (bulkFn E n (π * u) * bulkFn E n (π * v)) +
        (bulkFn E n (π * u) * bulkDeriv E n (π * v) - bulkDeriv E n (π * u) * bulkFn E n (π * v)) /
          (2 * (u - v)) := by
  have hΩ := bulkScale_pos hE n
  have hsq : √(bulkScale E n) * √(bulkScale E n) = bulkScale E n := mul_self_sqrt hΩ.le
  rw [bulkStep_mul_hermiteKernel_eq_sum hE, bulkFn, bulkFn, bulkDeriv, bulkDeriv]
  set X := bulkCentre E n + π * u / bulkScale E n
  set Y := bulkCentre E n + π * v / bulkScale E n
  have hXY : X - Y = π * (u - v) / bulkScale E n := by
    simp only [X, Y]
    ring
  have hcd := two_mul_sub_mul_sum_range_succ_hermiteFunction_mul n X Y
  rw [hXY] at hcd
  have e1 : √(bulkScale E n) * hermiteFunction n X * (√(bulkScale E n) * hermiteFunction n Y) =
      bulkScale E n * (hermiteFunction n X * hermiteFunction n Y) := by
    rw [show √(bulkScale E n) * hermiteFunction n X * (√(bulkScale E n) * hermiteFunction n Y) =
      √(bulkScale E n) * √(bulkScale E n) * (hermiteFunction n X * hermiteFunction n Y) by ring,
      hsq]
  have e2 : √(bulkScale E n) * hermiteFunction n X *
      (√(bulkScale E n) * (deriv (hermiteFunction n) Y / bulkScale E n)) -
        √(bulkScale E n) * (deriv (hermiteFunction n) X / bulkScale E n) *
          (√(bulkScale E n) * hermiteFunction n Y) =
      hermiteFunction n X * deriv (hermiteFunction n) Y -
        deriv (hermiteFunction n) X * hermiteFunction n Y := by
    rw [← mul_div_assoc, ← mul_div_assoc]
    field_simp
    rw [sq_sqrt hΩ.le]
  have hW : hermiteFunction n X * deriv (hermiteFunction n) Y -
      deriv (hermiteFunction n) X * hermiteFunction n Y =
        2 * (π * (u - v) / bulkScale E n * ∑ k ∈ Finset.range (n + 1),
          hermiteFunction k X * hermiteFunction k Y) -
        π * (u - v) / bulkScale E n * hermiteFunction n X * hermiteFunction n Y := by
    linear_combination (-1 : ℝ) * hcd
  rw [e1, e2, hW]
  field_simp
  ring

/-! ### The uniform kernel bound -/

/-- The uniform error bound `C = 2 (η' (A + η) + A η)` of the difference quotient, with
`A = |a| + |b|`. -/
private def bulkC (E : ℝ) (n : ℕ) (T : ℝ) : ℝ :=
  2 * (bulkEta' E n T * (|bulkA E n| + |bulkB E n| + bulkEta E n T) +
    (|bulkA E n| + |bulkB E n|) * bulkEta E n T)

/-- The Christoffel–Darboux numerator minus its trigonometric approximant, as a function of the
first variable `r` with the second variable `v` fixed. -/
private def bulkNum (E : ℝ) (n : ℕ) (v r : ℝ) : ℝ :=
  (bulkFn E n r * bulkDeriv E n v - bulkDeriv E n r * bulkFn E n v) -
    (bulkF E n r * bulkG E n v - bulkG E n r * bulkF E n v)

/-- The derivative of `TauCeti.Probability.bulkNum E n v` in `r`. -/
private def bulkNum' (E : ℝ) (n : ℕ) (v r : ℝ) : ℝ :=
  (bulkDeriv E n r * bulkDeriv E n v -
    -(1 + ((2 * n + 1 - (bulkCentre E n + r / bulkScale E n) ^ 2) / bulkScale E n ^ 2 - 1)) *
      bulkFn E n r * bulkFn E n v) - (bulkG E n r * bulkG E n v + bulkF E n r * bulkF E n v)

private theorem hasDerivAt_bulkNum (n : ℕ) (v r : ℝ) :
    HasDerivAt (bulkNum E n v) (bulkNum' E n v r) r := by
  have h1 := ((hasDerivAt_bulkFn E n r).mul_const (bulkDeriv E n v)).sub
    ((hasDerivAt_bulkDeriv E n r).mul_const (bulkFn E n v))
  have hFd : HasDerivAt (bulkF E n) (bulkA E n * -sin r + bulkB E n * cos r) r :=
    ((hasDerivAt_cos r).const_mul _).add ((hasDerivAt_sin r).const_mul _)
  have hGd : HasDerivAt (bulkG E n) (bulkB E n * -sin r - bulkA E n * cos r) r :=
    ((hasDerivAt_cos r).const_mul _).sub ((hasDerivAt_sin r).const_mul _)
  refine HasDerivAt.congr_deriv
    (h1.sub ((hFd.mul_const (bulkG E n v)).sub (hGd.mul_const (bulkF E n v)))) ?_
  simp only [bulkNum', bulkF, bulkG]
  ring

/-- The derivative of the numerator difference is bounded by `C` on `[-T, T]`. -/
private theorem abs_bulkNum'_le (n : ℕ) {T r v : ℝ} (hr : r ∈ Icc (-T) T)
    (hv : v ∈ Icc (-T) T) : |bulkNum' E n v r| ≤ bulkC E n T := by
  have h3 := (abs_bulk_sub_le (E := E) n hr).2
  have h4 := abs_bulkDeriv_deriv_add_le (E := E) n hr
  obtain ⟨h1v, h2v⟩ := abs_bulk_sub_le (E := E) n hv
  have hfv := abs_bulkFn_le (E := E) n hv
  have hgv := abs_bulkDeriv_le (E := E) n hv
  have hη0 : 0 ≤ bulkEta E n T := (abs_nonneg _).trans h3
  have hη'0 : 0 ≤ bulkEta' E n T := (abs_nonneg _).trans h4
  have hA0 : 0 ≤ |bulkA E n| + |bulkB E n| := by positivity
  have hηη' : bulkEta E n T ≤ bulkEta' E n T := by
    rw [bulkEta']
    exact le_add_of_nonneg_right (mul_nonneg (bulkDelta_nonneg n (by linarith [hr.1, hr.2]))
      (add_nonneg hA0 hη0))
  set ε := (2 * (n : ℝ) + 1 - (bulkCentre E n + r / bulkScale E n) ^ 2) / bulkScale E n ^ 2 - 1
  have heq : bulkNum' E n v r = (bulkDeriv E n r - bulkG E n r) * bulkDeriv E n v +
      bulkG E n r * (bulkDeriv E n v - bulkG E n v) -
        (-(1 + ε) * bulkFn E n r + bulkF E n r) * bulkFn E n v +
          bulkF E n r * (bulkFn E n v - bulkF E n v) := by
    simp only [bulkNum', ε]
    ring
  have e1 := mul_le_mul (h3.trans hηη') hgv (abs_nonneg _) hη'0
  have e2 := mul_le_mul (abs_bulkG_le n r) h2v (abs_nonneg _) hA0
  have e3 := mul_le_mul h4 hfv (abs_nonneg _) hη'0
  have e4 := mul_le_mul (abs_bulkF_le n r) h1v (abs_nonneg _) hA0
  rw [← abs_mul] at e1 e2 e3 e4
  rw [heq, bulkC]
  calc _ ≤ |(bulkDeriv E n r - bulkG E n r) * bulkDeriv E n v| +
        |bulkG E n r * (bulkDeriv E n v - bulkG E n v)| +
          |(-(1 + ε) * bulkFn E n r + bulkF E n r) * bulkFn E n v| +
            |bulkF E n r * (bulkFn E n v - bulkF E n v)| :=
        (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
          (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    _ ≤ _ := by linarith

/-- Off the diagonal, the difference between the rescaled Hermite kernel and `(π / 2)(a² + b²)`
times the sine kernel is `π f(πu) f(πv) / (2Ω²)` plus the numerator difference divided by
`2 (u - v)`. -/
private theorem bulk_hermiteKernel_sub_eq (hE : |E| < 2) (n : ℕ) {u v : ℝ} (huv : u ≠ v) :
    bulkStep E n * hermiteKernel (n + 1) (E + bulkStep E n * u) (E + bulkStep E n * v) -
      π / 2 * (bulkA E n ^ 2 + bulkB E n ^ 2) * sineKernel u v =
        π / (2 * bulkScale E n ^ 2) * (bulkFn E n (π * u) * bulkFn E n (π * v)) +
          bulkNum E n (π * v) (π * u) / (2 * (u - v)) := by
  have huv' : u - v ≠ 0 := sub_ne_zero.2 huv
  rw [bulk_hermiteKernel_eq hE n huv, sineKernel_of_ne huv, bulkNum, bulkF, bulkG, bulkF, bulkG,
    mul_sub_mul_eq_mul_sin_sub, ← mul_sub]
  field_simp
  ring

/-- Off the diagonal, the rescaled Hermite kernel is within `π (A + η)² / (2Ω²) + (π / 2) C` of
`(π / 2)(a² + b²)` times the sine kernel, by the mean value inequality applied to the
Christoffel–Darboux numerator. -/
private theorem abs_bulk_hermiteKernel_sub_le_of_ne (hE : |E| < 2) (n : ℕ) {T u v : ℝ}
    (hu : π * u ∈ Icc (-T) T) (hv : π * v ∈ Icc (-T) T) (huv : u ≠ v) :
    |bulkStep E n * hermiteKernel (n + 1) (E + bulkStep E n * u) (E + bulkStep E n * v) -
        π / 2 * (bulkA E n ^ 2 + bulkB E n ^ 2) * sineKernel u v| ≤
      π / (2 * bulkScale E n ^ 2) * (|bulkA E n| + |bulkB E n| + bulkEta E n T) ^ 2 +
        π / 2 * bulkC E n T := by
  have hmvt := (convex_Icc (-T) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ ↦ (hasDerivAt_bulkNum (E := E) n (π * v) r).hasDerivWithinAt)
    (fun r hr ↦ abs_bulkNum'_le (E := E) n hr hv) hv hu
  have hφv : bulkNum E n (π * v) (π * v) = 0 := by
    simp only [bulkNum]
    ring
  rw [hφv, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, ← mul_sub, abs_mul,
    abs_of_pos pi_pos] at hmvt
  have hΩ := bulkScale_pos hE n
  rw [bulk_hermiteKernel_sub_eq hE n huv]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos (by positivity), abs_mul]
    gcongr
    have hfu := abs_bulkFn_le (E := E) n hu
    rw [sq]
    exact mul_le_mul hfu (abs_bulkFn_le (E := E) n hv) (abs_nonneg _) ((abs_nonneg _).trans hfu)
  · rw [abs_div, abs_mul, abs_two, div_le_iff₀ (by positivity)]
    calc |bulkNum E n (π * v) (π * u)| ≤ bulkC E n T * (π * |u - v|) := hmvt
      _ = π / 2 * bulkC E n T * (2 * |u - v|) := by ring

/-- The rescaled Hermite kernel is continuous in its second variable. -/
private theorem continuous_bulk_hermiteKernel (n : ℕ) (u : ℝ) :
    Continuous fun v ↦ bulkStep E n * hermiteKernel (n + 1) (E + bulkStep E n * u)
      (E + bulkStep E n * v) := by
  simp only [hermiteKernel_eq_sum]
  fun_prop

/-- On the square `[-T, T]²`, including its diagonal, the rescaled Hermite kernel is within
`π (A + η)² / (2Ω²) + (π / 2) C` of `(π / 2)(a² + b²)` times the sine kernel, with `η` and `C`
computed on `[-π (T + 1), π (T + 1)]`. -/
private theorem abs_bulk_hermiteKernel_sub_le (hE : |E| < 2) (n : ℕ) {T u v : ℝ} (hu : |u| ≤ T)
    (hv : |v| ≤ T) :
    |bulkStep E n * hermiteKernel (n + 1) (E + bulkStep E n * u) (E + bulkStep E n * v) -
        π / 2 * (bulkA E n ^ 2 + bulkB E n ^ 2) * sineKernel u v| ≤
      π / (2 * bulkScale E n ^ 2) *
          (|bulkA E n| + |bulkB E n| + bulkEta E n (π * (T + 1))) ^ 2 +
        π / 2 * bulkC E n (π * (T + 1)) := by
  have hmem : ∀ z : ℝ, |z| ≤ T + 1 → π * z ∈ Icc (-(π * (T + 1))) (π * (T + 1)) := fun z hz ↦ by
    have := abs_le.1 hz
    constructor <;> nlinarith [pi_pos]
  rcases ne_or_eq u v with huv | rfl
  · exact abs_bulk_hermiteKernel_sub_le_of_ne hE n (hmem u (by linarith))
      (hmem v (by linarith)) huv
  · -- on the diagonal, approach `(u, u)` along `(u, u + 1 / (j + 1))`
    have hlim : Tendsto (fun j : ℕ ↦ u + 1 / ((j : ℝ) + 1)) atTop (𝓝 u) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add u
    have hcont : Continuous fun v ↦ |bulkStep E n * hermiteKernel (n + 1) (E + bulkStep E n * u)
        (E + bulkStep E n * v) - π / 2 * (bulkA E n ^ 2 + bulkB E n ^ 2) * sineKernel u v| :=
      ((continuous_bulk_hermiteKernel n u).sub (continuous_const.mul
        (continuous_sineKernel.comp (continuous_const.prodMk continuous_id)))).abs
    refine le_of_tendsto' ((hcont.tendsto u).comp hlim) fun j ↦ ?_
    have hj : 0 < 1 / ((j : ℝ) + 1) := by positivity
    have hj1 : 1 / ((j : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
    refine abs_bulk_hermiteKernel_sub_le_of_ne hE n (hmem u (by linarith)) (hmem _ ?_)
      (by linarith)
    calc |u + 1 / ((j : ℝ) + 1)| ≤ |u| + |1 / ((j : ℝ) + 1)| := abs_add_le _ _
      _ ≤ T + 1 := by rw [abs_of_pos hj]; linarith

/-! ### The limits of the coefficients -/

/-- The point `ξ = √((n + 1) / 2) E` stays in a fixed proportion of the oscillatory region of
`ψₙ`: `|ξ| ≤ c √(2n + 1)` for large `n`, with `c = (|E| + 2) / 4 < 1`. -/
private theorem eventually_abs_bulkCentre_le (hE : |E| < 2) :
    ∀ᶠ n : ℕ in atTop, |bulkCentre E n| ≤ (|E| + 2) / 4 * √(2 * n + 1) := by
  set c := (|E| + 2) / 4
  have hd : 0 < 2 * c ^ 2 - E ^ 2 / 2 := by
    simp only [c]
    nlinarith [abs_nonneg E, sq_abs E]
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (2 * c ^ 2 - E ^ 2 / 2)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hd
  filter_upwards [hlim.eventually_ge_atTop (E ^ 2 / 2)] with n hn
  have hc0 : 0 ≤ c := by positivity
  rw [bulkCentre, abs_mul, abs_of_nonneg (sqrt_nonneg _), ← sqrt_sq (abs_nonneg E),
    ← sqrt_mul (by positivity), ← sqrt_sq hc0, ← sqrt_mul (sq_nonneg _)]
  refine sqrt_le_sqrt ?_
  rw [sq_abs]
  nlinarith

/-- `Ω / √(2n + 1 - ξ²) → 1`. -/
private theorem tendsto_bulkScale_div (hE : |E| < 2) :
    Tendsto (fun n : ℕ ↦ bulkScale E n / √(2 * n + 1 - bulkCentre E n ^ 2)) atTop (𝓝 1) := by
  have hβ : 0 < 4 - E ^ 2 := by nlinarith [abs_nonneg E, sq_abs E]
  -- `y = Ω² - 1 → ∞` and `Ω / √(Ω² - 1) = √(1 + 1 / y)`
  have hy : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / 2 * (4 - E ^ 2) - 1) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / 2 * (4 - E ^ 2)) atTop atTop :=
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const
        two_pos).atTop_mul_const hβ
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-1) h1
  have hinv : Tendsto (fun n : ℕ ↦ 1 + (((n : ℝ) + 1) / 2 * (4 - E ^ 2) - 1)⁻¹) atTop (𝓝 1) := by
    simpa using hy.inv_tendsto_atTop.const_add 1
  have h := (continuous_sqrt.tendsto 1).comp hinv
  rw [sqrt_one] at h
  refine h.congr' ?_
  filter_upwards [hy.eventually_gt_atTop 0] with n hn
  rw [Function.comp_apply, two_mul_add_one_sub_bulkCentre_sq hE, bulkScale_sq hE,
    ← sqrt_sq (bulkScale_pos hE n).le, bulkScale_sq hE, ← sqrt_div' _ (by linarith)]
  congr 1
  rw [eq_div_iff hn.ne', add_mul, inv_mul_cancel₀ hn.ne']
  ring

/-- The coefficients satisfy `a² + b² = Ω ψₙ(ξ)² + ψₙ'(ξ)² / Ω`, which tends to `2 / π`. -/
private theorem tendsto_bulkA_sq_add_bulkB_sq (hE : |E| < 2) :
    Tendsto (fun n ↦ bulkA E n ^ 2 + bulkB E n ^ 2) atTop (𝓝 (2 / π)) := by
  have hc : (|E| + 2) / 4 < 1 := by linarith
  refine (tendsto_mul_hermiteFunction_sq_add_deriv_sq_div hc (eventually_abs_bulkCentre_le hE)
    (tendsto_bulkScale_div hE)).congr fun n ↦ ?_
  have hΩ := bulkScale_pos hE n
  rw [bulkA, bulkB, mul_pow, mul_pow, sq_sqrt hΩ.le, div_pow]
  field_simp

/-- `1 / Ω² = 2 / ((n + 1)(4 - E²)) → 0`. -/
private theorem tendsto_one_div_bulkScale_sq (hE : |E| < 2) :
    Tendsto (fun n ↦ 1 / bulkScale E n ^ 2) atTop (𝓝 0) := by
  have hβ : 0 < 4 - E ^ 2 := by nlinarith [abs_nonneg E, sq_abs E]
  have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 / (4 - E ^ 2))
  rw [mul_zero] at h
  refine h.congr fun n ↦ ?_
  rw [bulkScale_sq hE]
  field_simp

/-- The perturbation size tends to `0`. -/
private theorem tendsto_bulkDelta (hE : |E| < 2) (T : ℝ) :
    Tendsto (fun n ↦ bulkDelta E n T) atTop (𝓝 0) := by
  have hβ : 0 < 4 - E ^ 2 := by nlinarith [abs_nonneg E, sq_abs E]
  have hx := tendsto_one_div_bulkScale_sq hE
  -- `δ = 1 / Ω² + 2 |E| T / (√(4 - E²) Ω²) + T² (1 / Ω²)²`
  have h := (hx.add ((hx.const_mul (2 * |E| * T / √(4 - E ^ 2))).add
    ((hx.pow 2).const_mul (T ^ 2))))
  simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
  refine h.congr fun n ↦ ?_
  have hΩ := bulkScale_pos hE n
  have hξ : |bulkCentre E n| = bulkScale E n * |E| / √(4 - E ^ 2) := by
    rw [bulkCentre, bulkScale, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
    field_simp
  rw [bulkDelta, two_mul_add_one_sub_bulkCentre_sq hE, hξ, abs_of_pos hΩ,
    show (bulkScale E n ^ 2 - 1) / bulkScale E n ^ 2 - 1 = -(1 / bulkScale E n ^ 2) by
      field_simp; ring, abs_neg, abs_of_pos (one_div_pos.2 (pow_pos hΩ 2))]
  field_simp

/-- The comparison errors tend to `0`. -/
private theorem tendsto_bulk_errors (hE : |E| < 2) {T : ℝ} (hT : 0 ≤ T) :
    Tendsto (fun n ↦ π / (2 * bulkScale E n ^ 2) *
        (|bulkA E n| + |bulkB E n| + bulkEta E n T) ^ 2 + π / 2 * bulkC E n T) atTop (𝓝 0) := by
  have hδ := tendsto_bulkDelta hE T
  -- `|a| + |b| ≤ (a² + b²) / 2 + 1`, a convergent bound
  set U : ℕ → ℝ := fun n ↦ (bulkA E n ^ 2 + bulkB E n ^ 2) / 2 + 1 with hU
  have hUlim : Tendsto U atTop (𝓝 ((2 / π) / 2 + 1)) :=
    ((tendsto_bulkA_sq_add_bulkB_sq hE).div_const 2).add_const 1
  have hAU : ∀ n, |bulkA E n| + |bulkB E n| ≤ U n := fun n ↦ by
    simp only [hU]
    nlinarith [sq_nonneg (|bulkA E n| - 1), sq_nonneg (|bulkB E n| - 1), sq_abs (bulkA E n),
      sq_abs (bulkB E n)]
  have hA0 : ∀ n, 0 ≤ |bulkA E n| + |bulkB E n| := fun n ↦ by positivity
  have hexp : Tendsto (fun n ↦ exp ((1 + bulkDelta E n T) * T)) atTop
      (𝓝 (exp ((1 + 0) * T))) :=
    (continuous_exp.tendsto _).comp ((hδ.const_add 1).mul_const T)
  have hδ0 : ∀ n, 0 ≤ bulkDelta E n T := fun n ↦ bulkDelta_nonneg n hT
  have hη0 : ∀ n, 0 ≤ bulkEta E n T := fun n ↦
    mul_nonneg (mul_nonneg (hδ0 n) (hA0 n)) (exp_pos _).le
  have hη : Tendsto (fun n ↦ bulkEta E n T) atTop (𝓝 0) := by
    have := (hδ.mul hUlim).mul hexp
    rw [zero_mul, zero_mul] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this hη0 fun n ↦ ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hAU n) (hδ0 n)) (exp_pos _).le
  have hη'0 : ∀ n, 0 ≤ bulkEta' E n T := fun n ↦
    add_nonneg (hη0 n) (mul_nonneg (hδ0 n) (add_nonneg (hA0 n) (hη0 n)))
  have hη' : Tendsto (fun n ↦ bulkEta' E n T) atTop (𝓝 0) := by
    have hlim := hη.add (hδ.mul (hUlim.add hη))
    rw [zero_mul, add_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim hη'0 fun n ↦ ?_
    rw [bulkEta']
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith [hAU n]) (hδ0 n))
  have hC : Tendsto (fun n ↦ bulkC E n T) atTop (𝓝 0) := by
    have hlim := ((hη'.mul (hUlim.add hη)).add (hUlim.mul hη)).const_mul 2
    rw [zero_mul, mul_zero, add_zero, mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n ↦ ?_)
      fun n ↦ ?_
    · rw [bulkC]
      have := hA0 n
      have := hη0 n
      have := hη'0 n
      positivity
    · rw [bulkC]
      have h1 := mul_le_mul_of_nonneg_left (add_le_add_right (hAU n) (bulkEta E n T)) (hη'0 n)
      have h2 := mul_le_mul_of_nonneg_right (hAU n) (hη0 n)
      linarith
  have hfirst : Tendsto (fun n ↦ π / (2 * bulkScale E n ^ 2) *
      (|bulkA E n| + |bulkB E n| + bulkEta E n T) ^ 2) atTop (𝓝 0) := by
    have hlim := ((tendsto_one_div_bulkScale_sq hE).const_mul (π / 2)).mul ((hUlim.add hη).pow 2)
    rw [mul_zero, zero_mul] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n ↦ by positivity) fun n ↦ ?_
    rw [show π / (2 * bulkScale E n ^ 2) = π / 2 * (1 / bulkScale E n ^ 2) by
      rw [div_mul_div_comm, mul_one]]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg (hA0 n) (hη0 n))
      (by linarith [hAU n]) 2) (by positivity)
  simpa using hfirst.add (hC.const_mul (π / 2))

/-! ### The limit theorems -/

/-- The kernel limit with the step written as `TauCeti.Probability.bulkStep`. -/
private theorem tendstoLocallyUniformly_bulkStep_mul_hermiteKernel (hE : |E| < 2) :
    TendstoLocallyUniformly (fun n : ℕ ↦ uncurry fun x y ↦
      bulkStep E n * hermiteKernel (n + 1) (E + bulkStep E n * x) (E + bulkStep E n * y))
      (uncurry sineKernel) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨T, hT0, hT⟩ := hK.isBounded.exists_pos_norm_le
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hab : Tendsto (fun n ↦ π / 2 * (bulkA E n ^ 2 + bulkB E n ^ 2)) atTop (𝓝 1) := by
    have := (tendsto_bulkA_sq_add_bulkB_sq hE).const_mul (π / 2)
    rwa [show π / 2 * (2 / π) = 1 by field_simp] at this
  have hC := tendsto_bulk_errors hE (T := π * (T + 1)) (by positivity)
  filter_upwards [Metric.tendsto_nhds.1 hab (ε / 2) (half_pos hε),
    Metric.tendsto_nhds.1 hC (ε / 2) (half_pos hε)] with n h1 h2 p hp
  obtain ⟨x, y⟩ := p
  have hx : |x| ≤ T := by simpa using (norm_fst_le (x, y)).trans (hT _ hp)
  have hy : |y| ≤ T := by simpa using (norm_snd_le (x, y)).trans (hT _ hp)
  have hbd := abs_bulk_hermiteKernel_sub_le hE n hx hy
  have hs := abs_sineKernel_le_one x y
  rw [Real.dist_eq] at h1 h2
  rw [sub_zero] at h2
  have hH : |π / 2 * (bulkA E n ^ 2 + bulkB E n ^ 2) * sineKernel x y - sineKernel x y| <
      ε / 2 := by
    rw [← sub_one_mul, abs_mul]
    calc _ ≤ |π / 2 * (bulkA E n ^ 2 + bulkB E n ^ 2) - 1| * 1 := by gcongr
      _ < ε / 2 := by rwa [mul_one]
  have hC' := (le_abs_self _).trans_lt h2
  simp only [uncurry_apply_pair, Real.dist_eq]
  rw [abs_sub_comm]
  calc _ = |(bulkStep E n * hermiteKernel (n + 1) (E + bulkStep E n * x) (E + bulkStep E n * y) -
          π / 2 * (bulkA E n ^ 2 + bulkB E n ^ 2) * sineKernel x y) +
        (π / 2 * (bulkA E n ^ 2 + bulkB E n ^ 2) * sineKernel x y - sineKernel x y)| := by
          rw [sub_add_sub_cancel]
    _ ≤ _ := abs_add_le _ _
    _ < ε := by linarith

/-- **The bulk scaling limit of the Hermite kernel** (Anderson–Guionnet–Zeitouni, Theorem 3.1.1
and Exercise 3.7.5): for `|E| < 2`, the Hermite kernels `K_N` of the GUE of size `N = n + 1`,
rescaled about `E` by the semicircle density, with step
`h = 2π / (N √(4 - E²)) = (N ρ_sc(E))⁻¹`, converge to the sine kernel uniformly on compact
subsets of `ℝ²`: `h K_N(E + h x, E + h y) → sin (π (x - y)) / (π (x - y))`. -/
theorem tendstoLocallyUniformly_hermiteKernel_bulk (hE : |E| < 2) :
    TendstoLocallyUniformly (fun n : ℕ ↦ uncurry fun x y ↦
      2 * π / ((n + 1) * √(4 - E ^ 2)) * hermiteKernel (n + 1)
        (E + 2 * π / ((n + 1) * √(4 - E ^ 2)) * x) (E + 2 * π / ((n + 1) * √(4 - E ^ 2)) * y))
      (uncurry sineKernel) atTop := by
  simpa only [bulkStep] using tendstoLocallyUniformly_bulkStep_mul_hermiteKernel hE

/-- The scale `N ρ_sc(E) = N √(4 - E²) / (2π)` is positive in the bulk. -/
private theorem bulkRate_pos (hE : |E| < 2) (n : ℕ) :
    0 < ((n : ℝ) + 1) * √(4 - E ^ 2) / (2 * π) :=
  div_pos (mul_pos (by positivity) (sqrt_pos.2 (by nlinarith [abs_nonneg E, sq_abs E])))
    (by positivity)

/-- The inverse of the scale is the step `2π / (N √(4 - E²))` of the kernel limit. -/
private theorem abs_bulkRate_inv (hE : |E| < 2) (n : ℕ) :
    |((n : ℝ) + 1) * √(4 - E ^ 2) / (2 * π)|⁻¹ = 2 * π / ((n + 1) * √(4 - E ^ 2)) := by
  rw [abs_of_pos (bulkRate_pos hE n), inv_div]

/-- **The bulk gap probability of the GUE** (Anderson–Guionnet–Zeitouni, Theorem 3.1.1 and
Exercise 3.7.5): for `|E| < 2` and a bounded measurable `A`, the probability that no eigenvalue of
the GUE of size `N = n + 1`, rescaled about `E` by `N ρ_sc(E) = N √(4 - E²) / (2π)`, lies in `A`
tends to the Fredholm determinant `det (I - K_sine)` on `L²(A)`, Fredholm's series
`∑ₖ (-1)ᵏ / k! ∫_{Aᵏ} det [K_sine(xᵢ, xⱼ)] dx` of the sine kernel. -/
theorem tendsto_measureReal_gueMeasure_particleCount_bulk_eq_zero (hE : |E| < 2) {A : Set ℝ}
    (hA : MeasurableSet A) (hAb : Bornology.IsBounded A) :
    Tendsto (fun n : ℕ ↦ (gueMeasure (n + 1)).real {H | particleCount
      (fun i ↦ (n + 1) * √(4 - E ^ 2) / (2 * π) * (orderedEigenvalues H i - E)) A = 0})
      atTop (𝓝 (fredholmDet sineKernel (volume.restrict A))) := by
  have hcl : IsCompact (closure A) := hAb.isCompact_closure
  have : IsFiniteMeasure (volume.restrict A) :=
    isFiniteMeasure_restrict.2 (hAb.measure_lt_top (μ := volume)).ne
  have hK := ((tendstoLocallyUniformly_iff_forall_isCompact.1
    (tendstoLocallyUniformly_hermiteKernel_bulk hE)) _ (hcl.prod hcl)).mono
    (prod_mono subset_closure subset_closure)
  have h := hK.tendsto_fredholmDet (μ := volume.restrict A) (c := 1) (ae_restrict_mem hA)
    (fun x _ y _ ↦ by rw [Real.norm_eq_abs]; exact abs_sineKernel_le_one x y)
    (Eventually.of_forall fun n ↦ by
      simp only [hermiteKernel_eq_sum]
      exact Continuous.measurable (by fun_prop))
  refine h.congr fun n ↦ ?_
  have hgap := measureReal_gueMeasure_particleCount_mul_sub_orderedEigenvalues_eq_zero_eq_tsum
    (n := n + 1) hA hAb.isCompact_closure (bulkRate_pos hE n).ne' E
  simp only [abs_bulkRate_inv hE, inv_div] at hgap
  rw [hgap, fredholmDet_restrict]
  simp only [volume_pi]

/-- **The bulk gap probability of the GUE, in Gaussian coordinates**
(Anderson–Guionnet–Zeitouni, Theorem 3.1.1 and Exercise 3.7.5). Let `G n` have independent
standard Gaussian coordinates, so that `gaussianEnsemble 2 (n + 1) (G n)` is a GUE matrix of size
`N = n + 1`. For `|E| < 2` and bounded measurable `A`, the probability that none of its
eigenvalues, rescaled about `E` by `N ρ_sc(E) = N √(4 - E²) / (2π)`, lies in `A` tends to the
Fredholm determinant of the sine kernel on `L²(A)`. -/
theorem tendsto_measureReal_forall_eigenvalues_gaussianEnsemble_bulk_notMem {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {G : ∀ n : ℕ, Ω → Fin (n + 1) × Fin (n + 1) → ℝ}
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P) (hE : |E| < 2) {A : Set ℝ}
    (hA : MeasurableSet A) (hAb : Bornology.IsBounded A) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ∀ i, (n + 1) * √(4 - E ^ 2) / (2 * π) *
        ((isHermitian_gaussianEnsemble 2 (n + 1) (G n ω)).eigenvalues i - E) ∉ A})
      atTop (𝓝 (fredholmDet sineKernel (volume.restrict A))) := by
  refine (tendsto_measureReal_gueMeasure_particleCount_bulk_eq_zero hE hA hAb).congr fun n ↦ ?_
  set c := ((n : ℝ) + 1) * √(4 - E ^ 2) / (2 * π)
  set F : (Fin (n + 1) → ℝ) → ℕ := fun x ↦ particleCount (fun i ↦ c * (x i - E)) A
    with hFdef
  have hF : Measurable F := (measurable_particleCount hA).comp (by fun_prop)
  have hFσ : ∀ (σ : Equiv.Perm (Fin (n + 1))) (x : Fin (n + 1) → ℝ), F (x ∘ σ) = F x :=
    fun σ x ↦ particleCount_comp_equiv σ (fun i ↦ c * (x i - E)) A
  -- the count of the Gaussian matrix has the law of the count of the ordered GUE eigenvalues
  have hlaw : HasLaw (fun g ↦ F (isHermitian_gaussianEnsemble 2 (n + 1) g).eigenvalues)
      ((gueMeasure (n + 1)).map (F ∘ orderedEigenvalues))
      (Measure.pi fun _ ↦ gaussianReal 0 1) := by
    have h := map_comp_eigenvalues_gaussianEnsemble (Or.inr rfl) hF hFσ
    rw [Nat.cast_ofNat] at h
    rw [map_comp_orderedEigenvalues_gueMeasure hF hFσ, ← h]
    exact hasLaw_map (hF.comp (measurable_eigenvalues.comp (measurable_gaussianEnsemble.subtype_mk
      (h := isHermitian_gaussianEnsemble 2 (n + 1))))).aemeasurable
  have hcomp := hlaw.comp (hG n)
  have h0 : MeasurableSet ({0} : Set ℕ) := measurableSet_singleton 0
  have hP := map_measureReal_apply_of_aemeasurable hcomp.aemeasurable h0
  rw [hcomp.map_eq, map_measureReal_apply (hF.comp continuous_orderedEigenvalues.measurable) h0]
    at hP
  have hgue : {H | particleCount (fun i ↦ c * (orderedEigenvalues H i - E)) A = 0} =
      (F ∘ orderedEigenvalues (𝕜 := ℂ)) ⁻¹' {0} := by
    ext H
    simp only [mem_ofPred_eq, mem_preimage, Function.comp_apply, mem_singleton_iff, hFdef]
  have hgauss : {ω | ∀ i, c * ((isHermitian_gaussianEnsemble 2 (n + 1) (G n ω)).eigenvalues i -
      E) ∉ A} =
      ((fun g ↦ F (isHermitian_gaussianEnsemble 2 (n + 1) g).eigenvalues) ∘ G n) ⁻¹' {0} := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, Function.comp_apply, mem_singleton_iff, hFdef,
      particleCount_eq_zero_iff]
  rw [hgue, hgauss]
  exact hP

/-- **Joint count laws in the bulk of the GUE** (Anderson–Guionnet–Zeitouni, Theorem 3.1.1 and
Exercise 3.7.5; Soshnikov, Theorem 2). For `|E| < 2` and pairwise disjoint bounded measurable
windows `B 0, …, B (m - 1)`, the sine kernel has a joint count law `Q` on the windows
(`TauCeti.IsJointCountLaw`), and the probability that the numbers of eigenvalues of the GUE of
size `N = n + 1`, rescaled about `E` by `N ρ_sc(E) = N √(4 - E²) / (2π)`, in the windows are
`a 0, …, a (m - 1)` tends to `Q {a}`, for every count vector `a`. -/
theorem exists_isJointCountLaw_sineKernel_tendsto_gueMeasure (hE : |E| < 2) {m : ℕ}
    {B : Fin m → Set ℝ} (hB : ∀ j, MeasurableSet (B j)) (hBb : ∀ j, Bornology.IsBounded (B j))
    (hd : Pairwise (Disjoint on B)) :
    ∃ Q, IsJointCountLaw sineKernel volume B Q ∧ ∀ a, Tendsto (fun n : ℕ ↦
      (gueMeasure (n + 1)).real {H | (fun j ↦ ((PointMeasure.ofTuple fun i ↦
        (n + 1) * √(4 - E ^ 2) / (2 * π) * (orderedEigenvalues H i - E)).count (B j)).toNat) = a})
      atTop (𝓝 (Q.real {a})) := by
  have hW : Bornology.IsBounded (⋃ j, B j) := Bornology.isBounded_iUnion.2 hBb
  have hs : IsCompact (closure (⋃ j, B j)) := hW.isCompact_closure
  have : IsFiniteMeasure (volume.restrict (⋃ j, B j)) :=
    isFiniteMeasure_restrict.2 (hW.measure_lt_top (μ := volume)).ne
  have hu := (tendstoLocallyUniformly_iff_forall_isCompact.1
    (tendstoLocallyUniformly_hermiteKernel_bulk hE)) _ (hs.prod hs)
  refine IsDeterminantal.exists_isJointCountLaw_tendsto_measureReal (c := 1)
    (Pᵢ := fun n ↦ gueMeasure (n + 1))
    (Nᵢ := fun n H ↦ PointMeasure.ofTuple fun i ↦
      ((n : ℝ) + 1) * √(4 - E ^ 2) / (2 * π) * (orderedEigenvalues H i - E))
    (Kᵢ := fun n x y ↦ |((n : ℝ) + 1) * √(4 - E ^ 2) / (2 * π)|⁻¹ * hermiteKernel (n + 1)
      (E + (((n : ℝ) + 1) * √(4 - E ^ 2) / (2 * π))⁻¹ * x)
      (E + (((n : ℝ) + 1) * √(4 - E ^ 2) / (2 * π))⁻¹ * y))
    (fun n ↦ isDeterminantal_ofTuple_mul_sub_orderedEigenvalues_gueMeasure (n := n + 1)
      (bulkRate_pos hE n).ne' E)
    (fun n ↦ isAEPSDKernel_mul_hermiteKernel _ E) hB (fun j ↦ (hBb j).isCompact_closure) hd
    (ae_restrict_of_forall_mem (MeasurableSet.iUnion hB) fun x hx ↦ subset_closure hx) ?_
    continuous_sineKernel.measurable
    (fun x _ y _ ↦ by rw [Real.norm_eq_abs]; exact abs_sineKernel_le_one x y)
  simpa only [abs_bulkRate_inv hE, inv_div] using hu

end TauCeti.Probability
