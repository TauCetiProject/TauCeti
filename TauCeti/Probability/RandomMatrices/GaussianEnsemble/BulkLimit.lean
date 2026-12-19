/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Determinantal.Kernel.Fredholm
public import TauCeti.Probability.Determinantal.SineKernel
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.LocalScaling
import TauCeti.Analysis.ODE.PerturbedOscillator
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Centre

/-!
# The bulk scaling limit of the GUE at the centre

The GUE of size `n`, normalized so that its spectrum fills `[-2, 2]`, has semicircle density
`ρ_sc(0) = 1 / π` at the centre of the spectrum. Rescaled by `n ρ_sc(0) = n / π`, its eigenvalues
form a determinantal point process with kernel `(π / n) Kₙ(π x / n, π y / n)`, where `Kₙ` is the
Hermite kernel `TauCeti.Probability.hermiteKernel` (see
`TauCeti.Probability.isDeterminantal_ofTuple_mul_sub_orderedEigenvalues_gueMeasure`). This file
proves that these kernels converge to the sine kernel `TauCeti.sineKernel`,
`sin (π (x - y)) / (π (x - y))`, uniformly on compact subsets of `ℝ²`, and deduces the bulk gap
probability limit at the centre: for every bounded measurable window `A`, the probability that no
rescaled eigenvalue lies in `A` tends to the Fredholm determinant `det (I - K_sine)` on `L²(A)`
(Anderson–Guionnet–Zeitouni, Theorem 3.1.1), both for the GUE measure and for the GUE matrices
`gaussianEnsemble 2 n` built from independent standard Gaussian coordinates.

The proof follows the route through the Christoffel–Darboux formula. With `s = √(2n)`,
`f(t) = s^(1/2) ψₙ(t / s)` and `g(t) = s^(1/2) ψ_{n-1}(t / s)` for the Hermite functions `ψₖ`,
the rescaled kernel off the diagonal is `(f(πx) g(πy) - g(πx) f(πy)) / (2 (x - y))`. Near the
centre `f` and `g` are perturbations of the trigonometric functions `a cos t + b sin t` and
`b cos t - a sin t`, with `a = s^(1/2) ψₙ(0)` and `b = s^(1/2) ψ_{n-1}(0)`, uniformly on compact
sets together with their derivatives
(`TauCeti.abs_hermiteFunction_div_sub_le`, `TauCeti.abs_deriv_hermiteFunction_div_sub_le`), and
the trigonometric functions give exactly `(a² + b²) sin (π (x - y)) / (2 (x - y))`. The mean
value inequality bounds the difference quotient uniformly, including near the diagonal, and
`a² + b² → 2 / π` by Wallis' product
(`TauCeti.tendsto_sqrt_mul_hermiteFunction_apply_zero_sq_add_sq`).

## Main results

* `TauCeti.Probability.tendstoLocallyUniformly_hermiteKernel_bulk`: the rescaled Hermite kernels
  `(π / n) Kₙ(π x / n, π y / n)` converge locally uniformly to the sine kernel.
* `TauCeti.Probability.tendsto_measureReal_gueMeasure_particleCount_bulk_eq_zero`: the bulk gap
  probability of the GUE at the centre tends to the Fredholm determinant of the sine kernel.
* `TauCeti.Probability.tendsto_measureReal_forall_eigenvalues_gaussianEnsemble_bulk_notMem`: the
  same limit for the eigenvalues of `gaussianEnsemble 2 (n + 1)` with Gaussian coordinates.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*,
  Cambridge University Press (2010), Theorem 3.1.1, Lemma 3.2.7 and §3.5.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Real Function Matrix selfAdjoint

namespace TauCeti.Probability

/-- The scale `s = √(2(n + 1))` of the size `n + 1` kernel near the centre. -/
private def bulkScale (n : ℕ) : ℝ := √(2 * ((n : ℝ) + 1))

/-- The rescaled Hermite function `t ↦ s^(1/2) ψₖ(t / s)` with `s = √(2(n + 1))`. -/
private def bulkFn (n k : ℕ) (t : ℝ) : ℝ :=
  √(bulkScale n) * hermiteFunction k (t / bulkScale n)

/-- The derivative of `TauCeti.Probability.bulkFn n k`. -/
private def bulkDeriv (n k : ℕ) (t : ℝ) : ℝ :=
  √(bulkScale n) * (deriv (hermiteFunction k) (t / bulkScale n) / bulkScale n)

/-- The coefficient `a = s^(1/2) ψ_{n+1}(0)`. -/
private def bulkA (n : ℕ) : ℝ := √(bulkScale n) * hermiteFunction (n + 1) 0

/-- The coefficient `b = s^(1/2) ψₙ(0)`. -/
private def bulkB (n : ℕ) : ℝ := √(bulkScale n) * hermiteFunction n 0

/-- The size `1 / (2(n + 1)) + T² / (4(n + 1)²)` of the perturbation on `[-T, T]`. -/
private def bulkDelta (n : ℕ) (T : ℝ) : ℝ :=
  1 / (2 * ((n : ℝ) + 1)) + T ^ 2 / (4 * ((n : ℝ) + 1) ^ 2)

/-- The error bound `δ (|a| + |b|) exp ((1 + δ) T)` of the comparison on `[-T, T]`. -/
private def bulkEta (n : ℕ) (T : ℝ) : ℝ :=
  bulkDelta n T * (|bulkA n| + |bulkB n|) * exp ((1 + bulkDelta n T) * T)

private theorem bulkScale_pos (n : ℕ) : 0 < bulkScale n := sqrt_pos.2 (by positivity)

private theorem bulkScale_sq (n : ℕ) : bulkScale n ^ 2 = 2 * ((n : ℝ) + 1) :=
  sq_sqrt (by positivity)

private theorem hasDerivAt_bulkFn (n k : ℕ) (t : ℝ) :
    HasDerivAt (bulkFn n k) (bulkDeriv n k t) t :=
  (hasDerivAt_hermiteFunction_div k (bulkScale n) t).const_mul _

/-- The comparison of `bulkFn n k` and its derivative with trigonometric functions, when the
perturbation coefficient `|(2k + 1) / s² - 1|` is `1 / (2(n + 1))`. -/
private theorem abs_bulk_sub_le (n k : ℕ)
    (hk : |(2 * (k : ℝ) + 1) / bulkScale n ^ 2 - 1| = 1 / (2 * ((n : ℝ) + 1))) {T t : ℝ}
    (ht : t ∈ Icc (-T) T) :
    |bulkFn n k t - (√(bulkScale n) * hermiteFunction k 0 * cos t +
        √(bulkScale n) * (√(2 * k) * hermiteFunction (k - 1) 0 / bulkScale n) * sin t)| ≤
      bulkDelta n T * (|√(bulkScale n) * hermiteFunction k 0| +
        |√(bulkScale n) * (√(2 * k) * hermiteFunction (k - 1) 0 / bulkScale n)|) *
          exp ((1 + bulkDelta n T) * T) ∧
    |bulkDeriv n k t - (√(bulkScale n) * (√(2 * k) * hermiteFunction (k - 1) 0 / bulkScale n) *
        cos t - √(bulkScale n) * hermiteFunction k 0 * sin t)| ≤
      bulkDelta n T * (|√(bulkScale n) * hermiteFunction k 0| +
        |√(bulkScale n) * (√(2 * k) * hermiteFunction (k - 1) 0 / bulkScale n)|) *
          exp ((1 + bulkDelta n T) * T) := by
  have hs := bulkScale_pos n
  have hδ : |(2 * (k : ℝ) + 1) / bulkScale n ^ 2 - 1| + T ^ 2 / bulkScale n ^ 4 =
      bulkDelta n T := by
    rw [hk, bulkDelta, show bulkScale n ^ 4 = (bulkScale n ^ 2) ^ 2 by ring, bulkScale_sq]
    ring
  have hδ0 : 0 ≤ bulkDelta n T := by rw [bulkDelta]; positivity
  have hexp : exp ((1 + bulkDelta n T) * |t|) ≤ exp ((1 + bulkDelta n T) * T) :=
    exp_le_exp.2 (mul_le_mul_of_nonneg_left (abs_le.2 ⟨ht.1, ht.2⟩) (by linarith))
  have h1 := abs_hermiteFunction_div_sub_le (k := k) (s := bulkScale n) ht
  have h2 := abs_deriv_hermiteFunction_div_sub_le (k := k) (s := bulkScale n) ht
  rw [hδ] at h1 h2
  have hss : 0 ≤ √(bulkScale n) := sqrt_nonneg _
  constructor
  · calc _ = √(bulkScale n) * |hermiteFunction k (t / bulkScale n) - (hermiteFunction k 0 * cos t
          + √(2 * k) * hermiteFunction (k - 1) 0 / bulkScale n * sin t)| := by
          rw [bulkFn, ← abs_of_nonneg hss, ← abs_mul, abs_of_nonneg hss]
          ring_nf
      _ ≤ √(bulkScale n) * (bulkDelta n T * (|hermiteFunction k 0| +
          |√(2 * k) * hermiteFunction (k - 1) 0 / bulkScale n|) *
            exp ((1 + bulkDelta n T) * T)) := by
          gcongr
          exact h1.trans (by gcongr)
      _ = _ := by
          rw [abs_mul (√(bulkScale n)), abs_mul (√(bulkScale n)), abs_of_nonneg hss]
          ring
  · calc _ = √(bulkScale n) * |deriv (hermiteFunction k) (t / bulkScale n) / bulkScale n -
          (√(2 * k) * hermiteFunction (k - 1) 0 / bulkScale n * cos t -
            hermiteFunction k 0 * sin t)| := by
          rw [bulkDeriv, ← abs_of_nonneg hss, ← abs_mul, abs_of_nonneg hss]
          ring_nf
      _ ≤ √(bulkScale n) * (bulkDelta n T * (|hermiteFunction k 0| +
          |√(2 * k) * hermiteFunction (k - 1) 0 / bulkScale n|) *
            exp ((1 + bulkDelta n T) * T)) := by
          gcongr
          exact h2.trans (by gcongr)
      _ = _ := by
          rw [abs_mul (√(bulkScale n)), abs_mul (√(bulkScale n)), abs_of_nonneg hss]
          ring

/-- The rescaled Hermite function `f = bulkFn n (n + 1)` is close to `a cos t + b sin t`, and
its derivative to `b cos t - a sin t`. -/
private theorem abs_bulkFn_succ_sub_le (n : ℕ) {T t : ℝ} (ht : t ∈ Icc (-T) T) :
    |bulkFn n (n + 1) t - (bulkA n * cos t + bulkB n * sin t)| ≤ bulkEta n T ∧
      |bulkDeriv n (n + 1) t - (bulkB n * cos t - bulkA n * sin t)| ≤ bulkEta n T := by
  have hs := bulkScale_pos n
  have hk : |(2 * ((n + 1 : ℕ) : ℝ) + 1) / bulkScale n ^ 2 - 1| = 1 / (2 * ((n : ℝ) + 1)) := by
    have h : (2 * ((n : ℝ) + 1) + 1) / (2 * ((n : ℝ) + 1)) - 1 = 1 / (2 * ((n : ℝ) + 1)) := by
      field_simp
      ring
    rw [bulkScale_sq]
    push_cast
    rw [h, abs_of_nonneg (by positivity)]
  have hc : √(2 * ((n + 1 : ℕ) : ℝ)) * hermiteFunction (n + 1 - 1) 0 / bulkScale n =
      hermiteFunction n 0 := by
    rw [Nat.add_sub_cancel, show √(2 * ((n + 1 : ℕ) : ℝ)) = bulkScale n by
      rw [bulkScale]; push_cast; ring_nf]
    field_simp
  simpa only [hc, bulkEta, bulkA, bulkB] using abs_bulk_sub_le n (n + 1) hk ht

/-- The rescaled Hermite function `g = bulkFn n n` is close to `b cos t - a sin t`, and its
derivative to `-a cos t - b sin t`. -/
private theorem abs_bulkFn_sub_le (n : ℕ) {T t : ℝ} (ht : t ∈ Icc (-T) T) :
    |bulkFn n n t - (bulkB n * cos t - bulkA n * sin t)| ≤ bulkEta n T ∧
      |bulkDeriv n n t - (-bulkA n * cos t - bulkB n * sin t)| ≤ bulkEta n T := by
  have hs := bulkScale_pos n
  have hk : |(2 * (n : ℝ) + 1) / bulkScale n ^ 2 - 1| = 1 / (2 * ((n : ℝ) + 1)) := by
    have h : (2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1)) - 1 = -(1 / (2 * ((n : ℝ) + 1))) := by
      field_simp
      ring
    rw [bulkScale_sq, h, abs_neg, abs_of_nonneg (by positivity)]
  have hc : √(2 * (n : ℝ)) * hermiteFunction (n - 1) 0 / bulkScale n =
      -hermiteFunction (n + 1) 0 := by
    have h := sqrt_mul_hermiteFunction_succ_apply_zero n
    rw [div_eq_iff hs.ne', bulkScale]
    linear_combination h
  have h := abs_bulk_sub_le n n hk ht
  simp only [hc, mul_neg, neg_mul, abs_neg] at h
  refine ⟨?_, ?_⟩
  · convert h.1 using 2
    · rw [bulkA, bulkB]; ring
    · rw [bulkEta, bulkA, bulkB]; ring
  · convert h.2 using 2
    · rw [bulkA, bulkB]; ring
    · rw [bulkEta, bulkA, bulkB]; ring

private theorem sqrt_half_eq_bulkScale (n : ℕ) : √(((n + 1 : ℕ) : ℝ) / 2) = bulkScale n / 2 := by
  rw [← sqrt_sq (by have := bulkScale_pos n; positivity : 0 ≤ bulkScale n / 2), div_pow,
    bulkScale_sq]
  push_cast
  ring_nf

/-- At the bulk scale, the Hermite kernel of size `N = n + 1` is
`(s / 2) ∑_{k<N} ψₖ(π x / s) ψₖ(π y / s)`. -/
private theorem hermiteKernel_bulk_eq_sum (n : ℕ) (x y : ℝ) :
    hermiteKernel (n + 1) (π / (n + 1) * x) (π / (n + 1) * y) =
      bulkScale n / 2 * ∑ k ∈ Finset.range (n + 1),
        hermiteFunction k (π * x / bulkScale n) * hermiteFunction k (π * y / bulkScale n) := by
  have hs := bulkScale_pos n
  have harg : ∀ z : ℝ, √(((n + 1 : ℕ) : ℝ) / 2) * (π / (n + 1) * z) = π * z / bulkScale n := by
    intro z
    rw [sqrt_half_eq_bulkScale]
    field_simp
    linear_combination z * bulkScale_sq n
  rw [hermiteKernel_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hermiteEnsembleFunction_def, hermiteEnsembleFunction_def, harg, harg]
  have hsq : √(√(((n + 1 : ℕ) : ℝ) / 2)) * √(√(((n + 1 : ℕ) : ℝ) / 2)) = bulkScale n / 2 := by
    rw [mul_self_sqrt (sqrt_nonneg _), sqrt_half_eq_bulkScale]
  linear_combination hermiteFunction k (π * x / bulkScale n) *
    hermiteFunction k (π * y / bulkScale n) * hsq

/-- The **Christoffel–Darboux form of the rescaled Hermite kernel**: off the diagonal,
`(π / N) K_N(π x / N, π y / N) = (f(πx) g(πy) - g(πx) f(πy)) / (2 (x - y))` for `N = n + 1`. -/
private theorem bulk_hermiteKernel_eq (n : ℕ) {x y : ℝ} (hxy : x ≠ y) :
    π / (n + 1) * hermiteKernel (n + 1) (π / (n + 1) * x) (π / (n + 1) * y) =
      (bulkFn n (n + 1) (π * x) * bulkFn n n (π * y) -
        bulkFn n n (π * x) * bulkFn n (n + 1) (π * y)) / (2 * (x - y)) := by
  have hs := bulkScale_pos n
  set N := hermiteFunction (n + 1) (π * x / bulkScale n) * hermiteFunction n (π * y / bulkScale n) -
    hermiteFunction n (π * x / bulkScale n) * hermiteFunction (n + 1) (π * y / bulkScale n)
  set S := ∑ k ∈ Finset.range (n + 1),
    hermiteFunction k (π * x / bulkScale n) * hermiteFunction k (π * y / bulkScale n)
  have hcd := sub_mul_sum_hermiteFunction_mul (n + 1) (π * x / bulkScale n) (π * y / bulkScale n)
  rw [Nat.add_sub_cancel, sqrt_half_eq_bulkScale] at hcd
  -- Christoffel–Darboux, multiplied through by the scale
  have hcd' : π * (x - y) * S = bulkScale n ^ 2 / 2 * N := by
    have hxs : π * (x - y) = bulkScale n * (π * x / bulkScale n - π * y / bulkScale n) := by
      field_simp
    rw [hxs, mul_assoc, hcd]
    ring
  have hn : ((n : ℝ) + 1) = bulkScale n ^ 2 / 2 := by rw [bulkScale_sq]; ring
  rw [hermiteKernel_bulk_eq_sum, eq_div_iff (mul_ne_zero two_ne_zero (sub_ne_zero.2 hxy))]
  simp only [bulkFn]
  calc π / (n + 1) * (bulkScale n / 2 * S) * (2 * (x - y))
      = bulkScale n / (n + 1) * (π * (x - y) * S) := by ring
    _ = bulkScale n * N := by
        rw [hcd', hn]
        field_simp
    _ = _ := by linear_combination -N * mul_self_sqrt hs.le

/-- The trigonometric identity behind the sine kernel. -/
private theorem mul_sub_mul_eq_mul_sin_sub (a b u v : ℝ) :
    (a * cos u + b * sin u) * (b * cos v - a * sin v) -
      (b * cos u - a * sin u) * (a * cos v + b * sin v) = (a ^ 2 + b ^ 2) * sin (u - v) := by
  rw [sin_sub]
  ring

/-- The uniform error bound `C = 2 (η (A + η) + A η)` of the difference quotient, with
`A = |a| + |b|`. -/
private def bulkC (n : ℕ) (T : ℝ) : ℝ :=
  2 * (bulkEta n T * (|bulkA n| + |bulkB n| + bulkEta n T) +
    (|bulkA n| + |bulkB n|) * bulkEta n T)

/-- The trigonometric approximant `F(r) = a cos r + b sin r` of `bulkFn n (n + 1)`. -/
private def bulkF (n : ℕ) (r : ℝ) : ℝ := bulkA n * cos r + bulkB n * sin r

/-- The trigonometric approximant `G(r) = b cos r - a sin r` of `bulkFn n n`. -/
private def bulkG (n : ℕ) (r : ℝ) : ℝ := bulkB n * cos r - bulkA n * sin r

private theorem abs_bulkF_le (n : ℕ) (r : ℝ) : |bulkF n r| ≤ |bulkA n| + |bulkB n| :=
  abs_mul_cos_add_mul_sin_le _ _ r

private theorem abs_bulkG_le (n : ℕ) (r : ℝ) : |bulkG n r| ≤ |bulkA n| + |bulkB n| := by
  have h := abs_mul_cos_add_mul_sin_le (bulkB n) (-bulkA n) r
  rw [abs_neg, add_comm (|bulkB n|)] at h
  simpa only [bulkG, neg_mul, ← sub_eq_add_neg] using h

/-- The four comparison bounds of `f`, `g` and their derivatives on `[-T, T]`. -/
private theorem abs_bulk_approx_le (n : ℕ) {T r : ℝ} (hr : r ∈ Icc (-T) T) :
    |bulkFn n (n + 1) r - bulkF n r| ≤ bulkEta n T ∧ |bulkFn n n r - bulkG n r| ≤ bulkEta n T ∧
      |bulkDeriv n (n + 1) r - bulkG n r| ≤ bulkEta n T ∧
        |bulkDeriv n n r + bulkF n r| ≤ bulkEta n T := by
  obtain ⟨h1, h2⟩ := abs_bulkFn_succ_sub_le n hr
  obtain ⟨h3, h4⟩ := abs_bulkFn_sub_le n hr
  refine ⟨h1, h3, h2, ?_⟩
  convert h4 using 2
  simp only [bulkF]
  ring

/-- The Christoffel–Darboux numerator minus its trigonometric approximant, as a function of the
first variable `r` with the second variable `v` fixed. -/
private def bulkNum (n : ℕ) (v r : ℝ) : ℝ :=
  (bulkFn n (n + 1) r * bulkFn n n v - bulkFn n n r * bulkFn n (n + 1) v) -
    (bulkF n r * bulkG n v - bulkG n r * bulkF n v)

/-- The derivative of `TauCeti.Probability.bulkNum n v` in `r`. -/
private def bulkNum' (n : ℕ) (v r : ℝ) : ℝ :=
  (bulkDeriv n (n + 1) r * bulkFn n n v - bulkDeriv n n r * bulkFn n (n + 1) v) -
    (bulkG n r * bulkG n v + bulkF n r * bulkF n v)

private theorem hasDerivAt_bulkNum (n : ℕ) (v r : ℝ) :
    HasDerivAt (bulkNum n v) (bulkNum' n v r) r := by
  have h1 := ((hasDerivAt_bulkFn n (n + 1) r).mul_const (bulkFn n n v)).sub
    ((hasDerivAt_bulkFn n n r).mul_const (bulkFn n (n + 1) v))
  have hFd : HasDerivAt (bulkF n) (bulkA n * -sin r + bulkB n * cos r) r :=
    ((hasDerivAt_cos r).const_mul _).add ((hasDerivAt_sin r).const_mul _)
  have hGd : HasDerivAt (bulkG n) (bulkB n * -sin r - bulkA n * cos r) r :=
    ((hasDerivAt_cos r).const_mul _).sub ((hasDerivAt_sin r).const_mul _)
  refine HasDerivAt.congr_deriv
    (h1.sub ((hFd.mul_const (bulkG n v)).sub (hGd.mul_const (bulkF n v)))) ?_
  simp only [bulkNum', bulkF, bulkG]
  ring

/-- The derivative of the numerator difference is bounded by `C` on `[-T, T]`. -/
private theorem abs_bulkNum'_le (n : ℕ) {T r v : ℝ} (hr : r ∈ Icc (-T) T) (hv : v ∈ Icc (-T) T) :
    |bulkNum' n v r| ≤ bulkC n T := by
  obtain ⟨-, -, h3, h4⟩ := abs_bulk_approx_le n hr
  obtain ⟨h1v, h2v, -, -⟩ := abs_bulk_approx_le n hv
  have hη0 : 0 ≤ bulkEta n T := (abs_nonneg _).trans h3
  have hA0 : 0 ≤ |bulkA n| + |bulkB n| := by positivity
  -- the values of `f` and `g` at `v` are within `η` of the approximants
  have hfv : |bulkFn n (n + 1) v| ≤ |bulkA n| + |bulkB n| + bulkEta n T := by
    calc |bulkFn n (n + 1) v| = |bulkF n v + (bulkFn n (n + 1) v - bulkF n v)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_bulkF_le n v) h1v)
  have hgv : |bulkFn n n v| ≤ |bulkA n| + |bulkB n| + bulkEta n T := by
    calc |bulkFn n n v| = |bulkG n v + (bulkFn n n v - bulkG n v)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_bulkG_le n v) h2v)
  have heq : bulkNum' n v r = (bulkDeriv n (n + 1) r - bulkG n r) * bulkFn n n v +
      bulkG n r * (bulkFn n n v - bulkG n v) - (bulkDeriv n n r + bulkF n r) * bulkFn n (n + 1) v +
        bulkF n r * (bulkFn n (n + 1) v - bulkF n v) := by
    simp only [bulkNum']
    ring
  have e1 := mul_le_mul h3 hgv (abs_nonneg _) hη0
  have e2 := mul_le_mul (abs_bulkG_le n r) h2v (abs_nonneg _) hA0
  have e3 := mul_le_mul h4 hfv (abs_nonneg _) hη0
  have e4 := mul_le_mul (abs_bulkF_le n r) h1v (abs_nonneg _) hA0
  rw [← abs_mul] at e1 e2 e3 e4
  rw [heq, bulkC]
  calc _ ≤ |(bulkDeriv n (n + 1) r - bulkG n r) * bulkFn n n v| +
        |bulkG n r * (bulkFn n n v - bulkG n v)| +
          |(bulkDeriv n n r + bulkF n r) * bulkFn n (n + 1) v| +
            |bulkF n r * (bulkFn n (n + 1) v - bulkF n v)| :=
        (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
          (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    _ ≤ _ := by linarith

/-- Off the diagonal, the difference between the rescaled Hermite kernel and `(π / 2)(a² + b²)`
times the sine kernel is the numerator difference divided by `2 (x - y)`. -/
private theorem bulk_hermiteKernel_sub_eq (n : ℕ) {x y : ℝ} (hxy : x ≠ y) :
    π / (n + 1) * hermiteKernel (n + 1) (π / (n + 1) * x) (π / (n + 1) * y) -
      π / 2 * (bulkA n ^ 2 + bulkB n ^ 2) * sineKernel x y =
        bulkNum n (π * y) (π * x) / (2 * (x - y)) := by
  have hxy' : x - y ≠ 0 := sub_ne_zero.2 hxy
  rw [bulk_hermiteKernel_eq n hxy, sineKernel_of_ne hxy, bulkNum, bulkF, bulkG, bulkF, bulkG,
    mul_sub_mul_eq_mul_sin_sub, ← mul_sub]
  field_simp

/-- Off the diagonal, the rescaled Hermite kernel is within `(π / 2) C` of `(π / 2)(a² + b²)`
times the sine kernel, by the mean value inequality applied to the Christoffel–Darboux
numerator. -/
private theorem abs_bulk_hermiteKernel_sub_le_of_ne (n : ℕ) {T x y : ℝ} (hx : π * x ∈ Icc (-T) T)
    (hy : π * y ∈ Icc (-T) T) (hxy : x ≠ y) :
    |π / (n + 1) * hermiteKernel (n + 1) (π / (n + 1) * x) (π / (n + 1) * y) -
        π / 2 * (bulkA n ^ 2 + bulkB n ^ 2) * sineKernel x y| ≤ π / 2 * bulkC n T := by
  have hmvt := (convex_Icc (-T) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ ↦ (hasDerivAt_bulkNum n (π * y) r).hasDerivWithinAt)
    (fun r hr ↦ (abs_bulkNum'_le n hr hy)) hy hx
  have hφv : bulkNum n (π * y) (π * y) = 0 := by
    simp only [bulkNum]
    ring
  rw [hφv, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, ← mul_sub, abs_mul,
    abs_of_pos pi_pos] at hmvt
  rw [bulk_hermiteKernel_sub_eq n hxy, abs_div, abs_mul, abs_two, div_le_iff₀ (by
    have := sub_ne_zero.2 hxy; positivity)]
  calc |bulkNum n (π * y) (π * x)| ≤ bulkC n T * (π * |x - y|) := hmvt
    _ = π / 2 * bulkC n T * (2 * |x - y|) := by ring

/-- The rescaled Hermite kernel is continuous in its second variable. -/
private theorem continuous_bulk_hermiteKernel (n : ℕ) (x : ℝ) :
    Continuous fun y ↦ π / (n + 1) * hermiteKernel (n + 1) (π / (n + 1) * x) (π / (n + 1) * y) := by
  simp only [hermiteKernel_eq_sum]
  fun_prop

/-- On the square `[-T, T]²`, including its diagonal, the rescaled Hermite kernel is within
`(π / 2) C` of `(π / 2)(a² + b²)` times the sine kernel, with `C` computed on
`[-π (T + 1), π (T + 1)]`. -/
private theorem abs_bulk_hermiteKernel_sub_le (n : ℕ) {T x y : ℝ} (hx : |x| ≤ T) (hy : |y| ≤ T) :
    |π / (n + 1) * hermiteKernel (n + 1) (π / (n + 1) * x) (π / (n + 1) * y) -
        π / 2 * (bulkA n ^ 2 + bulkB n ^ 2) * sineKernel x y| ≤
      π / 2 * bulkC n (π * (T + 1)) := by
  have hmem : ∀ z : ℝ, |z| ≤ T + 1 → π * z ∈ Icc (-(π * (T + 1))) (π * (T + 1)) := fun z hz ↦ by
    have := abs_le.1 hz
    constructor <;> nlinarith [pi_pos]
  rcases ne_or_eq x y with hxy | rfl
  · exact abs_bulk_hermiteKernel_sub_le_of_ne n (hmem x (by linarith)) (hmem y (by linarith)) hxy
  · -- on the diagonal, approach `(x, x)` along `(x, x + 1 / (j + 1))`
    have hlim : Tendsto (fun j : ℕ ↦ x + 1 / ((j : ℝ) + 1)) atTop (𝓝 x) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add x
    have hcont : Continuous fun y ↦ |π / (n + 1) * hermiteKernel (n + 1) (π / (n + 1) * x)
        (π / (n + 1) * y) - π / 2 * (bulkA n ^ 2 + bulkB n ^ 2) * sineKernel x y| :=
      ((continuous_bulk_hermiteKernel n x).sub (continuous_const.mul
        (continuous_sineKernel.comp (continuous_const.prodMk continuous_id)))).abs
    refine le_of_tendsto' ((hcont.tendsto x).comp hlim) fun j ↦ ?_
    have hj : 0 < 1 / ((j : ℝ) + 1) := by positivity
    have hj1 : 1 / ((j : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
    refine abs_bulk_hermiteKernel_sub_le_of_ne n (hmem x (by linarith)) (hmem _ ?_) (by linarith)
    calc |x + 1 / ((j : ℝ) + 1)| ≤ |x| + |1 / ((j : ℝ) + 1)| := abs_add_le _ _
      _ ≤ T + 1 := by rw [abs_of_pos hj]; linarith

/-- The coefficients satisfy `a² + b² = √(2(n+1)) (ψ_{n+1}(0)² + ψₙ(0)²)`, which tends to
`2 / π`. -/
private theorem tendsto_bulkA_sq_add_bulkB_sq :
    Tendsto (fun n ↦ bulkA n ^ 2 + bulkB n ^ 2) atTop (𝓝 (2 / π)) := by
  refine tendsto_sqrt_mul_hermiteFunction_apply_zero_sq_add_sq.congr fun n ↦ ?_
  rw [bulkA, bulkB, mul_pow, mul_pow, sq_sqrt (bulkScale_pos n).le, bulkScale]
  ring

/-- The comparison error tends to `0`. -/
private theorem tendsto_bulkC (T : ℝ) : Tendsto (fun n ↦ bulkC n T) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hδ : Tendsto (fun n ↦ bulkDelta n T) atTop (𝓝 0) := by
    have := (hinv.const_mul (1 / 2)).add ((hinv.pow 2).const_mul (T ^ 2 / 4))
    simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
    refine this.congr fun n ↦ ?_
    rw [bulkDelta]
    field_simp
  -- `|a| + |b| ≤ (a² + b²) / 2 + 1`, a convergent bound
  set U : ℕ → ℝ := fun n ↦ (bulkA n ^ 2 + bulkB n ^ 2) / 2 + 1 with hU
  have hUlim : Tendsto U atTop (𝓝 ((2 / π) / 2 + 1)) :=
    (tendsto_bulkA_sq_add_bulkB_sq.div_const 2).add_const 1
  have hAU : ∀ n, |bulkA n| + |bulkB n| ≤ U n := fun n ↦ by
    simp only [hU]
    nlinarith [sq_nonneg (|bulkA n| - 1), sq_nonneg (|bulkB n| - 1), sq_abs (bulkA n),
      sq_abs (bulkB n)]
  have hexp : Tendsto (fun n ↦ exp ((1 + bulkDelta n T) * T)) atTop (𝓝 (exp ((1 + 0) * T))) :=
    ((continuous_exp.tendsto _).comp (((hδ.const_add 1).mul_const T)))
  have hη0 : ∀ n, 0 ≤ bulkEta n T := fun n ↦ by rw [bulkEta, bulkDelta]; positivity
  have hηU : ∀ n, bulkEta n T ≤ bulkDelta n T * U n * exp ((1 + bulkDelta n T) * T) := fun n ↦ by
    rw [bulkEta]
    gcongr
    · rw [bulkDelta]; positivity
    · exact hAU n
  have hη : Tendsto (fun n ↦ bulkEta n T) atTop (𝓝 0) := by
    have := (hδ.mul hUlim).mul hexp
    rw [zero_mul, zero_mul] at this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this hη0 hηU
  have hCU : ∀ n, bulkC n T ≤ 2 * (bulkEta n T * (U n + bulkEta n T) + U n * bulkEta n T) :=
    fun n ↦ by
      rw [bulkC]
      have := hAU n
      have := hη0 n
      gcongr
  have hC0 : ∀ n, 0 ≤ bulkC n T := fun n ↦ by rw [bulkC]; have := hη0 n; positivity
  have hlim := ((hη.mul (hUlim.add hη)).add (hUlim.mul hη)).const_mul 2
  rw [zero_mul, mul_zero, add_zero, mul_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim hC0 hCU

/-- **The bulk scaling limit of the Hermite kernel at the centre** (Anderson–Guionnet–Zeitouni,
Theorem 3.1.1 and §3.5): the Hermite kernels `K_N` of the GUE of size `N = n + 1`, rescaled by
the semicircle density `ρ_sc(0) = 1 / π` at the centre, converge to the sine kernel uniformly on
compact subsets of `ℝ²`:
`(π / N) K_N(π x / N, π y / N) → sin (π (x - y)) / (π (x - y))`. -/
theorem tendstoLocallyUniformly_hermiteKernel_bulk :
    TendstoLocallyUniformly (fun n : ℕ ↦ uncurry fun x y ↦
      π / (n + 1) * hermiteKernel (n + 1) (π / (n + 1) * x) (π / (n + 1) * y))
      (uncurry sineKernel) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨T, hT⟩ := hK.isBounded.exists_norm_le
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hab : Tendsto (fun n ↦ π / 2 * (bulkA n ^ 2 + bulkB n ^ 2)) atTop (𝓝 1) := by
    have := tendsto_bulkA_sq_add_bulkB_sq.const_mul (π / 2)
    rwa [show π / 2 * (2 / π) = 1 by field_simp] at this
  have hC := (tendsto_bulkC (π * (T + 1))).const_mul (π / 2)
  rw [mul_zero] at hC
  filter_upwards [Metric.tendsto_nhds.1 hab (ε / 2) (half_pos hε),
    Metric.tendsto_nhds.1 hC (ε / 2) (half_pos hε)] with n h1 h2 p hp
  obtain ⟨x, y⟩ := p
  have hx : |x| ≤ T := by simpa using (norm_fst_le (x, y)).trans (hT _ hp)
  have hy : |y| ≤ T := by simpa using (norm_snd_le (x, y)).trans (hT _ hp)
  have hbd := abs_bulk_hermiteKernel_sub_le n hx hy
  have hs := abs_sineKernel_le_one x y
  rw [Real.dist_eq] at h1 h2
  rw [sub_zero] at h2
  have hH : |π / 2 * (bulkA n ^ 2 + bulkB n ^ 2) * sineKernel x y - sineKernel x y| < ε / 2 := by
    rw [← sub_one_mul, abs_mul]
    calc _ ≤ |π / 2 * (bulkA n ^ 2 + bulkB n ^ 2) - 1| * 1 := by gcongr
      _ < ε / 2 := by rwa [mul_one]
  have hC' : π / 2 * bulkC n (π * (T + 1)) < ε / 2 := (le_abs_self _).trans_lt h2
  simp only [uncurry_apply_pair, Real.dist_eq]
  rw [abs_sub_comm]
  calc _ = |(π / (n + 1) * hermiteKernel (n + 1) (π / (n + 1) * x) (π / (n + 1) * y) -
          π / 2 * (bulkA n ^ 2 + bulkB n ^ 2) * sineKernel x y) +
        (π / 2 * (bulkA n ^ 2 + bulkB n ^ 2) * sineKernel x y - sineKernel x y)| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ < ε := by linarith

/-- **The bulk gap probability of the GUE at the centre** (Anderson–Guionnet–Zeitouni,
Theorem 3.1.1): for a bounded measurable `A`, the probability that no eigenvalue of the GUE of size
`N = n + 1`, rescaled by `N ρ_sc(0) = N / π`, lies in `A` tends to the Fredholm determinant
`det (I - K_sine)` on `L²(A)`, Fredholm's series
`∑ₖ (-1)ᵏ / k! ∫_{Aᵏ} det [K_sine(xᵢ, xⱼ)] dx` of the sine kernel. -/
theorem tendsto_measureReal_gueMeasure_particleCount_bulk_eq_zero {A : Set ℝ}
    (hA : MeasurableSet A) (hAb : Bornology.IsBounded A) :
    Tendsto (fun n : ℕ ↦ (gueMeasure (n + 1)).real
      {H | particleCount (fun i ↦ (n + 1) / π * orderedEigenvalues H i) A = 0})
      atTop (𝓝 (fredholmDet sineKernel (volume.restrict A))) := by
  have hcl : IsCompact (closure A) := hAb.isCompact_closure
  have : IsFiniteMeasure (volume.restrict A) :=
    isFiniteMeasure_restrict.2 (hAb.measure_lt_top (μ := volume)).ne
  have hK := ((tendstoLocallyUniformly_iff_forall_isCompact.1
    tendstoLocallyUniformly_hermiteKernel_bulk) _ (hcl.prod hcl)).mono
    (prod_mono subset_closure subset_closure)
  have h := hK.tendsto_fredholmDet (μ := volume.restrict A) (c := 1) (ae_restrict_mem hA)
    (fun x _ y _ ↦ by rw [Real.norm_eq_abs]; exact abs_sineKernel_le_one x y)
    (Eventually.of_forall fun n ↦ by
      simp only [hermiteKernel_eq_sum]
      exact Continuous.measurable (by fun_prop))
  refine h.congr fun n ↦ ?_
  have hc : ((n : ℝ) + 1) / π ≠ 0 := by positivity
  have hgap := measureReal_gueMeasure_particleCount_mul_sub_orderedEigenvalues_eq_zero_eq_tsum
    (n := n + 1) hA hAb.isCompact_closure hc 0
  have habs : |((n : ℝ) + 1) / π|⁻¹ = π / (n + 1) := by
    rw [abs_of_pos (by positivity), inv_div]
  simp only [sub_zero, zero_add, habs, inv_div] at hgap
  rw [hgap, fredholmDet_restrict]
  simp only [volume_pi]

/-- **The bulk gap probability of the GUE at the centre, in Gaussian coordinates**
(Anderson–Guionnet–Zeitouni, Theorem 3.1.1). Let `G n` have independent standard Gaussian
coordinates, so that `gaussianEnsemble 2 (n + 1) (G n)` is a GUE matrix of size `N = n + 1`. For
bounded measurable `A`, the probability that none of its eigenvalues, rescaled by
`N ρ_sc(0) = N / π`, lies in `A` tends to the Fredholm determinant of the sine kernel on `L²(A)`. -/
theorem tendsto_measureReal_forall_eigenvalues_gaussianEnsemble_bulk_notMem {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {G : ∀ n : ℕ, Ω → Fin (n + 1) × Fin (n + 1) → ℝ}
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P) {A : Set ℝ}
    (hA : MeasurableSet A) (hAb : Bornology.IsBounded A) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ∀ i, (n + 1) / π *
        (isHermitian_gaussianEnsemble 2 (n + 1) (G n ω)).eigenvalues i ∉ A})
      atTop (𝓝 (fredholmDet sineKernel (volume.restrict A))) := by
  refine (tendsto_measureReal_gueMeasure_particleCount_bulk_eq_zero hA hAb).congr fun n ↦ ?_
  set F : (Fin (n + 1) → ℝ) → ℕ := fun x ↦ particleCount (fun i ↦ (n + 1) / π * x i) A
    with hFdef
  have hF : Measurable F := (measurable_particleCount hA).comp (by fun_prop)
  have hFσ : ∀ (σ : Equiv.Perm (Fin (n + 1))) (x : Fin (n + 1) → ℝ), F (x ∘ σ) = F x :=
    fun σ x ↦ particleCount_comp_equiv σ (fun i ↦ (n + 1) / π * x i) A
  -- the count of the Gaussian matrix is the count of the ordered eigenvalues of the GUE matrix
  have heig : (fun g ↦ F (isHermitian_gaussianEnsemble 2 (n + 1) g).eigenvalues) =
      (F ∘ orderedEigenvalues) ∘ gueMatrix (n + 1) := funext fun g ↦ by
    rw [IsHermitian.apply_eigenvalues_eq hFσ,
      eigenvalues₀_gaussianEnsemble_two_eq_orderedEigenvalues_gueMatrix, Function.comp_apply,
      Function.comp_apply]
  have hFo : Measurable (F ∘ orderedEigenvalues (n := n + 1) (𝕜 := ℂ)) :=
    hF.comp continuous_orderedEigenvalues.measurable
  have hlaw : HasLaw (fun g ↦ F (isHermitian_gaussianEnsemble 2 (n + 1) g).eigenvalues)
      ((gueMeasure (n + 1)).map (F ∘ orderedEigenvalues))
      (Measure.pi fun _ ↦ gaussianReal 0 1) := by
    refine ⟨?_, ?_⟩
    · rw [heig]
      exact (hFo.comp (measurable_gueMatrix _)).aemeasurable
    · rw [map_comp_eigenvalues_gaussianEnsemble (Or.inr rfl) hF hFσ,
        map_comp_orderedEigenvalues_gueMeasure hF hFσ, Nat.cast_ofNat]
  have hcomp := hlaw.comp (hG n)
  have h0 : MeasurableSet ({0} : Set ℕ) := measurableSet_singleton 0
  have hP := map_measureReal_apply_of_aemeasurable hcomp.aemeasurable h0
  rw [hcomp.map_eq, map_measureReal_apply hFo h0] at hP
  convert hP using 2 <;> ext <;> simp [hFdef, particleCount_eq_zero_iff]

end TauCeti.Probability
