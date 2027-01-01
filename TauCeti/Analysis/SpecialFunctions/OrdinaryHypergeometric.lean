/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.RingTheory.PowerSeries.Derivative
public import TauCeti.Analysis.Analytic.OfScalars
public import TauCeti.Analysis.Analytic.TaylorSeries
public import TauCeti.RingTheory.Binomial
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Analysis.SpecialFunctions.Pochhammer
import TauCeti.RingTheory.Polynomial.Pochhammer
import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Rescale
import TauCeti.RingTheory.PowerSeries.EvalAt

/-!
# The ordinary hypergeometric function on the unit ball

Mathlib computes the radius of convergence of the series of `₂F₁(a, b; c; ·)`: it is `1`, unless
one of the parameters is a nonpositive integer, in which case the series is finite or its
coefficients take the junk value `0`, and the radius is `⊤`. This file records the uniform
consequence that the radius is always at least `1`, so `₂F₁(a, b; c; ·)` is analytic on the open
unit ball for all parameters.

Over a complete nontrivially normed field of characteristic zero, the series can be
differentiated termwise inside its disc of convergence. This shows that, when `c` is not a
nonpositive integer, `y = ₂F₁(a, b; c; ·)` solves **Gauss's hypergeometric equation**
`x (1 - x) y'' + (c - (a + b + 1) x) y' - a b y = 0` (DLMF 15.10.1) inside that disc. Over `ℝ` or
`ℂ`, this gives the iterated derivatives `(a)ₙ (b)ₙ / (c)ₙ` of `₂F₁(a, b; c; ·)` at `0`, and the
equation on the open unit disc, and on the whole field when the series terminates. The equation
is equivalent to the recurrence `(n + 1) (c + n) cₙ₊₁ = (a + n) (b + n) cₙ` for the coefficients
`cₙ` of the series. Conversely, differentiating the equation `n` times at `0` shows that a
solution analytic at `0` is determined by its value there, so it is a multiple of
`₂F₁(a, b; c; ·)` near `0`; this is how identities between Gauss functions, such as the quadratic
transformations, are proved.

## Main statements

* `Complex.ofReal_ordinaryHypergeometric`: the real and the complex `₂F₁` agree at real arguments.
* `TauCeti.one_le_radius_ordinaryHypergeometricSeries`: the radius of convergence of
  `ordinaryHypergeometricSeries 𝔸 a b c` is at least `1`.
* `TauCeti.analyticOnNhd_ordinaryHypergeometric`: `₂F₁ a b c` is analytic on the open unit ball.
* `TauCeti.mem_eball_ordinaryHypergeometricSeries_radius`: the open unit ball lies inside the
  ball of convergence of the series.
* `TauCeti.hasSum_ordinaryHypergeometric`: on the open unit ball, `₂F₁ a b c` is the sum of its
  series, and `TauCeti.summable_norm_ordinaryHypergeometricCoefficient_smul_pow`: the series
  converges absolutely there.
* `TauCeti.ordinaryHypergeometricCoefficient_nonneg`, `TauCeti.one_le_ordinaryHypergeometric`: for
  nonnegative parameters the coefficients are nonnegative, and `1 ≤ ₂F₁(a, b; c; x)` for
  `0 ≤ x < 1`.
* `TauCeti.hasSum_multichoose_mul_multichoose_mul_pow`: with lower parameter `1`, the coefficients
  are products of generalized multichoose numbers, so `∑ (a)ₙ (b)ₙ / (n!)² xⁿ = ₂F₁(a, b; 1; x)`.
  For `a = b` over `𝕂` this is `TauCeti.hasSum_multichoose_sq_mul_pow`.
* `TauCeti.ordinaryHypergeometric_eq_one_add_sq_mul_add_tsum`,
  `TauCeti.one_add_sq_mul_le_ordinaryHypergeometric`, `TauCeti.exists_ordinaryHypergeometric_le`:
  `₂F₁(a, a; 1; x) = 1 + a² x + O(x²)`, with the explicit tail on the open unit disc and two-sided
  bounds for real `0 ≤ x ≤ r < 1`.
* `TauCeti.ordinaryHypergeometricCoefficient_self_add_one`: coefficients of `₂F₁(a, c; a + 1; ·)`.
* `TauCeti.ordinaryHypergeometricCoefficient_self_one_self_add_one`,
  `TauCeti.hasSum_ordinaryHypergeometric_self_one_self_add_one`: the coefficients and series of
  `₂F₁(a, 1; a + 1; z)`.
* `TauCeti.ordinaryHypergeometric_neg_natCast_neg_natCast`: with equal nonpositive integer
  first and third parameters, `₂F₁(−m, b; −m; z)` is the first `m + 1` binomial-series terms.
* `TauCeti.ordinaryHypergeometric_neg_nat_eq_sum`: a terminating `₂F₁(−n, b; c; z)` is the sum of
  its first `n + 1` terms.
* `TauCeti.differentiable_ordinaryHypergeometric_neg_nat`: a terminating `₂F₁(−n, b; c; ·)` is
  differentiable everywhere.
* `TauCeti.ordinaryHypergeometricCoefficient_eq_div`: the coefficient as `(a)ₙ (b)ₙ / ((c)ₙ n!)`.
* `TauCeti.ordinaryHypergeometricCoefficient_add_one`: the coefficient recurrence.
* `TauCeti.ordinaryHypergeometric_contiguous_15_5_12`: Gauss's contiguous relation DLMF 15.5.12
  `(b - a) • ₂F₁(a, b; c; z) + a • ₂F₁(a + 1, b; c; z) - b • ₂F₁(a, b + 1; c; z) = 0` on the open
  unit ball of a complete normed division algebra over the real or complex parameter field.
* `TauCeti.iteratedDeriv_ordinaryHypergeometric_zero`: the iterated derivatives at `0`; in
  particular `TauCeti.deriv_ordinaryHypergeometric_zero` gives `(₂F₁ a b c)' 0 = a b / c`.
* `TauCeti.ordinaryHypergeometric_gaussEquation`: Gauss's hypergeometric equation inside the disc
  of convergence, with the special cases
  `TauCeti.ordinaryHypergeometric_gaussEquation_of_norm_lt_one` (the open unit disc) and
  `TauCeti.ordinaryHypergeometric_gaussEquation_of_neg_nat` (terminating series, everywhere).
* `AnalyticAt.eventuallyEq_mul_ordinaryHypergeometric_of_gaussEquation`: a solution of Gauss's
  equation analytic at `0` is `w(0) ₂F₁(a, b; c; ·)` near `0`, when `c` is not a nonpositive
  integer.
* `TauCeti.mul_comp_eventuallyEq_ordinaryHypergeometric`: the common step, also used for the cubic
  transformations: a function `p · (F ∘ φ)` that solves a hypergeometric equation near `0` and
  takes the value `1` at `0` is the Gauss function of that equation.
* `TauCeti.mk_ordinaryHypergeometricCoefficient_gaussEquation`: Gauss's hypergeometric equation
  for the series as a formal power series, over any field of characteristic zero, and
  `TauCeti.mk_ordinaryHypergeometricCoefficient_gaussEquation_eulerOperator`: the same equation
  written with the Euler operator `X * d⁄dX`.
* `TauCeti.analyticAt_ordinaryHypergeometric_const_mul`: `₂F₁(a, b; c; r y)` is analytic in `y`
  at `0`, for every `r`.
* `TauCeti.taylorSeries_ordinaryHypergeometric`: the Taylor series of `₂F₁(a, b; c; ·)` at `0`.
* `TauCeti.centralBinomSqSeries`: the integral series `K₀ = ∑ₙ C(2n, n)² Xⁿ`. Since
  `(1/2)ₙ / n! = C(2n, n) / 4ⁿ`, it is the Gauss series of `₂F₁(1/2, 1/2; 1; ·)` at `16 X`
  (`TauCeti.centralBinomSqSeries_eq_rescale`,
  `TauCeti.taylorSeries_ordinaryHypergeometric_sixteen_mul`), so it solves
  `X (1 - 16 X) K₀'' + (1 - 32 X) K₀' - 4 K₀ = 0` over every commutative ring
  (`TauCeti.centralBinomSqSeries_hypergeometricEquation`).
* `TauCeti.hasSum_centralBinom_sq_mul_pow`: `∑ₙ C(2n, n)² xⁿ = ₂F₁(1/2, 1/2; 1; 16 x)` for
  `‖16 x‖ < 1`.

## References

* NIST Digital Library of Mathematical Functions, §15.2 and equations 15.5.12 and 15.10.1.

B. Braams's `lean-DLMF` treats the binomial sum in
`DLMF/Hypergeometric/Basic/GaussSeries.lean` (`ordinaryHypergeometric_eq_sum_neg_nat`) and
analyticity in the lower parameter in `DLMF/Hypergeometric/Continuation.lean`
(`analyticOnNhd_gauss_neg_nat_param`).

The coefficient and series lemmas `ordinaryHypergeometricCoefficient_self_one_self_add_one` and
`hasSum_ordinaryHypergeometric_self_one_self_add_one` adapt the coefficient computations in
B. Braams's `lean-DLMF`, `DLMF/Hypergeometric/Basic/SpecialValues.lean`
(<https://github.com/bjbraams/lean-DLMF>), from `log_one_add_eq_ordinaryHypergeometric` and
`arctan_eq_ordinaryHypergeometric`. The two computations are merged into one coefficient lemma
for `₂F₁(a, 1; a + 1; ·)`.
-/

public section

namespace TauCeti

/-- The ordinary hypergeometric function is symmetric in its upper parameters. -/
theorem ordinaryHypergeometric_symm {𝕂 𝔸 : Type*} [Field 𝕂] [Ring 𝔸] [Algebra 𝕂 𝔸]
    [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸] (a b c : 𝕂) (z : 𝔸) :
    ₂F₁ a b c z = ₂F₁ b a c z := by
  rw [ordinaryHypergeometric, ordinaryHypergeometricSeries_symm, ← ordinaryHypergeometric]

/-- The ordinary hypergeometric function is the sum of the scalar power series with the
hypergeometric coefficients. -/
theorem ordinaryHypergeometric_eq_ofScalarsSum {𝕂 𝔸 : Type*} [Field 𝕂] [Ring 𝔸] [Algebra 𝕂 𝔸]
    [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸] (a b c : 𝕂) :
    (₂F₁ a b c : 𝔸 → 𝔸) =
      FormalMultilinearSeries.ofScalarsSum (ordinaryHypergeometricCoefficient a b c) :=
  rfl

/-- The real and the complex `₂F₁` agree at real parameters and argument. Both are the sum of the
same series, so this needs no convergence. -/
@[simp, norm_cast]
theorem _root_.Complex.ofReal_ordinaryHypergeometric (a b c x : ℝ) :
    ((₂F₁ a b c x : ℝ) : ℂ) = ₂F₁ (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ) := by
  simp only [ordinaryHypergeometric_eq_tsum, Complex.ofReal_tsum, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_pow,
    Complex.ascPochhammer_eval_ofReal]

/-- The coefficient `cₙ` of `₂F₁(a, b; c; ·)` written as the quotient
`(a)ₙ (b)ₙ / ((c)ₙ n!)`, the form in which DLMF 15.2.1 prints the terms of the series. -/
theorem ordinaryHypergeometricCoefficient_eq_div {K : Type*} [Field K] (a b c : K) (n : ℕ) :
    ordinaryHypergeometricCoefficient a b c n =
      (ascPochhammer K n).eval a * (ascPochhammer K n).eval b /
        ((ascPochhammer K n).eval c * n.factorial) := by
  simp only [ordinaryHypergeometricCoefficient, div_eq_mul_inv, mul_inv]
  ring

/-- **The hypergeometric coefficient recurrence.** The coefficients `cₙ = (a)ₙ (b)ₙ / ((c)ₙ n!)`
of `₂F₁(a, b; c; ·)` satisfy `cₙ₊₁ = (a + n) (b + n) / ((n + 1) (c + n)) cₙ`. With the convention
`x / 0 = 0` this holds for all parameters; when `c + n = 0` both sides vanish. -/
theorem ordinaryHypergeometricCoefficient_add_one {K : Type*} [Field K] (a b c : K) (n : ℕ) :
    ordinaryHypergeometricCoefficient a b c (n + 1) =
      (a + n) * (b + n) / ((n + 1) * (c + n)) * ordinaryHypergeometricCoefficient a b c n := by
  simp only [ordinaryHypergeometricCoefficient, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, ascPochhammer_succ_eval, div_eq_mul_inv, mul_inv]
  ring

/-- The `n`-th coefficient of `₂F₁(a, 1; a + 1; ·)` is `a / (a + n)`, when `a` is none of
`0, -1, …, -n`. -/
theorem ordinaryHypergeometricCoefficient_self_one_self_add_one {K : Type*} [Field K] [CharZero K]
    {a : K} {n : ℕ} (ha : ∀ k ≤ n, a ≠ -(k : K)) :
    ordinaryHypergeometricCoefficient a 1 (a + 1) n = a / (a + n) := by
  induction n with
  | zero =>
    have h₀ : a ≠ 0 := by simpa using ha 0 le_rfl
    simp [ordinaryHypergeometricCoefficient, h₀]
  | succ n ih =>
    have han (k : ℕ) (hk : k ≤ n + 1) : a + k ≠ 0 := fun h =>
      ha k hk (eq_neg_of_add_eq_zero_left h)
    have h₁ := han n n.le_succ
    have h₂ : a + ((n : K) + 1) ≠ 0 := mod_cast han (n + 1) le_rfl
    have h₂' : a + 1 + (n : K) ≠ 0 := by rwa [add_assoc, add_comm 1]
    have h₃ : (n : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
    rw [ordinaryHypergeometricCoefficient_add_one, ih fun k hk => ha k (hk.trans n.le_succ)]
    push_cast
    field_simp
    ring

/-- The hypergeometric coefficients of `₂F₁(a, c; a + 1; ·)` are `a / (a + n) · (c)ₙ / n!`
when `a` is none of `0, -1, …, -n`. -/
theorem ordinaryHypergeometricCoefficient_self_add_one {K : Type*} [Field K] [CharZero K]
    {a : K} {n : ℕ} (ha : ∀ k ≤ n, a ≠ -(k : K)) (c : K) :
    ordinaryHypergeometricCoefficient a c (a + 1) n = a / (a + n) * Ring.multichoose c n := by
  have hfac : (n.factorial : K) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [← ordinaryHypergeometricCoefficient_self_one_self_add_one ha,
    Ring.multichoose_eq_inv_factorial_mul_eval_ascPochhammer, ordinaryHypergeometricCoefficient,
    ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]
  field_simp

/-- The hypergeometric coefficient recurrence without division:
`cₙ₊₁ ((n + 1) (c + n)) = (a + n) (b + n) cₙ` when `n + 1` and `c + n` are nonzero in `K`. -/
theorem ordinaryHypergeometricCoefficient_add_one_mul {K : Type*} [Field K] (a b : K) {c : K}
    {n : ℕ} (hn : (n + 1 : K) ≠ 0) (hc : c + n ≠ 0) :
    ordinaryHypergeometricCoefficient a b c (n + 1) * ((n + 1) * (c + n)) =
      (a + n) * (b + n) * ordinaryHypergeometricCoefficient a b c n := by
  rw [ordinaryHypergeometricCoefficient_add_one, mul_right_comm,
    div_mul_cancel₀ _ (mul_ne_zero hn hc)]

/-- With lower parameter `1`, the hypergeometric coefficient `(a)ₙ (b)ₙ / ((1)ₙ n!)` is the product
of the generalized multichoose numbers `(a)ₙ / n!` and `(b)ₙ / n!`. -/
theorem ordinaryHypergeometricCoefficient_one_eq_multichoose_mul {K : Type*} [Field K] [CharZero K]
    (a b : K) (n : ℕ) :
    ordinaryHypergeometricCoefficient a b 1 n = Ring.multichoose a n * Ring.multichoose b n := by
  rw [ordinaryHypergeometricCoefficient, Ring.multichoose_eq_inv_factorial_mul_eval_ascPochhammer,
    Ring.multichoose_eq_inv_factorial_mul_eval_ascPochhammer, ascPochhammer_eval_one]
  ring

/-- For nonnegative parameters, the hypergeometric coefficients are nonnegative. -/
theorem ordinaryHypergeometricCoefficient_nonneg {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {a b c : K} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (n : ℕ) :
    0 ≤ ordinaryHypergeometricCoefficient a b c n := by
  rw [ordinaryHypergeometricCoefficient_eq_div]
  exact div_nonneg (mul_nonneg (ascPochhammer_eval_nonneg ha n) (ascPochhammer_eval_nonneg hb n))
    (mul_nonneg (ascPochhammer_eval_nonneg hc n) (Nat.cast_nonneg _))

variable {𝕂 : Type*} (𝔸 : Type*) [RCLike 𝕂] [NormedDivisionRing 𝔸] [NormedAlgebra 𝕂 𝔸]

/-- The radius of convergence of the hypergeometric series `₂F₁(a, b; c; ·)` is at least `1`, for
all parameters. -/
theorem one_le_radius_ordinaryHypergeometricSeries (a b c : 𝕂) :
    1 ≤ (ordinaryHypergeometricSeries 𝔸 a b c).radius := by
  by_cases h : ∀ k : ℕ, (k : 𝕂) ≠ -a ∧ (k : 𝕂) ≠ -b ∧ (k : 𝕂) ≠ -c
  · exact (ordinaryHypergeometricSeries_radius_eq_one 𝔸 a b c h).ge
  · push Not at h
    obtain ⟨k, hk⟩ := h
    by_cases ha : (k : 𝕂) = -a
    · have ha' : a = -(k : 𝕂) := by rw [ha, neg_neg]
      rw [ha', ordinaryHypergeometric_radius_top_of_neg_nat₁]
      exact le_top
    by_cases hb : (k : 𝕂) = -b
    · have hb' : b = -(k : 𝕂) := by rw [hb, neg_neg]
      rw [hb', ordinaryHypergeometric_radius_top_of_neg_nat₂]
      exact le_top
    · have hc : c = -(k : 𝕂) := by rw [hk ha hb, neg_neg]
      rw [hc, ordinaryHypergeometric_radius_top_of_neg_nat₃]
      exact le_top

/-- The ordinary hypergeometric function `₂F₁(a, b; c; ·)` is analytic on the open unit ball, for
all parameters. -/
theorem analyticOnNhd_ordinaryHypergeometric [CompleteSpace 𝔸] (a b c : 𝕂) :
    AnalyticOnNhd 𝕂 (₂F₁ a b c : 𝔸 → 𝔸) (Metric.ball 0 1) := by
  intro x hx
  have h1 := one_le_radius_ordinaryHypergeometricSeries 𝔸 a b c
  exact ((ordinaryHypergeometricSeries 𝔸 a b c).hasFPowerSeriesOnBall
    (zero_lt_one.trans_le h1)).analyticAt_of_mem
      (Metric.eball_subset_eball h1 (by
        simpa only [Metric.mem_eball, edist_dist, ENNReal.ofReal_lt_one, Metric.mem_ball] using hx))

variable {𝔸} in
/-- The open unit ball lies inside the ball of convergence of the hypergeometric series, for all
parameters. -/
theorem mem_eball_ordinaryHypergeometricSeries_radius (a b c : 𝕂) {x : 𝔸} (hx : ‖x‖ < 1) :
    x ∈ Metric.eball (0 : 𝔸) (ordinaryHypergeometricSeries 𝔸 a b c).radius :=
  Metric.eball_subset_eball (one_le_radius_ordinaryHypergeometricSeries 𝔸 a b c) (by
    simpa only [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one]
      using hx)

variable {𝔸} in
/-- Inside the open unit ball, `₂F₁(a, b; c; x)` is the sum of its hypergeometric series
`∑ (a)ₙ (b)ₙ / ((c)ₙ n!) xⁿ`, for all parameters. -/
theorem hasSum_ordinaryHypergeometric [CompleteSpace 𝔸] (a b c : 𝕂) {x : 𝔸} (hx : ‖x‖ < 1) :
    HasSum (fun n ↦ ordinaryHypergeometricCoefficient a b c n • x ^ n) (₂F₁ a b c x) := by
  have h := (ordinaryHypergeometricSeries 𝔸 a b c).hasSum
    (mem_eball_ordinaryHypergeometricSeries_radius a b c hx)
  rw [ordinaryHypergeometricSeries_apply_eq'] at h
  exact h

/-- For nonnegative parameters and `0 ≤ x < 1`, `₂F₁(a, b; c; x)` is at least its constant
term `1`. -/
theorem one_le_ordinaryHypergeometric {a b c x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx0 : 0 ≤ x) (hx1 : x < 1) : 1 ≤ ₂F₁ a b c x := by
  have h := le_hasSum (hasSum_ordinaryHypergeometric a b c
    (by rwa [Real.norm_of_nonneg hx0] : ‖x‖ < 1)) 0 fun n _ =>
      smul_nonneg (ordinaryHypergeometricCoefficient_nonneg ha hb hc n) (pow_nonneg hx0 n)
  simpa [ordinaryHypergeometricCoefficient_eq_div] using h

variable {𝔸} in
/-- Inside the open unit ball, `₂F₁(a, 1; a + 1; x) = ∑ a / (a + n) xⁿ`, for `a` not a
nonpositive integer. -/
theorem hasSum_ordinaryHypergeometric_self_one_self_add_one [CompleteSpace 𝔸] {a : 𝕂}
    (ha : ∀ k : ℕ, a ≠ -k) {x : 𝔸} (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ => (a / (a + n)) • x ^ n) (₂F₁ a 1 (a + 1) x) := by
  simpa only [ordinaryHypergeometricCoefficient_self_one_self_add_one fun k _ => ha k] using
    hasSum_ordinaryHypergeometric a 1 (a + 1) hx

variable {𝔸} in
/-- Inside the open unit ball, the hypergeometric series `∑ (a)ₙ (b)ₙ / ((c)ₙ n!) xⁿ` converges
absolutely, for all parameters. -/
theorem summable_norm_ordinaryHypergeometricCoefficient_smul_pow (a b c : 𝕂) {x : 𝔸}
    (hx : ‖x‖ < 1) :
    Summable fun n ↦ ‖ordinaryHypergeometricCoefficient a b c n • x ^ n‖ := by
  simpa only [ordinaryHypergeometricSeries_apply_eq] using
    (ordinaryHypergeometricSeries 𝔸 a b c).summable_norm_apply
      (mem_eball_ordinaryHypergeometricSeries_radius a b c hx)

variable {𝔸} in
/-- Inside the open unit ball, the series `∑ (a)ₙ (b)ₙ / (n!)² xⁿ` of products of generalized
multichoose numbers sums to `₂F₁(a, b; 1; x)`. For `a = b` this is the series of squared
coefficients of `(1 - x)⁻ᵃ`. -/
theorem hasSum_multichoose_mul_multichoose_mul_pow [CompleteSpace 𝔸] (a b : 𝕂) {x : 𝔸}
    (hx : ‖x‖ < 1) :
    HasSum (fun n ↦ (Ring.multichoose a n * Ring.multichoose b n) • x ^ n) (₂F₁ a b 1 x) := by
  simpa only [ordinaryHypergeometricCoefficient_one_eq_multichoose_mul] using
    hasSum_ordinaryHypergeometric a b 1 hx

/-- Inside the open unit disc, the series `∑ c_a(n)² xⁿ` of squared coefficients
`c_a(n) = (a)ₙ / n!` of `(1 - x)⁻ᵃ` sums to `₂F₁(a, a; 1; x)`. -/
theorem hasSum_multichoose_sq_mul_pow (a : 𝕂) {x : 𝕂} (hx : ‖x‖ < 1) :
    HasSum (fun n ↦ Ring.multichoose a n ^ 2 * x ^ n) (₂F₁ a a 1 x) := by
  simpa only [sq, smul_eq_mul] using hasSum_multichoose_mul_multichoose_mul_pow (𝔸 := 𝕂) a a hx

/-- Inside the open unit disc, `₂F₁(a, a; 1; x)` is `1 + a² x` plus the tail
`∑ c_a(n + 2)² x^(n + 2)` of its series, where `c_a(n) = (a)ₙ / n!`. -/
theorem ordinaryHypergeometric_eq_one_add_sq_mul_add_tsum (a : 𝕂) {x : 𝕂} (hx : ‖x‖ < 1) :
    ₂F₁ a a 1 x = 1 + a ^ 2 * x + ∑' n : ℕ, Ring.multichoose a (n + 2) ^ 2 * x ^ (n + 2) := by
  have h := hasSum_multichoose_sq_mul_pow a hx
  rw [← h.tsum_eq, ← h.summable.sum_add_tsum_nat_add 2]
  simp [Finset.sum_range_succ]

/-- For `0 ≤ x < 1`, `₂F₁(a, a; 1; x)` is at least `1 + a² x`. -/
theorem one_add_sq_mul_le_ordinaryHypergeometric (a : ℝ) {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 1) :
    1 + a ^ 2 * x ≤ ₂F₁ a a 1 x := by
  rw [ordinaryHypergeometric_eq_one_add_sq_mul_add_tsum a
    (by rw [Real.norm_eq_abs, abs_of_nonneg hx₀]; exact hx₁)]
  exact le_add_of_nonneg_right (tsum_nonneg fun n ↦ by positivity)

/-- On `[0, r]` with `0 < r < 1`, `₂F₁(a, a; 1; x)` is `1 + a² x + O(x²)`: it is at most
`1 + a² x + C x²` for some constant `C ≥ 0`. -/
theorem exists_ordinaryHypergeometric_le (a : ℝ) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    ∃ C, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → x ≤ r → ₂F₁ a a 1 x ≤ 1 + a ^ 2 * x + C * x ^ 2 := by
  -- The tail at `x` is dominated termwise by `x²` times the shifted series at `r`.
  set g : ℕ → ℝ := fun n ↦ Ring.multichoose a (n + 2) ^ 2 * r ^ n
  have hg : Summable g := by
    have h := (summable_nat_add_iff 2).2 (hasSum_multichoose_sq_mul_pow a
      (by rwa [Real.norm_eq_abs, abs_of_pos hr₀])).summable
    convert h.mul_left (r ^ 2)⁻¹ using 2 with n
    simp only [g, pow_add]
    field_simp
  refine ⟨∑' n, g n, tsum_nonneg fun n ↦ by positivity, fun x hx₀ hxr ↦ ?_⟩
  rw [ordinaryHypergeometric_eq_one_add_sq_mul_add_tsum a
    (by rw [Real.norm_eq_abs, abs_of_nonneg hx₀]; linarith), mul_comm (∑' n, g n),
    ← tsum_mul_left]
  have hterm (n : ℕ) : Ring.multichoose a (n + 2) ^ 2 * x ^ (n + 2) ≤ x ^ 2 * g n := by
    have hxn : x ^ n ≤ r ^ n := pow_le_pow_left₀ hx₀ hxr n
    calc Ring.multichoose a (n + 2) ^ 2 * x ^ (n + 2)
        = x ^ 2 * (Ring.multichoose a (n + 2) ^ 2 * x ^ n) := by ring
      _ ≤ x ^ 2 * g n :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxn (by positivity)) (by positivity)
  have hsum : Summable fun n ↦ Ring.multichoose a (n + 2) ^ 2 * x ^ (n + 2) :=
    (hg.mul_left (x ^ 2)).of_nonneg_of_le (fun n ↦ by positivity) hterm
  exact (add_le_add_iff_left _).2 (hsum.tsum_le_tsum hterm (hg.mul_left _))

section Terminating

open scoped Nat

variable {𝕂 𝔸 : Type*} [Field 𝕂] [Ring 𝔸] [Algebra 𝕂 𝔸] [TopologicalSpace 𝔸]
  [IsTopologicalRing 𝔸]

/-- A terminating `₂F₁(−n, b; c; z)` is the sum of its first `n + 1` terms, for all `b`, `c`. -/
theorem ordinaryHypergeometric_neg_nat_eq_sum (n : ℕ) (b c : 𝕂) (z : 𝔸) :
    ordinaryHypergeometric (-n : 𝕂) b c z =
      ∑ k ∈ Finset.range (n + 1), ((k ! : 𝕂)⁻¹ * (ascPochhammer 𝕂 k).eval (-n : 𝕂) *
        (ascPochhammer 𝕂 k).eval b * ((ascPochhammer 𝕂 k).eval c)⁻¹) • z ^ k := by
  rw [ordinaryHypergeometric_eq_tsum]
  refine tsum_eq_sum fun k hk => ?_
  rw [ascPochhammer_eval_neg_natCast_of_lt (by simpa using hk)]
  simp

/-- **DLMF 15.2.4**: `₂F₁(-m, b; c; z) = ∑_{k ≤ m} (-1)ᵏ C(m, k) (b)ₖ / (c)ₖ zᵏ`, for all `b`, `c`
and `z`. Terms with `(c)ₖ = 0` are zero by the convention `0⁻¹ = 0`. -/
theorem ordinaryHypergeometric_neg_natCast_eq_sum_choose [CharZero 𝕂]
    (m : ℕ) (b c : 𝕂) (z : 𝔸) :
    ₂F₁ (-m : 𝕂) b c z = ∑ k ∈ Finset.range (m + 1),
      ((-1) ^ k * m.choose k * (ascPochhammer 𝕂 k).eval b / (ascPochhammer 𝕂 k).eval c) •
        z ^ k := by
  rw [ordinaryHypergeometric_neg_nat_eq_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ascPochhammer_eval_neg_natCast]
  congr 1
  field [k.factorial_ne_zero]

/-- With equal nonpositive integer first and third parameters, Mathlib's `₂F₁ (-m) b (-m) z` is
the sum of the first `m + 1` terms `(b)ₖ / k! zᵏ` of the binomial series of `(1 - z) ^ (-b)`. -/
theorem ordinaryHypergeometric_neg_natCast_neg_natCast [CharZero 𝕂] (m : ℕ) (b : 𝕂) (z : 𝔸) :
    ₂F₁ (-m : 𝕂) b (-m : 𝕂) z =
      ∑ k ∈ Finset.range (m + 1), ((k ! : 𝕂)⁻¹ * (ascPochhammer 𝕂 k).eval b) • z ^ k := by
  rw [ordinaryHypergeometric_neg_nat_eq_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hne : (ascPochhammer 𝕂 k).eval (-(m : 𝕂)) ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨l, hl, h⟩
    have hlm : l = m := by exact_mod_cast h.trans (neg_neg (m : 𝕂))
    have := Finset.mem_range.1 hk
    omega
  congr 1
  field_simp

/-- A terminating `₂F₁(−n, b; c; ·)` is a polynomial, so it is differentiable everywhere, for all
`b`, `c`. -/
theorem differentiable_ordinaryHypergeometric_neg_nat {𝕂 𝔸 : Type*} [NontriviallyNormedField 𝕂]
    [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] (n : ℕ) (b c : 𝕂) :
    Differentiable 𝕂 (ordinaryHypergeometric (-n : 𝕂) b c : 𝔸 → 𝔸) := by
  rw [show (ordinaryHypergeometric (-n : 𝕂) b c : 𝔸 → 𝔸) = fun z ↦ _ from
    funext (ordinaryHypergeometric_neg_nat_eq_sum n b c)]
  fun_prop

open Filter Finset in
/-- For fixed `z`, the polynomial `₂F₁(-m, b; c; z)` is continuous in `c` where no `(c)ₖ` with
`k ≤ m` vanishes. -/
theorem continuousAt_ordinaryHypergeometric_neg_natCast
    [TopologicalSpace 𝕂] [IsTopologicalDivisionRing 𝕂] [ContinuousSMul 𝕂 𝔸]
    (b : 𝕂) {c : 𝕂} (m : ℕ) (hc : ∀ k < m, c ≠ -k) (z : 𝔸) :
    ContinuousAt (fun c => ₂F₁ (-m : 𝕂) b c z) c := by
  simp only [ordinaryHypergeometric_neg_nat_eq_sum]
  refine tendsto_finsetSum _ fun k hk => (ContinuousAt.mul continuousAt_const
    ((Polynomial.continuous _).continuousAt.inv₀ fun h => ?_)).smul continuousAt_const
  obtain ⟨j, hj, hj'⟩ := (ascPochhammer_eval_eq_zero_iff k c).mp h
  exact hc j (hj.trans_le (mem_range_succ_iff.mp hk)) (by rw [hj', neg_neg])

end Terminating

section Scalar

variable {𝕂 : Type*} [RCLike 𝕂]

/-- The iterated derivatives of `₂F₁(a, b; c; ·)` at `0` are `(a)ₙ (b)ₙ / (c)ₙ`, for all
parameters. -/
@[simp]
theorem iteratedDeriv_ordinaryHypergeometric_zero (a b c : 𝕂) (n : ℕ) :
    iteratedDeriv n (₂F₁ a b c : 𝕂 → 𝕂) 0 =
      (ascPochhammer 𝕂 n).eval a * (ascPochhammer 𝕂 n).eval b / (ascPochhammer 𝕂 n).eval c := by
  have hr := zero_lt_one.trans_le (one_le_radius_ordinaryHypergeometricSeries 𝕂 a b c)
  rw [ordinaryHypergeometric_eq_ofScalarsSum,
    FormalMultilinearSeries.iteratedDeriv_ofScalarsSum_zero _ hr, ordinaryHypergeometricCoefficient]
  simp only [mul_assoc]
  rw [mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero), div_eq_mul_inv, mul_assoc]

/-- The derivative of `₂F₁(a, b; c; ·)` at `0` is `a b / c`, for all parameters. -/
@[simp]
theorem deriv_ordinaryHypergeometric_zero (a b c : 𝕂) :
    deriv (₂F₁ a b c : 𝕂 → 𝕂) 0 = a * b / c := by
  rw [← iteratedDeriv_one, iteratedDeriv_ordinaryHypergeometric_zero]
  simp

/-- **Gauss's contiguous relation DLMF 15.5.12** on the open unit ball of a complete normed
division algebra over the real or complex parameter field, for all parameters. At nonpositive
integral `c`, coefficients whose denominator vanishes take the junk value `0`:
`(b - a) • ₂F₁(a, b; c; z) + a • ₂F₁(a + 1, b; c; z) - b • ₂F₁(a, b + 1; c; z) = 0`. -/
theorem ordinaryHypergeometric_contiguous_15_5_12 {𝔸 : Type*} [NormedDivisionRing 𝔸]
    [NormedAlgebra 𝕂 𝔸] [CompleteSpace 𝔸] {a b c : 𝕂} {z : 𝔸} (hz : ‖z‖ < 1) :
    (b - a) • ₂F₁ a b c z + a • ₂F₁ (a + 1) b c z - b • ₂F₁ a (b + 1) c z = 0 := by
  have hcoeff (n : ℕ) : (b - a) * ordinaryHypergeometricCoefficient a b c n +
      a * ordinaryHypergeometricCoefficient (a + 1) b c n -
      b * ordinaryHypergeometricCoefficient a (b + 1) c n = 0 := by
    simp only [ordinaryHypergeometricCoefficient]
    linear_combination
      ((n.factorial : 𝕂)⁻¹ * (ascPochhammer 𝕂 n).eval b *
        ((ascPochhammer 𝕂 n).eval c)⁻¹) * ascPochhammer_eval_succ n a -
      ((n.factorial : 𝕂)⁻¹ * (ascPochhammer 𝕂 n).eval a *
        ((ascPochhammer 𝕂 n).eval c)⁻¹) * ascPochhammer_eval_succ n b
  have hsum := (((hasSum_ordinaryHypergeometric a b c hz).const_smul (b - a)).add
    ((hasSum_ordinaryHypergeometric (a + 1) b c hz).const_smul a)).sub
    ((hasSum_ordinaryHypergeometric a (b + 1) c hz).const_smul b)
  refine hsum.unique (HasSum.congr_fun hasSum_zero fun n => ?_)
  simp only [← mul_smul, ← add_smul, ← sub_smul, hcoeff, zero_smul]

end Scalar

section GaussEquation

variable {𝕂 : Type*} [NontriviallyNormedField 𝕂] [CompleteSpace 𝕂] [CharZero 𝕂]

/-- **Gauss's hypergeometric differential equation.** If the lower parameter `c` is not a
nonpositive integer, then `y = ₂F₁(a, b; c; ·)` satisfies
`x (1 - x) y'' + (c - (a + b + 1) x) y' - a b y = 0` at every `x` inside the disc of convergence of
its series. -/
theorem ordinaryHypergeometric_gaussEquation (a b c : 𝕂) (hc : ∀ k : ℕ, (k : 𝕂) ≠ -c) {x : 𝕂}
    (hx : ‖x‖ₑ < (ordinaryHypergeometricSeries 𝕂 a b c).radius) :
    x * (1 - x) * deriv (deriv (₂F₁ a b c)) x + (c - (a + b + 1) * x) * deriv (₂F₁ a b c) x -
      a * b * ₂F₁ a b c x = 0 := by
  set C := ordinaryHypergeometricCoefficient a b c with hC
  set f : 𝕂 → 𝕂 := ₂F₁ a b c
  -- by definition, `₂F₁ a b c` is the sum of `ordinaryHypergeometricSeries 𝕂 a b c`, which is the
  -- scalar series `ofScalars 𝕂 C`
  have hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars 𝕂 C) 0
      (ordinaryHypergeometricSeries 𝕂 a b c).radius :=
    (ordinaryHypergeometricSeries 𝕂 a b c).hasFPowerSeriesOnBall (pos_of_gt hx)
  have hf' := hf.deriv_ofScalars
  -- the series of `f`, `f'`, `x f'`, `x f''` and `x² f''` at `x`, all indexed by powers `x ^ n`
  have h0 := hf.hasSum_ofScalars hx
  have h1 := hf'.hasSum_ofScalars hx
  have h2 := hf.hasSum_mul_deriv_ofScalars hx
  have h3 := hf'.hasSum_mul_deriv_ofScalars hx
  have h4 : HasSum (fun n : ℕ ↦ ((n : 𝕂) - 1) * n * C n * x ^ n) (x * (x * deriv (deriv f) x)) := by
    simpa [sq, mul_assoc, mul_comm, mul_left_comm] using hf.hasSum_sq_mul_deriv_deriv_ofScalars hx
  have hsum := (h3.add (h1.mul_left c)).sub ((h4.add (h2.mul_left (a + b + 1))).add
    (h0.mul_left (a * b)))
  -- by the coefficient recurrence, every term of the combined series vanishes
  have hzero : (fun n : ℕ ↦ n * ((n + 1) * C (n + 1)) * x ^ n + c * ((n + 1) * C (n + 1) * x ^ n) -
      (((n : 𝕂) - 1) * n * C n * x ^ n + (a + b + 1) * (n * C n * x ^ n) + a * b * (C n * x ^ n))) =
      0 := by
    funext n
    have hcn : c + n ≠ 0 := fun h ↦ hc n (eq_neg_of_add_eq_zero_right h)
    have hrec : (n + 1) * (c + n) * C (n + 1) = (a + n) * (b + n) * C n := by
      rw [hC, ordinaryHypergeometricCoefficient_add_one a b c n]
      field_simp
    rw [Pi.zero_apply]
    linear_combination x ^ n * hrec
  rw [hzero] at hsum
  linear_combination hsum.unique hasSum_zero

end GaussEquation

section Scalar

variable {𝕂 : Type*} [RCLike 𝕂]

/-- **Gauss's hypergeometric differential equation** on the open unit disc. -/
theorem ordinaryHypergeometric_gaussEquation_of_norm_lt_one (a b c : 𝕂)
    (hc : ∀ k : ℕ, (k : 𝕂) ≠ -c) {x : 𝕂} (hx : ‖x‖ < 1) :
    x * (1 - x) * deriv (deriv (₂F₁ a b c)) x + (c - (a + b + 1) * x) * deriv (₂F₁ a b c) x -
      a * b * ₂F₁ a b c x = 0 :=
  ordinaryHypergeometric_gaussEquation a b c hc <|
    (by rw [← ofReal_norm]; exact ENNReal.ofReal_lt_one.mpr hx : ‖x‖ₑ < 1).trans_le
      (one_le_radius_ordinaryHypergeometricSeries 𝕂 a b c)

/-- **Gauss's hypergeometric differential equation for a terminating series.** If `a` or `b` is a
nonpositive integer, `₂F₁(a, b; c; ·)` is a polynomial, and it satisfies Gauss's equation at every
point, provided `c` is not a nonpositive integer. -/
theorem ordinaryHypergeometric_gaussEquation_of_neg_nat (a b c : 𝕂) {k : ℕ}
    (hab : (k : 𝕂) = -a ∨ (k : 𝕂) = -b) (hc : ∀ k : ℕ, (k : 𝕂) ≠ -c) (x : 𝕂) :
    x * (1 - x) * deriv (deriv (₂F₁ a b c)) x + (c - (a + b + 1) * x) * deriv (₂F₁ a b c) x -
      a * b * ₂F₁ a b c x = 0 := by
  refine ordinaryHypergeometric_gaussEquation a b c hc ?_
  rcases hab with ha | hb
  · rw [← neg_neg a, ← ha, ordinaryHypergeometric_radius_top_of_neg_nat₁]
    exact eNorm_lt_top
  · rw [← neg_neg b, ← hb, ordinaryHypergeometric_radius_top_of_neg_nat₂]
    exact eNorm_lt_top

open Filter
open scoped Topology

/-- The derivatives at `0` of a solution `w` of Gauss's hypergeometric equation that is analytic
at `0` satisfy `(n + c) w⁽ⁿ⁺¹⁾(0) = (n + a) (n + b) w⁽ⁿ⁾(0)`. -/
private theorem iteratedDeriv_succ_of_gaussEquation {a b c : 𝕂} {w : 𝕂 → 𝕂}
    (hw : AnalyticAt 𝕂 w 0)
    (h : ∀ᶠ x in 𝓝 0, x * (1 - x) * deriv (deriv w) x + (c - (a + b + 1) * x) * deriv w x -
      a * b * w x = 0) (n : ℕ) :
    (n + c) * iteratedDeriv (n + 1) w 0 = (n + a) * (n + b) * iteratedDeriv n w 0 := by
  have e₁ : iteratedDeriv 1 w = deriv w := iteratedDeriv_one
  have e₂ : iteratedDeriv 2 w = deriv (deriv w) := by rw [iteratedDeriv_succ, e₁]
  have h₁ : AnalyticAt 𝕂 (iteratedDeriv 1 w) 0 := e₁ ▸ hw.deriv
  have h₂ : AnalyticAt 𝕂 (iteratedDeriv 2 w) 0 := e₂ ▸ hw.deriv.deriv
  -- Differentiate `n` times at `0` the left side of the equation, written with the factors
  -- `x` and `x²` in the form `(x - 0) ^ p` of Leibniz's rule at a zero of a power.
  set R : 𝕂 → 𝕂 := fun x => (x - 0) ^ 1 • iteratedDeriv 2 w x -
    (x - 0) ^ 2 • iteratedDeriv 2 w x + c * iteratedDeriv 1 w x -
    (a + b + 1) * ((x - 0) ^ 1 • iteratedDeriv 1 w x) - a * b * w x with hR
  have hR0 : iteratedDeriv n R 0 = 0 := by
    have hev : R =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [h] with x hx
      simp only [hR, e₁, e₂, sub_zero, pow_one, smul_eq_mul]
      linear_combination hx
    rw [hev.iteratedDeriv_eq, iteratedDeriv_const]
    simp
  -- Distribute the derivative over the summands, which are smooth at `0` since `w`, `w'` and
  -- `w''` are analytic there.
  have c₀ : ContDiffAt 𝕂 n w 0 := hw.contDiffAt.of_le le_top
  have c₁ : ContDiffAt 𝕂 n (iteratedDeriv 1 w) 0 := h₁.contDiffAt.of_le le_top
  have c₂ : ContDiffAt 𝕂 n (iteratedDeriv 2 w) 0 := h₂.contDiffAt.of_le le_top
  simp (disch := fun_prop) only [hR, iteratedDeriv_fun_sub, iteratedDeriv_fun_add,
    iteratedDeriv_const_mul, iteratedDeriv_pow_sub_smul_iteratedDeriv,
    iteratedDeriv_iteratedDeriv] at hR0
  rcases n with _ | n
  · simp only [Nat.descFactorial_succ, tsub_self, Nat.descFactorial_zero, mul_one, zero_add,
      Nat.add_one_sub_one, iteratedDeriv_one, zero_nsmul, zero_tsub, mul_zero, iteratedDeriv_zero,
      sub_self, sub_zero, CharP.cast_eq_zero] at hR0 ⊢
    linear_combination hR0
  · simp only [Nat.descFactorial_one, Nat.succ_descFactorial_succ, Nat.descFactorial_zero,
      nsmul_eq_mul, Nat.add_sub_cancel, show n + 1 + 2 - 1 = n + 2 by omega,
      show n + 1 + 2 - 2 = n + 1 by omega] at hR0
    push_cast at hR0 ⊢
    linear_combination hR0

/-- **The solution of Gauss's hypergeometric equation analytic at `0`.** If `c` is not a
nonpositive integer and `w` is analytic at `0` and satisfies
`x (1 - x) w'' + (c - (a + b + 1) x) w' - a b w = 0` (DLMF 15.10.1) near `0`, then
`w = w(0) ₂F₁(a, b; c; ·)` near `0`. The exponents of the equation at `0` are `0` and `1 - c`, so
for `c ∈ {0, -1, -2, …}` the statement fails: `x ^ (1 - c) ₂F₁(a - c + 1, b - c + 1; 2 - c; x)` is
then a solution analytic at `0` that vanishes there. -/
theorem _root_.AnalyticAt.eventuallyEq_mul_ordinaryHypergeometric_of_gaussEquation {a b c : 𝕂}
    {w : 𝕂 → 𝕂} (hw : AnalyticAt 𝕂 w 0) (hc : ∀ k : ℕ, (k : 𝕂) ≠ -c)
    (h : ∀ᶠ x in 𝓝 0, x * (1 - x) * deriv (deriv w) x + (c - (a + b + 1) * x) * deriv w x -
      a * b * w x = 0) :
    w =ᶠ[𝓝 0] fun x => w 0 * ₂F₁ a b c x := by
  have hF : AnalyticAt 𝕂 (₂F₁ a b c : 𝕂 → 𝕂) 0 :=
    analyticOnNhd_ordinaryHypergeometric 𝕂 a b c 0 (Metric.mem_ball_self one_pos)
  have hFode : ∀ᶠ x in 𝓝 (0 : 𝕂), x * (1 - x) * deriv (deriv (₂F₁ a b c)) x +
      (c - (a + b + 1) * x) * deriv (₂F₁ a b c) x - a * b * ₂F₁ a b c x = 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : 𝕂) one_pos] with x hx
    exact ordinaryHypergeometric_gaussEquation_of_norm_lt_one a b c hc (mem_ball_zero_iff.mp hx)
  -- The derivatives at `0` of `w` and of `w(0) ₂F₁(a, b; c; ·)` satisfy the same first-order
  -- recurrence with the same initial value, so they agree.
  have hD (n : ℕ) : iteratedDeriv n w 0 = w 0 * iteratedDeriv n (₂F₁ a b c) 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn : (n : 𝕂) + c ≠ 0 := fun h0 => hc n (by linear_combination h0)
      apply mul_left_cancel₀ hn
      rw [iteratedDeriv_succ_of_gaussEquation hw h n, mul_left_comm,
        iteratedDeriv_succ_of_gaussEquation hF hFode n, ih]
      ring
  -- So `w - w(0) ₂F₁(a, b; c; ·)` vanishes to infinite order at `0`.
  have hd : AnalyticAt 𝕂 (fun x => w x - w 0 * ₂F₁ a b c x) 0 := by fun_prop
  have htop : analyticOrderAt (fun x => w x - w 0 * ₂F₁ a b c x) 0 = ⊤ := by
    refine ENat.eq_top_iff_forall_ge.mpr fun n => ?_
    refine (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hd).mpr fun i _ => ?_
    rw [iteratedDeriv_fun_sub (hw.contDiffAt.of_le le_top)
      (contDiffAt_const.mul (hF.contDiffAt.of_le le_top)),
      iteratedDeriv_const_mul _ (hF.contDiffAt.of_le le_top), hD i, sub_self]
  filter_upwards [analyticOrderAt_eq_top.mp htop] with x hx
  exact sub_eq_zero.mp hx

/-- The hypergeometric operator with parameters `(A, B, C)`, applied to `p · (F ∘ φ)` at `z`,
where `F = ₂F₁(a, b; c; ·)`, written through the derivatives of `p`, `φ` and `F`. -/
private theorem gaussOperator_mul_comp {a b c A B C z : 𝕂} {p φ : 𝕂 → 𝕂}
    (hp : AnalyticAt 𝕂 p z) (hφ : AnalyticAt 𝕂 φ z) (hz : ‖φ z‖ < 1) :
    z * (1 - z) * deriv (deriv fun y => p y * ₂F₁ a b c (φ y)) z +
        (C - (A + B + 1) * z) * deriv (fun y => p y * ₂F₁ a b c (φ y)) z -
        A * B * (p z * ₂F₁ a b c (φ z)) =
      z * (1 - z) * (deriv (deriv p) z * ₂F₁ a b c (φ z) +
          2 * deriv p z * (deriv (₂F₁ a b c) (φ z) * deriv φ z) +
          p z * (deriv (deriv (₂F₁ a b c)) (φ z) * deriv φ z ^ 2 +
            deriv (₂F₁ a b c) (φ z) * deriv (deriv φ) z)) +
        (C - (A + B + 1) * z) * (deriv p z * ₂F₁ a b c (φ z) +
          p z * (deriv (₂F₁ a b c) (φ z) * deriv φ z)) -
        A * B * (p z * ₂F₁ a b c (φ z)) := by
  have hF : AnalyticAt 𝕂 (₂F₁ a b c) (φ z) :=
    analyticOnNhd_ordinaryHypergeometric 𝕂 a b c _ (mem_ball_zero_iff.mpr hz)
  rw [(hp.hasDerivAt_deriv_mul_comp hφ hF).deriv,
    (hp.deriv_mul_comp_eventuallyEq hφ hF).self_of_nhds]

/-- **The common step of the quadratic and cubic transformations.** Let `p` and `φ` be analytic
at `0` with `p 0 = 1` and `φ 0 = 0`, and let `F = ₂F₁(a, b; c; ·)`. If, near `0` and wherever
`‖φ z‖ < 1`, the hypergeometric operator with parameters `(A, B, C)` applied to `p · (F ∘ φ)`,
written through the derivatives of `p`, `φ` and `F` by the product and chain rules, vanishes,
and `C` is not a nonpositive integer, then `p · (F ∘ φ) = ₂F₁(A, B; C; ·)` near `0`. -/
theorem mul_comp_eventuallyEq_ordinaryHypergeometric {a b c A B C : 𝕂} {p φ : 𝕂 → 𝕂}
    (hC : ∀ k : ℕ, (k : 𝕂) ≠ -C) (hp : AnalyticAt 𝕂 p 0) (hp0 : p 0 = 1)
    (hφ : AnalyticAt 𝕂 φ 0) (hφ0 : φ 0 = 0)
    (h : ∀ᶠ z in 𝓝 0, ‖φ z‖ < 1 →
      z * (1 - z) * (deriv (deriv p) z * ₂F₁ a b c (φ z) +
          2 * deriv p z * (deriv (₂F₁ a b c) (φ z) * deriv φ z) +
          p z * (deriv (deriv (₂F₁ a b c)) (φ z) * deriv φ z ^ 2 +
            deriv (₂F₁ a b c) (φ z) * deriv (deriv φ) z)) +
        (C - (A + B + 1) * z) * (deriv p z * ₂F₁ a b c (φ z) +
          p z * (deriv (₂F₁ a b c) (φ z) * deriv φ z)) -
        A * B * (p z * ₂F₁ a b c (φ z)) = 0) :
    (fun z => p z * ₂F₁ a b c (φ z)) =ᶠ[𝓝 0] ₂F₁ A B C := by
  have hF0 : AnalyticAt 𝕂 (₂F₁ a b c) (φ 0) :=
    analyticOnNhd_ordinaryHypergeometric 𝕂 a b c _ (by simp [hφ0])
  have hg0 : AnalyticAt 𝕂 (fun z => p z * ₂F₁ a b c (φ z)) 0 := hp.mul (hF0.comp hφ)
  have hball : ∀ᶠ z in 𝓝 (0 : 𝕂), ‖φ z‖ < 1 :=
    hφ.continuousAt.norm.eventually_lt continuousAt_const (by simp [hφ0])
  have hode : ∀ᶠ z in 𝓝 0, z * (1 - z) * deriv (deriv fun y => p y * ₂F₁ a b c (φ y)) z +
      (C - (A + B + 1) * z) * deriv (fun y => p y * ₂F₁ a b c (φ y)) z -
      A * B * (p z * ₂F₁ a b c (φ z)) = 0 := by
    filter_upwards [h, hball, hp.eventually_analyticAt, hφ.eventually_analyticAt]
      with z hz hφz hpz hφz'
    rw [gaussOperator_mul_comp hpz hφz' hφz]
    exact hz hφz
  refine (hg0.eventuallyEq_mul_ordinaryHypergeometric_of_gaussEquation hC hode).trans
    (Filter.Eventually.of_forall fun z => ?_)
  simp [hp0, hφ0]

end Scalar

section FormalGaussEquation

open _root_.PowerSeries

/-- For any lower parameter, the square of a formal solution of Gauss's equation
satisfies a third-order equation quadratic in `X`, with Euler operator `θ = X * d⁄dX`.
The certificate follows B. Braams, lean-DLMF, GeneralizedHypergeometric/GeneralSquare.lean. -/
theorem symmetricSquareEquation_of_gaussEquation {K : Type*} [CommRing K] {a b c : K}
    {u : K⟦X⟧}
    (hu : X * d⁄dX (X * d⁄dX u) + C (c - 1) * (X * d⁄dX u) =
      X * (X * d⁄dX (X * d⁄dX u) + C (a + b) * (X * d⁄dX u) + C (a * b) * u)) :
    let θ := fun f : K⟦X⟧ => X * d⁄dX f
    θ (θ (θ (u ^ 2))) + C (3 * (c - 1)) * θ (θ (u ^ 2)) +
        C (2 * (c - 1) ^ 2) * θ (u ^ 2) -
      X * (C 2 * θ (θ (θ (u ^ 2))) + C (3 * (a + b + c - 1)) * θ (θ (u ^ 2)) +
        C (4 * a * b + 4 * a * c + 4 * b * c - 3 * a - 3 * b - c + 1) * θ (u ^ 2) +
        C (2 * a * b * (2 * c - 1)) * u ^ 2) +
      X * (X * (θ (θ (θ (u ^ 2))) + C (3 * (a + b)) * θ (θ (u ^ 2)) +
        C (2 * (a + b) ^ 2 + 4 * (a * b)) * θ (u ^ 2) +
        C (4 * (a * b) * (a + b)) * u ^ 2)) = 0 := by
  dsimp only
  -- The Euler operator `θ = X * d⁄dX`, as a derivation `D`
  obtain ⟨D, hD⟩ : ∃ D : Derivation K K⟦X⟧ K⟦X⟧, ∀ f, X * d⁄dX f = D f :=
    ⟨(X : K⟦X⟧) • d⁄dX, fun f => by rw [smul_apply, smul_eq_mul]⟩
  have hDC (k : K) : D (C k) = 0 := by rw [← hD, derivative_C, mul_zero]
  have hDX : D X = X := by rw [← hD, derivative_X, mul_one]
  simp only [hD] at hu ⊢
  have hu' := congrArg D hu
  simp only [map_add, Derivation.leibniz, smul_eq_mul, hDC, hDX, mul_zero, add_zero] at hu'
  have h1 : D (u ^ 2) = C 2 * (u * D u) := by
    rw [sq, Derivation.leibniz, smul_eq_mul, map_ofNat]; ring
  have h2 : D (D (u ^ 2)) = C 2 * (D u ^ 2 + u * D (D u)) := by
    rw [h1]; simp only [Derivation.leibniz, smul_eq_mul, hDC]; ring
  have h3 : D (D (D (u ^ 2))) = C 2 * (3 * D u * D (D u) + u * D (D (D u))) := by
    rw [h2, sq]; simp only [map_add, Derivation.leibniz, smul_eq_mul, hDC]; ring
  rw [h3, h2, h1]
  simp only [map_mul, map_sub, map_add, map_pow, map_ofNat, map_one] at hu hu' ⊢
  linear_combination (2 * (1 - X) * u) * hu' +
    (6 * (1 - X) * D u + (4 * (C c - 1 - X * (C a + C b)) + 2 * X) * u) * hu

variable {K : Type*} [Field K] [CharZero K]

/-- The Gauss series `F = ∑ (a)ₙ (b)ₙ / ((c)ₙ n!) Xⁿ` satisfies the hypergeometric equation
written with the Euler operator `θ = X * d⁄dX`, `θ (θ + c - 1) F = X (θ + a) (θ + b) F`, as a
formal power series, when `c` is not a nonpositive integer. Comparing coefficients, this is the
recurrence `(n + 1) (c + n) fₙ₊₁ = (a + n) (b + n) fₙ`. -/
theorem mk_ordinaryHypergeometricCoefficient_gaussEquation_eulerOperator (a b c : K)
    (hc : ∀ k : ℕ, (k : K) ≠ -c) :
    X * d⁄dX (X * d⁄dX (mk (ordinaryHypergeometricCoefficient a b c))) +
        C (c - 1) * (X * d⁄dX (mk (ordinaryHypergeometricCoefficient a b c))) =
      X * (X * d⁄dX (X * d⁄dX (mk (ordinaryHypergeometricCoefficient a b c))) +
        C (a + b) * (X * d⁄dX (mk (ordinaryHypergeometricCoefficient a b c))) +
        C (a * b) * mk (ordinaryHypergeometricCoefficient a b c)) := by
  ext n
  cases n with
  | zero => simp
  | succ m =>
    have hm₁ : (m : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
    have hm₂ : c + (m : K) ≠ 0 := fun h ↦ hc m (by linear_combination h)
    simp only [map_add, add_mul, coeff_C_mul, coeff_X_mul_derivative]
    rw [coeff_succ_X_mul]
    simp only [map_add, coeff_C_mul, coeff_X_mul_derivative, coeff_mk]
    rw [ordinaryHypergeometricCoefficient_add_one]
    generalize ordinaryHypergeometricCoefficient a b c m = t
    have hr : ((m : K) + 1) * (c + m) * ((a + m) * (b + m) / ((m + 1) * (c + m))) =
        (a + m) * (b + m) := mul_div_cancel₀ _ (mul_ne_zero hm₁ hm₂)
    push_cast
    linear_combination t * hr

/-- The Gauss series `∑ (a)ₙ (b)ₙ / ((c)ₙ n!) Xⁿ` satisfies the hypergeometric equation
`X (1 - X) F'' + (c - (a + b + 1) X) F' = a b F` (DLMF 15.10.1) as a formal power series, when `c`
is not a nonpositive integer. -/
theorem mk_ordinaryHypergeometricCoefficient_gaussEquation (a b c : K)
    (hc : ∀ k : ℕ, (k : K) ≠ -c) :
    X * (1 - X) * d⁄dX (d⁄dX (mk (ordinaryHypergeometricCoefficient a b c))) +
        (C c - C (a + b + 1) * X) * d⁄dX (mk (ordinaryHypergeometricCoefficient a b c)) =
      C (a * b) * mk (ordinaryHypergeometricCoefficient a b c) := by
  -- The equation multiplied by `X` is the Euler-operator form of the equation.
  have hθ := mk_ordinaryHypergeometricCoefficient_gaussEquation_eulerOperator a b c hc
  refine mul_left_cancel₀ (X_ne_zero (R := K)) ?_
  simp only [Derivation.leibniz, derivative_X, smul_eq_mul, map_add, map_sub,
    map_mul, map_one] at hθ ⊢
  linear_combination hθ

end FormalGaussEquation

/-- For every scalar `r`, the function `y ↦ ₂F₁(a, b; c; r y)` is analytic at `0`, for all
parameters. -/
theorem analyticAt_ordinaryHypergeometric_const_mul {𝕂 : Type*} [RCLike 𝕂] (a b c r : 𝕂) :
    AnalyticAt 𝕂 (fun y : 𝕂 ↦ ₂F₁ a b c (r * y)) 0 :=
  (analyticOnNhd_ordinaryHypergeometric 𝕂 a b c (r * 0) (by simp)).comp
    (analyticAt_const.mul analyticAt_id)

/-- The Taylor series at `0` of `₂F₁(a, b; c; ·)` is its series `∑ (a)ₙ (b)ₙ / ((c)ₙ n!) Xⁿ`, for
all parameters. -/
@[simp]
theorem taylorSeries_ordinaryHypergeometric {𝕂 : Type*} [RCLike 𝕂] (a b c : 𝕂) :
    taylorSeries (₂F₁ a b c : 𝕂 → 𝕂) 0 =
      PowerSeries.mk (ordinaryHypergeometricCoefficient a b c) := by
  have h : HasFPowerSeriesAt (₂F₁ a b c : 𝕂 → 𝕂) (ordinaryHypergeometricSeries 𝕂 a b c) 0 :=
    ((ordinaryHypergeometricSeries 𝕂 a b c).hasFPowerSeriesOnBall
      (zero_lt_one.trans_le (one_le_radius_ordinaryHypergeometricSeries 𝕂 a b c))).hasFPowerSeriesAt
  ext n
  rw [h.coeff_taylorSeries, ordinaryHypergeometricSeries,
    FormalMultilinearSeries.coeff_ofScalars, PowerSeries.coeff_mk]

/-! ### The series `∑ₙ C(2n, n)² Xⁿ` -/

section CentralBinomSq

open _root_.PowerSeries

section Semiring

variable (R : Type*) [Semiring R]

/-- The integral power series `K₀ = ∑ₙ C(2n, n)² Xⁿ`. Over `ℝ` or `ℂ` it is the Taylor series at
`0` of `₂F₁(1/2, 1/2; 1; 16 X)`
(`TauCeti.taylorSeries_ordinaryHypergeometric_sixteen_mul`). -/
noncomputable def centralBinomSqSeries : R⟦X⟧ :=
  mk fun n ↦ (n.centralBinom : R) ^ 2

variable {R}

@[simp]
theorem coeff_centralBinomSqSeries (n : ℕ) :
    coeff n (centralBinomSqSeries R) = (n.centralBinom : R) ^ 2 :=
  coeff_mk _ _

@[simp]
theorem constantCoeff_centralBinomSqSeries : constantCoeff (centralBinomSqSeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_centralBinomSqSeries, Nat.centralBinom_zero,
    Nat.cast_one, one_pow]

@[simp]
theorem map_centralBinomSqSeries {S : Type*} [Semiring S] (f : R →+* S) :
    (centralBinomSqSeries R).map f = centralBinomSqSeries S := by
  ext n
  simp

end Semiring

/-- Over a field of characteristic zero, `K₀` is the series of `₂F₁(1/2, 1/2; 1; ·)` rescaled
by `16`. -/
theorem centralBinomSqSeries_eq_rescale {K : Type*} [Field K] [CharZero K] :
    centralBinomSqSeries K =
      rescale 16 (mk (ordinaryHypergeometricCoefficient (1 / 2 : K) (1 / 2) 1)) := by
  ext n
  rw [coeff_centralBinomSqSeries, coeff_rescale, coeff_mk,
    ordinaryHypergeometricCoefficient_one_eq_multichoose_mul, one_div, Ring.multichoose_inv_two,
    show (16 : K) = 4 * 4 by norm_num, mul_pow]
  field_simp

/-- **The hypergeometric equation of `K₀`**: `X (1 - 16 X) K₀'' + (1 - 32 X) K₀' - 4 K₀ = 0`. -/
theorem centralBinomSqSeries_hypergeometricEquation {R : Type*} [CommRing R] :
    X * (1 - 16 * X) * d⁄dX (d⁄dX (centralBinomSqSeries R)) +
      (1 - 32 * X) * d⁄dX (centralBinomSqSeries R) - 4 * centralBinomSqSeries R = 0 := by
  -- Over `ℚ` this is Gauss's equation at `(1/2, 1/2; 1)`, rescaled by `16`.
  have hℚ : X * (1 - 16 * X) * d⁄dX (d⁄dX (centralBinomSqSeries ℚ)) +
      (1 - 32 * X) * d⁄dX (centralBinomSqSeries ℚ) - 4 * centralBinomSqSeries ℚ = 0 := by
    have h := congrArg (rescale (16 : ℚ))
      (mk_ordinaryHypergeometricCoefficient_gaussEquation (1 / 2 : ℚ) (1 / 2) 1
        fun k hk ↦ by linarith [(Nat.cast_nonneg k : (0 : ℚ) ≤ k)])
    rw [show (1 / 2 + 1 / 2 + 1 : ℚ) = 2 by norm_num,
      show (1 / 2 * (1 / 2) : ℚ) = 1 / 4 by norm_num] at h
    have h4 : (4 : ℚ⟦X⟧) * C (1 / 4 : ℚ) = 1 := by
      rw [← map_ofNat (C (R := ℚ)) 4, ← map_mul]
      norm_num
    rw [centralBinomSqSeries_eq_rescale]
    simp only [derivative_rescale, Derivation.leibniz, smul_eq_mul, derivative_C]
    simp only [map_mul, map_add, map_sub, map_one, map_ofNat, rescale_X, rescale_C] at h ⊢
    linear_combination 16 * h +
      4 * rescale 16 (mk (ordinaryHypergeometricCoefficient (1 / 2) (1 / 2) 1)) * h4
  -- The equation descends to `ℤ`, and maps from there to every commutative ring.
  have hℤ : X * (1 - 16 * X) * d⁄dX (d⁄dX (centralBinomSqSeries ℤ)) +
      (1 - 32 * X) * d⁄dX (centralBinomSqSeries ℤ) - 4 * centralBinomSqSeries ℤ = 0 :=
    map_injective (Int.castRingHom ℚ) Int.cast_injective (by
      simpa only [map_add, map_sub, map_mul, map_one, map_zero, map_X, map_ofNat,
        ← derivative_map, map_centralBinomSqSeries] using hℚ)
  simpa only [map_add, map_sub, map_mul, map_one, map_zero, map_X, map_ofNat, ← derivative_map,
    map_centralBinomSqSeries] using congrArg (PowerSeries.map (Int.castRingHom R)) hℤ

/-- **`K₀` is Gauss's function at `16 X`**: the Taylor series at `0` of
`y ↦ ₂F₁(1/2, 1/2; 1; 16 y)` is `K₀`. -/
theorem taylorSeries_ordinaryHypergeometric_sixteen_mul {𝕂 : Type*} [RCLike 𝕂] :
    taylorSeries (fun y : 𝕂 ↦ ₂F₁ (1 / 2 : 𝕂) (1 / 2) 1 (16 * y)) 0 = centralBinomSqSeries 𝕂 := by
  rw [taylorSeries_comp_mul_left_zero
      (by simpa using analyticAt_ordinaryHypergeometric_const_mul (1 / 2 : 𝕂) (1 / 2) 1 1),
    taylorSeries_ordinaryHypergeometric, centralBinomSqSeries_eq_rescale]

/-- For `‖16 x‖ < 1`, the series `∑ₙ C(2n, n)² xⁿ` sums to `₂F₁(1/2, 1/2; 1; 16 x)`. -/
theorem hasSum_centralBinom_sq_mul_pow {𝕂 : Type*} [RCLike 𝕂] {x : 𝕂} (hx : ‖16 * x‖ < 1) :
    HasSum (fun n ↦ (n.centralBinom : 𝕂) ^ 2 * x ^ n) (₂F₁ (1 / 2 : 𝕂) (1 / 2) 1 (16 * x)) := by
  convert hasSum_ordinaryHypergeometric (1 / 2 : 𝕂) (1 / 2) 1 hx using 2 with n
  rw [← coeff_centralBinomSqSeries, centralBinomSqSeries_eq_rescale, coeff_rescale, coeff_mk,
    smul_eq_mul, mul_comm (16 ^ n), mul_assoc, ← mul_pow]

end CentralBinomSq

open _root_.PowerSeries in
/-- A formal identity for a power of the Gauss series gives a convergent expansion of
the corresponding power of the Gauss function on the open unit ball. -/
theorem hasSum_ordinaryHypergeometric_pow_of_mk_eq {𝕂 𝔸 : Type*} [RCLike 𝕂] [NormedRing 𝔸]
    [NormedAlgebra 𝕂 𝔸] [CompleteSpace 𝔸] {a b c : 𝕂} {k : ℕ} {f : ℕ → 𝕂}
    (h : mk (ordinaryHypergeometricCoefficient a b c) ^ k = mk f) {x : 𝔸} (hx : ‖x‖ < 1) :
    HasSum (fun n ↦ f n • x ^ n) (₂F₁ a b c x ^ k) := by
  let F := mk (ordinaryHypergeometricCoefficient a b c)
  have hF : Summable fun n ↦ ‖coeff n F • x ^ n‖ := by
    apply summable_norm_smul_pow_of_summable_norm_mul_pow
    have hr : ‖(‖x‖ : 𝕂)‖ < 1 := by simpa using hx
    simpa only [F, coeff_mk, norm_smul, norm_pow, RCLike.norm_ofReal, Real.norm_eq_abs,
      abs_norm] using summable_norm_ordinaryHypergeometricCoefficient_smul_pow a b c hr
  have he : F.evalAt x = ₂F₁ a b c x := by
    simp only [evalAt_def, F, coeff_mk, ordinaryHypergeometric_eq_tsum,
      ordinaryHypergeometricCoefficient]
  have hs := hasSum_evalAt_of_summable_norm (summable_norm_coeff_pow_smul_pow hF k)
  rw [evalAt_pow_of_summable_norm hF, he] at hs
  simpa only [F, h, coeff_mk] using hs

end TauCeti
