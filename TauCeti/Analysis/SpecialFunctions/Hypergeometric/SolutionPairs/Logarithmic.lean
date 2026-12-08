/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Digamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.AbelIdentity
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# The logarithmic solution of the hypergeometric equation at `0` for `c = n`

When the third parameter of the hypergeometric equation (DLMF 15.10.1)

`z (1 − z) w'' + (c − (a + b + 1) z) w′ − a b w = 0`

is a positive integer `c = n`, its exponents `0` and `1 − n` at `z = 0` differ by an integer, the
second function `z^{1−c} F(a − c + 1, b − c + 1; 2 − c; z)` of the pair 15.10.2 is not defined
for `n ≥ 2` (`2 − c` is a nonpositive integer) and coincides with `F(a, b; 1; z)` for `n = 1`,
and for general `a`, `b` the second local solution at `0` carries a logarithm. For
`a, b ∉ {n − 1, n − 2, …}` it is (DLMF 15.10.8)

`F(a, b; n; z) ln z − ∑_{k=1}^{n−1} (n − 1)! (k − 1)! / ((n − k − 1)! (1 − a)ₖ (1 − b)ₖ) (−z)^{−k}`
`  + ∑_{k≥0} (a)ₖ (b)ₖ / ((n)ₖ k!) zᵏ (ψ(a + k) + ψ(b + k) − ψ(1 + k) − ψ(n + k))`,

where `F(a, b; n; z)` is the Gauss series and `ψ` is the digamma function. This file defines that
function as `Complex.hypergeometricLogSolution a b n`, proves that it is holomorphic and solves
15.10.1 on the slit unit disk `slitPlane ∩ Metric.ball 0 1`, where the power series converges and
the principal logarithm is holomorphic, and computes its Wronskian with `F(a, b; n; z)`, which has
no zero there. So the two functions are a fundamental pair of solutions on the slit unit disk.

## Main definitions

* `Complex.hypergeometricLogSolution a b n`: the function of DLMF 15.10.8.

## Main results

* `Complex.differentiableOn_hypergeometricLogSolution`: it is holomorphic on the slit unit disk.
* `Complex.hypergeometricLogSolution_ode`: it solves the hypergeometric equation 15.10.1 with
  `c = n` there.
* `Complex.wronskian_ordinaryHypergeometric_hypergeometricLogSolution`: its Wronskian with
  `F(a, b; n; z)` is `(−1)ⁿ⁻¹ ((n − 1)!)² / ((1 − a)ₙ₋₁ (1 − b)ₙ₋₁) z^{−n} (1 − z)^{n−a−b−1}`.
* `Complex.wronskian_ordinaryHypergeometric_hypergeometricLogSolution_ne_zero`: that Wronskian has
  no zero on the slit unit disk.

## Implementation notes

The function is split as `F ln z − P(z) + g(z)` with `P` the finite sum and `g` the power series.
Multiplied by `z`, the equation applied to `F ln z` gives
`2 z (1 − z) F′ + (n − 1) F − (a + b) z F`, to `P` the constant `n − 1` (the sum telescopes), and
to `g` the series whose coefficients are `(k + 1) (k + n) gₖ₊₁ − (k + a) (k + b) gₖ`. The
recurrence `ψ(x + 1) = ψ(x) + 1/x` of the digamma function and the recurrence of the Gauss
coefficients reduce the latter to `(2k + a + b) fₖ − (2k + n + 1) fₖ₊₁`, which cancels the
contribution of `F ln z`. The digamma values grow at most linearly along `x + k`, so the series
`g` has radius of convergence at least `1`.

The general logarithmic solution at a regular singularity (`TauCeti.regularSingular_log_solution`,
DLMF 2.7.6) is stated with the recursions for the full Taylor coefficients of `z f(z)` and
`z² g(z)`, which for 15.10.1 are those of `(n − (a + b + 1) z)/(1 − z)` and `−a b z/(1 − z)`.
The explicit coefficients of 15.10.8 are checked here instead against the two-term recurrences
of the equation multiplied by `z (1 − z)`, where they are a single application of the digamma
recurrence.

For the Wronskian, Abel's identity
(`IsOpen.exists_wronskian_eq_mul_cpow_mul_one_sub_cpow_of_hypergeometricEquation`) gives
`C z^{−n} (1 − z)^{n−a−b−1}` on the slit unit disk. Multiplied by `zⁿ`, the Wronskian has no
logarithm and extends continuously to `z = 0`, where only the term of the derivative of `P` with
`k = n − 1` (and, for `n = 1`, the term `F²/z`) survives. Letting `z → 0` along `(0, 1)` gives `C`.

## References

* NIST *Digital Library of Mathematical Functions*, 15.10.1 and 15.10.8,
  <https://dlmf.nist.gov/15.10>.
* G. E. Andrews, R. Askey and R. Roy, *Special Functions*, Cambridge University Press, 1999,
  §2.3, (2.3.18).
* R. Beals and R. Wong, *Special Functions: A Graduate Text*, Cambridge University Press, 2010,
  §8.4.
-/

public section

noncomputable section

open Filter Finset FormalMultilinearSeries
open scoped Nat Topology

namespace Complex

/-- **The logarithmic solution at `0`** of the hypergeometric equation with `c = n` (DLMF 15.10.8):
`F(a, b; n; z) ln z − ∑_{k=1}^{n−1} (n − 1)! (k − 1)! / ((n − k − 1)! (1 − a)ₖ (1 − b)ₖ) (−z)^{−k}`
`+ ∑_{k≥0} (a)ₖ (b)ₖ / ((n)ₖ k!) zᵏ (ψ(a + k) + ψ(b + k) − ψ(1 + k) − ψ(n + k))`, with the principal
logarithm. For `n ≥ 1` and `a, b ∉ {n − 1, n − 2, …}` it solves 15.10.1 with `c = n` on the slit
unit disk (`Complex.hypergeometricLogSolution_ode`); outside the unit disk the infinite sum is
Lean's value of a divergent `tsum`. -/
def hypergeometricLogSolution (a b : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  ordinaryHypergeometric a b (n : ℂ) z * log z -
    ∑ k ∈ Ico 1 n, ((n - 1)! * (k - 1)! : ℂ) /
        ((n - k - 1)! * (ascPochhammer ℂ k).eval (1 - a) * (ascPochhammer ℂ k).eval (1 - b)) *
      (-z) ^ (-(k : ℤ)) +
    ∑' k : ℕ, ordinaryHypergeometricCoefficient a b (n : ℂ) k *
      (digamma (a + k) + digamma (b + k) - digamma (1 + k) - digamma (n + k)) * z ^ k

/-- The defining formula of `Complex.hypergeometricLogSolution` (DLMF 15.10.8). -/
theorem hypergeometricLogSolution_def (a b : ℂ) (n : ℕ) (z : ℂ) :
    hypergeometricLogSolution a b n z =
      ordinaryHypergeometric a b (n : ℂ) z * log z -
        ∑ k ∈ Ico 1 n, ((n - 1)! * (k - 1)! : ℂ) /
            ((n - k - 1)! * (ascPochhammer ℂ k).eval (1 - a) * (ascPochhammer ℂ k).eval (1 - b)) *
          (-z) ^ (-(k : ℤ)) +
        ∑' k : ℕ, ordinaryHypergeometricCoefficient a b (n : ℂ) k *
          (digamma (a + k) + digamma (b + k) - digamma (1 + k) - digamma (n + k)) * z ^ k :=
  (rfl)

/-! ### The power series part -/

/-- A positive integer is not a nonpositive integer. -/
private theorem natCast_ne_neg_natCast {n : ℕ} (hn : n ≠ 0) (m : ℕ) : (n : ℂ) ≠ -m :=
  ne_neg_natCast_of_re_pos (by simpa using Nat.pos_of_ne_zero hn) m

/-- The hypothesis `a ∉ {n − 1, n − 2, …}` of DLMF 15.10.8 excludes the poles of `ψ` at
`a ∈ {0, −1, −2, …}`. -/
private theorem ne_neg_natCast_of_forall_lt {a : ℂ} {n : ℕ} (hn : n ≠ 0)
    (ha : ∀ k : ℤ, k < n → a ≠ k) (m : ℕ) : a ≠ -m :=
  fun h ↦ ha (-m) (by omega) (by push_cast; exact h)

/-- The bracket `ψ(a + k) + ψ(b + k) − ψ(1 + k) − ψ(n + k)` of DLMF 15.10.8. -/
private def digammaBracket (a b : ℂ) (n k : ℕ) : ℂ :=
  digamma (a + k) + digamma (b + k) - digamma (1 + k) - digamma (n + k)

/-- The coefficients of the power series part of DLMF 15.10.8. -/
private def logSeriesCoeff (a b : ℂ) (n k : ℕ) : ℂ :=
  ordinaryHypergeometricCoefficient a b (n : ℂ) k * digammaBracket a b n k

/-- The power series part of DLMF 15.10.8. -/
private def logSeries (a b : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, logSeriesCoeff a b n k * z ^ k

/-- The finite sum of DLMF 15.10.8, with its coefficients `pₖ`. -/
private def logLaurentCoeff (a b : ℂ) (n k : ℕ) : ℂ :=
  ((n - 1)! * (k - 1)! : ℂ) /
    ((n - k - 1)! * (ascPochhammer ℂ k).eval (1 - a) * (ascPochhammer ℂ k).eval (1 - b))

/-- The finite sum of DLMF 15.10.8. -/
private def logLaurent (a b : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Ico 1 n, logLaurentCoeff a b n k * (-z) ^ (-(k : ℤ))

private theorem hypergeometricLogSolution_eq (a b : ℂ) (n : ℕ) :
    hypergeometricLogSolution a b n =
      fun z ↦ ordinaryHypergeometric a b (n : ℂ) z * log z - logLaurent a b n z +
        logSeries a b n z := by
  funext z
  simp only [hypergeometricLogSolution_def, logLaurent, logLaurentCoeff, logSeries, logSeriesCoeff,
    digammaBracket, mul_assoc]

/-- The bracket of DLMF 15.10.8 grows at most linearly in `k`. -/
private theorem exists_norm_digammaBracket_le {a b : ℂ} {n : ℕ} (hn : n ≠ 0)
    (ha : ∀ m : ℕ, a ≠ -m) (hb : ∀ m : ℕ, b ≠ -m) :
    ∃ A B : ℝ, ∀ k : ℕ, ‖digammaBracket a b n k‖ ≤ A + B * k := by
  obtain ⟨A₁, B₁, h₁⟩ := exists_norm_digamma_add_natCast_le ha
  obtain ⟨A₂, B₂, h₂⟩ := exists_norm_digamma_add_natCast_le hb
  obtain ⟨A₃, B₃, h₃⟩ := exists_norm_digamma_add_natCast_le (a := 1)
    (by simpa using natCast_ne_neg_natCast one_ne_zero)
  obtain ⟨A₄, B₄, h₄⟩ := exists_norm_digamma_add_natCast_le (natCast_ne_neg_natCast hn)
  refine ⟨A₁ + A₂ + A₃ + A₄, B₁ + B₂ + B₃ + B₄, fun k ↦ ?_⟩
  have := norm_sub_le (digamma (a + k) + digamma (b + k) - digamma (1 + k)) (digamma (n + k))
  have := norm_sub_le (digamma (a + k) + digamma (b + k)) (digamma (1 + k))
  have := norm_add_le (digamma (a + k)) (digamma (b + k))
  have := h₁ k
  have := h₂ k
  have := h₃ k
  have := h₄ k
  simp only [digammaBracket]
  linarith

/-- The power series part of DLMF 15.10.8 has radius of convergence at least `1`. -/
private theorem one_le_radius_logSeries {a b : ℂ} {n : ℕ} (hn : n ≠ 0) (ha : ∀ m : ℕ, a ≠ -m)
    (hb : ∀ m : ℕ, b ≠ -m) : 1 ≤ (ofScalars ℂ (logSeriesCoeff a b n)).radius := by
  obtain ⟨A, B, hAB⟩ := exists_norm_digammaBracket_le hn ha hb
  refine le_radius_ofScalars_of_summable _ fun z _ hz ↦ ?_
  have hz' : ‖z‖ₑ < (ofScalars ℂ (ordinaryHypergeometricCoefficient a b (n : ℂ))).radius :=
    hz.trans_le (TauCeti.one_le_radius_ordinaryHypergeometricSeries ℂ a b (n : ℂ))
  refine Summable.of_norm_bounded
    (((summable_norm_mul_pow_of_lt_radius _ hz').mul_left A).add
      ((summable_norm_natCast_mul_ofScalars _ hz').mul_left B)) fun k ↦ ?_
  have e₁ : ‖logSeriesCoeff a b n k * z ^ k‖ =
      ‖ordinaryHypergeometricCoefficient a b (n : ℂ) k * z ^ k‖ * ‖digammaBracket a b n k‖ := by
    rw [logSeriesCoeff, mul_right_comm, norm_mul]
  have e₂ : ‖(k : ℂ) * ordinaryHypergeometricCoefficient a b (n : ℂ) k * z ^ k‖ =
      k * ‖ordinaryHypergeometricCoefficient a b (n : ℂ) k * z ^ k‖ := by
    rw [mul_assoc, norm_mul, norm_natCast]
  rw [e₁, e₂]
  calc ‖ordinaryHypergeometricCoefficient a b (n : ℂ) k * z ^ k‖ * ‖digammaBracket a b n k‖
      ≤ ‖ordinaryHypergeometricCoefficient a b (n : ℂ) k * z ^ k‖ * (A + B * k) :=
        mul_le_mul_of_nonneg_left (hAB k) (norm_nonneg _)
    _ = _ := by ring

/-- The coefficient identity behind DLMF 15.10.8: the hypergeometric operator with `c = n` maps
the power series part to the series with coefficients `(2k + a + b) fₖ − (2k + n + 1) fₖ₊₁`, where
`fₖ` are the Gauss coefficients. -/
private theorem logSeriesCoeff_recurrence {a b : ℂ} {n : ℕ} (hn : n ≠ 0)
    (ha : ∀ m : ℕ, a ≠ -m) (hb : ∀ m : ℕ, b ≠ -m) (k : ℕ) :
    (k + 1) * (k + n) * logSeriesCoeff a b n (k + 1) -
        (k + a) * (k + b) * logSeriesCoeff a b n k =
      (2 * k + a + b) * ordinaryHypergeometricCoefficient a b (n : ℂ) k -
        (2 * k + n + 1) * ordinaryHypergeometricCoefficient a b (n : ℂ) (k + 1) := by
  have hak : a + k ≠ 0 := fun h ↦ ha k (by linear_combination h)
  have hbk : b + k ≠ 0 := fun h ↦ hb k (by linear_combination h)
  have hk1 : (k : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero k
  have hnk : (n : ℂ) + k ≠ 0 := by
    have : ((n + k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact_mod_cast this
  -- the digamma recurrence `ψ(x + 1) = ψ(x) + x⁻¹` at the four arguments
  have hψ (x : ℂ) (hx' : ∀ m : ℕ, x ≠ -m) :
      digamma (x + (k + 1 : ℕ)) = digamma (x + k) + (x + k)⁻¹ := by
    rw [Nat.cast_succ, ← add_assoc, digamma_apply_add_one]
    intro m h
    exact hx' (m + k) (by push_cast; linear_combination h)
  have h1 : (1 : ℂ) + k ≠ 0 := by rw [add_comm]; exact hk1
  have hψa := hψ a ha
  have hψb := hψ b hb
  have hψ1 := hψ 1 (by simpa using natCast_ne_neg_natCast one_ne_zero)
  have hψn := hψ n (natCast_ne_neg_natCast hn)
  -- the recurrence of the Gauss coefficients
  have hrec := TauCeti.ordinaryHypergeometricCoefficient_add_one a b (n : ℂ) k
  simp only [logSeriesCoeff, digammaBracket]
  rw [hψa, hψb, hψ1, hψn, hrec]
  field_simp
  ring

/-! ### The finite sum -/

/-- The hypergeometric operator, multiplied by `z`, on a single power `(−z)^m`:
`z (z (1 − z) w'' + (c − (a + b + 1) z) w′ − a b w)` is
`m (m + c − 1) (−z)^m + (m + a) (m + b) (−z)^{m+1}` for `w = (−z)^m`. -/
private theorem mul_hypergeometricOperator_neg_zpow (a b c : ℂ) (m : ℤ) {z : ℂ} (hz : z ≠ 0) :
    z * (z * (1 - z) * -((m : ℂ) * -(((m - 1 : ℤ) : ℂ) * (-z) ^ (m - 1 - 1))) +
        (c - (a + b + 1) * z) * -((m : ℂ) * (-z) ^ (m - 1)) - a * b * (-z) ^ m) =
      m * (m + c - 1) * (-z) ^ m + (m + a) * (m + b) * (-z) ^ (m + 1) := by
  have hy : -z ≠ 0 := neg_ne_zero.mpr hz
  rw [zpow_sub_one₀ hy, zpow_sub_one₀ hy, zpow_add_one₀ hy]
  push_cast
  field_simp
  ring

/-- The derivatives of `(−z)^m`. -/
private theorem hasDerivAt_neg_zpow (m : ℤ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ (-w) ^ m) (-(m * (-z) ^ (m - 1))) z := by
  have h := (hasDerivAt_zpow m (-z) (Or.inl (neg_ne_zero.mpr hz))).comp z (hasDerivAt_neg z)
  rw [mul_neg_one] at h
  exact h

private theorem hasDerivAt_logLaurent (a b : ℂ) (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (logLaurent a b n)
      (∑ k ∈ Ico 1 n,
        logLaurentCoeff a b n k * -(((-(k : ℤ) : ℤ) : ℂ) * (-z) ^ (-(k : ℤ) - 1))) z := by
  unfold logLaurent
  exact HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_neg_zpow _ hz).const_mul _

private theorem hasDerivAt_deriv_logLaurent (a b : ℂ) (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (deriv (logLaurent a b n))
      (∑ k ∈ Ico 1 n, logLaurentCoeff a b n k *
        -(((-(k : ℤ) : ℤ) : ℂ) * -(((-(k : ℤ) - 1 : ℤ) : ℂ) * (-z) ^ (-(k : ℤ) - 1 - 1)))) z := by
  have hev : deriv (logLaurent a b n) =ᶠ[𝓝 z] fun w ↦
      ∑ k ∈ Ico 1 n, logLaurentCoeff a b n k * -(((-(k : ℤ) : ℤ) : ℂ) * (-w) ^ (-(k : ℤ) - 1)) := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    exact (hasDerivAt_logLaurent a b n hw).deriv
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  exact HasDerivAt.fun_sum fun k _ ↦
    (((hasDerivAt_neg_zpow (-(k : ℤ) - 1) hz).const_mul (((-(k : ℤ) : ℤ) : ℂ))).neg).const_mul
      (logLaurentCoeff a b n k)

/-- For `x ∉ {n − 1, n − 2, …}`, the Pochhammer symbol `(1 − x)ₖ` does not vanish for `k < n`. -/
private theorem ascPochhammer_eval_one_sub_ne_zero_of_lt {x : ℂ} {n : ℕ}
    (hx : ∀ k : ℤ, k < n → x ≠ k) {k : ℕ} (hk : k < n) : (ascPochhammer ℂ k).eval (1 - x) ≠ 0 :=
  TauCeti.ascPochhammer_eval_one_sub_ne_zero fun j hj ↦ by
    exact_mod_cast hx (j + 1) (by omega)

/-- The coefficients `pₖ` of the finite sum of DLMF 15.10.8 satisfy
`pₖ₊₁ (k + 1 − a) (k + 1 − b) = −k (k − (n − 1)) pₖ` for `1 ≤ k` and `k + 1 < n`, here with
`n = m + 1` and `k = 1 + i`. -/
private theorem logLaurentCoeff_succ {a b : ℂ} {m i : ℕ} (hi : i + 2 ≤ m)
    (ha : ∀ k : ℤ, k < (m + 1 : ℕ) → a ≠ k) (hb : ∀ k : ℤ, k < (m + 1 : ℕ) → b ≠ k) :
    logLaurentCoeff a b (m + 1) (1 + i + 1) * ((1 + i + 1 : ℕ) - a) * ((1 + i + 1 : ℕ) - b) =
      -((1 + i : ℕ) * ((1 + i : ℕ) - m) * logLaurentCoeff a b (m + 1) (1 + i)) := by
  have hA := ascPochhammer_eval_one_sub_ne_zero_of_lt ha (k := 1 + i + 1) (by omega)
  have hB := ascPochhammer_eval_one_sub_ne_zero_of_lt hb (k := 1 + i + 1) (by omega)
  rw [ascPochhammer_succ_eval] at hA hB
  obtain ⟨hA, hA'⟩ := mul_ne_zero_iff.mp hA
  obtain ⟨hB, hB'⟩ := mul_ne_zero_iff.mp hB
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  simp only [logLaurentCoeff]
  rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval,
    show i + 2 + j + 1 - 1 = i + 2 + j by omega, show i + 2 + j + 1 - (1 + i + 1) - 1 = j by omega,
    show i + 2 + j + 1 - (1 + i) - 1 = j + 1 by omega, show 1 + i + 1 - 1 = i + 1 by omega,
    show 1 + i - 1 = i by omega, Nat.factorial_succ j, Nat.factorial_succ i]
  have hj : ((j : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero j
  have hjf : ((j ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  push_cast at hA' hB' ⊢
  field_simp
  ring

/-- The telescoping terms `pₖ (k − a) (k − b) y^{1−k}` of the finite sum of DLMF 15.10.8, for
`k = 1 + i ≤ m = n − 1`, and `0` beyond. -/
private def logLaurentTail (a b : ℂ) (m : ℕ) (y : ℂ) (i : ℕ) : ℂ :=
  if i < m then
    logLaurentCoeff a b (m + 1) (1 + i) * ((1 + i : ℕ) - a) * ((1 + i : ℕ) - b) * y ^ (-(i : ℤ))
  else 0

/-- Each term of the finite sum of DLMF 15.10.8 under the hypergeometric operator is a difference
of consecutive telescoping terms. -/
private theorem logLaurent_term_eq_sub {a b : ℂ} {m i : ℕ} (hi : i < m)
    (ha : ∀ k : ℤ, k < (m + 1 : ℕ) → a ≠ k) (hb : ∀ k : ℤ, k < (m + 1 : ℕ) → b ≠ k) (y : ℂ) :
    logLaurentCoeff a b (m + 1) (1 + i) *
        ((-((1 + i : ℕ) : ℤ) : ℂ) * ((-((1 + i : ℕ) : ℤ) : ℂ) + (m + 1 : ℕ) - 1) *
            y ^ (-((1 + i : ℕ) : ℤ)) +
          ((-((1 + i : ℕ) : ℤ) : ℂ) + a) * ((-((1 + i : ℕ) : ℤ) : ℂ) + b) *
            y ^ (-((1 + i : ℕ) : ℤ) + 1)) =
      logLaurentTail a b m y i - logLaurentTail a b m y (i + 1) := by
  have hpow : y ^ (-((1 + i : ℕ) : ℤ) + 1) = y ^ (-(i : ℤ)) := by push_cast; ring_nf
  have hpow' : y ^ (-((i + 1 : ℕ) : ℤ)) = y ^ (-((1 + i : ℕ) : ℤ)) := by rw [add_comm i 1]
  rw [hpow]
  simp only [logLaurentTail, ite_eq_left hi, hpow']
  generalize y ^ (-((1 + i : ℕ) : ℤ)) = Y
  by_cases hi2 : i + 1 < m
  · rw [ite_eq_left hi2]
    have hrel := logLaurentCoeff_succ (show i + 2 ≤ m by omega) ha hb
    rw [show 1 + (i + 1) = 1 + i + 1 by ring]
    push_cast at hrel ⊢
    linear_combination Y * hrel
  · rw [ite_eq_right hi2]
    have him : (i : ℂ) + 1 = m := by exact_mod_cast (show i + 1 = m by omega)
    push_cast
    linear_combination logLaurentCoeff a b (m + 1) (1 + i) * (1 + i) * Y * him

/-- The hypergeometric operator with `c = n`, multiplied by `z`, maps the finite sum of
DLMF 15.10.8 to the constant `n − 1`: the sum telescopes. -/
private theorem logLaurent_telescope {a b : ℂ} {n : ℕ} (hn : n ≠ 0)
    (ha : ∀ k : ℤ, k < n → a ≠ k) (hb : ∀ k : ℤ, k < n → b ≠ k) (y : ℂ) :
    ∑ k ∈ Ico 1 n, logLaurentCoeff a b n k *
        ((-(k : ℤ) : ℂ) * ((-(k : ℤ) : ℂ) + n - 1) * y ^ (-(k : ℤ)) +
          ((-(k : ℤ) : ℂ) + a) * ((-(k : ℤ) : ℂ) + b) * y ^ (-(k : ℤ) + 1)) = n - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_iff_ne_zero.mpr hn)
  rw [sum_Ico_eq_sum_range, show m + 1 - 1 = m by omega,
    sum_congr rfl fun i hi ↦ logLaurent_term_eq_sub (mem_range.mp hi) ha hb y, sum_range_sub']
  simp only [logLaurentTail, lt_irrefl, ite_false, sub_zero]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rw [ite_eq_left hm]
  -- the first term is `p₁ (1 − a) (1 − b) = m`
  have hA := ascPochhammer_eval_one_sub_ne_zero_of_lt ha (k := 1) (by omega)
  have hB := ascPochhammer_eval_one_sub_ne_zero_of_lt hb (k := 1) (by omega)
  simp only [ascPochhammer_one, Polynomial.eval_X] at hA hB
  simp only [logLaurentCoeff, add_zero, Nat.cast_zero, neg_zero, zpow_zero, mul_one,
    ascPochhammer_one, Polynomial.eval_X]
  rw [Nat.sub_self, Nat.factorial_zero]
  obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
  simp only [show l + 1 + 1 - 1 = l + 1 by omega, Nat.factorial_succ]
  have hlf : ((l ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  push_cast
  field_simp
  ring

/-- The hypergeometric operator with `c = n`, multiplied by `z`, maps the finite sum of
DLMF 15.10.8 to the constant `n − 1`. -/
private theorem mul_hypergeometricOperator_logLaurent {a b : ℂ} {n : ℕ} (hn : n ≠ 0)
    (ha : ∀ k : ℤ, k < n → a ≠ k) (hb : ∀ k : ℤ, k < n → b ≠ k) {z : ℂ} (hz : z ≠ 0) :
    z * (z * (1 - z) * deriv (deriv (logLaurent a b n)) z +
        ((n : ℂ) - (a + b + 1) * z) * deriv (logLaurent a b n) z -
        a * b * logLaurent a b n z) = n - 1 := by
  rw [(hasDerivAt_deriv_logLaurent a b n hz).deriv, (hasDerivAt_logLaurent a b n hz).deriv]
  rw [← logLaurent_telescope hn ha hb (-z)]
  simp only [logLaurent, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  have h := mul_hypergeometricOperator_neg_zpow a b (n : ℂ) (-(k : ℤ)) hz
  push_cast at h ⊢
  linear_combination logLaurentCoeff a b n k * h

/-! ### The power series part under the hypergeometric operator -/

/-- The power series part of DLMF 15.10.8 is the sum of its coefficient series on the unit disk. -/
private theorem hasFPowerSeriesOnBall_logSeries {a b : ℂ} {n : ℕ} (hn : n ≠ 0)
    (ha : ∀ m : ℕ, a ≠ -m) (hb : ∀ m : ℕ, b ≠ -m) :
    HasFPowerSeriesOnBall (logSeries a b n) (ofScalars ℂ (logSeriesCoeff a b n)) 0 1 :=
  TauCeti.hasFPowerSeriesOnBall_tsum_mul_pow _ zero_lt_one (one_le_radius_logSeries hn ha hb)

/-- The hypergeometric operator with `c = n`, multiplied by `z`, maps the power series part of
DLMF 15.10.8 to `z ((a + b) F − 2 (1 − z) F′) − (n − 1) (F − 1)` with `F = F(a, b; n; ·)`, on the
unit disk. -/
private theorem mul_hypergeometricOperator_logSeries {a b : ℂ} {n : ℕ} (hn : n ≠ 0)
    (ha : ∀ m : ℕ, a ≠ -m) (hb : ∀ m : ℕ, b ≠ -m) {z : ℂ} (hz : ‖z‖ < 1) :
    z * (z * (1 - z) * deriv (deriv (logSeries a b n)) z +
        ((n : ℂ) - (a + b + 1) * z) * deriv (logSeries a b n) z - a * b * logSeries a b n z) =
      z * ((a + b) * ordinaryHypergeometric a b (n : ℂ) z -
          2 * (1 - z) * deriv (ordinaryHypergeometric a b (n : ℂ) : ℂ → ℂ) z) -
        (n - 1) * (ordinaryHypergeometric a b (n : ℂ) z - 1) := by
  set G := logSeriesCoeff a b n
  set f := ordinaryHypergeometricCoefficient a b (n : ℂ) with hf
  have hz' : ‖z‖ₑ < 1 := by rw [← ofReal_norm]; exact ENNReal.ofReal_lt_one.mpr hz
  have hg := hasFPowerSeriesOnBall_logSeries hn ha hb
  have h1 := TauCeti.one_le_radius_ordinaryHypergeometricSeries ℂ a b (n : ℂ)
  have hF :
      HasFPowerSeriesOnBall (ordinaryHypergeometric a b (n : ℂ) : ℂ → ℂ) (ofScalars ℂ f) 0 1 :=
    ((ordinaryHypergeometricSeries ℂ a b (n : ℂ)).hasFPowerSeriesOnBall
      (zero_lt_one.trans_le h1)).mono zero_lt_one h1
  -- the series of `g`, `g′`, `z g′`, `z g''`, `z² g''`, and of `F`, `F′`, `z F′` and `F − 1`
  have g₀ := hg.hasSum_ofScalars hz'
  have g₁ := hg.deriv_ofScalars.hasSum_ofScalars hz'
  have g₂ := hg.hasSum_mul_deriv_ofScalars hz'
  have g₃ := hg.deriv_ofScalars.hasSum_mul_deriv_ofScalars hz'
  have g₄ := hg.hasSum_sq_mul_deriv_deriv_ofScalars hz'
  have f₀ := hF.hasSum_ofScalars hz'
  have f₁ := hF.deriv_ofScalars.hasSum_ofScalars hz'
  have f₂ := hF.hasSum_mul_deriv_ofScalars hz'
  have f₃ := (hasSum_nat_add_iff' 1).mpr f₀
  have hsum := (((((((g₃.sub g₄).add (g₁.mul_left (n : ℂ))).sub (g₂.mul_left (a + b + 1))).sub
    (g₀.mul_left (a * b))).mul_left z).sub
      ((((f₀.mul_left (a + b)).sub (f₁.mul_left 2)).add (f₂.mul_left 2)).mul_left z)).add
        (f₃.mul_left ((n : ℂ) - 1)))
  -- by the coefficient identity, every term of the combined series vanishes
  have hzero : (fun k : ℕ ↦ z * ((k : ℂ) * ((k + 1) * G (k + 1)) * z ^ k -
      (k : ℂ) * (k - 1) * G k * z ^ k + (n : ℂ) * ((k + 1) * G (k + 1) * z ^ k) -
      (a + b + 1) * (k * G k * z ^ k) - a * b * (G k * z ^ k)) -
      z * ((a + b) * (f k * z ^ k) - 2 * ((k + 1) * f (k + 1) * z ^ k) + 2 * (k * f k * z ^ k)) +
      ((n : ℂ) - 1) * (f (k + 1) * z ^ (k + 1))) = 0 := by
    funext k
    have hrec := logSeriesCoeff_recurrence hn ha hb k
    rw [Pi.zero_apply]
    linear_combination z ^ (k + 1) * hrec
  rw [hzero] at hsum
  have h := hsum.unique hasSum_zero
  simp only [range_one, sum_singleton, pow_zero, mul_one, hf] at h
  rw [show ordinaryHypergeometricCoefficient a b (n : ℂ) 0 = 1 by
    simp [ordinaryHypergeometricCoefficient]] at h
  linear_combination h

/-! ### The equation -/

/-- The derivative of the function of DLMF 15.10.8 on the slit unit disk. -/
private theorem hasDerivAt_hypergeometricLogSolution {a b : ℂ} {n : ℕ} (hn : n ≠ 0)
    (ha : ∀ m : ℕ, a ≠ -m) (hb : ∀ m : ℕ, b ≠ -m) {z : ℂ} (hz : z ∈ slitPlane) (hz₁ : ‖z‖ < 1) :
    HasDerivAt (hypergeometricLogSolution a b n)
      (deriv (ordinaryHypergeometric a b (n : ℂ) : ℂ → ℂ) z * log z +
          ordinaryHypergeometric a b (n : ℂ) z * z⁻¹ -
        deriv (logLaurent a b n) z + deriv (logSeries a b n) z) z := by
  have hF := TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a b (n : ℂ) z (by simpa using hz₁)
  have hg := (hasFPowerSeriesOnBall_logSeries hn ha hb).analyticAt_of_mem
    (by simpa [← ofReal_norm] using hz₁)
  rw [hypergeometricLogSolution_eq]
  exact ((hF.differentiableAt.hasDerivAt.mul (hasDerivAt_log hz)).sub
    (hasDerivAt_logLaurent a b n (slitPlane_ne_zero hz)).differentiableAt.hasDerivAt).add
      hg.differentiableAt.hasDerivAt

/-- The function `Complex.hypergeometricLogSolution a b n` of DLMF 15.10.8 is holomorphic on the
slit unit disk, for `n ≠ 0` and `a, b ∉ {0, −1, −2, …}`. -/
theorem differentiableOn_hypergeometricLogSolution {a b : ℂ} {n : ℕ} (hn : n ≠ 0)
    (ha : ∀ m : ℕ, a ≠ -m) (hb : ∀ m : ℕ, b ≠ -m) :
    DifferentiableOn ℂ (hypergeometricLogSolution a b n) (slitPlane ∩ Metric.ball 0 1) :=
  fun _ hz ↦ (hasDerivAt_hypergeometricLogSolution hn ha hb hz.1
    (mem_ball_zero_iff.mp hz.2)).differentiableAt.differentiableWithinAt

/-- **The logarithmic solution at `0`** (DLMF 15.10.8): for `c = n ∈ {1, 2, …}` and
`a, b ∉ {n − 1, n − 2, …}`, the function `w = Complex.hypergeometricLogSolution a b n` satisfies
the hypergeometric equation `z (1 − z) w'' + (n − (a + b + 1) z) w′ − a b w = 0` on the slit unit
disk. -/
theorem hypergeometricLogSolution_ode {a b : ℂ} {n : ℕ} (hn : n ≠ 0)
    (ha : ∀ k : ℤ, k < n → a ≠ k) (hb : ∀ k : ℤ, k < n → b ≠ k) {z : ℂ} (hz : z ∈ slitPlane)
    (hz₁ : ‖z‖ < 1) :
    z * (1 - z) * deriv^[2] (hypergeometricLogSolution a b n) z +
        ((n : ℂ) - (a + b + 1) * z) * deriv (hypergeometricLogSolution a b n) z -
      a * b * hypergeometricLogSolution a b n z = 0 := by
  have ha' := ne_neg_natCast_of_forall_lt hn ha
  have hb' := ne_neg_natCast_of_forall_lt hn hb
  have hz₀ := slitPlane_ne_zero hz
  set F : ℂ → ℂ := ordinaryHypergeometric a b (n : ℂ)
  have hF (w : ℂ) (hw : ‖w‖ < 1) : AnalyticAt ℂ F w :=
    TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a b (n : ℂ) w (by simpa using hw)
  have hg := (hasFPowerSeriesOnBall_logSeries hn ha' hb').analyticAt_of_mem
    (by simpa [← ofReal_norm] using hz₁)
  -- the first derivative near `z`, and the second derivative at `z`
  have hev : deriv (hypergeometricLogSolution a b n) =ᶠ[𝓝 z] fun w ↦
      deriv F w * log w + F w * w⁻¹ - deriv (logLaurent a b n) w + deriv (logSeries a b n) w := by
    filter_upwards [(isOpen_slitPlane.inter Metric.isOpen_ball).mem_nhds
      ⟨hz, mem_ball_zero_iff.mpr hz₁⟩] with w hw
    exact (hasDerivAt_hypergeometricLogSolution hn ha' hb' hw.1 (mem_ball_zero_iff.mp hw.2)).deriv
  have hd₂ : HasDerivAt (fun w ↦
      deriv F w * log w + F w * w⁻¹ - deriv (logLaurent a b n) w + deriv (logSeries a b n) w)
      (deriv (deriv F) z * log z + deriv F z * z⁻¹ + (deriv F z * z⁻¹ + F z * -(z ^ 2)⁻¹) -
        deriv (deriv (logLaurent a b n)) z + deriv (deriv (logSeries a b n)) z) z :=
    (((((hF z hz₁).deriv.differentiableAt.hasDerivAt.mul (hasDerivAt_log hz)).add
    ((hF z hz₁).differentiableAt.hasDerivAt.mul (hasDerivAt_inv hz₀))).sub
      (hasDerivAt_deriv_logLaurent a b n hz₀).differentiableAt.hasDerivAt).add
        hg.deriv.differentiableAt.hasDerivAt)
  -- the three parts under the operator
  have hFode := TauCeti.ordinaryHypergeometric_gaussEquation_of_norm_lt_one a b (n : ℂ)
    (fun k h ↦ natCast_ne_neg_natCast hn k (by linear_combination h)) hz₁
  have hPode := mul_hypergeometricOperator_logLaurent hn ha hb hz₀
  have hgode := mul_hypergeometricOperator_logSeries hn ha' hb' hz₁
  rw [Function.iterate_succ_apply, Function.iterate_one, hev.deriv_eq, hd₂.deriv,
    (hasDerivAt_hypergeometricLogSolution hn ha' hb' hz hz₁).deriv, hypergeometricLogSolution_eq]
  refine mul_left_cancel₀ hz₀ ?_
  rw [mul_zero]
  field_simp
  linear_combination (z * log z) * hFode - hPode + hgode

/-! ### The Wronskian -/

/-- `zⁿ (−z)^{−j} = (−1)ʲ z^{n−j}` for `j ≤ n` and `z ≠ 0`. -/
private theorem pow_mul_neg_zpow_neg {n j : ℕ} (hj : j ≤ n) {z : ℂ} (hz : z ≠ 0) :
    z ^ n * (-z) ^ (-(j : ℤ)) = (-1) ^ j * z ^ (n - j) := by
  rw [zpow_neg, zpow_natCast, neg_pow, mul_inv, ← inv_pow, inv_neg_one, ← pow_sub_mul_pow z hj]
  have hzj : z ^ j ≠ 0 := pow_ne_zero j hz
  field_simp

/-- The finite sum of DLMF 15.10.8 times `zⁿ` is a polynomial. -/
private theorem pow_mul_logLaurent (a b : ℂ) (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    z ^ n * logLaurent a b n z =
      ∑ k ∈ Ico 1 n, logLaurentCoeff a b n k * (-1) ^ k * z ^ (n - k) := by
  rw [logLaurent, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [mul_left_comm, pow_mul_neg_zpow_neg (mem_Ico.mp hk).2.le hz, mul_assoc]

/-- The derivative of the finite sum of DLMF 15.10.8 times `zⁿ` is a polynomial. -/
private theorem pow_mul_deriv_logLaurent (a b : ℂ) (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    z ^ n * deriv (logLaurent a b n) z =
      ∑ k ∈ Ico 1 n, logLaurentCoeff a b n k * k * (-1) ^ (k + 1) * z ^ (n - (k + 1)) := by
  rw [(hasDerivAt_logLaurent a b n hz).deriv, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have h := pow_mul_neg_zpow_neg (j := k + 1) (n := n) (mem_Ico.mp hk).2 hz
  rw [show (-(k : ℤ) - 1) = -((k + 1 : ℕ) : ℤ) by push_cast; ring]
  push_cast at h ⊢
  linear_combination logLaurentCoeff a b n k * k * h

/-- `zⁿ` times the Wronskian of `F(a, b; n; ·)` and the function of DLMF 15.10.8, in a form that is
continuous on the whole unit disk: the logarithms cancel, and `zⁿ` times the finite sum and its
derivative are polynomials. -/
private def logWronskianFactor (a b : ℂ) (n : ℕ) (w : ℂ) : ℂ :=
  w ^ (n - 1) * ordinaryHypergeometric a b (n : ℂ) w ^ 2 -
    ordinaryHypergeometric a b (n : ℂ) w *
      ∑ k ∈ Ico 1 n, logLaurentCoeff a b n k * k * (-1) ^ (k + 1) * w ^ (n - (k + 1)) +
    deriv (ordinaryHypergeometric a b (n : ℂ) : ℂ → ℂ) w *
      ∑ k ∈ Ico 1 n, logLaurentCoeff a b n k * (-1) ^ k * w ^ (n - k) +
    w ^ n * (ordinaryHypergeometric a b (n : ℂ) w * deriv (logSeries a b n) w -
      deriv (ordinaryHypergeometric a b (n : ℂ) : ℂ → ℂ) w * logSeries a b n w)

private theorem logWronskianFactor_eq {a b : ℂ} {n : ℕ} (hn : n ≠ 0) (ha : ∀ m : ℕ, a ≠ -m)
    (hb : ∀ m : ℕ, b ≠ -m) {w : ℂ} (hw : w ∈ slitPlane) (hw₁ : ‖w‖ < 1) :
    logWronskianFactor a b n w = w ^ n *
      (ordinaryHypergeometric a b (n : ℂ) w * deriv (hypergeometricLogSolution a b n) w -
        deriv (ordinaryHypergeometric a b (n : ℂ) : ℂ → ℂ) w *
          hypergeometricLogSolution a b n w) := by
  have hw₀ : w ≠ 0 := slitPlane_ne_zero hw
  rw [(hasDerivAt_hypergeometricLogSolution hn ha hb hw hw₁).deriv, hypergeometricLogSolution_eq,
    logWronskianFactor, ← pow_mul_logLaurent a b n hw₀, ← pow_mul_deriv_logLaurent a b n hw₀,
    ← pow_sub_mul_pow w (Nat.one_le_iff_ne_zero.mpr hn), pow_one]
  field_simp
  ring

private theorem continuousAt_logWronskianFactor {a b : ℂ} {n : ℕ} (hn : n ≠ 0)
    (ha : ∀ m : ℕ, a ≠ -m) (hb : ∀ m : ℕ, b ≠ -m) : ContinuousAt (logWronskianFactor a b n) 0 := by
  have hF := TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a b (n : ℂ) 0 (by simp)
  have hg := (hasFPowerSeriesOnBall_logSeries hn ha hb).analyticAt_of_mem
    (Metric.mem_eball_self zero_lt_one)
  have hQ₀ : Continuous fun w : ℂ ↦
      ∑ k ∈ Ico 1 n, logLaurentCoeff a b n k * (-1) ^ k * w ^ (n - k) := by fun_prop
  have hQ₁ : Continuous fun w : ℂ ↦
      ∑ k ∈ Ico 1 n, logLaurentCoeff a b n k * k * (-1) ^ (k + 1) * w ^ (n - (k + 1)) := by fun_prop
  exact ((((continuous_pow _).continuousAt.mul (hF.continuousAt.pow 2)).sub
    (hF.continuousAt.mul hQ₁.continuousAt)).add (hF.deriv.continuousAt.mul hQ₀.continuousAt)).add
      ((continuous_pow _).continuousAt.mul ((hF.continuousAt.mul hg.deriv.continuousAt).sub
        (hF.deriv.continuousAt.mul hg.continuousAt)))

/-- At `0`, only the leading term `(n − 1) pₙ₋₁ (−z)^{−n}` of the derivative of the finite sum
contributes to `zⁿ` times the Wronskian, and for `n = 1` only the term `F²/z` of the logarithm. -/
private theorem logWronskianFactor_zero {a b : ℂ} {n : ℕ} (hn : n ≠ 0) :
    logWronskianFactor a b n 0 = (-1) ^ (n - 1) * ((n - 1)! : ℂ) ^ 2 /
      ((ascPochhammer ℂ (n - 1)).eval (1 - a) * (ascPochhammer ℂ (n - 1)).eval (1 - b)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hQ₀ : ∑ k ∈ Ico 1 (m + 1), logLaurentCoeff a b (m + 1) k * (-1) ^ k * (0 : ℂ) ^ (m + 1 - k) =
      0 := sum_eq_zero fun k hk ↦ by
    rw [zero_pow (by have := (mem_Ico.mp hk).2; omega), mul_zero]
  simp only [logWronskianFactor, hQ₀, ordinaryHypergeometric_zero, add_tsub_cancel_right, mul_zero,
    add_zero, zero_pow hn, zero_mul, one_pow, one_mul]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rw [sum_eq_single_of_mem m (mem_Ico.mpr ⟨hm, by omega⟩) fun k hk hkm ↦ by
      rw [zero_pow (by have := (mem_Ico.mp hk).2; omega), mul_zero]]
  simp only [show m + 1 - (m + 1) = 0 by omega, pow_zero, mul_one, zero_pow hm.ne', zero_sub]
  rw [logLaurentCoeff, show m + 1 - 1 = m by omega, show m + 1 - m - 1 = 0 by omega,
    Nat.factorial_zero]
  obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
  rw [show l + 1 - 1 = l by omega, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- **The Wronskian of the pair at `0` for `c = n`** (DLMF 15.10.1 and 15.10.8): for
`n ∈ {1, 2, …}` and `a, b ∉ {n − 1, n − 2, …}`, on the slit unit disk,
`𝒲{F(a, b; n; z), w(z)} = (−1)ⁿ⁻¹ ((n − 1)!)² / ((1 − a)ₙ₋₁ (1 − b)ₙ₋₁) z^{−n} (1 − z)^{n−a−b−1}`,
where `w = Complex.hypergeometricLogSolution a b n` is the logarithmic solution of DLMF 15.10.8. -/
theorem wronskian_ordinaryHypergeometric_hypergeometricLogSolution {a b : ℂ} {n : ℕ} (hn : n ≠ 0)
    (ha : ∀ k : ℤ, k < n → a ≠ k) (hb : ∀ k : ℤ, k < n → b ≠ k) {z : ℂ} (hz : z ∈ slitPlane)
    (hz₁ : ‖z‖ < 1) :
    ordinaryHypergeometric a b (n : ℂ) z * deriv (hypergeometricLogSolution a b n) z -
        deriv (ordinaryHypergeometric a b (n : ℂ) : ℂ → ℂ) z *
          hypergeometricLogSolution a b n z =
      (-1) ^ (n - 1) * ((n - 1)! : ℂ) ^ 2 /
          ((ascPochhammer ℂ (n - 1)).eval (1 - a) * (ascPochhammer ℂ (n - 1)).eval (1 - b)) *
        z ^ (-(n : ℂ)) * (1 - z) ^ ((n : ℂ) - a - b - 1) := by
  have ha' := ne_neg_natCast_of_forall_lt hn ha
  have hb' := ne_neg_natCast_of_forall_lt hn hb
  have hcn (k : ℕ) : (k : ℂ) ≠ -(n : ℂ) := fun h ↦
    natCast_ne_neg_natCast hn k (by linear_combination h)
  set U : Set ℂ := slitPlane ∩ Metric.ball 0 1
  -- Abel's identity: the Wronskian is `C z^{−n} (1 − z)^{n−a−b−1}` on the slit unit disk
  have hUo : IsOpen U := isOpen_slitPlane.inter Metric.isOpen_ball
  obtain ⟨C, hC⟩ :=
    hUo.exists_wronskian_eq_mul_cpow_mul_one_sub_cpow_of_hypergeometricEquation (c := (n : ℂ))
      (isPreconnected_slitPlane_inter_ball 1)
      (fun w hw ↦ ⟨hw.1, one_sub_mem_slitPlane_of_norm_lt_one (mem_ball_zero_iff.mp hw.2)⟩)
      ((TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a b (n : ℂ)).differentiableOn.mono
        Set.inter_subset_right)
      (differentiableOn_hypergeometricLogSolution hn ha' hb')
      (fun w hw ↦ TauCeti.ordinaryHypergeometric_gaussEquation_of_norm_lt_one a b (n : ℂ) hcn
        (mem_ball_zero_iff.mp hw.2))
      (fun w hw ↦ by
        have h := hypergeometricLogSolution_ode hn ha hb hw.1 (mem_ball_zero_iff.mp hw.2)
        rwa [Function.iterate_succ_apply, Function.iterate_one] at h)
  -- so `zⁿ` times the Wronskian is `C (1 − z)^{n−a−b−1}` there
  have hKC (w : ℂ) (hw : w ∈ U) :
      logWronskianFactor a b n w = C * (1 - w) ^ ((n : ℂ) - a - b - 1) := by
    rw [logWronskianFactor_eq hn ha' hb' hw.1 (mem_ball_zero_iff.mp hw.2), hC w hw, cpow_neg,
      cpow_natCast]
    field_simp [pow_ne_zero n (slitPlane_ne_zero hw.1)]
  -- letting `z → 0` along `(0, 1)` identifies `C` with the value of the factor at `0`
  have hlim₁ : Tendsto (fun t : ℝ ↦ logWronskianFactor a b n t) (𝓝[>] 0)
      (𝓝 (logWronskianFactor a b n 0)) :=
    ((continuousAt_logWronskianFactor hn ha' hb').tendsto.comp
      (continuous_ofReal.tendsto' 0 0 ofReal_zero)).mono_left nhdsWithin_le_nhds
  have hlim₂ : Tendsto (fun t : ℝ ↦ C * (1 - (t : ℂ)) ^ ((n : ℂ) - a - b - 1)) (𝓝[>] 0)
      (𝓝 (C * (1 - ((0 : ℝ) : ℂ)) ^ ((n : ℂ) - a - b - 1))) :=
    (continuousAt_const.mul (ContinuousAt.cpow (by fun_prop) continuousAt_const
      (by simp))).tendsto.mono_left nhdsWithin_le_nhds
  have hev : (fun t : ℝ ↦ logWronskianFactor a b n t) =ᶠ[𝓝[>] 0]
      fun t : ℝ ↦ C * (1 - (t : ℂ)) ^ ((n : ℂ) - a - b - 1) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    refine hKC t ⟨ofReal_mem_slitPlane.mpr ht.1, ?_⟩
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg ht.1.le]
    exact ht.2
  have hK0 : logWronskianFactor a b n 0 = C := by
    simpa using tendsto_nhds_unique (hlim₁.congr' hev) hlim₂
  rw [hC z ⟨hz, mem_ball_zero_iff.mpr hz₁⟩, ← hK0, logWronskianFactor_zero hn]

/-- The Wronskian of `F(a, b; n; z)` and the logarithmic solution of DLMF 15.10.8 has no zero on
the slit unit disk, so the two form a fundamental pair of solutions of 15.10.1 there. -/
theorem wronskian_ordinaryHypergeometric_hypergeometricLogSolution_ne_zero {a b : ℂ} {n : ℕ}
    (hn : n ≠ 0) (ha : ∀ k : ℤ, k < n → a ≠ k) (hb : ∀ k : ℤ, k < n → b ≠ k) {z : ℂ}
    (hz : z ∈ slitPlane) (hz₁ : ‖z‖ < 1) :
    ordinaryHypergeometric a b (n : ℂ) z * deriv (hypergeometricLogSolution a b n) z -
        deriv (ordinaryHypergeometric a b (n : ℂ) : ℂ → ℂ) z *
          hypergeometricLogSolution a b n z ≠ 0 := by
  rw [wronskian_ordinaryHypergeometric_hypergeometricLogSolution hn ha hb hz hz₁]
  have hA := ascPochhammer_eval_one_sub_ne_zero_of_lt ha (k := n - 1) (by omega)
  have hB := ascPochhammer_eval_one_sub_ne_zero_of_lt hb (k := n - 1) (by omega)
  have hz₀ := slitPlane_ne_zero hz
  have hz₂ := slitPlane_ne_zero (one_sub_mem_slitPlane_of_norm_lt_one hz₁)
  have hf : ((n - 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  exact mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (pow_ne_zero _ hf)) (mul_ne_zero hA hB)) (cpow_ne_zero_iff.mpr (Or.inl hz₀)))
      (cpow_ne_zero_iff.mpr (Or.inl hz₂))

end Complex
