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
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Algebra.Field.Basic
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Calculus.Deriv.ZPow
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Gamma.Digamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.AbelIdentity
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.Data.Nat.Cast.Basic
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# The logarithmic solutions of the hypergeometric equation at `0` for `c = n`

When the third parameter of the hypergeometric equation (DLMF 15.10.1)

`z (1 − z) w'' + (c − (a + b + 1) z) w′ − a b w = 0`

is a positive integer `c = n`, its exponents `0` and `1 − n` at `z = 0` differ by an integer, the
second function `z^{1−c} F(a − c + 1, b − c + 1; 2 − c; z)` of the pair 15.10.2 is not defined
for `n ≥ 2` (`2 − c` is a nonpositive integer) and coincides with `F(a, b; 1; z)` for `n = 1`,
and the second local solution at `0` carries a logarithm. For `a, b ∉ {n − 1, n − 2, …}` it is
(DLMF 15.10.8)

`F(a, b; n; z) ln z − ∑_{k=1}^{n−1} (n − 1)! (k − 1)! / ((n − k − 1)! (1 − a)ₖ (1 − b)ₖ) (−z)^{−k}`
`  + ∑_{k≥0} (a)ₖ (b)ₖ / ((n)ₖ k!) zᵏ (ψ(a + k) + ψ(b + k) − ψ(1 + k) − ψ(n + k))`,

where `F(a, b; n; z)` is the Gauss series and `ψ` is the digamma function. When `a = −m` is a
nonpositive integer, `ψ(a + k)` has poles at `k ≤ m` and DLMF 15.10.9 replaces it there by
`ψ(1 + m − k)`; the coefficients beyond `k = m`, where `(a)ₖ` vanishes, become
`(−1)ᵐ m! (k − 1 − m)! (b)ₖ / ((n)ₖ k!)`. When also `b = −ℓ` with `ℓ ≤ m`, DLMF 15.10.10 does the
same for `b`, and every sum is finite.

This file defines the three functions, proves that they are holomorphic and solve 15.10.1 on
the slit unit disk `slitPlane ∩ Metric.ball 0 1` (for 15.10.10, whose sums are finite, on the
whole slit plane), and computes their Wronskians with `F(a, b; n; z)`, which have no zero there.
So each forms a fundamental pair of solutions with `F(a, b; n; z)`.

## Main definitions

* `Complex.hypergeometricLogSolution a b n`: the function of DLMF 15.10.8.
* `Complex.hypergeometricLogSolutionNegNat m b n`: the function of DLMF 15.10.9, for `a = −m`.
* `Complex.hypergeometricLogSolutionNegNatNegNat m ℓ n`: the function of DLMF 15.10.10, for
  `a = −m` and `b = −ℓ`.

## Main results

* `Complex.hypergeometricLogSolution_ode`, `Complex.hypergeometricLogSolutionNegNat_ode`: they
  solve the hypergeometric equation 15.10.1 with `c = n` on the slit unit disk.
* `Complex.hypergeometricLogSolutionNegNatNegNat_ode`: the function of 15.10.10 solves it on the
  slit plane.
* `Complex.wronskian_ordinaryHypergeometric_hypergeometricLogSolution` and its analogues: the
  Wronskian with `F(a, b; n; z)` is `(−1)ⁿ⁻¹ ((n − 1)!)² / ((1 − a)ₙ₋₁ (1 − b)ₙ₋₁) z^{−n}
  (1 − z)^{n−a−b−1}`, and it has no zero.

## Implementation notes

Each function is split as `F ln z − P(z) + g(z)` with `P` the finite sum and `g` a power series
`∑ Gₖ zᵏ`. Multiplied by `z`, the equation applied to `F ln z` gives
`2 z (1 − z) F′ + (n − 1) F − (a + b) z F`, to `P` the constant `n − 1` (the sum telescopes), and
to `g` the series whose coefficients are `(k + 1) (k + n) Gₖ₊₁ − (k + a) (k + b) Gₖ`. So the
function solves the equation exactly when these are `(2k + a + b) fₖ − (2k + n + 1) fₖ₊₁`, where
`fₖ` are the Gauss coefficients, and the equation and the Wronskian are proved once for every
coefficient sequence `G` with this recurrence and radius of convergence at least `1`. For the
coefficients `fₖ (αₖ + βₖ − ψ(1 + k) − ψ(n + k))` the recurrence is
`αₖ₊₁ = αₖ + 1/(a + k)`, `βₖ₊₁ = βₖ + 1/(b + k)`, which `ψ(a + k)` satisfies by the recurrence
of the digamma function and `ψ(1 + m − k)` for `a = −m` and `k < m` by the same recurrence read
backwards. At `k = m` the factor `k + a` vanishes, and beyond it the coefficients of 15.10.9 and
15.10.10 satisfy the two-term recurrence of `(k − 1 − m)! (b)ₖ / ((n)ₖ k!)`.

The general logarithmic solution at a regular singularity (`TauCeti.regularSingular_log_solution`,
DLMF 2.7.6) is stated with the recursions for the full Taylor coefficients of `z f(z)` and
`z² g(z)`, which for 15.10.1 are those of `(n − (a + b + 1) z)/(1 − z)` and `−a b z/(1 − z)`.
The explicit coefficients of 15.10.8–15.10.10 are checked here instead against the two-term
recurrences of the equation multiplied by `z (1 − z)`.

For the Wronskian, Abel's identity
(`IsOpen.exists_wronskian_eq_mul_cpow_mul_one_sub_cpow_of_hypergeometricEquation`) gives
`C z^{−n} (1 − z)^{n−a−b−1}` on the slit unit disk. Multiplied by `zⁿ`, the Wronskian has no
logarithm and extends continuously to `z = 0`, where only the term of the derivative of `P` with
`k = n − 1` (and, for `n = 1`, the term `F²/z`) survives. Letting `z → 0` along `(0, 1)` gives `C`.
For 15.10.10 both the equation and the Wronskian identity are between functions holomorphic on
the slit plane, so they extend from the slit unit disk by the identity theorem.

## References

* NIST *Digital Library of Mathematical Functions*, 15.10.1 and 15.10.8–15.10.10,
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

/-- **The logarithmic solution at `0` for `a = −m`** of the hypergeometric equation with `c = n`
(DLMF 15.10.9):
`F(−m, b; n; z) ln z − ∑_{k=1}^{n−1} (n − 1)! (k − 1)! / ((n − k − 1)! (m + 1)ₖ (1 − b)ₖ) (−z)^{−k}
+ ∑_{k≥0} cₖ zᵏ`, where
`cₖ = (−m)ₖ (b)ₖ / ((n)ₖ k!) (ψ(1 + m − k) + ψ(b + k) − ψ(1 + k) − ψ(n + k))` for `k ≤ m` and
`cₖ = (−1)ᵐ m! (k − 1 − m)! (b)ₖ / ((n)ₖ k!)` for `k > m`, with the principal logarithm. For
`n ≥ 1` and `b ∉ {n − 1, n − 2, …}` it solves 15.10.1 with `c = n` and `a = −m` on the slit unit
disk (`Complex.hypergeometricLogSolutionNegNat_ode`); outside the unit disk the infinite sum is
Lean's value of a divergent `tsum`. -/
def hypergeometricLogSolutionNegNat (m : ℕ) (b : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  ordinaryHypergeometric (-m : ℂ) b (n : ℂ) z * log z -
    ∑ k ∈ Ico 1 n, ((n - 1)! * (k - 1)! : ℂ) /
        ((n - k - 1)! * (ascPochhammer ℂ k).eval ((m : ℂ) + 1) *
          (ascPochhammer ℂ k).eval (1 - b)) * (-z) ^ (-(k : ℤ)) +
    ∑' k : ℕ, (if k ≤ m then ordinaryHypergeometricCoefficient (-m : ℂ) b (n : ℂ) k *
        (digamma (1 + (m - k : ℕ)) + digamma (b + k) - digamma (1 + k) - digamma (n + k))
      else (-1) ^ m * m ! * (k - 1 - m)! * (ascPochhammer ℂ k).eval b /
        ((ascPochhammer ℂ k).eval (n : ℂ) * k !)) * z ^ k

/-- The defining formula of `Complex.hypergeometricLogSolutionNegNat` (DLMF 15.10.9). -/
theorem hypergeometricLogSolutionNegNat_def (m : ℕ) (b : ℂ) (n : ℕ) (z : ℂ) :
    hypergeometricLogSolutionNegNat m b n z =
      ordinaryHypergeometric (-m : ℂ) b (n : ℂ) z * log z -
        ∑ k ∈ Ico 1 n, ((n - 1)! * (k - 1)! : ℂ) /
            ((n - k - 1)! * (ascPochhammer ℂ k).eval ((m : ℂ) + 1) *
              (ascPochhammer ℂ k).eval (1 - b)) * (-z) ^ (-(k : ℤ)) +
        ∑' k : ℕ, (if k ≤ m then ordinaryHypergeometricCoefficient (-m : ℂ) b (n : ℂ) k *
            (digamma (1 + (m - k : ℕ)) + digamma (b + k) - digamma (1 + k) - digamma (n + k))
          else (-1) ^ m * m ! * (k - 1 - m)! * (ascPochhammer ℂ k).eval b /
            ((ascPochhammer ℂ k).eval (n : ℂ) * k !)) * z ^ k :=
  (rfl)

/-- **The logarithmic solution at `0` for `a = −m`, `b = −ℓ`** of the hypergeometric equation
with `c = n` (DLMF 15.10.10):
`F(−m, −ℓ; n; z) ln z`
`− ∑_{k=1}^{n−1} (n − 1)! (k − 1)! / ((n − k − 1)! (m + 1)ₖ (ℓ + 1)ₖ) (−z)^{−k}`
`+ ∑_{k=0}^{ℓ} (−m)ₖ (−ℓ)ₖ / ((n)ₖ k!) zᵏ (ψ(1 + m − k) + ψ(1 + ℓ − k) − ψ(1 + k) − ψ(n + k))`
`+ (−1)^ℓ ℓ! ∑_{k=ℓ+1}^{m} (k − 1 − ℓ)! (−m)ₖ / ((n)ₖ k!) zᵏ`, with the principal logarithm. All
sums are finite. For `n ≥ 1` and `ℓ ≤ m` it solves 15.10.1 with `c = n`, `a = −m` and `b = −ℓ`
on the slit plane (`Complex.hypergeometricLogSolutionNegNatNegNat_ode`). -/
def hypergeometricLogSolutionNegNatNegNat (m ℓ n : ℕ) (z : ℂ) : ℂ :=
  ordinaryHypergeometric (-m : ℂ) (-ℓ : ℂ) (n : ℂ) z * log z -
    ∑ k ∈ Ico 1 n, ((n - 1)! * (k - 1)! : ℂ) /
        ((n - k - 1)! * (ascPochhammer ℂ k).eval ((m : ℂ) + 1) *
          (ascPochhammer ℂ k).eval ((ℓ : ℂ) + 1)) * (-z) ^ (-(k : ℤ)) +
    ∑ k ∈ range (ℓ + 1), ordinaryHypergeometricCoefficient (-m : ℂ) (-ℓ : ℂ) (n : ℂ) k *
      (digamma (1 + (m - k : ℕ)) + digamma (1 + (ℓ - k : ℕ)) - digamma (1 + k) -
        digamma (n + k)) * z ^ k +
    (-1) ^ ℓ * ℓ ! * ∑ k ∈ Ico (ℓ + 1) (m + 1), ((k - 1 - ℓ)! : ℂ) *
      (ascPochhammer ℂ k).eval (-m : ℂ) / ((ascPochhammer ℂ k).eval (n : ℂ) * k !) * z ^ k

/-- The defining formula of `Complex.hypergeometricLogSolutionNegNatNegNat` (DLMF 15.10.10). -/
theorem hypergeometricLogSolutionNegNatNegNat_def (m ℓ n : ℕ) (z : ℂ) :
    hypergeometricLogSolutionNegNatNegNat m ℓ n z =
      ordinaryHypergeometric (-m : ℂ) (-ℓ : ℂ) (n : ℂ) z * log z -
        ∑ k ∈ Ico 1 n, ((n - 1)! * (k - 1)! : ℂ) /
            ((n - k - 1)! * (ascPochhammer ℂ k).eval ((m : ℂ) + 1) *
              (ascPochhammer ℂ k).eval ((ℓ : ℂ) + 1)) * (-z) ^ (-(k : ℤ)) +
        ∑ k ∈ range (ℓ + 1), ordinaryHypergeometricCoefficient (-m : ℂ) (-ℓ : ℂ) (n : ℂ) k *
          (digamma (1 + (m - k : ℕ)) + digamma (1 + (ℓ - k : ℕ)) - digamma (1 + k) -
            digamma (n + k)) * z ^ k +
        (-1) ^ ℓ * ℓ ! * ∑ k ∈ Ico (ℓ + 1) (m + 1), ((k - 1 - ℓ)! : ℂ) *
          (ascPochhammer ℂ k).eval (-m : ℂ) / ((ascPochhammer ℂ k).eval (n : ℂ) * k !) * z ^ k :=
  (rfl)

/-! ### The finite sum -/

/-- The coefficients `pₖ` of the finite sum of DLMF 15.10.8–15.10.10. -/
private def logLaurentCoeff (a b : ℂ) (n k : ℕ) : ℂ :=
  ((n - 1)! * (k - 1)! : ℂ) /
    ((n - k - 1)! * (ascPochhammer ℂ k).eval (1 - a) * (ascPochhammer ℂ k).eval (1 - b))

/-- The finite sum of DLMF 15.10.8–15.10.10. -/
private def logLaurent (a b : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Ico 1 n, logLaurentCoeff a b n k * (-z) ^ (-(k : ℤ))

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

private theorem hasDerivAt_logLaurent (a b : ℂ) (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (logLaurent a b n)
      (∑ k ∈ Ico 1 n,
        logLaurentCoeff a b n k * -(((-(k : ℤ) : ℤ) : ℂ) * (-z) ^ (-(k : ℤ) - 1))) z := by
  unfold logLaurent
  exact HasDerivAt.fun_sum fun k _ ↦ (TauCeti.hasDerivAt_neg_zpow _ (Or.inl hz)).const_mul _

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
    (((TauCeti.hasDerivAt_neg_zpow (-(k : ℤ) - 1) (Or.inl hz)).const_mul
      (((-(k : ℤ) : ℤ) : ℂ))).neg).const_mul (logLaurentCoeff a b n k)

/-- For `x ∉ {n − 1, n − 2, …}`, the Pochhammer symbol `(1 − x)ₖ` does not vanish for `k < n`. -/
private theorem ascPochhammer_eval_one_sub_ne_zero_of_lt {x : ℂ} {n : ℕ}
    (hx : ∀ k : ℤ, k < n → x ≠ k) {k : ℕ} (hk : k < n) : (ascPochhammer ℂ k).eval (1 - x) ≠ 0 :=
  TauCeti.ascPochhammer_eval_one_sub_ne_zero fun j hj ↦ by
    exact_mod_cast hx (j + 1) (by omega)

/-- The Pochhammer symbol `(1 − (−m))ₖ = (m + 1)ₖ` does not vanish. -/
private theorem ascPochhammer_eval_one_sub_neg_natCast_ne_zero (m k : ℕ) :
    (ascPochhammer ℂ k).eval (1 - -(m : ℂ)) ≠ 0 :=
  TauCeti.ascPochhammer_eval_one_sub_ne_zero fun j _ h ↦ by
    have h' : -(m : ℤ) = j + 1 := by exact_mod_cast h
    omega

/-- The coefficients `pₖ` of the finite sum of DLMF 15.10.8 satisfy
`pₖ₊₁ (k + 1 − a) (k + 1 − b) = −k (k − (n − 1)) pₖ` for `1 ≤ k` and `k + 1 < n`, here with
`n = m + 1` and `k = 1 + i`. -/
private theorem logLaurentCoeff_succ {a b : ℂ} {m i : ℕ} (hi : i + 2 ≤ m)
    (hA : ∀ k < m + 1, (ascPochhammer ℂ k).eval (1 - a) ≠ 0)
    (hB : ∀ k < m + 1, (ascPochhammer ℂ k).eval (1 - b) ≠ 0) :
    logLaurentCoeff a b (m + 1) (1 + i + 1) * ((1 + i + 1 : ℕ) - a) * ((1 + i + 1 : ℕ) - b) =
      -((1 + i : ℕ) * ((1 + i : ℕ) - m) * logLaurentCoeff a b (m + 1) (1 + i)) := by
  have hA := hA (1 + i + 1) (by omega)
  have hB := hB (1 + i + 1) (by omega)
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
    (hA : ∀ k < m + 1, (ascPochhammer ℂ k).eval (1 - a) ≠ 0)
    (hB : ∀ k < m + 1, (ascPochhammer ℂ k).eval (1 - b) ≠ 0) (y : ℂ) :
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
    have hrel := logLaurentCoeff_succ (show i + 2 ≤ m by omega) hA hB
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
    (hA : ∀ k < n, (ascPochhammer ℂ k).eval (1 - a) ≠ 0)
    (hB : ∀ k < n, (ascPochhammer ℂ k).eval (1 - b) ≠ 0) (y : ℂ) :
    ∑ k ∈ Ico 1 n, logLaurentCoeff a b n k *
        ((-(k : ℤ) : ℂ) * ((-(k : ℤ) : ℂ) + n - 1) * y ^ (-(k : ℤ)) +
          ((-(k : ℤ) : ℂ) + a) * ((-(k : ℤ) : ℂ) + b) * y ^ (-(k : ℤ) + 1)) = n - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_iff_ne_zero.mpr hn)
  rw [sum_Ico_eq_sum_range, show m + 1 - 1 = m by omega,
    sum_congr rfl fun i hi ↦ logLaurent_term_eq_sub (mem_range.mp hi) hA hB y, sum_range_sub']
  simp only [logLaurentTail, lt_irrefl, ite_false, sub_zero]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rw [ite_eq_left hm]
  -- the first term is `p₁ (1 − a) (1 − b) = m`
  have hA := hA 1 (by omega)
  have hB := hB 1 (by omega)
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
    (hA : ∀ k < n, (ascPochhammer ℂ k).eval (1 - a) ≠ 0)
    (hB : ∀ k < n, (ascPochhammer ℂ k).eval (1 - b) ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    z * (z * (1 - z) * deriv (deriv (logLaurent a b n)) z +
        ((n : ℂ) - (a + b + 1) * z) * deriv (logLaurent a b n) z -
        a * b * logLaurent a b n z) = n - 1 := by
  rw [(hasDerivAt_deriv_logLaurent a b n hz).deriv, (hasDerivAt_logLaurent a b n hz).deriv]
  rw [← logLaurent_telescope hn hA hB (-z)]
  simp only [logLaurent, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  have h := mul_hypergeometricOperator_neg_zpow a b (n : ℂ) (-(k : ℤ)) hz
  push_cast at h ⊢
  linear_combination logLaurentCoeff a b n k * h

/-! ### The power series part under the hypergeometric operator -/

/-- The power series part `∑ Gₖ zᵏ` of the logarithmic solutions. -/
private def logSeries (G : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, G k * z ^ k

/-- The two-term recurrence `(k + 1) (k + n) Gₖ₊₁ − (k + a) (k + b) Gₖ =
(2k + a + b) fₖ − (2k + n + 1) fₖ₊₁` of the power series coefficients of a logarithmic solution,
where `fₖ` are the Gauss coefficients of `F(a, b; n; z)`. -/
private def LogCoeffRecurrence (a b : ℂ) (n : ℕ) (G : ℕ → ℂ) : Prop :=
  ∀ k : ℕ, (k + 1) * (k + n) * G (k + 1) - (k + a) * (k + b) * G k =
    (2 * k + a + b) * ordinaryHypergeometricCoefficient a b (n : ℂ) k -
      (2 * k + n + 1) * ordinaryHypergeometricCoefficient a b (n : ℂ) (k + 1)

private theorem LogCoeffRecurrence.symm {a b : ℂ} {n : ℕ} {G : ℕ → ℂ}
    (h : LogCoeffRecurrence a b n G) : LogCoeffRecurrence b a n G := by
  intro k
  have hs (j : ℕ) : ordinaryHypergeometricCoefficient b a (n : ℂ) j =
      ordinaryHypergeometricCoefficient a b (n : ℂ) j := by
    simp only [ordinaryHypergeometricCoefficient]
    ring
  rw [hs, hs]
  linear_combination h k

/-- A power series of radius at least `1` is the sum of its coefficient series on the unit
disk. -/
private theorem hasFPowerSeriesOnBall_logSeries {G : ℕ → ℂ} (hG : 1 ≤ (ofScalars ℂ G).radius) :
    HasFPowerSeriesOnBall (logSeries G) (ofScalars ℂ G) 0 1 :=
  TauCeti.hasFPowerSeriesOnBall_tsum_mul_pow _ zero_lt_one hG

/-- The hypergeometric operator with `c = n`, multiplied by `z`, maps a power series whose
coefficients satisfy `LogCoeffRecurrence` to `z ((a + b) F − 2 (1 − z) F′) − (n − 1) (F − 1)`
with `F = F(a, b; n; ·)`, on the unit disk. -/
private theorem mul_hypergeometricOperator_logSeries {a b : ℂ} {n : ℕ} {G : ℕ → ℂ}
    (hG : 1 ≤ (ofScalars ℂ G).radius) (hrec : LogCoeffRecurrence a b n G) {z : ℂ}
    (hz : ‖z‖ < 1) :
    z * (z * (1 - z) * deriv (deriv (logSeries G)) z +
        ((n : ℂ) - (a + b + 1) * z) * deriv (logSeries G) z - a * b * logSeries G z) =
      z * ((a + b) * ordinaryHypergeometric a b (n : ℂ) z -
          2 * (1 - z) * deriv (ordinaryHypergeometric a b (n : ℂ) : ℂ → ℂ) z) -
        (n - 1) * (ordinaryHypergeometric a b (n : ℂ) z - 1) := by
  set f := ordinaryHypergeometricCoefficient a b (n : ℂ) with hf
  have hz' : ‖z‖ₑ < 1 := by rw [← ofReal_norm]; exact ENNReal.ofReal_lt_one.mpr hz
  have hg := hasFPowerSeriesOnBall_logSeries hG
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
    rw [Pi.zero_apply]
    linear_combination z ^ (k + 1) * hrec k
  rw [hzero] at hsum
  have h := hsum.unique hasSum_zero
  simp only [range_one, sum_singleton, pow_zero, mul_one, hf] at h
  rw [show ordinaryHypergeometricCoefficient a b (n : ℂ) 0 = 1 by
    simp [ordinaryHypergeometricCoefficient]] at h
  linear_combination h

/-! ### The equation -/

/-- The logarithmic solution `F(a, b; n; z) ln z − P(z) + ∑ Gₖ zᵏ` with power series
coefficients `G`. -/
private def logSolution (a b : ℂ) (n : ℕ) (G : ℕ → ℂ) (z : ℂ) : ℂ :=
  ordinaryHypergeometric a b (n : ℂ) z * log z - logLaurent a b n z + logSeries G z

/-- The derivative of a logarithmic solution on the slit unit disk. -/
private theorem hasDerivAt_logSolution {a b : ℂ} {n : ℕ} {G : ℕ → ℂ}
    (hG : 1 ≤ (ofScalars ℂ G).radius) {z : ℂ} (hz : z ∈ slitPlane) (hz₁ : ‖z‖ < 1) :
    HasDerivAt (logSolution a b n G)
      (deriv (ordinaryHypergeometric a b (n : ℂ) : ℂ → ℂ) z * log z +
          ordinaryHypergeometric a b (n : ℂ) z * z⁻¹ -
        deriv (logLaurent a b n) z + deriv (logSeries G) z) z := by
  have hF := TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a b (n : ℂ) z (by simpa using hz₁)
  have hg := (hasFPowerSeriesOnBall_logSeries hG).analyticAt_of_mem
    (by simpa [← ofReal_norm] using hz₁)
  exact ((hF.differentiableAt.hasDerivAt.mul (hasDerivAt_log hz)).sub
    (hasDerivAt_logLaurent a b n (slitPlane_ne_zero hz)).differentiableAt.hasDerivAt).add
      hg.differentiableAt.hasDerivAt

private theorem differentiableOn_logSolution {a b : ℂ} {n : ℕ} {G : ℕ → ℂ}
    (hG : 1 ≤ (ofScalars ℂ G).radius) :
    DifferentiableOn ℂ (logSolution a b n G) (slitPlane ∩ Metric.ball 0 1) :=
  fun _ hz ↦ (hasDerivAt_logSolution hG hz.1
    (mem_ball_zero_iff.mp hz.2)).differentiableAt.differentiableWithinAt

/-- A logarithmic solution whose power series coefficients satisfy `LogCoeffRecurrence` solves
the hypergeometric equation with `c = n` on the slit unit disk. -/
private theorem logSolution_ode {a b : ℂ} {n : ℕ} {G : ℕ → ℂ} (hn : n ≠ 0)
    (hA : ∀ k < n, (ascPochhammer ℂ k).eval (1 - a) ≠ 0)
    (hB : ∀ k < n, (ascPochhammer ℂ k).eval (1 - b) ≠ 0)
    (hG : 1 ≤ (ofScalars ℂ G).radius) (hrec : LogCoeffRecurrence a b n G) {z : ℂ}
    (hz : z ∈ slitPlane) (hz₁ : ‖z‖ < 1) :
    z * (1 - z) * deriv^[2] (logSolution a b n G) z +
        ((n : ℂ) - (a + b + 1) * z) * deriv (logSolution a b n G) z -
      a * b * logSolution a b n G z = 0 := by
  have hz₀ := slitPlane_ne_zero hz
  set F : ℂ → ℂ := ordinaryHypergeometric a b (n : ℂ)
  have hF (w : ℂ) (hw : ‖w‖ < 1) : AnalyticAt ℂ F w :=
    TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a b (n : ℂ) w (by simpa using hw)
  have hg := (hasFPowerSeriesOnBall_logSeries hG).analyticAt_of_mem
    (by simpa [← ofReal_norm] using hz₁)
  -- the first derivative near `z`, and the second derivative at `z`
  have hev : deriv (logSolution a b n G) =ᶠ[𝓝 z] fun w ↦
      deriv F w * log w + F w * w⁻¹ - deriv (logLaurent a b n) w + deriv (logSeries G) w := by
    filter_upwards [(isOpen_slitPlane.inter Metric.isOpen_ball).mem_nhds
      ⟨hz, mem_ball_zero_iff.mpr hz₁⟩] with w hw
    exact (hasDerivAt_logSolution hG hw.1 (mem_ball_zero_iff.mp hw.2)).deriv
  have hd₂ : HasDerivAt (fun w ↦
      deriv F w * log w + F w * w⁻¹ - deriv (logLaurent a b n) w + deriv (logSeries G) w)
      (deriv (deriv F) z * log z + deriv F z * z⁻¹ + (deriv F z * z⁻¹ + F z * -(z ^ 2)⁻¹) -
        deriv (deriv (logLaurent a b n)) z + deriv (deriv (logSeries G)) z) z :=
    (((((hF z hz₁).deriv.differentiableAt.hasDerivAt.mul (hasDerivAt_log hz)).add
    ((hF z hz₁).differentiableAt.hasDerivAt.mul (hasDerivAt_inv hz₀))).sub
      (hasDerivAt_deriv_logLaurent a b n hz₀).differentiableAt.hasDerivAt).add
        hg.deriv.differentiableAt.hasDerivAt)
  -- the three parts under the operator
  have hFode := TauCeti.ordinaryHypergeometric_gaussEquation_of_norm_lt_one a b (n : ℂ)
    (fun k h ↦ TauCeti.natCast_ne_neg_natCast hn k (by linear_combination h)) hz₁
  have hPode := mul_hypergeometricOperator_logLaurent hn hA hB hz₀
  have hgode := mul_hypergeometricOperator_logSeries hG hrec hz₁
  rw [Function.iterate_succ_apply, Function.iterate_one, hev.deriv_eq, hd₂.deriv,
    (hasDerivAt_logSolution hG hz hz₁).deriv, logSolution]
  refine mul_left_cancel₀ hz₀ ?_
  rw [mul_zero]
  field_simp
  linear_combination (z * log z) * hFode - hPode + hgode

/-! ### The Wronskian -/

/-- The finite sum of DLMF 15.10.8 times `zⁿ` is a polynomial. -/
private theorem pow_mul_logLaurent (a b : ℂ) (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    z ^ n * logLaurent a b n z =
      ∑ k ∈ Ico 1 n, logLaurentCoeff a b n k * (-1) ^ k * z ^ (n - k) := by
  rw [logLaurent, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [mul_left_comm, TauCeti.pow_mul_neg_zpow_neg (mem_Ico.mp hk).2.le hz, mul_assoc]

/-- The derivative of the finite sum of DLMF 15.10.8 times `zⁿ` is a polynomial. -/
private theorem pow_mul_deriv_logLaurent (a b : ℂ) (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    z ^ n * deriv (logLaurent a b n) z =
      ∑ k ∈ Ico 1 n, logLaurentCoeff a b n k * k * (-1) ^ (k + 1) * z ^ (n - (k + 1)) := by
  rw [(hasDerivAt_logLaurent a b n hz).deriv, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have h := TauCeti.pow_mul_neg_zpow_neg (j := k + 1) (n := n) (mem_Ico.mp hk).2 hz
  rw [show (-(k : ℤ) - 1) = -((k + 1 : ℕ) : ℤ) by push_cast; ring]
  push_cast at h ⊢
  linear_combination logLaurentCoeff a b n k * k * h

/-- `zⁿ` times the Wronskian of `F(a, b; n; ·)` and a logarithmic solution, in a form that is
continuous on the whole unit disk: the logarithms cancel, and `zⁿ` times the finite sum and its
derivative are polynomials. -/
private def logWronskianFactor (a b : ℂ) (n : ℕ) (G : ℕ → ℂ) (w : ℂ) : ℂ :=
  w ^ (n - 1) * ordinaryHypergeometric a b (n : ℂ) w ^ 2 -
    ordinaryHypergeometric a b (n : ℂ) w *
      ∑ k ∈ Ico 1 n, logLaurentCoeff a b n k * k * (-1) ^ (k + 1) * w ^ (n - (k + 1)) +
    deriv (ordinaryHypergeometric a b (n : ℂ) : ℂ → ℂ) w *
      ∑ k ∈ Ico 1 n, logLaurentCoeff a b n k * (-1) ^ k * w ^ (n - k) +
    w ^ n * (ordinaryHypergeometric a b (n : ℂ) w * deriv (logSeries G) w -
      deriv (ordinaryHypergeometric a b (n : ℂ) : ℂ → ℂ) w * logSeries G w)

private theorem logWronskianFactor_eq {a b : ℂ} {n : ℕ} {G : ℕ → ℂ} (hn : n ≠ 0)
    (hG : 1 ≤ (ofScalars ℂ G).radius) {w : ℂ} (hw : w ∈ slitPlane) (hw₁ : ‖w‖ < 1) :
    logWronskianFactor a b n G w = w ^ n *
      (ordinaryHypergeometric a b (n : ℂ) w * deriv (logSolution a b n G) w -
        deriv (ordinaryHypergeometric a b (n : ℂ) : ℂ → ℂ) w * logSolution a b n G w) := by
  have hw₀ : w ≠ 0 := slitPlane_ne_zero hw
  rw [(hasDerivAt_logSolution hG hw hw₁).deriv, logSolution,
    logWronskianFactor, ← pow_mul_logLaurent a b n hw₀, ← pow_mul_deriv_logLaurent a b n hw₀,
    ← pow_sub_mul_pow w (Nat.one_le_iff_ne_zero.mpr hn), pow_one]
  field_simp
  ring

private theorem continuousAt_logWronskianFactor {a b : ℂ} {n : ℕ} {G : ℕ → ℂ}
    (hG : 1 ≤ (ofScalars ℂ G).radius) : ContinuousAt (logWronskianFactor a b n G) 0 := by
  have hF := TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a b (n : ℂ) 0 (by simp)
  have hg := (hasFPowerSeriesOnBall_logSeries hG).analyticAt_of_mem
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
private theorem logWronskianFactor_zero {a b : ℂ} {n : ℕ} (G : ℕ → ℂ) (hn : n ≠ 0) :
    logWronskianFactor a b n G 0 = (-1) ^ (n - 1) * ((n - 1)! : ℂ) ^ 2 /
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

/-- The Wronskian of `F(a, b; n; ·)` and a logarithmic solution whose power series coefficients
satisfy `LogCoeffRecurrence` is
`(−1)ⁿ⁻¹ ((n − 1)!)² / ((1 − a)ₙ₋₁ (1 − b)ₙ₋₁) z^{−n} (1 − z)^{n−a−b−1}` on the slit unit disk. -/
private theorem wronskian_logSolution {a b : ℂ} {n : ℕ} {G : ℕ → ℂ} (hn : n ≠ 0)
    (hA : ∀ k < n, (ascPochhammer ℂ k).eval (1 - a) ≠ 0)
    (hB : ∀ k < n, (ascPochhammer ℂ k).eval (1 - b) ≠ 0)
    (hG : 1 ≤ (ofScalars ℂ G).radius) (hrec : LogCoeffRecurrence a b n G) {z : ℂ}
    (hz : z ∈ slitPlane) (hz₁ : ‖z‖ < 1) :
    ordinaryHypergeometric a b (n : ℂ) z * deriv (logSolution a b n G) z -
        deriv (ordinaryHypergeometric a b (n : ℂ) : ℂ → ℂ) z * logSolution a b n G z =
      (-1) ^ (n - 1) * ((n - 1)! : ℂ) ^ 2 /
          ((ascPochhammer ℂ (n - 1)).eval (1 - a) * (ascPochhammer ℂ (n - 1)).eval (1 - b)) *
        z ^ (-(n : ℂ)) * (1 - z) ^ ((n : ℂ) - a - b - 1) := by
  have hcn (k : ℕ) : (k : ℂ) ≠ -(n : ℂ) := fun h ↦
    TauCeti.natCast_ne_neg_natCast hn k (by linear_combination h)
  set U : Set ℂ := slitPlane ∩ Metric.ball 0 1
  -- Abel's identity: the Wronskian is `C z^{−n} (1 − z)^{n−a−b−1}` on the slit unit disk
  have hUo : IsOpen U := isOpen_slitPlane.inter Metric.isOpen_ball
  obtain ⟨C, hC⟩ :=
    hUo.exists_wronskian_eq_mul_cpow_mul_one_sub_cpow_of_hypergeometricEquation (c := (n : ℂ))
      (isPreconnected_slitPlane_inter_ball 1)
      (fun w hw ↦ ⟨hw.1, one_sub_mem_slitPlane_of_norm_lt_one (mem_ball_zero_iff.mp hw.2)⟩)
      ((TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a b (n : ℂ)).differentiableOn.mono
        Set.inter_subset_right)
      (differentiableOn_logSolution hG)
      (fun w hw ↦ TauCeti.ordinaryHypergeometric_gaussEquation_of_norm_lt_one a b (n : ℂ) hcn
        (mem_ball_zero_iff.mp hw.2))
      (fun w hw ↦ by
        have h := logSolution_ode hn hA hB hG hrec hw.1 (mem_ball_zero_iff.mp hw.2)
        rwa [Function.iterate_succ_apply, Function.iterate_one] at h)
  -- so `zⁿ` times the Wronskian is `C (1 − z)^{n−a−b−1}` there
  have hKC (w : ℂ) (hw : w ∈ U) :
      logWronskianFactor a b n G w = C * (1 - w) ^ ((n : ℂ) - a - b - 1) := by
    rw [logWronskianFactor_eq hn hG hw.1 (mem_ball_zero_iff.mp hw.2), hC w hw, cpow_neg,
      cpow_natCast]
    field_simp [pow_ne_zero n (slitPlane_ne_zero hw.1)]
  -- letting `z → 0` along `(0, 1)` identifies `C` with the value of the factor at `0`
  have hlim₁ : Tendsto (fun t : ℝ ↦ logWronskianFactor a b n G t) (𝓝[>] 0)
      (𝓝 (logWronskianFactor a b n G 0)) :=
    ((continuousAt_logWronskianFactor hG).tendsto.comp
      (continuous_ofReal.tendsto' 0 0 ofReal_zero)).mono_left nhdsWithin_le_nhds
  have hlim₂ : Tendsto (fun t : ℝ ↦ C * (1 - (t : ℂ)) ^ ((n : ℂ) - a - b - 1)) (𝓝[>] 0)
      (𝓝 (C * (1 - ((0 : ℝ) : ℂ)) ^ ((n : ℂ) - a - b - 1))) :=
    (continuousAt_const.mul (ContinuousAt.cpow (by fun_prop) continuousAt_const
      (by simp))).tendsto.mono_left nhdsWithin_le_nhds
  have hev : (fun t : ℝ ↦ logWronskianFactor a b n G t) =ᶠ[𝓝[>] 0]
      fun t : ℝ ↦ C * (1 - (t : ℂ)) ^ ((n : ℂ) - a - b - 1) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    refine hKC t ⟨ofReal_mem_slitPlane.mpr ht.1, ?_⟩
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg ht.1.le]
    exact ht.2
  have hK0 : logWronskianFactor a b n G 0 = C := by
    simpa using tendsto_nhds_unique (hlim₁.congr' hev) hlim₂
  rw [hC z ⟨hz, mem_ball_zero_iff.mpr hz₁⟩, ← hK0, logWronskianFactor_zero G hn]

/-- The constant `(−1)ⁿ⁻¹ ((n − 1)!)² / ((1 − a)ₙ₋₁ (1 − b)ₙ₋₁)` of the Wronskian does not
vanish. -/
private theorem wronskianConst_ne_zero {a b : ℂ} {n : ℕ} (hn : n ≠ 0)
    (hA : ∀ k < n, (ascPochhammer ℂ k).eval (1 - a) ≠ 0)
    (hB : ∀ k < n, (ascPochhammer ℂ k).eval (1 - b) ≠ 0) :
    (-1) ^ (n - 1) * ((n - 1)! : ℂ) ^ 2 /
      ((ascPochhammer ℂ (n - 1)).eval (1 - a) * (ascPochhammer ℂ (n - 1)).eval (1 - b)) ≠ 0 := by
  have hf : ((n - 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hf))
    (mul_ne_zero (hA _ (by omega)) (hB _ (by omega)))

/-- The Wronskian of `F(a, b; n; ·)` and a logarithmic solution has no zero on the slit unit
disk. -/
private theorem wronskian_logSolution_ne_zero {a b : ℂ} {n : ℕ} {G : ℕ → ℂ} (hn : n ≠ 0)
    (hA : ∀ k < n, (ascPochhammer ℂ k).eval (1 - a) ≠ 0)
    (hB : ∀ k < n, (ascPochhammer ℂ k).eval (1 - b) ≠ 0)
    (hG : 1 ≤ (ofScalars ℂ G).radius) (hrec : LogCoeffRecurrence a b n G) {z : ℂ}
    (hz : z ∈ slitPlane) (hz₁ : ‖z‖ < 1) :
    ordinaryHypergeometric a b (n : ℂ) z * deriv (logSolution a b n G) z -
        deriv (ordinaryHypergeometric a b (n : ℂ) : ℂ → ℂ) z * logSolution a b n G z ≠ 0 := by
  rw [wronskian_logSolution hn hA hB hG hrec hz hz₁]
  exact mul_ne_zero (mul_ne_zero (wronskianConst_ne_zero hn hA hB)
    (cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero hz))))
      (cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero (one_sub_mem_slitPlane_of_norm_lt_one hz₁))))

/-! ### The power series coefficients -/

/-- The coefficient `fₖ (αₖ + βₖ − ψ(1 + k) − ψ(n + k))` of the power series of
DLMF 15.10.8–15.10.10, where `fₖ` is the Gauss coefficient and `α`, `β` are the digamma values
attached to `a` and `b`. -/
private def bracketCoeff (a b : ℂ) (n : ℕ) (α β : ℕ → ℂ) (k : ℕ) : ℂ :=
  ordinaryHypergeometricCoefficient a b (n : ℂ) k * (α k + β k - digamma (1 + k) - digamma (n + k))

/-- The coefficient identity behind DLMF 15.10.8–15.10.10: if `αₖ₊₁ = αₖ + 1/(a + k)` and
`βₖ₊₁ = βₖ + 1/(b + k)`, the coefficients `bracketCoeff a b n α β` satisfy the recurrence of
`LogCoeffRecurrence` at `k`. -/
private theorem bracketCoeff_recurrence {a b : ℂ} {n k : ℕ} (hn : n ≠ 0) {α β : ℕ → ℂ}
    (hak : a + k ≠ 0) (hbk : b + k ≠ 0) (hα : α (k + 1) = α k + (a + k)⁻¹)
    (hβ : β (k + 1) = β k + (b + k)⁻¹) :
    (k + 1) * (k + n) * bracketCoeff a b n α β (k + 1) -
        (k + a) * (k + b) * bracketCoeff a b n α β k =
      (2 * k + a + b) * ordinaryHypergeometricCoefficient a b (n : ℂ) k -
        (2 * k + n + 1) * ordinaryHypergeometricCoefficient a b (n : ℂ) (k + 1) := by
  have hk1 : (k : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero k
  have hnk : (n : ℂ) + k ≠ 0 := by
    have : ((n + k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact_mod_cast this
  -- the digamma recurrence `ψ(x + 1) = ψ(x) + x⁻¹` at `1 + k` and `n + k`
  have hψ (x : ℂ) (hx' : ∀ m : ℕ, x ≠ -m) :
      digamma (x + (k + 1 : ℕ)) = digamma (x + k) + (x + k)⁻¹ := by
    rw [Nat.cast_succ, ← add_assoc, digamma_apply_add_one]
    intro m h
    exact hx' (m + k) (by push_cast; linear_combination h)
  have h1 : (1 : ℂ) + k ≠ 0 := by rw [add_comm]; exact hk1
  have hψ1 := hψ 1 (by simpa using TauCeti.natCast_ne_neg_natCast one_ne_zero)
  have hψn := hψ n (TauCeti.natCast_ne_neg_natCast hn)
  -- the recurrence of the Gauss coefficients
  have hrec := TauCeti.ordinaryHypergeometricCoefficient_add_one a b (n : ℂ) k
  simp only [bracketCoeff]
  rw [hα, hβ, hψ1, hψn, hrec]
  field_simp
  ring

/-- `−p + k` vanishes only at `k = p`. -/
private theorem neg_natCast_add_natCast_ne_zero {p k : ℕ} (hk : k ≠ p) : -(p : ℂ) + k ≠ 0 :=
  fun h ↦ hk (by exact_mod_cast (by linear_combination h : (k : ℂ) = p))

/-- The recurrence `ψ(1 + m − (k + 1)) = ψ(1 + m − k) + 1/(−m + k)` for `k < m`, which lets
`ψ(1 + m − k)` replace `ψ(a + k)` at `a = −m` in DLMF 15.10.9 and 15.10.10. -/
private theorem digamma_one_add_sub_succ {m k : ℕ} (hk : k < m) :
    digamma (1 + ((m - (k + 1) : ℕ) : ℂ)) = digamma (1 + ((m - k : ℕ) : ℂ)) + (-(m : ℂ) + k)⁻¹ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hk
  rw [show k + j + 1 - (k + 1) = j by omega, show k + j + 1 - k = j + 1 by omega]
  have hx : ∀ i : ℕ, (1 + j : ℂ) ≠ -i := by
    simpa using TauCeti.natCast_ne_neg_natCast (R := ℂ) (show 1 + j ≠ 0 by omega)
  have h := digamma_apply_add_one (1 + j) hx
  push_cast
  rw [show (1 : ℂ) + (j + 1) = 1 + j + 1 by ring, h,
    show -((k : ℂ) + j + 1) + k = -(1 + j) by ring, inv_neg]
  ring

/-- The coefficient `(−1)ᵖ p! (k − 1 − p)! (c)ₖ / ((n)ₖ k!)` of the power series of
DLMF 15.10.9 and 15.10.10 beyond `k = p`. -/
private def tailCoeff (p : ℕ) (c : ℂ) (n k : ℕ) : ℂ :=
  (-1) ^ p * p ! * (k - 1 - p)! * (ascPochhammer ℂ k).eval c /
    ((ascPochhammer ℂ k).eval (n : ℂ) * k !)

/-- The two-term recurrence of `tailCoeff` beyond `k = p`. -/
private theorem tailCoeff_succ {p k n : ℕ} (c : ℂ) (hn : n ≠ 0) (hpk : p < k) :
    (k + 1) * (k + n) * tailCoeff p c n (k + 1) = (k + -(p : ℂ)) * (k + c) * tailCoeff p c n k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hpk
  have hN := TauCeti.ascPochhammer_eval_ne_zero (R := ℂ)
    (TauCeti.natCast_ne_neg_natCast hn) (p + j + 1)
  have hnk : (n : ℂ) + (p + j + 1 : ℕ) ≠ 0 := by
    have : ((n + (p + j + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact_mod_cast this
  simp only [tailCoeff]
  rw [ascPochhammer_succ_eval (p + j + 1) c, ascPochhammer_succ_eval (p + j + 1) (n : ℂ),
    show p + j + 1 + 1 - 1 - p = j + 1 by omega,
    show p + j + 1 - 1 - p = j by omega, Nat.factorial_succ j, Nat.factorial_succ (p + j + 1)]
  have hf : (((p + j + 1)! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk : ((p + j + 1 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast at hnk hf hk ⊢
  field_simp
  ring

/-- At `k = p`, where `(k + a) = 0` for `a = −p`, `tailCoeff` continues the Gauss coefficient of
`F(−p, c; n; z)`. -/
private theorem tailCoeff_boundary {p n : ℕ} (c : ℂ) (hn : n ≠ 0) :
    (p + 1) * (p + n) * tailCoeff p c n (p + 1) =
      (p + c) * ordinaryHypergeometricCoefficient (-p : ℂ) c (n : ℂ) p := by
  have hN := TauCeti.ascPochhammer_eval_ne_zero (R := ℂ)
    (TauCeti.natCast_ne_neg_natCast hn) p
  have hnp : (n : ℂ) + p ≠ 0 := by
    have : ((n + p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact_mod_cast this
  have hf : ((p ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp only [tailCoeff, ordinaryHypergeometricCoefficient]
  rw [show p + 1 - 1 - p = 0 by omega, Nat.factorial_zero, ascPochhammer_succ_eval,
    ascPochhammer_succ_eval, TauCeti.ascPochhammer_eval_neg_natCast, Nat.choose_self,
    Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- Power series coefficients that follow `H` up to `k = p` and `tailCoeff` beyond satisfy the
recurrence of a logarithmic solution for `a = −p` and `b = c`, as soon as `H` satisfies it below
`p`. -/
private theorem logCoeffRecurrence_ite {c : ℂ} {n p : ℕ} (hn : n ≠ 0) {H : ℕ → ℂ}
    (hH : ∀ k < p, (k + 1) * (k + n) * H (k + 1) - (k + -(p : ℂ)) * (k + c) * H k =
      (2 * k + -(p : ℂ) + c) * ordinaryHypergeometricCoefficient (-p : ℂ) c (n : ℂ) k -
        (2 * k + n + 1) * ordinaryHypergeometricCoefficient (-p : ℂ) c (n : ℂ) (k + 1)) :
    LogCoeffRecurrence (-p : ℂ) c n fun k ↦ if k ≤ p then H k else tailCoeff p c n k := by
  have hf (j : ℕ) (hj : p < j) : ordinaryHypergeometricCoefficient (-p : ℂ) c (n : ℂ) j = 0 := by
    simp [ordinaryHypergeometricCoefficient, ascPochhammer_eval_neg_natCast_of_lt hj]
  intro k
  dsimp only
  rcases lt_trichotomy k p with hk | rfl | hk
  · rw [ite_eq_left hk.le, ite_eq_left (by omega : k + 1 ≤ p)]
    exact hH k hk
  · rw [ite_eq_left le_rfl, ite_eq_right (by omega), hf (k + 1) (by omega)]
    linear_combination tailCoeff_boundary (p := k) c hn
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), hf k hk, hf (k + 1) (by omega)]
    linear_combination tailCoeff_succ c hn hk

/-- `tailCoeff p c n k` is at most the Gauss coefficient of `F(c, 1; n; z)` in norm, for `k > p`. -/
private theorem norm_tailCoeff_le {p k : ℕ} (c : ℂ) (n : ℕ) (hpk : p < k) :
    ‖tailCoeff p c n k‖ ≤ ‖ordinaryHypergeometricCoefficient c 1 (n : ℂ) k‖ := by
  have hk : ((k ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hle : p ! * (k - 1 - p)! ≤ k ! :=
    (Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add _ _)).trans
      (Nat.factorial_le (by omega))
  have heq : tailCoeff p c n k = ((-1) ^ p * ((p ! * (k - 1 - p)! : ℕ) : ℂ) / k !) *
      ordinaryHypergeometricCoefficient c 1 (n : ℂ) k := by
    simp only [tailCoeff, ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]
    push_cast
    field_simp
  rw [heq, norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_natCast,
    norm_natCast, div_le_one (by exact_mod_cast Nat.factorial_pos k)]
  exact_mod_cast hle

/-! ### DLMF 15.10.8 -/

/-- The hypothesis `a ∉ {n − 1, n − 2, …}` of DLMF 15.10.8 excludes the poles of `ψ` at
`a ∈ {0, −1, −2, …}`. -/
private theorem ne_neg_natCast_of_forall_lt {a : ℂ} {n : ℕ} (hn : n ≠ 0)
    (ha : ∀ k : ℤ, k < n → a ≠ k) (m : ℕ) : a ≠ -m :=
  fun h ↦ ha (-m) (by omega) (by push_cast; exact h)

/-- The coefficients of the power series part of DLMF 15.10.8. -/
private def logSeriesCoeff (a b : ℂ) (n : ℕ) : ℕ → ℂ :=
  bracketCoeff a b n (fun k ↦ digamma (a + k)) (fun k ↦ digamma (b + k))

private theorem hypergeometricLogSolution_eq (a b : ℂ) (n : ℕ) :
    hypergeometricLogSolution a b n = logSolution a b n (logSeriesCoeff a b n) := by
  funext z
  simp only [hypergeometricLogSolution_def, logSolution, logLaurent, logLaurentCoeff, logSeries,
    logSeriesCoeff, bracketCoeff, mul_assoc]

/-- The bracket of DLMF 15.10.8 grows at most linearly in `k`. -/
private theorem exists_norm_digammaBracket_le {a b : ℂ} {n : ℕ} (hn : n ≠ 0)
    (ha : ∀ m : ℕ, a ≠ -m) (hb : ∀ m : ℕ, b ≠ -m) :
    ∃ A B : ℝ, ∀ k : ℕ,
      ‖digamma (a + k) + digamma (b + k) - digamma (1 + k) - digamma (n + k)‖ ≤ A + B * k := by
  obtain ⟨A₁, B₁, h₁⟩ := exists_norm_digamma_add_natCast_le ha
  obtain ⟨A₂, B₂, h₂⟩ := exists_norm_digamma_add_natCast_le hb
  obtain ⟨A₃, B₃, h₃⟩ := exists_norm_digamma_add_natCast_le (a := 1)
    (by simpa using TauCeti.natCast_ne_neg_natCast one_ne_zero)
  obtain ⟨A₄, B₄, h₄⟩ := exists_norm_digamma_add_natCast_le (TauCeti.natCast_ne_neg_natCast hn)
  refine ⟨A₁ + A₂ + A₃ + A₄, B₁ + B₂ + B₃ + B₄, fun k ↦ ?_⟩
  have := norm_sub_le (digamma (a + k) + digamma (b + k) - digamma (1 + k)) (digamma (n + k))
  have := norm_sub_le (digamma (a + k) + digamma (b + k)) (digamma (1 + k))
  have := norm_add_le (digamma (a + k)) (digamma (b + k))
  have := h₁ k
  have := h₂ k
  have := h₃ k
  have := h₄ k
  linarith

/-- The power series part of DLMF 15.10.8 has radius of convergence at least `1`. -/
private theorem one_le_radius_logSeriesCoeff {a b : ℂ} {n : ℕ} (hn : n ≠ 0) (ha : ∀ m : ℕ, a ≠ -m)
    (hb : ∀ m : ℕ, b ≠ -m) : 1 ≤ (ofScalars ℂ (logSeriesCoeff a b n)).radius := by
  obtain ⟨A, B, hAB⟩ := exists_norm_digammaBracket_le hn ha hb
  refine le_radius_ofScalars_of_summable _ fun z _ hz ↦ ?_
  have hz' : ‖z‖ₑ < (ofScalars ℂ (ordinaryHypergeometricCoefficient a b (n : ℂ))).radius :=
    hz.trans_le (TauCeti.one_le_radius_ordinaryHypergeometricSeries ℂ a b (n : ℂ))
  refine Summable.of_norm_bounded
    (((summable_norm_mul_pow_of_lt_radius _ hz').mul_left A).add
      ((summable_norm_natCast_mul_ofScalars _ hz').mul_left B)) fun k ↦ ?_
  have e₁ : ‖logSeriesCoeff a b n k * z ^ k‖ =
      ‖ordinaryHypergeometricCoefficient a b (n : ℂ) k * z ^ k‖ *
        ‖digamma (a + k) + digamma (b + k) - digamma (1 + k) - digamma (n + k)‖ := by
    rw [logSeriesCoeff, bracketCoeff, mul_right_comm, norm_mul]
  have e₂ : ‖(k : ℂ) * ordinaryHypergeometricCoefficient a b (n : ℂ) k * z ^ k‖ =
      k * ‖ordinaryHypergeometricCoefficient a b (n : ℂ) k * z ^ k‖ := by
    rw [mul_assoc, norm_mul, norm_natCast]
  rw [e₁, e₂]
  calc ‖ordinaryHypergeometricCoefficient a b (n : ℂ) k * z ^ k‖ *
        ‖digamma (a + k) + digamma (b + k) - digamma (1 + k) - digamma (n + k)‖
      ≤ ‖ordinaryHypergeometricCoefficient a b (n : ℂ) k * z ^ k‖ * (A + B * k) :=
        mul_le_mul_of_nonneg_left (hAB k) (norm_nonneg _)
    _ = _ := by ring

/-- The coefficients of the power series part of DLMF 15.10.8 satisfy the recurrence of a
logarithmic solution, by the digamma recurrence. -/
private theorem logCoeffRecurrence_logSeriesCoeff {a b : ℂ} {n : ℕ} (hn : n ≠ 0)
    (ha : ∀ m : ℕ, a ≠ -m) (hb : ∀ m : ℕ, b ≠ -m) :
    LogCoeffRecurrence a b n (logSeriesCoeff a b n) := by
  intro k
  have hψ (x : ℂ) (hx' : ∀ m : ℕ, x ≠ -m) :
      digamma (x + (k + 1 : ℕ)) = digamma (x + k) + (x + k)⁻¹ := by
    rw [Nat.cast_succ, ← add_assoc, digamma_apply_add_one]
    intro m h
    exact hx' (m + k) (by push_cast; linear_combination h)
  exact bracketCoeff_recurrence hn (fun h ↦ ha k (by linear_combination h))
    (fun h ↦ hb k (by linear_combination h)) (hψ a ha) (hψ b hb)

/-- The function `Complex.hypergeometricLogSolution a b n` of DLMF 15.10.8 is holomorphic on the
slit unit disk, for `n ≠ 0` and `a, b ∉ {0, −1, −2, …}`. -/
theorem differentiableOn_hypergeometricLogSolution {a b : ℂ} {n : ℕ} (hn : n ≠ 0)
    (ha : ∀ m : ℕ, a ≠ -m) (hb : ∀ m : ℕ, b ≠ -m) :
    DifferentiableOn ℂ (hypergeometricLogSolution a b n) (slitPlane ∩ Metric.ball 0 1) := by
  rw [hypergeometricLogSolution_eq]
  exact differentiableOn_logSolution (one_le_radius_logSeriesCoeff hn ha hb)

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
  rw [hypergeometricLogSolution_eq]
  exact logSolution_ode hn (fun _ hk ↦ ascPochhammer_eval_one_sub_ne_zero_of_lt ha hk)
    (fun _ hk ↦ ascPochhammer_eval_one_sub_ne_zero_of_lt hb hk)
    (one_le_radius_logSeriesCoeff hn ha' hb') (logCoeffRecurrence_logSeriesCoeff hn ha' hb') hz hz₁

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
  rw [hypergeometricLogSolution_eq]
  exact wronskian_logSolution hn (fun _ hk ↦ ascPochhammer_eval_one_sub_ne_zero_of_lt ha hk)
    (fun _ hk ↦ ascPochhammer_eval_one_sub_ne_zero_of_lt hb hk)
    (one_le_radius_logSeriesCoeff hn ha' hb') (logCoeffRecurrence_logSeriesCoeff hn ha' hb') hz hz₁

/-- The Wronskian of `F(a, b; n; z)` and the logarithmic solution of DLMF 15.10.8 has no zero on
the slit unit disk, so the two form a fundamental pair of solutions of 15.10.1 there. -/
theorem wronskian_ordinaryHypergeometric_hypergeometricLogSolution_ne_zero {a b : ℂ} {n : ℕ}
    (hn : n ≠ 0) (ha : ∀ k : ℤ, k < n → a ≠ k) (hb : ∀ k : ℤ, k < n → b ≠ k) {z : ℂ}
    (hz : z ∈ slitPlane) (hz₁ : ‖z‖ < 1) :
    ordinaryHypergeometric a b (n : ℂ) z * deriv (hypergeometricLogSolution a b n) z -
        deriv (ordinaryHypergeometric a b (n : ℂ) : ℂ → ℂ) z *
          hypergeometricLogSolution a b n z ≠ 0 := by
  have ha' := ne_neg_natCast_of_forall_lt hn ha
  have hb' := ne_neg_natCast_of_forall_lt hn hb
  rw [hypergeometricLogSolution_eq]
  exact wronskian_logSolution_ne_zero hn (fun _ hk ↦ ascPochhammer_eval_one_sub_ne_zero_of_lt ha hk)
    (fun _ hk ↦ ascPochhammer_eval_one_sub_ne_zero_of_lt hb hk)
    (one_le_radius_logSeriesCoeff hn ha' hb') (logCoeffRecurrence_logSeriesCoeff hn ha' hb') hz hz₁

/-! ### DLMF 15.10.9 -/

/-- The coefficients of the power series part of DLMF 15.10.9. -/
private def negNatLogCoeff (m : ℕ) (b : ℂ) (n k : ℕ) : ℂ :=
  if k ≤ m then
    bracketCoeff (-m : ℂ) b n (fun k ↦ digamma (1 + (m - k : ℕ))) (fun k ↦ digamma (b + k)) k
  else tailCoeff m b n k

private theorem hypergeometricLogSolutionNegNat_eq (m : ℕ) (b : ℂ) (n : ℕ) :
    hypergeometricLogSolutionNegNat m b n = logSolution (-m : ℂ) b n (negNatLogCoeff m b n) := by
  funext z
  simp only [hypergeometricLogSolutionNegNat_def, logSolution, logLaurent, logLaurentCoeff,
    logSeries, negNatLogCoeff, bracketCoeff, tailCoeff, show (1 : ℂ) - -(m : ℂ) = m + 1 by ring]

/-- The power series part of DLMF 15.10.9 has radius of convergence at least `1`: beyond `k = m`
its coefficients are bounded by those of `F(b, 1; n; z)`. -/
private theorem one_le_radius_negNatLogCoeff (m : ℕ) (b : ℂ) (n : ℕ) :
    1 ≤ (ofScalars ℂ (negNatLogCoeff m b n)).radius := by
  refine le_radius_ofScalars_of_summable _ fun z _ hz ↦ ?_
  have hz' : ‖z‖ₑ < (ofScalars ℂ (ordinaryHypergeometricCoefficient b 1 (n : ℂ))).radius :=
    hz.trans_le (TauCeti.one_le_radius_ordinaryHypergeometricSeries ℂ b 1 (n : ℂ))
  refine Summable.of_norm_bounded_eventually (summable_norm_mul_pow_of_lt_radius _ hz') ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop m] with k hk
  rw [negNatLogCoeff, ite_eq_right (by omega), norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_tailCoeff_le b n hk) (norm_nonneg _)

/-- The coefficients of the power series part of DLMF 15.10.9 satisfy the recurrence of a
logarithmic solution. -/
private theorem logCoeffRecurrence_negNatLogCoeff {m : ℕ} {b : ℂ} {n : ℕ} (hn : n ≠ 0)
    (hb : ∀ j : ℕ, b ≠ -j) : LogCoeffRecurrence (-m : ℂ) b n (negNatLogCoeff m b n) :=
  logCoeffRecurrence_ite hn fun k hk ↦ bracketCoeff_recurrence hn
    (neg_natCast_add_natCast_ne_zero hk.ne) (fun h ↦ hb k (by linear_combination h))
    (digamma_one_add_sub_succ hk)
    (by
      rw [Nat.cast_succ, ← add_assoc, digamma_apply_add_one]
      intro j h
      exact hb (j + k) (by push_cast; linear_combination h))

/-- The Pochhammer hypotheses of the finite sum hold for `a = −m` and `b ∉ {n − 1, n − 2, …}`. -/
private theorem negNat_pochhammer_ne_zero {m : ℕ} {b : ℂ} {n : ℕ}
    (hb : ∀ k : ℤ, k < n → b ≠ k) :
    (∀ k < n, (ascPochhammer ℂ k).eval (1 - -(m : ℂ)) ≠ 0) ∧
      ∀ k < n, (ascPochhammer ℂ k).eval (1 - b) ≠ 0 :=
  ⟨fun k _ ↦ ascPochhammer_eval_one_sub_neg_natCast_ne_zero m k,
    fun _ hk ↦ ascPochhammer_eval_one_sub_ne_zero_of_lt hb hk⟩

/-- The function `Complex.hypergeometricLogSolutionNegNat m b n` of DLMF 15.10.9 is holomorphic
on the slit unit disk. -/
theorem differentiableOn_hypergeometricLogSolutionNegNat (m : ℕ) (b : ℂ) (n : ℕ) :
    DifferentiableOn ℂ (hypergeometricLogSolutionNegNat m b n) (slitPlane ∩ Metric.ball 0 1) := by
  rw [hypergeometricLogSolutionNegNat_eq]
  exact differentiableOn_logSolution (one_le_radius_negNatLogCoeff m b n)

/-- **The logarithmic solution at `0` for `a = −m`** (DLMF 15.10.9): for `c = n ∈ {1, 2, …}`,
`a = −m` with `m ∈ ℕ` and `b ∉ {n − 1, n − 2, …}`, the function
`w = Complex.hypergeometricLogSolutionNegNat m b n` satisfies the hypergeometric equation
`z (1 − z) w'' + (n − (−m + b + 1) z) w′ − (−m) b w = 0` on the slit unit disk. -/
theorem hypergeometricLogSolutionNegNat_ode {m : ℕ} {b : ℂ} {n : ℕ} (hn : n ≠ 0)
    (hb : ∀ k : ℤ, k < n → b ≠ k) {z : ℂ} (hz : z ∈ slitPlane) (hz₁ : ‖z‖ < 1) :
    z * (1 - z) * deriv^[2] (hypergeometricLogSolutionNegNat m b n) z +
        ((n : ℂ) - (-(m : ℂ) + b + 1) * z) * deriv (hypergeometricLogSolutionNegNat m b n) z -
      -(m : ℂ) * b * hypergeometricLogSolutionNegNat m b n z = 0 := by
  obtain ⟨hA, hB⟩ := negNat_pochhammer_ne_zero (m := m) hb
  rw [hypergeometricLogSolutionNegNat_eq]
  exact logSolution_ode hn hA hB (one_le_radius_negNatLogCoeff m b n)
    (logCoeffRecurrence_negNatLogCoeff hn (ne_neg_natCast_of_forall_lt hn hb)) hz hz₁

/-- **The Wronskian of the pair at `0` for `c = n` and `a = −m`** (DLMF 15.10.1 and 15.10.9): for
`n ∈ {1, 2, …}`, `m ∈ ℕ` and `b ∉ {n − 1, n − 2, …}`, on the slit unit disk,
`𝒲{F(−m, b; n; z), w(z)} = (−1)ⁿ⁻¹ ((n − 1)!)² / ((m + 1)ₙ₋₁ (1 − b)ₙ₋₁) z^{−n} (1 − z)^{n+m−b−1}`,
where `w = Complex.hypergeometricLogSolutionNegNat m b n` is the logarithmic solution of
DLMF 15.10.9. -/
theorem wronskian_ordinaryHypergeometric_hypergeometricLogSolutionNegNat {m : ℕ} {b : ℂ} {n : ℕ}
    (hn : n ≠ 0) (hb : ∀ k : ℤ, k < n → b ≠ k) {z : ℂ} (hz : z ∈ slitPlane) (hz₁ : ‖z‖ < 1) :
    ordinaryHypergeometric (-m : ℂ) b (n : ℂ) z * deriv (hypergeometricLogSolutionNegNat m b n) z -
        deriv (ordinaryHypergeometric (-m : ℂ) b (n : ℂ) : ℂ → ℂ) z *
          hypergeometricLogSolutionNegNat m b n z =
      (-1) ^ (n - 1) * ((n - 1)! : ℂ) ^ 2 /
          ((ascPochhammer ℂ (n - 1)).eval ((m : ℂ) + 1) * (ascPochhammer ℂ (n - 1)).eval (1 - b)) *
        z ^ (-(n : ℂ)) * (1 - z) ^ ((n : ℂ) + m - b - 1) := by
  obtain ⟨hA, hB⟩ := negNat_pochhammer_ne_zero (m := m) hb
  rw [hypergeometricLogSolutionNegNat_eq, wronskian_logSolution hn hA hB
    (one_le_radius_negNatLogCoeff m b n)
    (logCoeffRecurrence_negNatLogCoeff hn (ne_neg_natCast_of_forall_lt hn hb)) hz hz₁,
    show (1 : ℂ) - -(m : ℂ) = m + 1 by ring,
    show (n : ℂ) - -(m : ℂ) - b - 1 = n + m - b - 1 by ring]

/-- The Wronskian of `F(−m, b; n; z)` and the logarithmic solution of DLMF 15.10.9 has no zero on
the slit unit disk, so the two form a fundamental pair of solutions of 15.10.1 there. -/
theorem wronskian_ordinaryHypergeometric_hypergeometricLogSolutionNegNat_ne_zero {m : ℕ} {b : ℂ}
    {n : ℕ} (hn : n ≠ 0) (hb : ∀ k : ℤ, k < n → b ≠ k) {z : ℂ} (hz : z ∈ slitPlane)
    (hz₁ : ‖z‖ < 1) :
    ordinaryHypergeometric (-m : ℂ) b (n : ℂ) z * deriv (hypergeometricLogSolutionNegNat m b n) z -
        deriv (ordinaryHypergeometric (-m : ℂ) b (n : ℂ) : ℂ → ℂ) z *
          hypergeometricLogSolutionNegNat m b n z ≠ 0 := by
  obtain ⟨hA, hB⟩ := negNat_pochhammer_ne_zero (m := m) hb
  rw [hypergeometricLogSolutionNegNat_eq]
  exact wronskian_logSolution_ne_zero hn hA hB (one_le_radius_negNatLogCoeff m b n)
    (logCoeffRecurrence_negNatLogCoeff hn (ne_neg_natCast_of_forall_lt hn hb)) hz hz₁

/-! ### DLMF 15.10.10 -/

/-- The coefficients of the power series part of DLMF 15.10.10, with the roles of `a = −m` and
`b = −ℓ` exchanged so that the coefficients follow `tailCoeff ℓ (−m) n` beyond `k = ℓ`. -/
private def negNatNegNatLogCoeff (m ℓ n k : ℕ) : ℂ :=
  if k ≤ ℓ then
    bracketCoeff (-ℓ : ℂ) (-m : ℂ) n (fun k ↦ digamma (1 + (ℓ - k : ℕ)))
      (fun k ↦ digamma (1 + (m - k : ℕ))) k
  else tailCoeff ℓ (-m : ℂ) n k

private theorem negNatNegNatLogCoeff_eq_zero {m ℓ n k : ℕ} (hℓm : ℓ ≤ m) (hk : m < k) :
    negNatNegNatLogCoeff m ℓ n k = 0 := by
  rw [negNatNegNatLogCoeff, ite_eq_right (by omega)]
  simp [tailCoeff, ascPochhammer_eval_neg_natCast_of_lt hk]

/-- The power series part of DLMF 15.10.10 is a polynomial of degree at most `m`. -/
private theorem logSeries_negNatNegNatLogCoeff {m ℓ n : ℕ} (hℓm : ℓ ≤ m) (z : ℂ) :
    logSeries (negNatNegNatLogCoeff m ℓ n) z =
      ∑ k ∈ range (m + 1), negNatNegNatLogCoeff m ℓ n k * z ^ k :=
  tsum_eq_sum fun k hk ↦ by
    rw [negNatNegNatLogCoeff_eq_zero hℓm (by simpa using hk), zero_mul]

private theorem hypergeometricLogSolutionNegNatNegNat_eq {m ℓ n : ℕ} (hℓm : ℓ ≤ m) :
    hypergeometricLogSolutionNegNatNegNat m ℓ n =
      logSolution (-m : ℂ) (-ℓ : ℂ) n (negNatNegNatLogCoeff m ℓ n) := by
  funext z
  have h₁ : ∀ k ∈ range (ℓ + 1), negNatNegNatLogCoeff m ℓ n k * z ^ k =
      ordinaryHypergeometricCoefficient (-m : ℂ) (-ℓ : ℂ) (n : ℂ) k *
        (digamma (1 + (m - k : ℕ)) + digamma (1 + (ℓ - k : ℕ)) - digamma (1 + k) -
          digamma (n + k)) * z ^ k := fun k hk ↦ by
    rw [negNatNegNatLogCoeff, ite_eq_left (by simpa [Nat.lt_succ_iff] using hk)]
    simp only [bracketCoeff, ordinaryHypergeometricCoefficient]
    ring
  have h₂ : ∀ k ∈ Ico (ℓ + 1) (m + 1), negNatNegNatLogCoeff m ℓ n k * z ^ k =
      (-1) ^ ℓ * ℓ ! * (((k - 1 - ℓ)! : ℂ) * (ascPochhammer ℂ k).eval (-m : ℂ) /
        ((ascPochhammer ℂ k).eval (n : ℂ) * k !) * z ^ k) := fun k hk ↦ by
    rw [negNatNegNatLogCoeff, ite_eq_right (by have := (mem_Ico.mp hk).1; omega), tailCoeff]
    ring
  rw [hypergeometricLogSolutionNegNatNegNat_def, logSolution, logSeries_negNatNegNatLogCoeff hℓm,
    ← sum_range_add_sum_Ico _ (by omega : ℓ + 1 ≤ m + 1), sum_congr rfl h₁, sum_congr rfl h₂,
    ← mul_sum]
  simp only [logLaurent, logLaurentCoeff, show (1 : ℂ) - -(m : ℂ) = m + 1 by ring,
    show (1 : ℂ) - -(ℓ : ℂ) = ℓ + 1 by ring]
  ring

/-- `F(−m, −ℓ; n; ·)` is a polynomial, so it is differentiable everywhere. -/
private theorem differentiable_ordinaryHypergeometric_neg_natCast (m : ℕ) (b c : ℂ) :
    Differentiable ℂ (ordinaryHypergeometric (-m : ℂ) b c : ℂ → ℂ) := by
  rw [show (ordinaryHypergeometric (-m : ℂ) b c : ℂ → ℂ) = fun z ↦ _ from
    funext (TauCeti.ordinaryHypergeometric_neg_nat_eq_sum m b c)]
  fun_prop

/-- The function `Complex.hypergeometricLogSolutionNegNatNegNat m ℓ n` of DLMF 15.10.10 is
holomorphic on the slit plane: its sums are finite. -/
theorem differentiableOn_hypergeometricLogSolutionNegNatNegNat (m ℓ n : ℕ) :
    DifferentiableOn ℂ (hypergeometricLogSolutionNegNatNegNat m ℓ n) slitPlane := by
  intro z hz
  have hz₀ : -z ≠ 0 := neg_ne_zero.mpr (slitPlane_ne_zero hz)
  have hF := differentiable_ordinaryHypergeometric_neg_natCast m (-ℓ : ℂ) (n : ℂ) z
  rw [show hypergeometricLogSolutionNegNatNegNat m ℓ n = fun z ↦ _ from
    funext (hypergeometricLogSolutionNegNatNegNat_def m ℓ n)]
  refine DifferentiableAt.differentiableWithinAt ?_
  fun_prop (disch := first | exact hz | exact Or.inl hz₀)

private theorem one_le_radius_negNatNegNatLogCoeff {m ℓ : ℕ} (n : ℕ) (hℓm : ℓ ≤ m) :
    1 ≤ (ofScalars ℂ (negNatNegNatLogCoeff m ℓ n)).radius :=
  le_radius_ofScalars_of_summable _ fun z _ _ ↦ summable_of_ne_finset_zero (s := range (m + 1))
    fun k hk ↦ by rw [negNatNegNatLogCoeff_eq_zero hℓm (by simpa using hk), zero_mul]

/-- The coefficients of the power series part of DLMF 15.10.10 satisfy the recurrence of a
logarithmic solution. -/
private theorem logCoeffRecurrence_negNatNegNatLogCoeff {m ℓ n : ℕ} (hn : n ≠ 0) (hℓm : ℓ ≤ m) :
    LogCoeffRecurrence (-m : ℂ) (-ℓ : ℂ) n (negNatNegNatLogCoeff m ℓ n) :=
  (logCoeffRecurrence_ite (c := (-m : ℂ)) hn fun k hk ↦ bracketCoeff_recurrence hn
    (neg_natCast_add_natCast_ne_zero hk.ne) (neg_natCast_add_natCast_ne_zero (by omega))
    (digamma_one_add_sub_succ hk) (digamma_one_add_sub_succ (hk.trans_le hℓm))).symm

/-- The point `1/2` lies in the slit unit disk. -/
private theorem half_mem_slitPlane_inter_ball : (2⁻¹ : ℂ) ∈ slitPlane ∩ Metric.ball 0 1 :=
  ⟨by simp, by
    rw [mem_ball_zero_iff, norm_inv, Complex.norm_ofNat]; norm_num⟩

/-- **The logarithmic solution at `0` for `a = −m`, `b = −ℓ`** (DLMF 15.10.10): for
`c = n ∈ {1, 2, …}`, `a = −m` and `b = −ℓ` with `ℓ ≤ m`, the function
`w = Complex.hypergeometricLogSolutionNegNatNegNat m ℓ n` satisfies the hypergeometric equation
`z (1 − z) w'' + (n − (−m − ℓ + 1) z) w′ − (−m) (−ℓ) w = 0` on the slit plane. -/
theorem hypergeometricLogSolutionNegNatNegNat_ode {m ℓ n : ℕ} (hn : n ≠ 0) (hℓm : ℓ ≤ m) {z : ℂ}
    (hz : z ∈ slitPlane) :
    z * (1 - z) * deriv^[2] (hypergeometricLogSolutionNegNatNegNat m ℓ n) z +
        ((n : ℂ) - (-(m : ℂ) + -(ℓ : ℂ) + 1) * z) *
          deriv (hypergeometricLogSolutionNegNatNegNat m ℓ n) z -
      -(m : ℂ) * -(ℓ : ℂ) * hypergeometricLogSolutionNegNatNegNat m ℓ n z = 0 := by
  set w := hypergeometricLogSolutionNegNatNegNat m ℓ n with hw_def
  have hw := (differentiableOn_hypergeometricLogSolutionNegNatNegNat m ℓ n).analyticOnNhd
    isOpen_slitPlane
  have hE : AnalyticOnNhd ℂ (fun z ↦ z * (1 - z) * deriv^[2] w z +
      ((n : ℂ) - (-(m : ℂ) + -(ℓ : ℂ) + 1) * z) * deriv w z - -(m : ℂ) * -(ℓ : ℂ) * w z)
      slitPlane := by
    simp only [Function.iterate_succ_apply]
    exact (((analyticOnNhd_id.mul (analyticOnNhd_const.sub analyticOnNhd_id)).mul
      hw.deriv.deriv).add ((analyticOnNhd_const.sub (analyticOnNhd_const.mul analyticOnNhd_id)).mul
        hw.deriv)).sub (analyticOnNhd_const.mul hw)
  -- the equation holds on the slit unit disk, a neighbourhood of `1/2`
  have hloc : (fun z ↦ z * (1 - z) * deriv^[2] w z +
      ((n : ℂ) - (-(m : ℂ) + -(ℓ : ℂ) + 1) * z) * deriv w z - -(m : ℂ) * -(ℓ : ℂ) * w z) =ᶠ[𝓝 2⁻¹]
      0 := by
    filter_upwards [(isOpen_slitPlane.inter Metric.isOpen_ball).mem_nhds
      half_mem_slitPlane_inter_ball] with x hx
    rw [Pi.zero_apply, hw_def, hypergeometricLogSolutionNegNatNegNat_eq hℓm]
    exact logSolution_ode hn (fun k _ ↦ ascPochhammer_eval_one_sub_neg_natCast_ne_zero m k)
      (fun k _ ↦ ascPochhammer_eval_one_sub_neg_natCast_ne_zero ℓ k)
      (one_le_radius_negNatNegNatLogCoeff n hℓm) (logCoeffRecurrence_negNatNegNatLogCoeff hn hℓm)
      hx.1 (mem_ball_zero_iff.mp hx.2)
  simpa using hE.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.isPreconnected
    half_mem_slitPlane_inter_ball.1 hloc hz

/-- **The Wronskian of the pair at `0` for `c = n`, `a = −m` and `b = −ℓ`** (DLMF 15.10.1 and
15.10.10): for `n ∈ {1, 2, …}` and `ℓ ≤ m`, on the slit plane,
`𝒲{F(−m, −ℓ; n; z), w(z)} = (−1)ⁿ⁻¹ ((n − 1)!)² / ((m + 1)ₙ₋₁ (ℓ + 1)ₙ₋₁) z^{−n} (1 − z)^{n+m+ℓ−1}`,
where `w = Complex.hypergeometricLogSolutionNegNatNegNat m ℓ n` is the logarithmic solution of
DLMF 15.10.10. The exponent `n + m + ℓ − 1` is a natural number. -/
theorem wronskian_ordinaryHypergeometric_hypergeometricLogSolutionNegNatNegNat {m ℓ n : ℕ}
    (hn : n ≠ 0) (hℓm : ℓ ≤ m) {z : ℂ} (hz : z ∈ slitPlane) :
    ordinaryHypergeometric (-m : ℂ) (-ℓ : ℂ) (n : ℂ) z *
          deriv (hypergeometricLogSolutionNegNatNegNat m ℓ n) z -
        deriv (ordinaryHypergeometric (-m : ℂ) (-ℓ : ℂ) (n : ℂ) : ℂ → ℂ) z *
          hypergeometricLogSolutionNegNatNegNat m ℓ n z =
      (-1) ^ (n - 1) * ((n - 1)! : ℂ) ^ 2 /
          ((ascPochhammer ℂ (n - 1)).eval ((m : ℂ) + 1) *
            (ascPochhammer ℂ (n - 1)).eval ((ℓ : ℂ) + 1)) *
        z ^ (-(n : ℂ)) * (1 - z) ^ (n + m + ℓ - 1) := by
  set w := hypergeometricLogSolutionNegNatNegNat m ℓ n with hw_def
  set F : ℂ → ℂ := ordinaryHypergeometric (-m : ℂ) (-ℓ : ℂ) (n : ℂ) with hF_def
  have hF : AnalyticOnNhd ℂ F slitPlane := fun x _ ↦
    (differentiable_ordinaryHypergeometric_neg_natCast m _ _).analyticAt x
  have hw := (differentiableOn_hypergeometricLogSolutionNegNatNegNat m ℓ n).analyticOnNhd
    isOpen_slitPlane
  have hW : AnalyticOnNhd ℂ (fun z ↦ F z * deriv w z - deriv F z * w z) slitPlane :=
    (hF.mul hw.deriv).sub (hF.deriv.mul hw)
  have hR : AnalyticOnNhd ℂ (fun z ↦ (-1) ^ (n - 1) * ((n - 1)! : ℂ) ^ 2 /
      ((ascPochhammer ℂ (n - 1)).eval ((m : ℂ) + 1) *
        (ascPochhammer ℂ (n - 1)).eval ((ℓ : ℂ) + 1)) *
      z ^ (-(n : ℂ)) * (1 - z) ^ (n + m + ℓ - 1)) slitPlane := fun x hx ↦
    (analyticAt_const.mul (analyticAt_id.cpow analyticAt_const hx)).mul
      ((analyticAt_const.sub analyticAt_id).pow _)
  -- the identity holds on the slit unit disk, a neighbourhood of `1/2`
  have hloc : (fun z ↦ F z * deriv w z - deriv F z * w z) =ᶠ[𝓝 2⁻¹] fun z ↦
      (-1) ^ (n - 1) * ((n - 1)! : ℂ) ^ 2 /
        ((ascPochhammer ℂ (n - 1)).eval ((m : ℂ) + 1) *
          (ascPochhammer ℂ (n - 1)).eval ((ℓ : ℂ) + 1)) *
        z ^ (-(n : ℂ)) * (1 - z) ^ (n + m + ℓ - 1) := by
    filter_upwards [(isOpen_slitPlane.inter Metric.isOpen_ball).mem_nhds
      half_mem_slitPlane_inter_ball] with x hx
    rw [hw_def, hF_def, hypergeometricLogSolutionNegNatNegNat_eq hℓm, wronskian_logSolution hn
      (fun k _ ↦ ascPochhammer_eval_one_sub_neg_natCast_ne_zero m k)
      (fun k _ ↦ ascPochhammer_eval_one_sub_neg_natCast_ne_zero ℓ k)
      (one_le_radius_negNatNegNatLogCoeff n hℓm) (logCoeffRecurrence_negNatNegNatLogCoeff hn hℓm)
      hx.1 (mem_ball_zero_iff.mp hx.2), show (1 : ℂ) - -(m : ℂ) = m + 1 by ring,
      show (1 : ℂ) - -(ℓ : ℂ) = ℓ + 1 by ring,
      show (n : ℂ) - -(m : ℂ) - -(ℓ : ℂ) - 1 = ((n + m + ℓ - 1 : ℕ) : ℂ) by
        push_cast [Nat.cast_sub (show 1 ≤ n + m + ℓ by omega)]; ring, cpow_natCast]
  exact hW.eqOn_of_preconnected_of_eventuallyEq hR
    (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.isPreconnected
    half_mem_slitPlane_inter_ball.1 hloc hz

/-- The Wronskian of `F(−m, −ℓ; n; z)` and the logarithmic solution of DLMF 15.10.10 has no zero
on the slit plane away from `z = 1`, so the two form a fundamental pair of solutions of 15.10.1
on `slitPlane ∩ {1 − z ∈ slitPlane}`. -/
theorem wronskian_ordinaryHypergeometric_hypergeometricLogSolutionNegNatNegNat_ne_zero
    {m ℓ n : ℕ} (hn : n ≠ 0) (hℓm : ℓ ≤ m) {z : ℂ} (hz : z ∈ slitPlane) (hz₁ : z ≠ 1) :
    ordinaryHypergeometric (-m : ℂ) (-ℓ : ℂ) (n : ℂ) z *
          deriv (hypergeometricLogSolutionNegNatNegNat m ℓ n) z -
        deriv (ordinaryHypergeometric (-m : ℂ) (-ℓ : ℂ) (n : ℂ) : ℂ → ℂ) z *
          hypergeometricLogSolutionNegNatNegNat m ℓ n z ≠ 0 := by
  rw [wronskian_ordinaryHypergeometric_hypergeometricLogSolutionNegNatNegNat hn hℓm hz]
  have hc := wronskianConst_ne_zero (a := -(m : ℂ)) (b := -(ℓ : ℂ)) hn
    (fun k _ ↦ ascPochhammer_eval_one_sub_neg_natCast_ne_zero m k)
    (fun k _ ↦ ascPochhammer_eval_one_sub_neg_natCast_ne_zero ℓ k)
  rw [show (1 : ℂ) - -(m : ℂ) = m + 1 by ring, show (1 : ℂ) - -(ℓ : ℂ) = ℓ + 1 by ring] at hc
  exact mul_ne_zero (mul_ne_zero hc (cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero hz))))
    (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm hz₁)))

end Complex
