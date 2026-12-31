/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Basic
public import TauCeti.NumericalAnalysis.Quadrature.ClenshawCurtis.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Integral
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Series.BoundedVariation
import TauCeti.Data.Nat.Factorial.NatCast
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Abs
import TauCeti.NumericalAnalysis.Quadrature.ChebyshevSeries
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Quadrature errors when a derivative has bounded variation

Let a quadrature rule on `[-1, 1]` have nonnegative weights and nodes in `[-1, 1]`, be exact on the
Chebyshev polynomials `T_k` for `k ≤ d`, and vanish on `T_k` for odd `k`, as every rule with
symmetric nodes and weights does. Let `f` take values in a real normed space with the Radon–Nikodým
property, for instance a finite-dimensional space or a Hilbert space, let `f, f', …, f^(ν-1)` be
absolutely continuous on `[-1, 1]`, `1 ≤ ν < d`, and let `f^(ν)` agree almost everywhere there with
a function of finite variation `V`. Then the error on `f` is at most `(32/15) V / (π ν (d - ν)^ν)`.
The `(n + 1)`-point Clenshaw–Curtis rule has `d = n`. For `d = 2n + 1`, the degree of exactness of
the `(n + 1)`-point Gauss–Legendre rule, the bound for a rule that vanishes on `T_k` for odd `k` is
`(32/15) V / (π ν (2n + 1 - ν)^ν)`, where `1 ≤ ν ≤ 2n`.

Only the Chebyshev coefficients `a_k` of `f` for even `k > d` contribute, each with a factor at most
`32/15`, and `TauCeti.tsum_norm_chebyshevCoeff_add_two_mul_add_two_le_of_boundedVariation`
bounds the sum of their norms.

## Main results

* `TauCeti.norm_integral_sub_sum_smul_le_of_boundedVariation`: the bound above for a general rule.
* `TauCeti.norm_integral_sub_sum_ccWeight_smul_le_of_boundedVariation`: the bound for the
  Clenshaw–Curtis rule.

## References

* L. N. Trefethen, *Approximation Theory and Approximation Practice*, SIAM, 2013, Theorem 19.4,
  (19.9). This is the bound for the Clenshaw–Curtis rule; here it follows from the bound for a
  general rule.
-/

public section

open MeasureTheory Polynomial Real Set

namespace TauCeti

section BoundedVariation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hE : HasRNP E)
  {f g : ℝ → E} {ν : ℕ} (hν : ν ≠ 0)
  (hac : ∀ j < ν, AbsolutelyContinuousOnInterval (iteratedDerivWithin j f (Icc (-1) 1)) (-1) 1)
  (hg : ∀ᵐ t ∂volume.restrict (Icc (-1) 1), iteratedDerivWithin ν f (Icc (-1) 1) t = g t)
  (hV : BoundedVariationOn g (Icc (-1) 1))
include hE hν hac hg hV

/-- **Quadrature errors when a derivative has bounded variation.** Let `f` take values in a real
normed space with the Radon–Nikodým property, let `f, f', …, f^(ν-1)`, `ν ≥ 1`, be absolutely
continuous on `[-1, 1]`, and let `f^(ν)` agree almost everywhere on `[-1, 1]` with a function `g` of
finite variation `V` there. Let a rule with nonnegative weights and nodes in `[-1, 1]` be exact on
the Chebyshev polynomials `T_k` for `k ≤ d`, where `d > ν`, and vanish on `T_k` for odd `k`. Then
its error on `f` is at most `(32/15) V / (π ν (d - ν)^ν)`. -/
theorem norm_integral_sub_sum_smul_le_of_boundedVariation {ι : Type*} [Fintype ι] {w x : ι → ℝ}
    {d : ℕ} (hd : ν < d) (hx : ∀ j, x j ∈ Icc (-1) 1) (hw : ∀ j, 0 ≤ w j)
    (hexact : ∀ k ≤ d, ∑ j, w j * (Chebyshev.T ℝ k).eval (x j) =
      ∫ t in (-1 : ℝ)..1, (Chebyshev.T ℝ k).eval t)
    (hodd : ∀ k : ℕ, Odd k → ∑ j, w j * (Chebyshev.T ℝ k).eval (x j) = 0) :
    ‖(∫ t in (-1 : ℝ)..1, f t) - ∑ j, w j • f (x j)‖ ≤
      32 / 15 * (eVariationOn g (Icc (-1) 1)).toReal / (π * ν * ((d : ℝ) - ν) ^ ν) := by
  have := hE.completeSpace
  have hf : ContinuousOn f (Icc (-1) 1) := by
    simpa [uIcc_of_le] using (hac 0 (Nat.pos_of_ne_zero hν)).continuousOn
  have hsum : ∑ j, w j = 2 := by
    simpa [integral_chebyshevT, one_add_one_eq_two] using hexact 0 d.zero_le
  -- The even degrees `k > d` are `m + 2, m + 4, …` with `m = 2 (d / 2)`.
  obtain ⟨m, s, hms, hmd, hdm⟩ : ∃ m s, 2 * s = m + 2 ∧ m ≤ d ∧ d ≤ m + 1 :=
    ⟨2 * (d / 2), d / 2 + 1, by omega, by omega, by omega⟩
  have h := hf.norm_integral_sub_sum_smul_le_mul_tsum (w := w) (D := 32 / 15) (s := s)
    (summable_norm_chebyshevCoeff_of_boundedVariation hE hac hg hV hν) hx
    (fun i hi ↦ hexact _ (by omega)) hodd
    fun i ↦ abs_integral_chebyshevT_sub_sum_le hx hw hsum (by omega)
  simp only [show ∀ i, 2 * (i + s) = m + 2 * i + 2 by omega] at h
  have hpow : ((d : ℝ) - ν) ^ ν ≤ m.descFactorial ν :=
    Nat.cast_sub_pow_le_cast_descFactorial hd.le (by omega)
  have hdν : (0 : ℝ) < (d : ℝ) - ν := sub_pos.2 (by exact_mod_cast hd)
  have : (0 : ℝ) < ν := by exact_mod_cast Nat.pos_of_ne_zero hν
  calc _ ≤ 32 / 15 * ((eVariationOn g (Icc (-1) 1)).toReal / π * (1 / (ν * ((d : ℝ) - ν) ^ ν))) :=
        h.trans (by
          gcongr
          exact (tsum_norm_chebyshevCoeff_add_two_mul_add_two_le_of_boundedVariation hE hac hg hV hν
            (by omega)).trans (by gcongr))
    _ = _ := by field_simp

/-- **Clenshaw–Curtis quadrature when a derivative has bounded variation** (Trefethen, Theorem 19.4,
(19.9)). Let `f` take values in a real normed space with the Radon–Nikodým property, let
`f, f', …, f^(ν-1)`, `ν ≥ 1`, be absolutely continuous on `[-1, 1]`, and let `f^(ν)` agree almost
everywhere on `[-1, 1]` with a function `g` of finite variation `V` there. Then for `n > ν` the
error of the `(n + 1)`-point Clenshaw–Curtis rule on `f` is at most `(32/15) V / (π ν (n - ν)^ν)`.
-/
theorem norm_integral_sub_sum_ccWeight_smul_le_of_boundedVariation {n : ℕ} (hn : ν < n) :
    ‖(∫ t in (-1 : ℝ)..1, f t) - ∑ j, ccWeight n j • f (ccNode n j)‖ ≤
      32 / 15 * (eVariationOn g (Icc (-1) 1)).toReal / (π * ν * ((n : ℝ) - ν) ^ ν) :=
  norm_integral_sub_sum_smul_le_of_boundedVariation hE hν hac hg hV hn (ccNode_mem_Icc n)
    (fun j ↦ (ccWeight_pos n j).le)
    (fun _ hk ↦ (integral_eq_sum_ccWeight_mul (by simpa using hk)).symm)
    fun _ hk ↦ sum_ccWeight_mul_eval_T_of_odd (by omega) hk

end BoundedVariation

/-- For `f = |t|`, with `ν = 1` and `V = 2`, the error is at most `(64/15) / (π (n - 1))`. -/
example {n : ℕ} (hn : 1 < n) :
    |(∫ t in (-1 : ℝ)..1, |t|) - ∑ j, ccWeight n j * (|ccNode n j|)| ≤
      32 / 15 * 2 / (π * (n - 1)) := by
  simpa using
    norm_integral_sub_sum_ccWeight_smul_le_of_boundedVariation
      (g := fun t ↦ (SignType.sign t : ℝ)) (hasRNP_rclike ℝ) one_ne_zero
      (fun j hj ↦ by simpa [Nat.lt_one_iff.1 hj] using absolutelyContinuousOnInterval_abs (-1) 1)
      (by simpa only [iteratedDerivWithin_one] using derivWithin_abs_ae (-1) 1)
      (by simp [BoundedVariationOn]) hn

end TauCeti
