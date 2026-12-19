/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.OrnsteinUhlenbeck.Basic
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Nelson's exponent for the Ornstein–Uhlenbeck semigroup cannot be improved

Nelson's hypercontractivity theorem bounds `‖P_t f‖_q` by `‖f‖_p` in `L^p` of the standard
Gaussian law `γ` when `t ≥ 0`, `p ≥ 1` and `q - 1 ≤ e^(2t) (p - 1)`. This file shows that the
condition on the exponents cannot be relaxed: on a positive-dimensional Euclidean space, if
`p ≥ 1` and `q - 1 > e^(2t) (p - 1)`, then no constant bounds `‖P_t f‖_q` by `‖f‖_p`, at any real
time `t`.

The witnesses are the exponentials `f x = exp (c ⟪v, x⟫)` of linear functions along a unit
vector `v`. For exponents `p, q > 0` their norms are explicit,
`‖f‖_p = exp (p c² / 2)` and `‖P_t f‖_q = exp ((max (1 - e^(-2t)) 0 + q e^(-2t)) c² / 2)`, so
the logarithm of `‖P_t f‖_q / ‖f‖_p` is `c²` times the coefficient
`(max (1 - e^(-2t)) 0 + q e^(-2t) - p) / 2`. The condition `q - 1 > e^(2t) (p - 1)` makes this
coefficient positive, so the ratio tends to infinity with `c`.

## Main statements

* `TauCeti.Probability.exists_eLpNorm_ouSemigroup_gt`: on a positive-dimensional Euclidean space,
  for `p ≥ 1` and `e^(2t) (p - 1) < q - 1`, no constant bounds `‖P_t f‖_q` by `‖f‖_p`.

## References

* R. van Handel, *Probability in High Dimension*, APC 550 lecture notes, Princeton University
  (2016), Theorem 8.9 and Example 8.13 (Nelson's theorem for the Ornstein–Uhlenbeck semigroup).
* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press (2014),
  Theorem 11.23.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι]

/-- The exponent in Nelson's hypercontractivity theorem cannot be improved: on a
positive-dimensional Euclidean space, if `p ≥ 1` and `e^(2t) (p - 1) < q - 1`, then for every
constant `C` some `f` in `L^p(γ)` has `C ‖f‖_p < ‖P_t f‖_q`. This holds at every real time `t`. -/
theorem exists_eLpNorm_ouSemigroup_gt [Nonempty ι] {t p q : ℝ} (hp : 1 ≤ p)
    (hpq : Real.exp (2 * t) * (p - 1) < q - 1) (C : ℝ≥0) :
    ∃ f : EuclideanSpace ℝ ι → ℝ,
      MemLp f (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
        C * eLpNorm f (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) <
          eLpNorm (ouSemigroup t f) (ENNReal.ofReal q) (stdGaussian (EuclideanSpace ℝ ι)) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by nlinarith [Real.exp_pos (2 * t)]
  obtain ⟨v, hv⟩ := exists_norm_eq (EuclideanSpace ℝ ι) zero_le_one
  have hexp : Real.exp (2 * t) * Real.exp (-2 * t) = 1 := by
    rw [← Real.exp_add]
    simp
  -- Multiplying the hypothesis by `e^(-2t)` gives `p - 1 < (q - 1) e^(-2t)`.
  have hpq' : p - 1 < (q - 1) * Real.exp (-2 * t) := by
    have h := mul_lt_mul_of_pos_right hpq (Real.exp_pos (-2 * t))
    rwa [mul_right_comm, hexp, one_mul] at h
  -- The coefficient of `c²` in the logarithm of `‖P_t f‖_q` exceeds that of `‖f‖_p`.
  set B := (max (1 - Real.exp (-2 * t)) 0 + q * Real.exp (-2 * t)) / 2 with hBdef
  have hB : 0 < B - p / 2 := by
    rw [hBdef]
    linarith [le_max_left (1 - Real.exp (-2 * t)) 0]
  have hgrow : Tendsto (fun c : ℝ ↦ Real.exp ((B - p / 2) * c ^ 2)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_const_mul_pow_atTop two_ne_zero hB)
  obtain ⟨c, hc⟩ := (hgrow.eventually_gt_atTop (C : ℝ)).exists
  have hfp : eLpNorm (fun y ↦ Real.exp (c * ⟪v, y⟫)) (ENNReal.ofReal p)
      (stdGaussian (EuclideanSpace ℝ ι)) = .ofReal (Real.exp (p / 2 * c ^ 2)) := by
    rw [eLpNorm_exp_mul_inner_stdGaussian v c (by simpa using hp0) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le, hv]
    ring_nf
  have hPq : eLpNorm (ouSemigroup t fun y ↦ Real.exp (c * ⟪v, y⟫)) (ENNReal.ofReal q)
      (stdGaussian (EuclideanSpace ℝ ι)) = .ofReal (Real.exp (B * c ^ 2)) := by
    rw [eLpNorm_ouSemigroup_exp_mul_inner t c v (by simpa using hq0) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hq0.le, hv, hBdef]
    ring_nf
  refine ⟨fun y ↦ Real.exp (c * ⟪v, y⟫), ?_, ?_⟩
  · rw [memLp_iff_eLpNorm_of_ne_zero (by simpa using hp0), hfp]
    exact ENNReal.ofReal_lt_top
  · rw [hfp, hPq, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
      ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)]
    calc (C : ℝ) * Real.exp (p / 2 * c ^ 2)
        < Real.exp ((B - p / 2) * c ^ 2) * Real.exp (p / 2 * c ^ 2) :=
          mul_lt_mul_of_pos_right hc (Real.exp_pos _)
      _ = Real.exp (B * c ^ 2) := by rw [← Real.exp_add]; ring_nf

end TauCeti.Probability
