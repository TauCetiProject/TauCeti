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
condition on the exponents cannot be relaxed: on a nonzero space, if `q - 1 > e^(2t) (p - 1)`,
then no constant bounds `‖P_t f‖_q` by `‖f‖_p`, at any real time `t`.

The witnesses are the exponentials `f x = exp (c ⟪v, x⟫)` of linear functions. For `t ≥ 0` the
semigroup maps such a function to a constant multiple of another one,
`P_t f x = exp (c e^(-t) ⟪v, x⟫ + (1 - e^(-2t)) c² ‖v‖² / 2)`, and `‖f‖_p = exp (p c² ‖v‖² / 2)`.
For a unit vector `v` the logarithm of `‖P_t f‖_q / ‖f‖_p` is therefore
`(c² / 2) ((q - 1) e^(-2t) - (p - 1))`, which tends to infinity with `c`. For `t < 0` the
semigroup is the rescaling `f ↦ f (e^(-t) • ·)`, and the logarithm of the ratio is
`(c² / 2) (q e^(-2t) - p)`, which is again positive.

## Main statements

* `TauCeti.Probability.ouSemigroup_exp_mul_inner`: for `t ≥ 0` the semigroup maps
  `exp (c ⟪v, ·⟫)` to `exp (c e^(-t) ⟪v, ·⟫ + (1 - e^(-2t)) c² ‖v‖² / 2)`.
* `TauCeti.Probability.exists_eLpNorm_ouSemigroup_gt_of_pos`: for `0 < q` and
  `e^(2t) (p - 1) < q - 1`, no constant bounds `‖P_t f‖_q` by `‖f‖_p`.
* `TauCeti.Probability.exists_eLpNorm_ouSemigroup_gt`: the same for `p ≥ 1`, the range of
  Nelson's theorem, where the positivity of `q` follows from the condition.

## References

* R. van Handel, *Probability in High Dimension*, APC 550 lecture notes, Princeton University
  (2016), Theorem 8.9 and Example 8.13 (Nelson's theorem for the Ornstein–Uhlenbeck semigroup).
* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press (2014),
  Theorem 11.23.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι]

/-- For `t ≥ 0` the Ornstein–Uhlenbeck semigroup maps the exponential `exp (c ⟪v, ·⟫)` of a
linear function to `exp (c e^(-t) ⟪v, ·⟫ + (1 - e^(-2t)) c² ‖v‖² / 2)`. -/
theorem ouSemigroup_exp_mul_inner {t : ℝ} (ht : 0 ≤ t) (c : ℝ) (v x : EuclideanSpace ℝ ι) :
    ouSemigroup t (fun y ↦ Real.exp (c * ⟪v, y⟫)) x =
      Real.exp (c * Real.exp (-t) * ⟪v, x⟫ + (1 - Real.exp (-2 * t)) * c ^ 2 * ‖v‖ ^ 2 / 2) := by
  have hσ : √(1 - Real.exp (-2 * t)) ^ 2 = 1 - Real.exp (-2 * t) :=
    Real.sq_sqrt (sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith)))
  rw [ouSemigroup_eq_integral_stdGaussian]
  set σ := √(1 - Real.exp (-2 * t))
  have hsplit (z : EuclideanSpace ℝ ι) :
      Real.exp (c * ⟪v, Real.exp (-t) • x + σ • z⟫) =
        Real.exp (c * Real.exp (-t) * ⟪v, x⟫) * Real.exp (c * σ * ⟪v, z⟫) := by
    rw [← Real.exp_add, inner_add_right, inner_smul_right, inner_smul_right]
    ring_nf
  simp_rw [hsplit]
  rw [integral_const_mul, integral_exp_mul_inner_stdGaussian, ← Real.exp_add, mul_pow, hσ]
  ring_nf

/-- A constant cannot dominate an exponential of a quadratic with larger leading coefficient:
if `a < b`, then `C exp (a c²) < exp (b c²)` for some `c`. -/
private theorem exists_mul_exp_lt_exp (C : ℝ) {a b : ℝ} (hab : a < b) :
    ∃ c : ℝ, C * Real.exp (a * c ^ 2) < Real.exp (b * c ^ 2) := by
  refine ⟨√((|C| + 1) / (b - a)), ?_⟩
  have hc : (b - a) * √((|C| + 1) / (b - a)) ^ 2 = |C| + 1 := by
    rw [Real.sq_sqrt (by have := abs_nonneg C; positivity)]
    field_simp [(sub_pos.2 hab).ne']
  set s := √((|C| + 1) / (b - a)) ^ 2
  have hlt : C < Real.exp ((b - a) * s) := by
    rw [hc]
    linarith [le_abs_self C, Real.add_one_le_exp (|C| + 1)]
  calc C * Real.exp (a * s) < Real.exp ((b - a) * s) * Real.exp (a * s) :=
        mul_lt_mul_of_pos_right hlt (Real.exp_pos _)
    _ = Real.exp (b * s) := by rw [← Real.exp_add]; ring_nf

/-- The `L^r` norm under the standard Gaussian of `exp (a ⟪v, ·⟫)` for a unit vector `v` and
`r > 0` is `exp (r a² / 2)`. -/
private theorem eLpNorm_exp_mul_inner_of_norm_eq_one {v : EuclideanSpace ℝ ι} (hv : ‖v‖ = 1)
    (a : ℝ) {r : ℝ} (hr : 0 < r) :
    eLpNorm (fun y ↦ Real.exp (a * ⟪v, y⟫)) (ENNReal.ofReal r)
        (stdGaussian (EuclideanSpace ℝ ι)) =
      ENNReal.ofReal (Real.exp (r / 2 * a ^ 2)) := by
  rw [eLpNorm_exp_mul_inner_stdGaussian v a (by simpa using hr) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hr.le, hv]
  ring_nf

/-- For a unit vector `v`, the `L^q` norm of `P_t exp (c ⟪v, ·⟫)` is `exp (B c²)` for a
coefficient `B` independent of `c`, which exceeds `p / 2` when `e^(2t) (p - 1) < q - 1`. -/
private theorem exists_eLpNorm_ouSemigroup_exp_mul_inner {v : EuclideanSpace ℝ ι}
    (hv : ‖v‖ = 1) {t p q : ℝ} (hq : 0 < q) (hpq : Real.exp (2 * t) * (p - 1) < q - 1) :
    ∃ B : ℝ, p / 2 < B ∧ ∀ c : ℝ,
      eLpNorm (ouSemigroup t fun y ↦ Real.exp (c * ⟪v, y⟫)) (ENNReal.ofReal q)
          (stdGaussian (EuclideanSpace ℝ ι)) =
        ENNReal.ofReal (Real.exp (B * c ^ 2)) := by
  have hρ : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
    rw [← Real.exp_natCast_mul]; ring_nf
  -- Multiplying the hypothesis by `e^(-2t)` gives `p - 1 < (q - 1) e^(-2t)`.
  have hpq' : p - 1 < (q - 1) * Real.exp (-2 * t) := by
    have h := mul_lt_mul_of_pos_right hpq (Real.exp_pos (-2 * t))
    rwa [mul_right_comm, ← Real.exp_add, show 2 * t + -2 * t = 0 by ring, Real.exp_zero,
      one_mul] at h
  rcases le_or_gt 0 t with ht | ht
  · refine ⟨(1 - Real.exp (-2 * t) + q * Real.exp (-2 * t)) / 2, by linarith, fun c ↦ ?_⟩
    have hfun : ouSemigroup t (fun y ↦ Real.exp (c * ⟪v, y⟫)) =
        Real.exp ((1 - Real.exp (-2 * t)) * c ^ 2 / 2) •
          fun y ↦ Real.exp (c * Real.exp (-t) * ⟪v, y⟫) := by
      ext y
      rw [ouSemigroup_exp_mul_inner ht, Pi.smul_apply, smul_eq_mul, ← Real.exp_add, hv]
      ring_nf
    rw [hfun, eLpNorm_const_smul, eLpNorm_exp_mul_inner_of_norm_eq_one hv _ hq,
      Real.eNorm_eq_ofReal (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add, mul_pow, hρ]
    ring_nf
  · -- For `t < 0` the semigroup is the rescaling by `e^(-t) > 1`.
    have h1 : 1 < Real.exp (-2 * t) := Real.one_lt_exp_iff.2 (by linarith)
    refine ⟨q * Real.exp (-2 * t) / 2, by nlinarith, fun c ↦ ?_⟩
    have hfun : ouSemigroup t (fun y ↦ Real.exp (c * ⟪v, y⟫)) =
        fun y ↦ Real.exp (c * Real.exp (-t) * ⟪v, y⟫) := by
      ext y
      rw [ouSemigroup_of_nonpos ht.le, inner_smul_right, mul_assoc]
    rw [hfun, eLpNorm_exp_mul_inner_of_norm_eq_one hv _ hq, mul_pow, hρ]
    ring_nf

/-- The exponent in Nelson's hypercontractivity theorem cannot be improved: on a nonzero space,
if `0 < q` and `e^(2t) (p - 1) < q - 1`, then for every constant `C` some `f` in `L^p(γ)` has
`C ‖f‖_p < ‖P_t f‖_q`. This holds at every real time `t`; for `p ≤ 0` the exponent
`ENNReal.ofReal p` is `0` and `‖f‖_p = 0`. -/
theorem exists_eLpNorm_ouSemigroup_gt_of_pos [Nonempty ι] {t p q : ℝ} (hq : 0 < q)
    (hpq : Real.exp (2 * t) * (p - 1) < q - 1) (C : ℝ≥0) :
    ∃ f : EuclideanSpace ℝ ι → ℝ,
      MemLp f (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
        C * eLpNorm f (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) <
          eLpNorm (ouSemigroup t f) (ENNReal.ofReal q) (stdGaussian (EuclideanSpace ℝ ι)) := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  set v : EuclideanSpace ℝ ι := EuclideanSpace.single i 1
  have hv : ‖v‖ = 1 := by simp [v]
  obtain ⟨B, hB, hPt⟩ := exists_eLpNorm_ouSemigroup_exp_mul_inner hv hq hpq
  obtain ⟨c, hc⟩ := exists_mul_exp_lt_exp C hB
  refine ⟨fun y ↦ Real.exp (c * ⟪v, y⟫), ?_⟩
  rcases le_or_gt p 0 with hp | hp
  · -- For `p ≤ 0` the exponent is `0`, and `‖f‖_0 = 0` under a probability measure.
    have hm : AEStronglyMeasurable (fun y ↦ Real.exp (c * ⟪v, y⟫))
        (stdGaussian (EuclideanSpace ℝ ι)) := by fun_prop
    rw [ENNReal.ofReal_of_nonpos hp, eLpNorm_exponent_zero hm, mul_zero, hPt c]
    exact ⟨memLp_zero_iff.2 ⟨hm, measure_lt_top _ _⟩, ENNReal.ofReal_pos.2 (Real.exp_pos _)⟩
  refine ⟨?_, ?_⟩
  · rw [memLp_iff_eLpNorm_of_ne_zero (by simpa using hp),
      eLpNorm_exp_mul_inner_of_norm_eq_one hv c hp]
    exact ENNReal.ofReal_lt_top
  · rw [eLpNorm_exp_mul_inner_of_norm_eq_one hv c hp, hPt c, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul C.coe_nonneg]
    exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).2 hc

/-- The exponent in Nelson's hypercontractivity theorem cannot be improved: on a nonzero space,
if `p ≥ 1` and `e^(2t) (p - 1) < q - 1`, then for every constant `C` some `f` in `L^p(γ)` has
`C ‖f‖_p < ‖P_t f‖_q`. This holds at every real time `t`. -/
theorem exists_eLpNorm_ouSemigroup_gt [Nonempty ι] {t p q : ℝ} (hp : 1 ≤ p)
    (hpq : Real.exp (2 * t) * (p - 1) < q - 1) (C : ℝ≥0) :
    ∃ f : EuclideanSpace ℝ ι → ℝ,
      MemLp f (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
        C * eLpNorm f (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) <
          eLpNorm (ouSemigroup t f) (ENNReal.ofReal q) (stdGaussian (EuclideanSpace ℝ ι)) :=
  exists_eLpNorm_ouSemigroup_gt_of_pos (by nlinarith [Real.exp_pos (2 * t)]) hpq C

end TauCeti.Probability
