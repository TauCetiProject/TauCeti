/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import TauCeti.Analysis.ODE.Jost.Volterra
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Algebra.Order.Group.Bounds
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.RealParameter
import TauCeti.Analysis.SpecialFunctions.Exp.Decay
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Exp
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam
import TauCeti.MeasureTheory.Function.L1Space.FirstMoment
import TauCeti.MeasureTheory.Integral.IntegralEqImproper.AbsolutelyContinuous

/-!
# The Jost solutions of the Schrödinger equation on the line

For a potential `q : ℝ → ℂ` with `∫_a^∞ (1 + |x|) ‖q(x)‖ dx < ∞` for every `a`, and `Im k ≥ 0`, this
file defines the Jost solution `f₊(x, k) = e^{ikx} m₊(x, k)` of

  `-f'' + q f = k² f`,

where `m₊` is the solution, bounded on right half-lines, of the Volterra equation
`TauCeti.IsJostVolterra`. The function `f₊` is continuously differentiable, `f₊'` is absolutely
continuous on compact intervals, and the equation holds almost everywhere, which is the sense in
which a potential that is merely locally integrable admits solutions. At `+∞`,
`e^{-ikx} f₊(x, k) → 1` and `e^{-ikx} f₊'(x, k) → ik`.

The Jost solution `f₋(x, k) = e^{-ikx} m₋(x, k)`, normalized at `-∞`, is the reflection of the
solution `f₊` of the reflected potential. Its theory needs `∫_{-∞}^a (1 + |x|) ‖q(x)‖ dx < ∞` for
every `a`, and no condition at `+∞`; that of `f₊` needs no condition at `-∞`.

The functions are defined for all `q` and `k`, but the results below on `m₊` and `f₊` hold for
`Im k ≥ 0` and `(1 + |x|) q(x)` integrable on every right half-line, and those on `m₋` and `f₋` for
`Im k ≥ 0` and `(1 + |x|) q(x)` integrable on every left half-line, unless they are stated without
these hypotheses.

## Main definitions and results

* `TauCeti.modifiedJostPlus`, `TauCeti.modifiedJostMinus`: the functions `m₊` and `m₋`, with
  `TauCeti.isJostVolterra_modifiedJostPlus`, `TauCeti.isJostVolterraLeft_modifiedJostMinus` and the
  uniqueness statements `TauCeti.IsJostVolterra.eq_modifiedJostPlus`,
  `TauCeti.IsJostVolterraLeft.eq_modifiedJostMinus`.
* `TauCeti.jostPlus`, `TauCeti.jostMinus`: the Jost solutions `f₊` and `f₋`.
* `TauCeti.ae_hasDerivAt_deriv_jostPlus`, `TauCeti.ae_hasDerivAt_deriv_jostMinus`: the differential
  equation, with `TauCeti.absolutelyContinuousOnInterval_deriv_jostPlus` and its counterpart for
  `f₋`.
* `TauCeti.tendsto_exp_mul_jostPlus`, `TauCeti.tendsto_exp_mul_deriv_jostPlus`, and their
  counterparts for `f₋`: the normalization at infinity.
* `TauCeti.jostPlus_neg_conj`, `TauCeti.jostMinus_neg_conj`: for a real potential
  `f_±(x, -conj k) = conj (f_±(x, k))`.

## References

* L. D. Faddeev, *Properties of the S-matrix of the one-dimensional Schrödinger equation*,
  Trudy Mat. Inst. Steklov 73 (1964), 314–336, (1.5)–(1.8).
* P. Deift and E. Trubowitz, *Inverse scattering on the line*, Comm. Pure Appl. Math. 32 (1979),
  121–251, Lemma 2.1 and Remarks 1–2, pp. 130–131.
-/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate ComplexOrder Topology

noncomputable section

namespace TauCeti

variable {q m : ℝ → ℂ} {k : ℂ}

/-! ### The normalized functions `m₊` and `m₋` -/

/-- The function `m₊(x, k) = e^{-ikx} f₊(x, k)`: the solution, bounded on every right half-line, of
the Volterra equation `m(x) = 1 + ∫_x^∞ D_k(y - x) q(y) m(y) dy`. For `Im k ≥ 0` and
`(1 + |x|) q(x)` integrable on every right half-line it exists and is unique, by
`TauCeti.existsUnique_isJostVolterra`. Outside these hypotheses existence and uniqueness are not
guaranteed: the definition chooses one such solution if there is any, and an arbitrary function
otherwise. -/
def modifiedJostPlus (q : ℝ → ℂ) (k : ℂ) : ℝ → ℂ :=
  Classical.epsilon fun m ↦ IsJostVolterra q k m ∧ ∀ a, BddAbove ((fun x ↦ ‖m x‖) '' Ici a)

/-- The function `m₋(x, k) = e^{ikx} f₋(x, k)`, defined as the reflection of `m₊` for the reflected
potential. For `Im k ≥ 0` and `(1 + |x|) q(x)` integrable on every left half-line it is the
solution, bounded on every left half-line, of `m(x) = 1 + ∫_{-∞}^x D_k(x - y) q(y) m(y) dy`; see
`TauCeti.isJostVolterraLeft_modifiedJostMinus` and
`TauCeti.IsJostVolterraLeft.eq_modifiedJostMinus`. -/
def modifiedJostMinus (q : ℝ → ℂ) (k : ℂ) (x : ℝ) : ℂ :=
  modifiedJostPlus (fun y ↦ q (-y)) k (-x)

/-- `m₋` is the reflection of `m₊` for the reflected potential. -/
theorem modifiedJostMinus_apply (q : ℝ → ℂ) (k : ℂ) (x : ℝ) :
    modifiedJostMinus q k x = modifiedJostPlus (fun y ↦ q (-y)) k (-x) := (rfl)

private theorem modifiedJostPlus_spec (hk : 0 ≤ k.im)
    (hq : ∀ a, IntegrableOn (fun x ↦ (1 + |x|) • q x) (Ioi a)) :
    IsJostVolterra q k (modifiedJostPlus q k) ∧
      ∀ a, BddAbove ((fun x ↦ ‖modifiedJostPlus q k x‖) '' Ici a) :=
  Classical.epsilon_spec (existsUnique_isJostVolterra hk hq).exists

/-- For `Im k ≥ 0` and `(1 + |x|) q(x)` integrable on every right half-line, `m₊` solves its
Volterra equation. -/
theorem isJostVolterra_modifiedJostPlus (hk : 0 ≤ k.im)
    (hq : ∀ a, IntegrableOn (fun x ↦ (1 + |x|) • q x) (Ioi a)) :
    IsJostVolterra q k (modifiedJostPlus q k) :=
  (modifiedJostPlus_spec hk hq).1

/-- `m₊` is bounded on every right half-line. -/
theorem bddAbove_norm_modifiedJostPlus (hk : 0 ≤ k.im)
    (hq : ∀ a, IntegrableOn (fun x ↦ (1 + |x|) • q x) (Ioi a)) (a : ℝ) :
    BddAbove ((fun x ↦ ‖modifiedJostPlus q k x‖) '' Ici a) :=
  (modifiedJostPlus_spec hk hq).2 a

/-- Every solution of the Volterra equation bounded on right half-lines is `m₊`. -/
theorem IsJostVolterra.eq_modifiedJostPlus (hm : IsJostVolterra q k m) (hk : 0 ≤ k.im)
    (hq : ∀ a, IntegrableOn (fun x ↦ (1 + |x|) • q x) (Ioi a))
    (hb : ∀ a, BddAbove ((fun x ↦ ‖m x‖) '' Ici a)) : m = modifiedJostPlus q k :=
  hm.unique hk hq hb (isJostVolterra_modifiedJostPlus hk hq) (bddAbove_norm_modifiedJostPlus hk hq)

/-- For `Im k ≥ 0` and `(1 + |x|) q(x)` integrable on every left half-line, `m₋` solves its Volterra
equation. -/
theorem isJostVolterraLeft_modifiedJostMinus (hk : 0 ≤ k.im)
    (hq : ∀ a, IntegrableOn (fun x ↦ (1 + |x|) • q x) (Iio a)) :
    IsJostVolterraLeft q k (modifiedJostMinus q k) := by
  rw [isJostVolterraLeft_iff_comp_neg]
  simpa [modifiedJostMinus_apply] using
    isJostVolterra_modifiedJostPlus hk (integrableOn_moment_comp_neg_iff.2 hq)

/-- `m₋` is bounded on every left half-line. -/
theorem bddAbove_norm_modifiedJostMinus (hk : 0 ≤ k.im)
    (hq : ∀ a, IntegrableOn (fun x ↦ (1 + |x|) • q x) (Iio a)) (a : ℝ) :
    BddAbove ((fun x ↦ ‖modifiedJostMinus q k x‖) '' Iic a) := by
  refine forall_bddAbove_image_comp_neg_Ici_iff.1 (fun b ↦ ?_) a
  simpa [modifiedJostMinus_apply] using
    bddAbove_norm_modifiedJostPlus hk (integrableOn_moment_comp_neg_iff.2 hq) b

/-- Every solution of the mirror Volterra equation bounded on left half-lines is `m₋`. -/
theorem IsJostVolterraLeft.eq_modifiedJostMinus (hm : IsJostVolterraLeft q k m) (hk : 0 ≤ k.im)
    (hq : ∀ a, IntegrableOn (fun x ↦ (1 + |x|) • q x) (Iio a))
    (hb : ∀ a, BddAbove ((fun x ↦ ‖m x‖) '' Iic a)) : m = modifiedJostMinus q k :=
  (existsUnique_isJostVolterraLeft hk hq).unique ⟨hm, hb⟩
    ⟨isJostVolterraLeft_modifiedJostMinus hk hq, bddAbove_norm_modifiedJostMinus hk hq⟩

/-- Conjugating the potential and reflecting `k` in the imaginary axis conjugates `m₊`. -/
theorem modifiedJostPlus_conj_neg_conj (hk : 0 ≤ k.im)
    (hq : ∀ a, IntegrableOn (fun x ↦ (1 + |x|) • q x) (Ioi a)) (x : ℝ) :
    modifiedJostPlus (fun y ↦ conj (q y)) (-conj k) x = conj (modifiedJostPlus q k x) := by
  refine (congrFun ((isJostVolterra_modifiedJostPlus hk hq).conj.eq_modifiedJostPlus (by simpa)
    (fun a ↦ ?_) fun a ↦ ?_) x).symm
  · refine (Complex.conjLIE.integrable_comp_iff.2 (hq a)).congr (ae_of_all _ fun y ↦ ?_)
    simp
  · simpa using bddAbove_norm_modifiedJostPlus hk hq a

/-- Conjugating the potential and reflecting `k` in the imaginary axis conjugates `m₋`. -/
theorem modifiedJostMinus_conj_neg_conj (hk : 0 ≤ k.im)
    (hq : ∀ a, IntegrableOn (fun x ↦ (1 + |x|) • q x) (Iio a)) (x : ℝ) :
    modifiedJostMinus (fun y ↦ conj (q y)) (-conj k) x = conj (modifiedJostMinus q k x) :=
  modifiedJostPlus_conj_neg_conj hk (integrableOn_moment_comp_neg_iff.2 hq) (-x)

/-- For the zero potential `m₊ = 1`, for every `k`. -/
@[simp]
theorem modifiedJostPlus_zero (k : ℂ) : modifiedJostPlus 0 k = 1 :=
  isJostVolterra_zero.1 (Classical.epsilon_spec
    (p := fun m ↦ IsJostVolterra 0 k m ∧ ∀ a, BddAbove ((fun x ↦ ‖m x‖) '' Ici a))
    ⟨1, isJostVolterra_zero.2 rfl, fun a ↦ ⟨1, by simp [upperBounds]⟩⟩).1

/-- For the zero potential `m₋ = 1`, for every `k`. -/
@[simp]
theorem modifiedJostMinus_zero (k : ℂ) : modifiedJostMinus 0 k = 1 := by
  funext x
  rw [modifiedJostMinus_apply]
  exact congrFun (modifiedJostPlus_zero k) (-x)

/-! ### The Jost solutions -/

/-- The function `f₊(x, k) = e^{ikx} m₊(x, k)`. For `Im k ≥ 0` and `(1 + |x|) q(x)` integrable on
every right half-line it is the Jost solution of `-f'' + q f = k² f` that behaves like `e^{ikx}` at
`+∞`; see `TauCeti.ae_hasDerivAt_deriv_jostPlus` and `TauCeti.tendsto_exp_mul_jostPlus`. -/
def jostPlus (q : ℝ → ℂ) (k : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * k * x) * modifiedJostPlus q k x

/-- The function `f₋(x, k) = e^{-ikx} m₋(x, k)`. For `Im k ≥ 0` and `(1 + |x|) q(x)` integrable on
every left half-line it is the Jost solution of `-f'' + q f = k² f` that behaves like `e^{-ikx}` at
`-∞`; see `TauCeti.ae_hasDerivAt_deriv_jostMinus` and `TauCeti.tendsto_exp_mul_jostMinus`. -/
def jostMinus (q : ℝ → ℂ) (k : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (-(Complex.I * k * x)) * modifiedJostMinus q k x

/-- The defining formula for `f₊`. -/
theorem jostPlus_apply (q : ℝ → ℂ) (k : ℂ) (x : ℝ) :
    jostPlus q k x = Complex.exp (Complex.I * k * x) * modifiedJostPlus q k x := (rfl)

/-- The defining formula for `f₋`. -/
theorem jostMinus_apply (q : ℝ → ℂ) (k : ℂ) (x : ℝ) :
    jostMinus q k x = Complex.exp (-(Complex.I * k * x)) * modifiedJostMinus q k x := (rfl)

/-- `f₋` is the reflection of `f₊` for the reflected potential. -/
theorem jostMinus_eq_jostPlus_neg (q : ℝ → ℂ) (k : ℂ) (x : ℝ) :
    jostMinus q k x = jostPlus (fun y ↦ q (-y)) k (-x) := by
  simp [jostMinus_apply, jostPlus_apply, modifiedJostMinus_apply]

/-- For the zero potential `f₊(x, k) = e^{ikx}`. -/
@[simp]
theorem jostPlus_zero (k : ℂ) (x : ℝ) :
    jostPlus 0 k x = Complex.exp (Complex.I * k * x) := by
  simp [jostPlus_apply]

/-- For the zero potential `f₋(x, k) = e^{-ikx}`. -/
@[simp]
theorem jostMinus_zero (k : ℂ) (x : ℝ) :
    jostMinus 0 k x = Complex.exp (-(Complex.I * k * x)) := by
  simp [jostMinus_apply]

/-- For a real potential, reflecting `k` in the imaginary axis conjugates `f₊`. -/
theorem jostPlus_neg_conj (hk : 0 ≤ k.im)
    (hq : ∀ a, IntegrableOn (fun x ↦ (1 + |x|) • q x) (Ioi a)) (hreal : ∀ x, conj (q x) = q x)
    (x : ℝ) : jostPlus q (-conj k) x = conj (jostPlus q k x) := by
  have h := modifiedJostPlus_conj_neg_conj hk hq x
  simp only [hreal] at h
  simp [jostPlus_apply, h, ← Complex.exp_conj]

/-- For a real potential, reflecting `k` in the imaginary axis conjugates `f₋`. -/
theorem jostMinus_neg_conj (hk : 0 ≤ k.im)
    (hq : ∀ a, IntegrableOn (fun x ↦ (1 + |x|) • q x) (Iio a)) (hreal : ∀ x, conj (q x) = q x)
    (x : ℝ) : jostMinus q (-conj k) x = conj (jostMinus q k x) := by
  simp only [jostMinus_eq_jostPlus_neg]
  exact jostPlus_neg_conj hk (integrableOn_moment_comp_neg_iff.2 hq) (fun x ↦ hreal _) _

/-! ### The differential equation -/

/-- The integrand `e^{2iky} q(y) m₊(y)` of the derivative of `f₊` is integrable on right
half-lines. -/
private theorem integrableOn_exp_mul_modifiedJostPlus (hk : 0 ≤ k.im)
    (hq : ∀ a, IntegrableOn (fun x ↦ (1 + |x|) • q x) (Ioi a)) (a : ℝ) :
    IntegrableOn (fun y : ℝ ↦ Complex.exp (2 * Complex.I * k * y) * (q y * modifiedJostPlus q k y))
      (Ioi a) := by
  refine ((isJostVolterra_modifiedJostPlus hk hq).integrableOn_mul hq
    (bddAbove_norm_modifiedJostPlus hk hq) a).bdd_mul
    (c := ‖Complex.exp (2 * Complex.I * k * a)‖) (by fun_prop)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun y (hy : a < y) ↦ ?_)
  have h : Complex.exp (2 * Complex.I * k * y) =
      Complex.exp (2 * Complex.I * k * a) * Complex.exp (2 * Complex.I * k * (y - a : ℝ)) := by
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  rw [h, norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  rw [mul_assoc (2 * Complex.I), mul_comm k]
  exact Complex.norm_exp_mul_I_mul_ofReal_mul_le_one zero_le_two (sub_nonneg.2 hy.le) hk

/-- The derivative of `f₊` is `e^{ikx} (ik m₊(x) + m₊'(x))`. -/
theorem hasDerivAt_jostPlus (hk : 0 ≤ k.im)
    (hq : ∀ a, IntegrableOn (fun x ↦ (1 + |x|) • q x) (Ioi a)) (x : ℝ) :
    HasDerivAt (jostPlus q k) (Complex.exp (Complex.I * k * x) *
      (Complex.I * k * modifiedJostPlus q k x + deriv (modifiedJostPlus q k) x)) x := by
  have hm := ((isJostVolterra_modifiedJostPlus hk hq).hasDerivAt hk hq
    (bddAbove_norm_modifiedJostPlus hk hq) x).differentiableAt.hasDerivAt
  exact ((Complex.hasDerivAt_exp_mul_ofReal (Complex.I * k) x).mul hm).congr_deriv (by ring)

/-- The derivative of `f₊`, in terms of a tail integral with integrand independent of `x`. -/
private theorem deriv_jostPlus (hk : 0 ≤ k.im)
    (hq : ∀ a, IntegrableOn (fun x ↦ (1 + |x|) • q x) (Ioi a)) :
    deriv (jostPlus q k) = fun x : ℝ ↦ Complex.I * k * jostPlus q k x -
      Complex.exp (-(Complex.I * k * x)) * ∫ y : ℝ in Ioi x,
        Complex.exp (2 * Complex.I * k * y) * (q y * modifiedJostPlus q k y) := by
  funext x
  rw [(hasDerivAt_jostPlus hk hq x).deriv, ((isJostVolterra_modifiedJostPlus hk hq).hasDerivAt hk hq
    (bddAbove_norm_modifiedJostPlus hk hq) x).deriv, jostPlus_apply]
  have h : ∫ y in Ioi x,
      Complex.exp (2 * Complex.I * k * (y - x : ℝ)) * q y * modifiedJostPlus q k y =
      Complex.exp (-(2 * Complex.I * k * x)) * ∫ y : ℝ in Ioi x,
        Complex.exp (2 * Complex.I * k * y) * (q y * modifiedJostPlus q k y) := by
    rw [← integral_const_mul]
    congr! 2
    rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add]
    push_cast
    ring_nf
  have he : Complex.exp (Complex.I * k * x) * Complex.exp (-(2 * Complex.I * k * x)) =
      Complex.exp (-(Complex.I * k * x)) := by
    rw [← Complex.exp_add]
    ring_nf
  rw [h, ← he]
  ring

/-- `f₊` is continuously differentiable. -/
theorem contDiff_jostPlus (hk : 0 ≤ k.im)
    (hq : ∀ a, IntegrableOn (fun x ↦ (1 + |x|) • q x) (Ioi a)) : ContDiff ℝ 1 (jostPlus q k) := by
  refine contDiff_one_iff_deriv.2 ⟨fun x ↦ (hasDerivAt_jostPlus hk hq x).differentiableAt, ?_⟩
  rw [deriv_jostPlus hk hq]
  have hf : Continuous (jostPlus q k) :=
    continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_jostPlus hk hq x).continuousAt
  have hT : Continuous fun x ↦ ∫ y : ℝ in Ioi x,
      Complex.exp (2 * Complex.I * k * y) * (q y * modifiedJostPlus q k y) :=
    continuous_iff_continuousAt.2 fun x ↦ ((integrableOn_exp_mul_modifiedJostPlus hk hq
      (x - 1)).continuousOn_Ici_primitive_Ioi).continuousAt
        (Ici_mem_nhds (sub_one_lt x))
  have he : Continuous fun x : ℝ ↦ Complex.exp (-(Complex.I * k * x)) := by fun_prop
  exact (continuous_const.mul hf).sub (he.mul hT)

/-- `f₊'` is absolutely continuous on compact intervals. -/
theorem absolutelyContinuousOnInterval_deriv_jostPlus (hk : 0 ≤ k.im)
    (hq : ∀ a, IntegrableOn (fun x ↦ (1 + |x|) • q x) (Ioi a)) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (deriv (jostPlus q k)) a b := by
  rw [deriv_jostPlus hk hq]
  have he : AbsolutelyContinuousOnInterval
      (fun x : ℝ ↦ Complex.exp (-(Complex.I * k * x))) a b := by
    simpa only [neg_mul] using
      Complex.absolutelyContinuousOnInterval_exp_mul_ofReal (-(Complex.I * k)) a b
  exact (contDiff_const.mul (contDiff_jostPlus hk hq)).contDiffOn.absolutelyContinuousOnInterval.sub
    (he.smul ((integrableOn_exp_mul_modifiedJostPlus hk hq
      (min a b)).absolutelyContinuousOnInterval_integral_Ioi (min_le_left a b)
        (min_le_right a b)))

/-- **The Jost solution solves the Schrödinger equation.** For `Im k ≥ 0` and `(1 + |x|) q(x)`
integrable on every right half-line, the derivative of `f₊` has derivative
`(q(x) - k²) f₊(x)` at almost every `x`, that is `-f₊'' + q f₊ = k² f₊` almost everywhere. -/
theorem ae_hasDerivAt_deriv_jostPlus (hk : 0 ≤ k.im)
    (hq : ∀ a, IntegrableOn (fun x ↦ (1 + |x|) • q x) (Ioi a)) :
    ∀ᵐ x, HasDerivAt (deriv (jostPlus q k)) ((q x - k ^ 2) * jostPlus q k x) x := by
  rw [deriv_jostPlus hk hq]
  filter_upwards [ae_all_iff.2 fun n : ℕ ↦
    (integrableOn_exp_mul_modifiedJostPlus hk hq (-n)).ae_hasDerivAt_integral_Ioi] with x hx'
  obtain ⟨n, hn⟩ := exists_nat_gt (-x)
  have hx := hx' n (neg_lt.1 hn)
  have he : HasDerivAt (fun x : ℝ ↦ Complex.exp (-(Complex.I * k * x)))
      (-(Complex.I * k) * Complex.exp (-(Complex.I * k * x))) x := by
    simpa only [neg_mul] using Complex.hasDerivAt_exp_mul_ofReal (-(Complex.I * k)) x
  have hf := (hasDerivAt_jostPlus hk hq x).differentiableAt.hasDerivAt
  refine ((hf.const_mul (Complex.I * k)).sub (he.mul hx)).congr_deriv ?_
  have h : Complex.exp (-(Complex.I * k * x)) * Complex.exp (2 * Complex.I * k * x) =
      Complex.exp (Complex.I * k * x) := by
    rw [← Complex.exp_add]
    ring_nf
  rw [deriv_jostPlus hk hq]
  beta_reduce
  rw [jostPlus_apply]
  linear_combination q x * modifiedJostPlus q k x * h +
    k ^ 2 * Complex.exp (Complex.I * k * x) * modifiedJostPlus q k x * Complex.I_sq

/-- `f₊` is normalized at `+∞`: `e^{-ikx} f₊(x, k) → 1`. -/
theorem tendsto_exp_mul_jostPlus (hk : 0 ≤ k.im)
    (hq : ∀ a, IntegrableOn (fun x ↦ (1 + |x|) • q x) (Ioi a)) :
    Tendsto (fun x : ℝ ↦ Complex.exp (-(Complex.I * k * x)) * jostPlus q k x) atTop (𝓝 1) := by
  refine ((isJostVolterra_modifiedJostPlus hk hq).tendsto_atTop hk hq
    (bddAbove_norm_modifiedJostPlus hk hq)).congr fun x ↦ ?_
  rw [jostPlus_apply, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

/-- The derivative of `f₊` is normalized at `+∞`: `e^{-ikx} f₊'(x, k) → ik`. -/
theorem tendsto_exp_mul_deriv_jostPlus (hk : 0 ≤ k.im)
    (hq : ∀ a, IntegrableOn (fun x ↦ (1 + |x|) • q x) (Ioi a)) :
    Tendsto (fun x : ℝ ↦ Complex.exp (-(Complex.I * k * x)) * deriv (jostPlus q k) x) atTop
      (𝓝 (Complex.I * k)) := by
  have hm := isJostVolterra_modifiedJostPlus hk hq
  have hb := bddAbove_norm_modifiedJostPlus hk hq
  have h := ((hm.tendsto_atTop hk hq hb).const_mul (Complex.I * k)).add
    (hm.tendsto_deriv_atTop hk hq hb)
  rw [mul_one, add_zero] at h
  refine h.congr fun x ↦ ?_
  rw [(hasDerivAt_jostPlus hk hq x).deriv, ← mul_assoc, ← Complex.exp_add, neg_add_cancel,
    Complex.exp_zero, one_mul]

/-! ### The Jost solution at `-∞` -/

/-- The derivative of `f₋` is the negative of the reflected derivative of `f₊` for the reflected
potential. -/
theorem deriv_jostMinus (q : ℝ → ℂ) (k : ℂ) (x : ℝ) :
    deriv (jostMinus q k) x = -deriv (jostPlus (fun y ↦ q (-y)) k) (-x) := by
  rw [funext (jostMinus_eq_jostPlus_neg q k), deriv_comp_neg]

/-- The derivative of `f₋` is `e^{-ikx} (m₋'(x) - ik m₋(x))`. -/
theorem hasDerivAt_jostMinus (hk : 0 ≤ k.im)
    (hq : ∀ a, IntegrableOn (fun x ↦ (1 + |x|) • q x) (Iio a)) (x : ℝ) :
    HasDerivAt (jostMinus q k) (Complex.exp (-(Complex.I * k * x)) *
      (deriv (modifiedJostMinus q k) x - Complex.I * k * modifiedJostMinus q k x)) x := by
  have h := (hasDerivAt_jostPlus hk (integrableOn_moment_comp_neg_iff.2 hq) (-x)).scomp x
    (hasDerivAt_neg x)
  rw [funext (jostMinus_eq_jostPlus_neg q k), funext (modifiedJostMinus_apply q k), deriv_comp_neg]
  refine h.congr_deriv ?_
  push_cast
  simp only [neg_smul, one_smul, mul_neg]
  ring

/-- `f₋` is continuously differentiable. -/
theorem contDiff_jostMinus (hk : 0 ≤ k.im)
    (hq : ∀ a, IntegrableOn (fun x ↦ (1 + |x|) • q x) (Iio a)) : ContDiff ℝ 1 (jostMinus q k) := by
  rw [funext (jostMinus_eq_jostPlus_neg q k)]
  exact (contDiff_jostPlus hk (integrableOn_moment_comp_neg_iff.2 hq)).comp contDiff_neg

/-- `f₋'` is absolutely continuous on compact intervals. -/
theorem absolutelyContinuousOnInterval_deriv_jostMinus (hk : 0 ≤ k.im)
    (hq : ∀ a, IntegrableOn (fun x ↦ (1 + |x|) • q x) (Iio a)) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (deriv (jostMinus q k)) a b := by
  have h := (absolutelyContinuousOnInterval_deriv_jostPlus hk
    (integrableOn_moment_comp_neg_iff.2 hq) (-1 * a + 0) (-1 * b + 0)).comp_mul_add.neg
  exact h.congr fun x _ ↦ by simp [deriv_jostMinus]

/-- **The Jost solution at `-∞` solves the Schrödinger equation.** For `Im k ≥ 0` and
`(1 + |x|) q(x)` integrable on every left half-line, the derivative of `f₋` has
derivative `(q(x) - k²) f₋(x)` at almost every `x`, that is `-f₋'' + q f₋ = k² f₋` almost
everywhere. -/
theorem ae_hasDerivAt_deriv_jostMinus (hk : 0 ≤ k.im)
    (hq : ∀ a, IntegrableOn (fun x ↦ (1 + |x|) • q x) (Iio a)) :
    ∀ᵐ x, HasDerivAt (deriv (jostMinus q k)) ((q x - k ^ 2) * jostMinus q k x) x := by
  rw [funext (deriv_jostMinus q k)]
  filter_upwards [(Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
    (ae_hasDerivAt_deriv_jostPlus hk (integrableOn_moment_comp_neg_iff.2 hq))] with x hx
  have h := (hx.scomp x (hasDerivAt_neg x)).fun_neg
  simpa [jostMinus_eq_jostPlus_neg, Function.comp_def] using h

/-- `f₋` is normalized at `-∞`: `e^{ikx} f₋(x, k) → 1`. -/
theorem tendsto_exp_mul_jostMinus (hk : 0 ≤ k.im)
    (hq : ∀ a, IntegrableOn (fun x ↦ (1 + |x|) • q x) (Iio a)) :
    Tendsto (fun x : ℝ ↦ Complex.exp (Complex.I * k * x) * jostMinus q k x) atBot (𝓝 1) := by
  refine ((tendsto_exp_mul_jostPlus hk (integrableOn_moment_comp_neg_iff.2 hq)).comp
    tendsto_neg_atBot_atTop).congr fun x ↦ ?_
  simp [jostMinus_eq_jostPlus_neg]

/-- The derivative of `f₋` is normalized at `-∞`: `e^{ikx} f₋'(x, k) → -ik`. -/
theorem tendsto_exp_mul_deriv_jostMinus (hk : 0 ≤ k.im)
    (hq : ∀ a, IntegrableOn (fun x ↦ (1 + |x|) • q x) (Iio a)) :
    Tendsto (fun x : ℝ ↦ Complex.exp (Complex.I * k * x) * deriv (jostMinus q k) x) atBot
      (𝓝 (-(Complex.I * k))) := by
  refine ((tendsto_exp_mul_deriv_jostPlus hk (integrableOn_moment_comp_neg_iff.2 hq)).comp
    tendsto_neg_atBot_atTop).neg.congr fun x ↦ ?_
  simp [deriv_jostMinus]

end TauCeti
