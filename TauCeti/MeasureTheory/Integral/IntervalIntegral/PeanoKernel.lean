/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Calculus.IteratedDeriv.Within

/-!
# The Peano kernel of a quadrature rule

A quadrature rule on `[a, b]` with weights `w i` and nodes `x i` replaces `∫_a^b f` by
`∑ i, w i * f (x i)`; its *error* on `f` is `∫_a^b f - ∑ i, w i * f (x i)`. The *truncated power*
`(y - t)₊ᵐ` is `(y - t) ^ m` for `t < y` and `0` for `y ≤ t`, and the *Peano kernel* of order `m`
of the rule is the function `K(t)` giving the error of the rule on `y ↦ (y - t)₊ᵐ`
(`TauCeti.peanoKernel`).

The Peano kernel theorem (`TauCeti.integral_sub_sum_eq_integral_peanoKernel`) represents the error
of a rule that integrates every polynomial of degree at most `m` exactly, on a function `f` of
class `C^{m+1}` on `[a, b]`, as `(1/m!) ∫_a^b K(t) f⁽ᵐ⁺¹⁾(t) dt`, provided the nodes lie in
`[a, b]`. Derivatives are taken within `[a, b]`, so that they are one-sided at the endpoints. When
`K` keeps one sign on `[a, b]`, the first mean value theorem for integrals turns this into
`E(y ^ (m + 1)) / (m + 1)! · f⁽ᵐ⁺¹⁾(ξ)` for some `ξ ∈ [a, b]`, where `E` is the error of the rule
(`TauCeti.exists_integral_sub_sum_eq_of_peanoKernel_sign`). This is the source of the mean value
forms of the errors of the classical rules (trapezoidal, midpoint, Simpson), whose Peano kernels
keep one sign.

The proof writes `f` on `[a, b]` as its Taylor polynomial of degree `m` at `a`, on which the error
vanishes, plus the integral remainder `(1/m!) ∫_a^b (y - t)₊ᵐ f⁽ᵐ⁺¹⁾(t) dt`, and exchanges the
integral over `y` and the sum over the nodes with the integral over `t`.

## Main definitions

* `TauCeti.peanoKernel a b w x m`: the Peano kernel of order `m` of the rule `(w, x)` on `[a, b]`.

## Main results

* `TauCeti.integral_sub_sum_eq_integral_peanoKernel`: the Peano kernel theorem.
* `TauCeti.exists_integral_sub_sum_eq_of_peanoKernel_sign`: its mean value form, for a kernel of
  one sign.
* `TauCeti.intervalIntegrable_peanoKernel`: the Peano kernel is integrable on `[a, b]`.
* `TauCeti.peanoKernel_of_mem_Icc`: the Peano kernel on `[a, b]`, with its integral term
  evaluated.

## References

* G. Peano, *Resto nelle formule di quadratura espresso con un integrale definito*, Atti della
  Reale Accademia dei Lincei, Rendiconti (5) 22 (1913), 562–569.
-/

public section

open Polynomial Set MeasureTheory intervalIntegral
open scoped Nat

namespace TauCeti

/-- The Peano kernel of order `m` of the quadrature rule with weights `w` and nodes `x` on
`[a, b]`, at `t`: the error `∫_a^b φ - ∑ i, w i * φ (x i)` of the rule on the truncated power
`φ y = (y - t)₊ᵐ`, which is `(y - t) ^ m` for `t < y` and `0` for `y ≤ t`. -/
noncomputable def peanoKernel {ι : Type*} [Fintype ι] (a b : ℝ) (w x : ι → ℝ) (m : ℕ) (t : ℝ) :
    ℝ :=
  (∫ y in a..b, if t < y then (y - t) ^ m else 0) -
    ∑ i, w i * if t < x i then (x i - t) ^ m else 0

/-- The defining formula of `peanoKernel`. -/
theorem peanoKernel_def {ι : Type*} [Fintype ι] (a b : ℝ) (w x : ι → ℝ) (m : ℕ) (t : ℝ) :
    peanoKernel a b w x m t =
      (∫ y in a..b, if t < y then (y - t) ^ m else 0) -
        ∑ i, w i * if t < x i then (x i - t) ^ m else 0 := (rfl)

/-- The truncated power `t ↦ (y - t)₊ᵐ` as an indicator function. -/
private theorem truncatedPow_eq_indicator (m : ℕ) (y : ℝ) :
    (fun t : ℝ ↦ if t < y then (y - t) ^ m else 0) = (Iio y).indicator fun t ↦ (y - t) ^ m := by
  ext t
  simp [indicator_apply]

/-- The truncated power `t ↦ (y - t)₊ᵐ` is integrable on every interval. -/
private theorem intervalIntegrable_truncatedPow (m : ℕ) (y a b : ℝ) :
    IntervalIntegrable (fun t ↦ if t < y then (y - t) ^ m else 0) volume a b := by
  rw [truncatedPow_eq_indicator, intervalIntegrable_iff]
  exact ((continuous_const.sub continuous_id).pow m).integrableOn_uIoc.indicator measurableSet_Iio

/-- The product of a truncated power `t ↦ (y - t)₊ᵐ` and a function continuous on `[a, b]` is
integrable on `[a, b]`. -/
private theorem intervalIntegrable_truncatedPow_mul {g : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (uIcc a b)) (m : ℕ) (y : ℝ) :
    IntervalIntegrable (fun t ↦ (if t < y then (y - t) ^ m else 0) * g t) volume a b :=
  (intervalIntegrable_truncatedPow m y a b).mul_continuousOn hg

/-- Taylor's theorem on `[a, b]` with the integral remainder written with a truncated power: for
`f` of class `C^{m+1}` on `[a, b]` and `y ∈ [a, b]`, `f y` is the Taylor polynomial of degree `m`
of `f` at `a`, evaluated at `y`, plus `(1/m!) ∫_a^b (y - t)₊ᵐ f⁽ᵐ⁺¹⁾(t) dt`. -/
private theorem eq_taylor_add_integral_truncatedPow {f : ℝ → ℝ} {a b : ℝ} {m : ℕ} (hab : a < b)
    (hf : ContDiffOn ℝ (m + 1 : ℕ) f (Icc a b)) {y : ℝ} (hy : y ∈ Icc a b) :
    f y = ∑ j ∈ Finset.range (m + 1),
        (j ! : ℝ)⁻¹ * (y - a) ^ j * iteratedDerivWithin j f (Icc a b) a +
      (m ! : ℝ)⁻¹ * ∫ t in a..b,
        (if t < y then (y - t) ^ m else 0) * iteratedDerivWithin (m + 1) f (Icc a b) t := by
  rcases hy.1.eq_or_lt with hay | hay
  · -- At `y = a` the truncated power vanishes on `[a, b]` and the Taylor polynomial is `f a`.
    subst hay
    have h0 : EqOn (fun t ↦ (if t < a then (a - t) ^ m else 0) *
        iteratedDerivWithin (m + 1) f (Icc a b) t) 0 (uIcc a b) := by
      intro t ht
      rw [uIcc_of_le hab.le] at ht
      simp [not_lt.2 ht.1]
    rw [integral_congr h0, Finset.sum_range_succ']
    simp
  -- For `a < y`, apply Taylor's theorem with integral remainder on `[a, y]`.
  have hsub : Icc a y ⊆ Icc a b := Icc_subset_Icc_right hy.2
  have htaylor := taylor_integral_remainder (x₀ := a) (x := y) (n := m)
    (by rw [uIcc_of_le hay.le]; exact hf.mono hsub)
  rw [uIcc_of_le hay.le, taylor_within_apply] at htaylor
  have hcoeff : ∀ j ∈ Finset.range (m + 1),
      ((j ! : ℝ)⁻¹ * (y - a) ^ j) • iteratedDerivWithin j f (Icc a y) a =
        (j ! : ℝ)⁻¹ * (y - a) ^ j * iteratedDerivWithin j f (Icc a b) a := fun j hj ↦ by
    rw [smul_eq_mul, hf.iteratedDerivWithin_eq_of_subset
      (by have := Finset.mem_range.1 hj; exact_mod_cast (by omega : j ≤ m + 1)) hsub
      (uniqueDiffOn_Icc hay) (uniqueDiffOn_Icc hab) (left_mem_Icc.2 hay.le)]
  rw [Finset.sum_congr rfl hcoeff] at htaylor
  -- The remainder over `[a, y]` is the truncated-power remainder over `[a, b]`.
  have hg : ContinuousOn (iteratedDerivWithin (m + 1) f (Icc a b)) (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    exact hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab)
  have hrem : ∫ t in a..y, ((y - t) ^ m / m !) • iteratedDerivWithin (m + 1) f (Icc a y) t =
      (m ! : ℝ)⁻¹ * ∫ t in a..b,
        (if t < y then (y - t) ^ m else 0) * iteratedDerivWithin (m + 1) f (Icc a b) t := by
    have hint := intervalIntegrable_truncatedPow_mul hg m y
    rw [← integral_add_adjacent_intervals
      (hint.mono_set (by
        rw [uIcc_of_le hay.le, uIcc_of_le hab.le]; exact Icc_subset_Icc_right hy.2))
      (hint.mono_set (by
        rw [uIcc_of_le hy.2, uIcc_of_le hab.le]; exact Icc_subset_Icc_left hy.1))]
    have hright : ∫ t in y..b,
        (if t < y then (y - t) ^ m else 0) * iteratedDerivWithin (m + 1) f (Icc a b) t = 0 := by
      refine (integral_congr fun t ht ↦ ?_).trans integral_zero
      rw [uIcc_of_le hy.2] at ht
      simp [not_lt.2 ht.1]
    rw [hright, add_zero, ← intervalIntegral.integral_const_mul, integral_of_le hay.le,
      integral_of_le hay.le, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    simp only [ht.2, ite_true, smul_eq_mul]
    rw [hf.iteratedDerivWithin_eq_of_subset le_rfl hsub (uniqueDiffOn_Icc hay)
      (uniqueDiffOn_Icc hab) (Ioo_subset_Icc_self ht)]
    ring
  linarith

/-- The function `(y, t) ↦ (y - t)₊ᵐ g t` is integrable on `[a, b]²` when `g` is continuous on
`[a, b]`. -/
private theorem integrableOn_truncatedPow_mul {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (m : ℕ) :
    IntegrableOn (Function.uncurry fun y t ↦ (if t < y then (y - t) ^ m else 0) * g t)
      (Ioc a b ×ˢ Ioc a b) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine IntegrableOn.mono_set ?_ (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  refine IntegrableOn.of_bound (isCompact_Icc.prod isCompact_Icc).measure_lt_top ?_
    ((b - a) ^ m * C) ?_
  · refine AEStronglyMeasurable.mul ?_ ?_
    · refine Measurable.aestronglyMeasurable (Measurable.ite ?_ ?_ measurable_const)
      · exact measurableSet_lt measurable_snd measurable_fst
      · exact (measurable_fst.sub measurable_snd).pow_const m
    · exact (hg.comp continuousOn_snd fun p hp ↦ (mem_prod.1 hp).2).aestronglyMeasurable
        (measurableSet_Icc.prod measurableSet_Icc)
  · refine (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)).mono ?_
    rintro ⟨y, t⟩ ⟨⟨-, hy₂⟩, ⟨ht₁, ht₂⟩⟩
    simp only [Function.uncurry_apply_pair, norm_mul]
    refine mul_le_mul ?_ (hC t ⟨ht₁, ht₂⟩) (norm_nonneg _) (by positivity)
    split_ifs with h
    · rw [norm_pow, Real.norm_of_nonneg (by linarith)]
      exact pow_le_pow_left₀ (by linarith) (by linarith) m
    · simp only [norm_zero]
      positivity

/-- The function `t ↦ ∫_a^b (y - t)₊ᵐ dy` is integrable on `[a, b]`. -/
private theorem intervalIntegrable_integral_truncatedPow (m : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ ∫ y in a..b, if t < y then (y - t) ^ m else 0) volume a b := by
  wlog hab : a ≤ b generalizing a b
  · have h := (this b a (le_of_not_ge hab)).neg.symm
    simp_rw [integral_symm b a]
    exact h
  have h := integrableOn_truncatedPow_mul hab (continuousOn_const (c := (1 : ℝ))) m
  simp only [mul_one] at h
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  simp_rw [integral_of_le hab]
  exact (show Integrable (Function.uncurry fun y t ↦ if t < y then (y - t) ^ m else 0)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]).integral_prod_right

/-- The Peano kernel is integrable on `[a, b]`. -/
theorem intervalIntegrable_peanoKernel {ι : Type*} [Fintype ι] (a b : ℝ) (w x : ι → ℝ) (m : ℕ) :
    IntervalIntegrable (peanoKernel a b w x m) volume a b := by
  have hsum : IntervalIntegrable
      (fun t ↦ ∑ i, w i * if t < x i then (x i - t) ^ m else 0) volume a b := by
    have h := IntervalIntegrable.sum Finset.univ fun i _ ↦
      (intervalIntegrable_truncatedPow m (x i) a b).const_mul (w i)
    rwa [Finset.sum_fn] at h
  rw [show peanoKernel a b w x m = _ from funext (peanoKernel_def a b w x m)]
  exact (intervalIntegrable_integral_truncatedPow m a b).sub hsum

/-- The Peano kernel at a point `t ∈ [a, b]`: the integral of the truncated power `y ↦ (y - t)₊ᵐ`
over `[a, b]` is `(b - t) ^ (m + 1) / (m + 1)`. -/
theorem peanoKernel_of_mem_Icc {ι : Type*} [Fintype ι] {a b : ℝ} (w x : ι → ℝ) (m : ℕ)
    {t : ℝ} (ht : t ∈ Icc a b) :
    peanoKernel a b w x m t =
      (b - t) ^ (m + 1) / (m + 1) - ∑ i, w i * if t < x i then (x i - t) ^ m else 0 := by
  rw [peanoKernel_def]
  congr 1
  have hint (c d : ℝ) :
      IntervalIntegrable (fun y ↦ if t < y then (y - t) ^ m else 0) volume c d := by
    have h : (fun y ↦ if t < y then (y - t) ^ m else 0) =
        (Ioi t).indicator fun y ↦ (y - t) ^ m := by
      ext y
      simp [indicator_apply]
    rw [h, intervalIntegrable_iff]
    exact ((continuous_id.sub continuous_const).pow m).integrableOn_uIoc.indicator
      measurableSet_Ioi
  -- The truncated power vanishes on `[a, t]` and is `(y - t) ^ m` on `(t, b]`.
  rw [← integral_add_adjacent_intervals (hint a t) (hint t b)]
  have hleft : ∫ y in a..t, (if t < y then (y - t) ^ m else 0) = 0 := by
    refine (integral_congr fun y hy ↦ ?_).trans integral_zero
    rw [uIcc_of_le ht.1] at hy
    simp [not_lt.2 hy.2]
  have hright : ∫ y in t..b, (if t < y then (y - t) ^ m else 0) = ∫ y in t..b, (y - t) ^ m := by
    rw [integral_of_le ht.2, integral_of_le ht.2]
    exact setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ by simp [hy.1]
  -- Integrate `(y - t) ^ m` over `[t, b]` with the antiderivative `(y - t) ^ (m + 1) / (m + 1)`.
  rw [hleft, zero_add, hright, integral_eq_sub_of_hasDerivAt
    (f := fun y ↦ (y - t) ^ (m + 1) / (m + 1)) (fun y _ ↦ ?_)
    ((by fun_prop : Continuous fun y : ℝ ↦ (y - t) ^ m).intervalIntegrable _ _)]
  · simp
  · have h := (((hasDerivAt_id' y).sub_const t).pow (m + 1)).div_const ((m : ℝ) + 1)
    rwa [Nat.add_sub_cancel, mul_one, Nat.cast_succ, mul_div_cancel_left₀ _ (by positivity)] at h

/-- The error of the rule on the integral remainder `y ↦ ∫_a^b (y - t)₊ᵐ g t dt` is
`∫_a^b K(t) g t dt`, `K = peanoKernel a b w x m`: the integral over `y` and the sum over the nodes
are exchanged with the integral over `t`. -/
private theorem integral_sub_sum_integral_truncatedPow_mul {ι : Type*} [Fintype ι] {a b : ℝ}
    (hab : a ≤ b) (w x : ι → ℝ) (m : ℕ) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) :
    (∫ y in a..b, ∫ t in a..b, (if t < y then (y - t) ^ m else 0) * g t) -
        ∑ i, w i * ∫ t in a..b, (if t < x i then (x i - t) ^ m else 0) * g t =
      ∫ t in a..b, peanoKernel a b w x m t * g t := by
  have hg' : ContinuousOn g (uIcc a b) := by rwa [uIcc_of_le hab]
  rw [intervalIntegral_intervalIntegral_swap
    (by rw [uIoc_of_le hab]; exact integrableOn_truncatedPow_mul hab hg m)]
  have hint (i : ι) := (intervalIntegrable_truncatedPow_mul hg' m (x i)).const_mul (w i)
  have hsum := IntervalIntegrable.sum Finset.univ fun i _ ↦ hint i
  rw [Finset.sum_fn] at hsum
  simp_rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
  rw [← integral_finsetSum fun i _ ↦ hint i,
    ← integral_sub ((intervalIntegrable_integral_truncatedPow m a b).mul_continuousOn hg') hsum]
  refine integral_congr fun t _ ↦ ?_
  simp only [peanoKernel_def, Finset.sum_mul, sub_mul]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by ring)

/-- A rule with nodes in `[a, b]` whose weights sum to `b - a` (that is, a rule exact on constants)
forces `a ≤ b`: for `b < a` there are no nodes, and the empty sum is not `b - a`. -/
private theorem le_of_sum_eq_sub {ι : Type*} [Fintype ι] {a b : ℝ} {w x : ι → ℝ}
    (hx : ∀ i, x i ∈ Icc a b) (hone : b - a = ∑ i, w i) : a ≤ b := by
  by_contra hba
  have : IsEmpty ι := ⟨fun i ↦ hba ((hx i).1.trans (hx i).2)⟩
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at hone
  linarith

/-- **Peano kernel theorem.** Let a quadrature rule with weights `w` and nodes `x i ∈ [a, b]`
integrate every real polynomial of degree at most `m` exactly over `[a, b]`, and let `f` be of
class `C^{m+1}` on `[a, b]`. Then the error of the rule on `f` is
`(1/m!) ∫_a^b K(t) f⁽ᵐ⁺¹⁾(t) dt`, where `K = peanoKernel a b w x m` and the derivative is taken
within `[a, b]`. -/
theorem integral_sub_sum_eq_integral_peanoKernel {ι : Type*} [Fintype ι] {a b : ℝ}
    {w x : ι → ℝ} {m : ℕ} {f : ℝ → ℝ} (hx : ∀ i, x i ∈ Icc a b)
    (hexact : ∀ p : ℝ[X], p.natDegree ≤ m →
      ∫ y in a..b, p.eval y = ∑ i, w i * p.eval (x i))
    (hf : ContDiffOn ℝ (m + 1 : ℕ) f (Icc a b)) :
    (∫ y in a..b, f y) - ∑ i, w i * f (x i) =
      (m ! : ℝ)⁻¹ * ∫ t in a..b,
        peanoKernel a b w x m t * iteratedDerivWithin (m + 1) f (Icc a b) t := by
  -- Exactness on the constant `1`.
  have hone : b - a = ∑ i, w i := by
    simpa using hexact 1 (by simp)
  rcases (le_of_sum_eq_sub hx hone).eq_or_lt with rfl | hab
  · -- For `a = b` all nodes are `a` and the weights sum to `0`.
    have hxa : ∀ i, x i = a := fun i ↦ le_antisymm (hx i).2 (hx i).1
    simp [hxa, ← Finset.sum_mul, ← hone]
  set g := iteratedDerivWithin (m + 1) f (Icc a b)
  set P : ℝ[X] := ∑ j ∈ Finset.range (m + 1),
    C ((j ! : ℝ)⁻¹ * iteratedDerivWithin j f (Icc a b) a) * (X - C a) ^ j
  set R : ℝ → ℝ := fun y ↦
    (m ! : ℝ)⁻¹ * ∫ t in a..b, (if t < y then (y - t) ^ m else 0) * g t
  -- On `[a, b]`, `f` is its Taylor polynomial `P` at `a` plus the integral remainder `R`.
  have hrep : ∀ y ∈ Icc a b, f y = P.eval y + R y := fun y hy ↦ by
    have hP : P.eval y = ∑ j ∈ Finset.range (m + 1),
        (j ! : ℝ)⁻¹ * (y - a) ^ j * iteratedDerivWithin j f (Icc a b) a := by
      simp only [P, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_sub, eval_X]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hP]
    exact eq_taylor_add_integral_truncatedPow hab hf hy
  -- `R = f - P` on `[a, b]`, so `R` is integrable there.
  have hRint : IntervalIntegrable R volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab.le]
    refine (hf.continuousOn.sub P.continuous.continuousOn).congr fun y hy ↦ ?_
    simp [hrep y hy]
  -- Split the error into the error on `P`, which vanishes, and the error on `R`.
  have hsplit : (∫ y in a..b, f y) - ∑ i, w i * f (x i) =
      ((∫ y in a..b, P.eval y) - ∑ i, w i * P.eval (x i)) +
        ((∫ y in a..b, R y) - ∑ i, w i * R (x i)) := by
    rw [integral_congr (g := fun y ↦ P.eval y + R y)
      (fun y hy ↦ hrep y (by rwa [uIcc_of_le hab.le] at hy)),
      integral_add (P.continuous.intervalIntegrable a b) hRint,
      Finset.sum_congr rfl fun i _ ↦ by rw [hrep (x i) (hx i)]]
    simp only [mul_add, Finset.sum_add_distrib]
    ring
  have hPdeg : P.natDegree ≤ m := natDegree_sum_le_of_forall_le _ _ fun j hj ↦ by
    refine (natDegree_C_mul_le _ _).trans <|
      (natDegree_pow_le_of_le j (natDegree_X_sub_C_le a)).trans ?_
    have := Finset.mem_range.1 hj
    omega
  rw [hsplit, hexact P hPdeg, sub_self, zero_add,
    ← integral_sub_sum_integral_truncatedPow_mul hab.le w x m
      (hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab))]
  simp only [R, intervalIntegral.integral_const_mul, Finset.mul_sum, mul_sub]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by ring)

/-- **Peano kernel theorem, mean value form.** Under the hypotheses of
`integral_sub_sum_eq_integral_peanoKernel`, if moreover the Peano kernel `K = peanoKernel a b w x m`
keeps one sign on `[a, b]`, then the error of the rule on `f` is its error on `y ↦ y ^ (m + 1)`,
divided by `(m + 1)!`, times `f⁽ᵐ⁺¹⁾(ξ)` for some `ξ ∈ [a, b]`, the derivative being taken within
`[a, b]`. -/
theorem exists_integral_sub_sum_eq_of_peanoKernel_sign {ι : Type*} [Fintype ι] {a b : ℝ}
    {w x : ι → ℝ} {m : ℕ} {f : ℝ → ℝ} (hx : ∀ i, x i ∈ Icc a b)
    (hexact : ∀ p : ℝ[X], p.natDegree ≤ m →
      ∫ y in a..b, p.eval y = ∑ i, w i * p.eval (x i))
    (hf : ContDiffOn ℝ (m + 1 : ℕ) f (Icc a b))
    (hK : (∀ t ∈ Icc a b, 0 ≤ peanoKernel a b w x m t) ∨
      ∀ t ∈ Icc a b, peanoKernel a b w x m t ≤ 0) :
    ∃ ξ ∈ Icc a b, (∫ y in a..b, f y) - ∑ i, w i * f (x i) =
      ((∫ y in a..b, y ^ (m + 1)) - ∑ i, w i * x i ^ (m + 1)) / (m + 1)! *
        iteratedDerivWithin (m + 1) f (Icc a b) ξ := by
  have hab : a ≤ b := le_of_sum_eq_sub hx (by simpa using hexact 1 (by simp))
  have hEf := integral_sub_sum_eq_integral_peanoKernel hx hexact hf
  have hEp := integral_sub_sum_eq_integral_peanoKernel hx hexact (f := fun y ↦ y ^ (m + 1))
    (by fun_prop)
  beta_reduce at hEp
  rcases hab.eq_or_lt with rfl | hab
  · refine ⟨a, left_mem_Icc.2 le_rfl, ?_⟩
    simp only [integral_same, mul_zero] at hEf hEp ⊢
    rw [hEf, hEp, zero_div, zero_mul]
  -- The error on `y ^ (m + 1)` is `(m + 1)! / m!` times the integral of the kernel.
  have hpow : ∀ t ∈ uIcc a b,
      iteratedDerivWithin (m + 1) (fun y ↦ y ^ (m + 1)) (Icc a b) t = (m + 1)! := by
    intro t ht
    rw [uIcc_of_le hab.le] at ht
    rw [iteratedDerivWithin_pow ht (uniqueDiffOn_Icc hab), Nat.descFactorial_self, Nat.sub_self,
      pow_zero, mul_one]
  have hKpow : ∫ t in a..b, peanoKernel a b w x m t *
      iteratedDerivWithin (m + 1) (fun y ↦ y ^ (m + 1)) (Icc a b) t =
        (∫ t in a..b, peanoKernel a b w x m t) * (m + 1)! := by
    rw [← intervalIntegral.integral_mul_const]
    exact integral_congr fun t ht ↦ by simp only [hpow t ht]
  rw [hKpow] at hEp
  -- The first mean value theorem for integrals, with the weight `K` or `-K`.
  have hgc : ContinuousOn (iteratedDerivWithin (m + 1) f (Icc a b)) (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    exact hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab)
  have hKint := intervalIntegrable_peanoKernel a b w x m
  have hmem {t : ℝ} (ht : t ∈ uIoc a b) : t ∈ Icc a b := by
    rw [uIoc_of_le hab.le] at ht
    exact Ioc_subset_Icc_self ht
  obtain ⟨ξ, hξ, hmv⟩ : ∃ ξ ∈ uIcc a b,
      ∫ t in a..b, peanoKernel a b w x m t * iteratedDerivWithin (m + 1) f (Icc a b) t =
        iteratedDerivWithin (m + 1) f (Icc a b) ξ * ∫ t in a..b, peanoKernel a b w x m t := by
    rcases hK with hK | hK
    · obtain ⟨ξ, hξ, h⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg hgc hKint
        fun t ht ↦ hK t (hmem ht)
      exact ⟨ξ, hξ, by simpa only [mul_comm] using h⟩
    · obtain ⟨ξ, hξ, h⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg hgc hKint.neg
        fun t ht ↦ neg_nonneg.2 (hK t (hmem ht))
      refine ⟨ξ, hξ, ?_⟩
      simp only [Pi.neg_apply, mul_neg, intervalIntegral.integral_neg, neg_inj] at h
      simpa only [mul_comm] using h
  refine ⟨ξ, by rwa [uIcc_of_le hab.le] at hξ, ?_⟩
  rw [hEf, hmv, hEp]
  field_simp

end TauCeti
