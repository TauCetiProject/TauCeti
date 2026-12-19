/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Calculus.DividedDifference.Basic
public import TauCeti.Analysis.SpecialFunctions.TruncatedPower
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.DividedDifference.Leibniz

/-!
# Integrating truncated powers in the breakpoint

For nodes in `[a, b]`, integrating the truncated power of degree `k` over breakpoints in
`[a, b)` gives the shifted monomial `(· - a) ^ (k + 1) / (k + 1)`. This commutes with
iterated derivatives and divided differences through order `k`, including at repeated nodes.
The divided difference formula is used to compute B-spline integrals. It follows by
taking the constant weight one in integration by parts. On a constant node list it
gives the iterated derivative formula after cancelling the factorial.

For interval-integrable weights, the integrals satisfy the divided difference recurrence
at distinct outer nodes (`TauCeti.integral_dividedDifference_truncatedPower_mul_succ_of_ne`) and
reduce to integrals up to the common node when the outer nodes agree in `[a, b]`
and that node has measure zero (`TauCeti.integral_dividedDifference_truncatedPower_mul_of_last_eq`).
`IntervalIntegrable.dividedDifference_truncatedPower_mul` gives integrability for any
interval-integrable weight and any measure. For nodes in `[a, b]`, integration against
the derivative of a continuous weight lowers the degree by one under the order and
integrability hypotheses of `TauCeti.integral_dividedDifference_truncatedPower_mul_deriv`.

For nondecreasing nodes with distinct endpoints, the Peano kernel of a divided difference
of order `n + 1` is the same divided difference of the truncated power of degree `n`,
divided by `n!` (`Monotone.dividedDifference_eq_integral_dividedDifference_truncatedPower`).
The interval may extend beyond the nodes. We require derivatives through order `n`
on the closed interval, with the derivative of order `n` continuous there. Its derivative
need only exist in the interior and be integrable. The order-`n` identity
`Monotone.integral_dividedDifference_truncatedPower_mul_iteratedDeriv` retains a
boundary term independent of the nodes, which cancels in the recurrence.
The B-spline form is in `TauCeti.Analysis.Spline.BSpline.PeanoKernel`.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer, 1993,
  Chapter 4, (7.16), p. 123 (Peano representation).
-/

public section

open MeasureTheory Set

namespace TauCeti

/-! ## Weighted interval integrals -/

section

variable {a b : ℝ} {m n : ℕ} {x : Fin (m + 1) → ℝ}
  {g g' : ℝ → ℝ}

/-- When the outer nodes agree, the weighted divided difference vanishes at and
above that breakpoint and is a weighted monomial below it. -/
private theorem dividedDifference_truncatedPower_mul_of_last_eq
    (h : x (Fin.last m) = x 0) (n : ℕ) (g : ℝ → ℝ) :
    (fun t ↦ dividedDifference (truncatedPower t n) m x * g t) =
      (Iio (x 0)).indicator (fun t ↦ (n.descFactorial m : ℝ) / m.factorial *
        ((x 0 - t) ^ (n - m) * g t)) := by
  funext t
  rw [dividedDifference_of_last_eq _ h, iteratedDeriv_truncatedPower, indicator_apply]
  simp only [mem_Iio]
  split <;> ring

/-- Multiplication by a divided difference of a truncated power, viewed as a function
of the breakpoint, preserves interval integrability for any measure. -/
theorem _root_.IntervalIntegrable.dividedDifference_truncatedPower_mul {μ : Measure ℝ}
    (hg : IntervalIntegrable g μ a b) (n m : ℕ) (x : Fin (m + 1) → ℝ) :
    IntervalIntegrable (fun t ↦ dividedDifference (truncatedPower t n) m x * g t) μ a b := by
  induction m, x using TauCeti.dividedDifference_induction_on with
  | same m x h =>
    rw [dividedDifference_truncatedPower_mul_of_last_eq h, intervalIntegrable_iff]
    apply IntegrableOn.indicator _ measurableSet_Iio
    simp_rw [← mul_assoc]
    exact (hg.continuousOn_mul (by fun_prop)).def'
  | step m x h ht hi =>
    simp_rw [dividedDifference_succ_of_ne _ h, div_mul_eq_mul_div, sub_mul]
    exact (ht.sub hi).div_const _

/-- For distinct outer nodes and an interval-integrable weight, the weighted integral
satisfies the divided difference recurrence in the nodes, for any measure. -/
theorem integral_dividedDifference_truncatedPower_mul_succ_of_ne {μ : Measure ℝ}
    {x : Fin (m + 2) → ℝ} (h : x 0 ≠ x (Fin.last (m + 1)))
    (hg : IntervalIntegrable g μ a b) (n : ℕ) :
    (∫ t in a..b, dividedDifference (truncatedPower t n) (m + 1) x * g t ∂μ) =
      ((∫ t in a..b, dividedDifference (truncatedPower t n) m (Fin.tail x) * g t ∂μ) -
        (∫ t in a..b, dividedDifference (truncatedPower t n) m (Fin.init x) * g t ∂μ)) /
        (x (Fin.last (m + 1)) - x 0) := by
  have hi := hg.dividedDifference_truncatedPower_mul n m
  simp_rw [dividedDifference_succ_of_ne _ h, div_mul_eq_mul_div, sub_mul]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (hi _) (hi _)]

/-- When the outer nodes agree in `[a, b]`, integrate the weighted monomial up to
that node. The strict cutoff makes no difference if the node has measure zero. -/
theorem integral_dividedDifference_truncatedPower_mul_of_last_eq {μ : Measure ℝ}
    (h : x (Fin.last m) = x 0) (hx : x 0 ∈ Icc a b) (hμ : μ {x 0} = 0) (n : ℕ) (g : ℝ → ℝ) :
    (∫ t in a..b, dividedDifference (truncatedPower t n) m x * g t ∂μ) =
      (n.descFactorial m : ℝ) / m.factorial * ∫ t in a..x 0, (x 0 - t) ^ (n - m) * g t ∂μ := by
  rw [dividedDifference_truncatedPower_mul_of_last_eq h,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_indicator hx, Set.Iic_def]
  exact intervalIntegral.integral_congr_ae
    ((indicator_ae_eq_of_ae_eq_set (Iio_ae_eq_Iic' hμ)).mono fun _ ht _ ↦ ht)

/-- Integration by parts up to the common outer node. The remaining exponent is
positive, so the upper endpoint contributes zero. -/
private theorem integral_dividedDifference_truncatedPower_mul_deriv_of_last_eq
    (h : x (Fin.last m) = x 0) (hx : x 0 ∈ Icc a b) (hm : m ≤ n)
    (hg : ContinuousOn g (Icc a (x 0)))
    (hd : ∀ t ∈ Ioo a (x 0), HasDerivAt g (g' t) t)
    (hg' : IntervalIntegrable g' volume a (x 0)) :
    (∫ t in a..b, dividedDifference (truncatedPower t (n + 1)) m x * g' t) =
      (n + 1 : ℝ) * (∫ t in a..b, dividedDifference (truncatedPower t n) m x * g t) -
        dividedDifference (fun y ↦ (y - a) ^ (n + 1)) m x * g a := by
  have he : n + 1 - m = n - m + 1 := (tsub_add_eq_add_tsub hm).symm
  have hc : ((n - m + 1 : ℕ) : ℝ) * (n + 1).descFactorial m =
      (n + 1 : ℝ) * n.descFactorial m := by
    rw [← he]
    exact_mod_cast Nat.succ_descFactorial n m
  have hp (t : ℝ) : HasDerivAt (fun u ↦ (x 0 - u) ^ (n - m + 1))
      (-((n - m + 1 : ℕ) : ℝ) * (x 0 - t) ^ (n - m)) t :=
    ((hasDerivAt_pow (n - m + 1) (x 0 - t)).comp_const_sub (x 0) t).congr_deriv
      (neg_mul _ _).symm
  rw [integral_dividedDifference_truncatedPower_mul_of_last_eq h hx (measure_singleton _),
    integral_dividedDifference_truncatedPower_mul_of_last_eq h hx (measure_singleton _),
    dividedDifference_of_last_eq _ h, iteratedDeriv_comp_sub_const m (fun y : ℝ ↦ y ^ (n + 1)) a]
  simp only [iteratedDeriv_pow, he]
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (by fun_prop) (by rwa [uIcc_of_le hx.1])
      (fun t _ ↦ hp t)
      (by rwa [min_eq_left hx.1, max_eq_right hx.1])
      (by apply Continuous.intervalIntegrable; fun_prop) hg']
  rw [sub_self, zero_pow (Nat.succ_ne_zero _), zero_mul]
  simp_rw [mul_assoc (-((n - m + 1 : ℕ) : ℝ))]
  rw [intervalIntegral.integral_const_mul]
  linear_combination
    ((∫ t in a..x 0, (x 0 - t) ^ (n - m) * g t) / m.factorial) * hc

/-- **Integration by parts for a divided difference of a truncated power.**
For nodes in `[a, b]` in any order, integrating against the derivative of `g` lowers
the degree from `n + 1` to `n` and contributes a boundary term at `a`. The order
`m` may be at most `n`, or `n + 1` if the outer nodes differ. We assume that
`g` is continuous on `[a, b]` with derivative `g'` on `(a, b)` and that `g'` is integrable. -/
theorem integral_dividedDifference_truncatedPower_mul_deriv
    (hx : ∀ j, x j ∈ Icc a b) (hm : m ≤ n ∨ m = n + 1 ∧ x 0 ≠ x (Fin.last m))
    (hg : ContinuousOn g (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt g (g' t) t)
    (hg' : IntervalIntegrable g' volume a b) :
    (∫ t in a..b, dividedDifference (truncatedPower t (n + 1)) m x * g' t) =
      (n + 1 : ℝ) * (∫ t in a..b, dividedDifference (truncatedPower t n) m x * g t) -
        dividedDifference (fun y ↦ (y - a) ^ (n + 1)) m x * g a := by
  induction m, x using TauCeti.dividedDifference_induction_on with
  | same m x h =>
    exact integral_dividedDifference_truncatedPower_mul_deriv_of_last_eq h (hx 0)
      (hm.resolve_right fun he ↦ he.2 h.symm) (hg.mono (Icc_subset_Icc_right (hx 0).2))
      (fun t ht ↦ hd t (Ioo_subset_Ioo_right (hx 0).2 ht))
      (hg'.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc (hx 0))))
  | step m x h ht hi =>
    have hg₀ := hg.intervalIntegrable_of_Icc (μ := volume) ((hx 0).1.trans (hx 0).2)
    have hmn : m ≤ n := by omega
    rw [integral_dividedDifference_truncatedPower_mul_succ_of_ne h hg',
      integral_dividedDifference_truncatedPower_mul_succ_of_ne h hg₀,
      dividedDifference_succ_of_ne _ h, div_mul_eq_mul_div, sub_mul,
      ht (fun j ↦ hx j.succ) (.inl hmn), hi (fun j ↦ hx j.castSucc) (.inl hmn)]
    ring

end

/-! ## Unweighted integrals -/

/-- For nodes in `[a, b]` and `n ≤ k`, the order-`n` divided difference of the truncated
power is integrable in the breakpoint over `[a, b)`. Its integral is the corresponding
divided difference of `(· - a) ^ (k + 1)` divided by `k + 1`. Nodes may repeat. -/
theorem integrableOn_and_integral_dividedDifference_truncatedPower {a b : ℝ} {n k : ℕ}
    (hn : n ≤ k) {τ : Fin (n + 1) → ℝ} (hτ : ∀ j, τ j ∈ Icc a b) :
    IntegrableOn (fun x => dividedDifference (truncatedPower x k) n τ) (Ico a b) ∧
      (∫ x in Ico a b, dividedDifference (truncatedPower x k) n τ) =
        dividedDifference (fun z => (z - a) ^ (k + 1)) n τ / (k + 1) := by
  have hab := (hτ 0).1.trans (hτ 0).2
  constructor
  · rw [← intervalIntegrable_iff_integrableOn_Ico_of_le hab]
    simpa only [mul_one] using (intervalIntegrable_const (c := (1 : ℝ)) (μ := volume)
      (a := a) (b := b)).dividedDifference_truncatedPower_mul k n τ
  · have hp := integral_dividedDifference_truncatedPower_mul_deriv hτ (.inl hn) continuousOn_const
      (fun t _ ↦ hasDerivAt_const t (1 : ℝ)) (intervalIntegrable_const (c := (0 : ℝ)))
    simp only [mul_zero, intervalIntegral.integral_zero, mul_one] at hp
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
      eq_div_iff (by positivity), mul_comm]
    exact sub_eq_zero.mp hp.symm

/-- For `y ∈ [a, b]` and `n ≤ k`, the order-`n` derivative in `y` of the truncated
power is integrable in the breakpoint over `[a, b)`. Its integral is the corresponding
derivative of `(y - a) ^ (k + 1)` divided by `k + 1`. -/
theorem integrableOn_and_integral_iteratedDeriv_truncatedPower {a b y : ℝ} (hy : y ∈ Icc a b)
    {n k : ℕ} (hn : n ≤ k) :
    IntegrableOn (fun x => iteratedDeriv n (truncatedPower x k) y) (Ico a b) ∧
      (∫ x in Ico a b, iteratedDeriv n (truncatedPower x k) y) =
        iteratedDeriv n (fun z => (z - a) ^ (k + 1)) y / (k + 1) := by
  obtain ⟨hi, he⟩ := integrableOn_and_integral_dividedDifference_truncatedPower hn
    (τ := fun _ ↦ y) (fun _ ↦ hy)
  simp only [dividedDifference_eq_iteratedDeriv_of_forall_eq _
    (x := fun _ : Fin (n + 1) ↦ y) (c := y) (fun _ ↦ rfl)] at hi he
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [integral_div, div_right_comm, div_left_inj₀ hfac] at he
  refine ⟨?_, he⟩
  simpa only [IntegrableOn, div_mul_cancel₀ _ hfac] using hi.integrable.mul_const (n.factorial : ℝ)

/-! ## Peano representation of divided differences -/

variable {a b : ℝ} {n : ℕ} {f g : ℝ → ℝ}

-- The boundary term is independent of the nodes and cancels on subtraction.
private theorem integral_dividedDifference_truncatedPower_mul_sub_cancel {μ : Measure ℝ}
    {x : Fin (n + 2) → ℝ} (hne : x 0 ≠ x (Fin.last (n + 1)))
    (hg : IntervalIntegrable g μ a b) {c d : ℝ}
    (ht : (∫ t in a..b, dividedDifference (truncatedPower t n) n (Fin.tail x) * g t ∂μ) =
      c * dividedDifference f n (Fin.tail x) - d)
    (hi : (∫ t in a..b, dividedDifference (truncatedPower t n) n (Fin.init x) * g t ∂μ) =
      c * dividedDifference f n (Fin.init x) - d) :
    (∫ t in a..b, dividedDifference (truncatedPower t n) (n + 1) x * g t ∂μ) =
      c * dividedDifference f (n + 1) x := by
  rw [integral_dividedDifference_truncatedPower_mul_succ_of_ne hne hg,
    dividedDifference_succ_of_ne _ hne, ht, hi]
  ring

/-- The divided difference of order `n` of the truncated power of degree `n`
on nondecreasing nodes in `[a, b]`, integrated against the derivative of order `n + 1`
of `f`, gives `n!` times the divided difference of `f` minus its derivative of order `n` at `a`.
All nodes may coincide. Derivatives through order `n` must exist on `[a, b]`, with the
last continuous there. Its derivative must exist on `(a, b)` and be integrable. -/
theorem _root_.Monotone.integral_dividedDifference_truncatedPower_mul_iteratedDeriv
    {x : Fin (n + 1) → ℝ} (hx : Monotone x) (hmem : ∀ j, x j ∈ Icc a b)
    (hf : ∀ k < n, ∀ t ∈ Icc a b, DifferentiableAt ℝ (iteratedDeriv k f) t)
    (hc : ContinuousOn (iteratedDeriv n f) (Icc a b))
    (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ (iteratedDeriv n f) t)
    (hi : IntervalIntegrable (iteratedDeriv (n + 1) f) volume a b) :
    (∫ t in a..b, dividedDifference (truncatedPower t n) n x * iteratedDeriv (n + 1) f t) =
      n.factorial * dividedDifference f n x - iteratedDeriv n f a := by
  rw [iteratedDeriv_succ] at hi ⊢
  induction n, x using TauCeti.dividedDifference_induction_on with
  | same n x h =>
    have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
    rw [integral_dividedDifference_truncatedPower_mul_of_last_eq h (hmem 0) (measure_singleton _),
      dividedDifference_of_last_eq _ h]
    simp only [Nat.descFactorial_self, div_self hfac, tsub_self, pow_zero, one_mul,
      mul_div_cancel₀ _ hfac]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (hmem 0).1
      (hc.mono (Icc_subset_Icc_right (hmem 0).2))
      (fun t ht ↦ (hd t (Ioo_subset_Ioo_right (hmem 0).2 ht)).hasDerivAt)
      (hi.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc (hmem 0))))
  | step n x h iht ihi =>
    have hi' := hc.intervalIntegrable_of_Icc (μ := volume) ((hmem 0).1.trans (hmem 0).2)
    have hn := hf n n.lt_succ_self
    have hf' := fun k (hk : k < n) ↦ hf k (hk.trans n.lt_succ_self)
    have hc' : ContinuousOn (iteratedDeriv n f) (Icc a b) :=
      fun t ht ↦ (hn t ht).continuousAt.continuousWithinAt
    have hd' := fun t (ht : t ∈ Ioo a b) ↦ hn t (Ioo_subset_Icc_self ht)
    rw [integral_dividedDifference_truncatedPower_mul_deriv hmem (.inr ⟨rfl, h⟩) hc
        (fun t ht ↦ (hd t ht).hasDerivAt) hi]
    rw [iteratedDeriv_succ] at hi' ⊢
    -- The two sublists are obtained by composing x with succ and castSucc.
    rw [integral_dividedDifference_truncatedPower_mul_sub_cancel h hi'
        (iht (hx.comp Fin.strictMono_succ.monotone) (fun j ↦ hmem j.succ) hf' hc' hd' hi')
        (ihi (hx.comp Fin.strictMono_castSucc.monotone) (fun j ↦ hmem j.castSucc) hf' hc' hd' hi'),
      hx.dividedDifference_sub_pow_eq_one, Nat.factorial_succ]
    push_cast
    ring

/-- **Peano representation of a divided difference.** Nondecreasing nodes may repeat if
the two outer nodes differ. One can integrate over any interval containing the nodes
on which derivatives through order `n` exist and the last is continuous, provided its
derivative exists in the interior and is integrable. -/
theorem _root_.Monotone.dividedDifference_eq_integral_dividedDifference_truncatedPower
    {x : Fin (n + 2) → ℝ} (hx : Monotone x) (hne : x 0 ≠ x (Fin.last (n + 1)))
    (hmem : ∀ j, x j ∈ Icc a b)
    (hf : ∀ k < n, ∀ t ∈ Icc a b, DifferentiableAt ℝ (iteratedDeriv k f) t)
    (hc : ContinuousOn (iteratedDeriv n f) (Icc a b))
    (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ (iteratedDeriv n f) t)
    (hi : IntervalIntegrable (iteratedDeriv (n + 1) f) volume a b) :
    dividedDifference f (n + 1) x =
      (∫ t in a..b, dividedDifference (truncatedPower t n) (n + 1) x *
        iteratedDeriv (n + 1) f t) / n.factorial := by
  -- Specialize to Fin.tail and Fin.init by composing with their index maps.
  have hrec {φ : Fin (n + 1) → Fin (n + 2)} (hφ : Monotone φ) :=
    (hx.comp hφ).integral_dividedDifference_truncatedPower_mul_iteratedDeriv
      (fun j ↦ hmem (φ j)) hf hc hd hi
  rw [integral_dividedDifference_truncatedPower_mul_sub_cancel hne hi
      (hrec Fin.strictMono_succ.monotone) (hrec Fin.strictMono_castSucc.monotone),
    mul_div_cancel_left₀ _ (by positivity)]

end TauCeti
