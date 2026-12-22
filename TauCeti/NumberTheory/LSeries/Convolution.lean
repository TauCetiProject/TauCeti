/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Injectivity

/-!
# Finite convolution products of `L`-series

Mathlib's `ArithmeticFunction.LSeriesHasSum_mul`, `ArithmeticFunction.LSeries_mul'`,
`ArithmeticFunction.LSeries_mul` and `ArithmeticFunction.LSeriesSummable_mul` relate the binary
Dirichlet convolution product in `ArithmeticFunction ℂ` to pointwise multiplication of `L`-series.
This file extends those statements to finite `Finset` products, starting from the convolution
identity `1`, whose `L`-series is the constant `1`, and to convolution powers `f ^ k`.

## Main results

* `TauCeti.toArithmeticFunction_apply`: evaluation of `toArithmeticFunction f` at a nonzero natural
  number.
* `ArithmeticFunction.LSeriesHasSum_one`: `(1 : ArithmeticFunction ℂ)` has `L`-series sum `1` at
  every `s : ℂ`.
* `ArithmeticFunction.LSeriesSummable_one`: `(1 : ArithmeticFunction ℂ)` has an absolutely
  convergent `L`-series at every `s : ℂ`.
* `ArithmeticFunction.LSeriesHasSum_prod`: if each `f i` (`i ∈ t`) has `L`-series sum `a i` at
  `s`, their convolution product `∏ i ∈ t, f i` has `L`-series sum `∏ i ∈ t, a i`.
* `ArithmeticFunction.LSeriesSummable_prod`: finite convolution products preserve `LSeriesSummable`.
* `ArithmeticFunction.LSeries_prod'`, `ArithmeticFunction.LSeries_prod`: the `L`-series of a finite
  convolution product of `ℂ`-valued arithmetic functions is the product of their `L`-series.
* `ArithmeticFunction.mul_eq_one_of_LSeries_mul_eq_one`: if `LSeries f s * LSeries g s = 1` on a
  right half-plane, then `f * g = 1`.
* `ArithmeticFunction.LSeriesHasSum_pow`: if the `L`-series of `f` has sum `a` at `s`, then the
  `L`-series of the convolution power `f ^ k` has sum `a ^ k`.
-/

public section

open scoped LSeries.notation

namespace TauCeti

/-- Away from `0`, `toArithmeticFunction f` evaluates to `f`. -/
@[simp]
theorem toArithmeticFunction_apply {R : Type*} [Zero R] (f : ℕ → R) {n : ℕ} (hn : n ≠ 0) :
    toArithmeticFunction f n = f n := by
  simp [toArithmeticFunction, hn]

end TauCeti

namespace ArithmeticFunction

variable {ι : Type*}

/-- The multiplicative identity `1 : ArithmeticFunction ℂ` has `L`-series sum `1` everywhere. -/
protected theorem LSeriesHasSum_one (s : ℂ) : LSeriesHasSum ↗(1 : ArithmeticFunction ℂ) s 1 := by
  rw [one_eq_delta, LSeriesHasSum, funext (LSeries.term_delta s)]
  exact hasSum_ite_eq (1 : ℕ) (1 : ℂ)

/-- The multiplicative identity `1 : ArithmeticFunction ℂ` has an absolutely convergent `L`-series
at every `s : ℂ`. -/
protected theorem LSeriesSummable_one (s : ℂ) : LSeriesSummable ↗(1 : ArithmeticFunction ℂ) s :=
  (ArithmeticFunction.LSeriesHasSum_one s).LSeriesSummable

/-- **Finite convolution product of `LSeriesHasSum`.** If each `f i` (`i ∈ t`) has `L`-series sum
`a i` at `s`, then the Dirichlet convolution product `∏ i ∈ t, f i` has `L`-series sum
`∏ i ∈ t, a i` at `s`. -/
theorem LSeriesHasSum_prod {t : Finset ι} {f : ι → ArithmeticFunction ℂ} {a : ι → ℂ} {s : ℂ}
    (hf : ∀ i ∈ t, LSeriesHasSum ↗(f i) s (a i)) :
    LSeriesHasSum ↗(∏ i ∈ t, f i) s (∏ i ∈ t, a i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa using ArithmeticFunction.LSeriesHasSum_one s
  | insert i t hit ih =>
    rw [Finset.prod_insert hit, Finset.prod_insert hit]
    exact LSeriesHasSum_mul (hf i (Finset.mem_insert_self i t))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- **Finite convolution product of `LSeriesSummable`.** If each `f i` (`i ∈ t`) has an absolutely
convergent `L`-series at `s`, so does `∏ i ∈ t, f i`. -/
theorem LSeriesSummable_prod {t : Finset ι} {f : ι → ArithmeticFunction ℂ} {s : ℂ}
    (hf : ∀ i ∈ t, LSeriesSummable ↗(f i) s) :
    LSeriesSummable ↗(∏ i ∈ t, f i) s :=
  (LSeriesHasSum_prod fun i hi ↦ (hf i hi).LSeriesHasSum).LSeriesSummable

/-- **The `L`-series of a finite convolution product** of `ℂ`-valued arithmetic functions is the
product of their `L`-series wherever each factor is `LSeriesSummable`. -/
theorem LSeries_prod' {t : Finset ι} {f : ι → ArithmeticFunction ℂ} {s : ℂ}
    (hf : ∀ i ∈ t, LSeriesSummable ↗(f i) s) :
    LSeries ↗(∏ i ∈ t, f i) s = ∏ i ∈ t, LSeries ↗(f i) s :=
  (LSeriesHasSum_prod fun i hi ↦ (hf i hi).LSeriesHasSum).LSeries_eq

/-- **The `L`-series of a finite convolution product** on the common half-plane of absolute
convergence of its factors. -/
theorem LSeries_prod {t : Finset ι} {f : ι → ArithmeticFunction ℂ} {s : ℂ}
    (hf : ∀ i ∈ t, LSeries.abscissaOfAbsConv ↗(f i) < s.re) :
    LSeries ↗(∏ i ∈ t, f i) s = ∏ i ∈ t, LSeries ↗(f i) s :=
  LSeries_prod' fun i hi ↦ LSeriesSummable_of_abscissaOfAbsConv_lt_re (hf i hi)

/-- **Convolution power of `LSeriesHasSum`.** If the `L`-series of `f` has sum `a` at `s`, then the
`L`-series of the convolution power `f ^ k` has sum `a ^ k` at `s`. -/
theorem LSeriesHasSum_pow {f : ArithmeticFunction ℂ} {s a : ℂ} (hf : LSeriesHasSum ↗f s a)
    (k : ℕ) : LSeriesHasSum ↗(f ^ k) s (a ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ArithmeticFunction.LSeriesHasSum_one s
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact LSeriesHasSum_mul ih hf

/-- **An inverse for `L`-series is a Dirichlet inverse.** If `LSeries f s * LSeries g s = 1` for
every `s` in a right half-plane `c < re s`, then `f * g = 1` for the Dirichlet convolution. No
convergence is assumed: a series that does not converge absolutely has `L`-series `0`. -/
theorem mul_eq_one_of_LSeries_mul_eq_one {f g : ArithmeticFunction ℂ} {c : ℝ}
    (hfg : ∀ s : ℂ, c < s.re → LSeries ↗f s * LSeries ↗g s = 1) : f * g = 1 := by
  -- Both series converge absolutely on the half-plane, because their `L`-series do not vanish.
  have hf : ∀ s : ℂ, c < s.re → LSeriesSummable ↗f s := fun s hs ↦ by
    by_contra h
    have h1 := hfg s hs
    rw [LSeries.eq_zero_of_not_LSeriesSummable _ s h, zero_mul] at h1
    exact zero_ne_one h1
  have hg : ∀ s : ℂ, c < s.re → LSeriesSummable ↗g s := fun s hs ↦ by
    by_contra h
    have h1 := hfg s hs
    rw [LSeries.eq_zero_of_not_LSeriesSummable _ s h, mul_zero] at h1
    exact zero_ne_one h1
  have habs {F : ℕ → ℂ} (hF : ∀ s : ℂ, c < s.re → LSeriesSummable F s) :
      LSeries.abscissaOfAbsConv F < ⊤ :=
    (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
      hF y (by rwa [Complex.ofReal_re])).trans_lt (EReal.coe_lt_top c)
  -- The `L`-series of `f * g` and of `1` agree on the real numbers greater than `c`.
  have hev : (fun x : ℝ ↦ LSeries ↗(f * g) x) =ᶠ[Filter.atTop]
      fun x ↦ LSeries ↗(1 : ArithmeticFunction ℂ) x := by
    filter_upwards [Filter.eventually_gt_atTop c] with x hx
    have hx' : c < (x : ℂ).re := by rwa [Complex.ofReal_re]
    rw [LSeries_mul' (hf _ hx') (hg _ hx'), hfg _ hx',
      (ArithmeticFunction.LSeriesHasSum_one (x : ℂ)).LSeries_eq]
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · rw [ArithmeticFunction.map_zero, ArithmeticFunction.map_zero]
  · exact LSeries.eq_of_LSeries_eventually_eq
      (habs fun s hs ↦ LSeriesSummable_mul (hf s hs) (hg s hs))
      (habs fun s _ ↦ ArithmeticFunction.LSeriesSummable_one s) hev hn

end ArithmeticFunction
