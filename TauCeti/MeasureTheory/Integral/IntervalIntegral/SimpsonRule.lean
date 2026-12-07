/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.IteratedDeriv.Within
import TauCeti.MeasureTheory.Integral.IntervalIntegral.PeanoKernel

/-!
# The composite Simpson rule

With `n` panels of width `2h`, `h = (b - a) / (2n)`, the composite Simpson rule approximates
`∫_a^b f` by

`S_n(f) = (h / 3) ∑_{j < n} (f(a + 2jh) + 4 f(a + (2j + 1)h) + f(a + (2j + 2)h))`

(`TauCeti.simpsonRule`). For `n ≥ 1` it integrates every cubic polynomial exactly
(`TauCeti.integral_eq_simpsonRule_of_natDegree_le`), and for `a ≤ b`, `n ≥ 1` and `f` of class
`C⁴` on `[a, b]` its error has the mean value form

`∫_a^b f - S_n(f) = -(b - a) h⁴ / 180 · f⁽⁴⁾(ξ)`

for some `ξ ∈ [a, b]`, the derivative being taken within `[a, b]`
(`TauCeti.exists_integral_sub_simpsonRule_eq`). For `n = 1` the constant is `(b - a)⁵ / 2880`.

On a single panel `[c, d]` Simpson's rule is exact in degree `3` and its Peano kernel of order `3`
is `u³ (3u - 2(d - c)) / 12 ≤ 0`, `u = t - c`, on the left half of the panel, and the mirror image
on the right half. The mean value form of the Peano kernel theorem
(`TauCeti.exists_integral_sub_sum_eq_of_peanoKernel_sign`) gives the error
`-(d - c)⁵ / 2880 · f⁽⁴⁾(ξ)` on the panel. Summing over the panels, the mean of the values of the
continuous `f⁽⁴⁾` at the points so obtained is again a value of `f⁽⁴⁾` on `[a, b]`.

The splitting of the rule and of its error over the panels follows Mathlib's
`Mathlib/MeasureTheory/Integral/IntervalIntegral/TrapezoidalRule.lean`
(`sum_trapezoidal_integral_adjacent_intervals`, `sum_trapezoidal_error_adjacent_intervals`).

## Main definitions

* `TauCeti.simpsonRule f n a b`: the composite Simpson rule with `n` panels on `[a, b]`.

## Main results

* `TauCeti.sum_simpsonRule_adjacent_intervals`: the composite rule is the sum of the one-panel
  rules on its panels.
* `TauCeti.integral_eq_simpsonRule_of_natDegree_le`: for `n ≥ 1`, Simpson's rule is exact on
  cubics.
* `TauCeti.exists_integral_sub_simpsonRule_eq`: the mean value form of the error.

## References

* M. Abramowitz and I. A. Stegun (eds.), *Handbook of Mathematical Functions*, National Bureau of
  Standards Applied Mathematics Series 55, formulas 25.4.5 and 25.4.6, p. 886.
-/

public section

open Polynomial Set MeasureTheory intervalIntegral
open scoped Nat

namespace TauCeti

/-- The composite Simpson rule for `f` on `[a, b]` with `n` panels of width `2h`,
`h = (b - a) / (2n)`: `(h / 3) ∑_{j < n} (f(a + 2jh) + 4 f(a + (2j + 1)h) + f(a + (2j + 2)h))`.
For `n = 0` it is `0`. -/
noncomputable def simpsonRule (f : ℝ → ℝ) (n : ℕ) (a b : ℝ) : ℝ :=
  (b - a) / (2 * n) / 3 * ∑ j ∈ Finset.range n,
    (f (a + 2 * j * ((b - a) / (2 * n))) + 4 * f (a + (2 * j + 1) * ((b - a) / (2 * n))) +
      f (a + (2 * j + 2) * ((b - a) / (2 * n))))

/-- The defining formula of `simpsonRule`. -/
theorem simpsonRule_def (f : ℝ → ℝ) (n : ℕ) (a b : ℝ) :
    simpsonRule f n a b = (b - a) / (2 * n) / 3 * ∑ j ∈ Finset.range n,
      (f (a + 2 * j * ((b - a) / (2 * n))) + 4 * f (a + (2 * j + 1) * ((b - a) / (2 * n))) +
        f (a + (2 * j + 2) * ((b - a) / (2 * n)))) := (rfl)

/-- Simpson's rule with no panels is `0`. -/
@[simp]
theorem simpsonRule_zero (f : ℝ → ℝ) (a b : ℝ) : simpsonRule f 0 a b = 0 := by
  simp [simpsonRule_def]

/-- Simpson's rule on the degenerate interval `[a, a]` is `0`. -/
@[simp]
theorem simpsonRule_same (f : ℝ → ℝ) (n : ℕ) (a : ℝ) : simpsonRule f n a a = 0 := by
  simp [simpsonRule_def]

/-- Simpson's rule with one panel: `(b - a) / 6 · (f a + 4 f((a + b) / 2) + f b)`. -/
theorem simpsonRule_one (f : ℝ → ℝ) (a b : ℝ) :
    simpsonRule f 1 a b = (b - a) / 6 * (f a + 4 * f ((a + b) / 2) + f b) := by
  rw [simpsonRule_def, Finset.sum_range_one, Nat.cast_zero, Nat.cast_one]
  rw [show a + 2 * 0 * ((b - a) / (2 * 1)) = a by ring,
    show a + (2 * 0 + 1) * ((b - a) / (2 * 1)) = (a + b) / 2 by ring,
    show a + (2 * 0 + 2) * ((b - a) / (2 * 1)) = b by ring]
  ring

/-- The composite Simpson rule with `n` panels of width `h` is the sum of the one-panel rules on
the panels `[a + j h, a + (j + 1) h]`. -/
theorem sum_simpsonRule_adjacent_intervals (f : ℝ → ℝ) (n : ℕ) (a h : ℝ) :
    ∑ j ∈ Finset.range n, simpsonRule f 1 (a + j * h) (a + (j + 1) * h) =
      simpsonRule f n a (a + n * h) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [simpsonRule_def, add_sub_cancel_left, show (n : ℝ) * h / (2 * n) = h / 2 by field_simp,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [simpsonRule_one, show a + 2 * j * (h / 2) = a + j * h by ring,
    show a + (2 * j + 1) * (h / 2) = (a + j * h + (a + (j + 1) * h)) / 2 by ring,
    show a + (2 * j + 2) * (h / 2) = a + (j + 1) * h by ring]
  ring

/-- The error of the composite Simpson rule with `n` panels of width `h` is the sum of the
one-panel errors on the panels `[a + j h, a + (j + 1) h]`. -/
private theorem sum_simpsonRule_error_adjacent_intervals {f : ℝ → ℝ} {n : ℕ} {a h : ℝ}
    (hf : ∀ j < n, IntervalIntegrable f volume (a + j * h) (a + (j + 1) * h)) :
    ∑ j ∈ Finset.range n, ((∫ x in a + j * h..a + (j + 1) * h, f x) -
        simpsonRule f 1 (a + j * h) (a + (j + 1) * h)) =
      (∫ x in a..a + n * h, f x) - simpsonRule f n a (a + n * h) := by
  rw [Finset.sum_sub_distrib, sum_simpsonRule_adjacent_intervals]
  have hsum := sum_integral_adjacent_intervals (μ := volume) (a := fun j : ℕ ↦ a + j * h)
    (n := n) (by exact_mod_cast hf)
  simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one] at hsum
  rw [hsum]

/-- Simpson's rule with one panel integrates every cubic polynomial exactly. -/
private theorem integral_eq_simpsonRule_one_of_natDegree_le {p : ℝ[X]} (hp : p.natDegree ≤ 3)
    (c d : ℝ) : ∫ x in c..d, p.eval x = simpsonRule (fun x ↦ p.eval x) 1 c d := by
  have hev (x : ℝ) : p.eval x = ∑ i ∈ Finset.range 4, p.coeff i * x ^ i :=
    eval_eq_sum_range' (by omega) x
  simp only [hev, simpsonRule_one]
  rw [integral_finsetSum (f := fun i x ↦ p.coeff i * x ^ i)
    fun i _ ↦ (continuous_const.mul (continuous_pow i)).intervalIntegrable _ _]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, intervalIntegral.integral_const_mul,
    integral_pow]
  ring

/-- **Simpson's rule is exact on cubics.** For `n ≥ 1` panels, the composite Simpson rule
integrates every real polynomial of degree at most `3` exactly over `[a, b]`. -/
theorem integral_eq_simpsonRule_of_natDegree_le {p : ℝ[X]} (hp : p.natDegree ≤ 3) {n : ℕ}
    (hn : 0 < n) (a b : ℝ) : ∫ x in a..b, p.eval x = simpsonRule (fun x ↦ p.eval x) n a b := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨h, rfl⟩ : ∃ h, b = a + n * h := ⟨(b - a) / n, by field_simp; ring⟩
  rw [← sub_eq_zero, ← sum_simpsonRule_error_adjacent_intervals fun j _ ↦
    p.continuous.intervalIntegrable _ _]
  exact Finset.sum_eq_zero fun j _ ↦
    sub_eq_zero.2 (integral_eq_simpsonRule_one_of_natDegree_le hp _ _)

/-- One Simpson panel on `[c, d]` as a quadrature rule in the sense of `TauCeti.peanoKernel`: the
weights `(d - c) / 6, 4 (d - c) / 6, (d - c) / 6` at the nodes `c, (c + d) / 2, d`. -/
private theorem sum_fin_three_eq_simpsonRule_one (f : ℝ → ℝ) (c d : ℝ) :
    ∑ i, ![(d - c) / 6, 4 * ((d - c) / 6), (d - c) / 6] i * f (![c, (c + d) / 2, d] i) =
      simpsonRule f 1 c d := by
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, simpsonRule_one]
  ring

/-- The Peano kernel of order `3` of one Simpson panel on `[c, d]` is nonpositive on `[c, d]`:
it is `u³ (3u - 2(d - c)) / 12`, `u = t - c`, on the left half of the panel, and
`v³ (3v - 2(d - c)) / 12`, `v = d - t`, on the right half. -/
private theorem peanoKernel_simpson_nonpos {c d t : ℝ} (ht : t ∈ Icc c d) :
    peanoKernel c d ![(d - c) / 6, 4 * ((d - c) / 6), (d - c) / 6] ![c, (c + d) / 2, d] 3 t ≤
      0 := by
  rw [peanoKernel_of_mem_Icc _ _ _ ht]
  obtain ⟨hct, htd⟩ := ht
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, not_lt.2 hct, ite_false, mul_zero, zero_add]
  by_cases hm : t < (c + d) / 2
  · have hu : 0 ≤ (t - c) ^ 3 := pow_nonneg (by linarith) 3
    simp only [hm, show t < d by linarith, ite_true]
    calc _ = (t - c) ^ 3 * (3 * (t - c) - 2 * (d - c)) / 12 := by push_cast; ring
      _ ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hu (by linarith)) (by norm_num)
  · by_cases hd : t < d
    · have hv : 0 ≤ (d - t) ^ 3 := pow_nonneg (by linarith) 3
      simp only [hm, hd, ite_true, ite_false, mul_zero, zero_add]
      calc _ = (d - t) ^ 3 * (3 * (d - t) - 2 * (d - c)) / 12 := by push_cast; ring
        _ ≤ 0 := div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos hv (by linarith)) (by norm_num)
    · obtain rfl := le_antisymm htd (not_lt.1 hd)
      simp [hm]

/-- **Simpson's rule on one panel.** For `c ≤ d` and `f` of class `C⁴` on `[c, d]`,
`∫_c^d f - S_1(f) = -(d - c)⁵ / 2880 · f⁽⁴⁾(ξ)` for some `ξ ∈ [c, d]`, the derivative being taken
within `[c, d]`. -/
private theorem exists_integral_sub_simpsonRule_one_eq {f : ℝ → ℝ} {c d : ℝ} (hcd : c ≤ d)
    (hf : ContDiffOn ℝ 4 f (Icc c d)) :
    ∃ ξ ∈ Icc c d, (∫ x in c..d, f x) - simpsonRule f 1 c d =
      -((d - c) ^ 5 / 2880) * iteratedDerivWithin 4 f (Icc c d) ξ := by
  have hx : ∀ i, ![c, (c + d) / 2, d] i ∈ Icc c d := by
    intro i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mem_Icc] <;>
      constructor <;> linarith
  obtain ⟨ξ, hξ, h⟩ := exists_integral_sub_sum_eq_of_peanoKernel_sign (m := 3) hx
    (fun p hp ↦ (integral_eq_simpsonRule_one_of_natDegree_le hp c d).trans
      (sum_fin_three_eq_simpsonRule_one _ c d).symm)
    hf (Or.inr fun t ht ↦ peanoKernel_simpson_nonpos ht)
  refine ⟨ξ, hξ, ?_⟩
  rw [sum_fin_three_eq_simpsonRule_one f c d, show (3 + 1)! = 24 from rfl] at h
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, integral_pow] at h
  linear_combination h

/-- **The error of the composite Simpson rule, mean value form.** For `a ≤ b`, `n ≥ 1` panels and
`f` of class `C⁴` on `[a, b]`, there is `ξ ∈ [a, b]` with
`∫_a^b f - S_n(f) = -(b - a) h⁴ / 180 · f⁽⁴⁾(ξ)`, `h = (b - a) / (2n)`, the derivative being taken
within `[a, b]`. (Abramowitz–Stegun 25.4.5 and 25.4.6.) -/
theorem exists_integral_sub_simpsonRule_eq {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContDiffOn ℝ 4 f (Icc a b)) {n : ℕ} (hn : 0 < n) :
    ∃ ξ ∈ Icc a b, (∫ x in a..b, f x) - simpsonRule f n a b =
      -((b - a) * ((b - a) / (2 * n)) ^ 4 / 180) * iteratedDerivWithin 4 f (Icc a b) ξ := by
  rcases hab.eq_or_lt with rfl | hab'
  · exact ⟨a, left_mem_Icc.2 le_rfl, by simp⟩
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  set g := iteratedDerivWithin 4 f (Icc a b)
  have hg : ContinuousOn g (Icc a b) :=
    hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab')
  -- The panels are `[a + j h, a + (j + 1) h]`, `h = (b - a) / n`.
  obtain ⟨h, hb⟩ : ∃ h, b = a + n * h := ⟨(b - a) / n, by field_simp; ring⟩
  have hh0 : 0 < h := by
    have : 0 < (n : ℝ) * h := by linarith
    exact pos_of_mul_pos_right this (Nat.cast_nonneg n)
  have hsub {j : ℕ} (hj : j < n) : Icc (a + j * h) (a + (j + 1) * h) ⊆ Icc a b := by
    have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    exact Icc_subset_Icc (by nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]) (by rw [hb]; nlinarith)
  have hlt (j : ℕ) : a + j * h < a + (j + 1) * h := by nlinarith
  have hpanel : ∀ j ∈ Finset.range n, ∃ ξ ∈ Icc a b,
      (∫ x in a + j * h..a + (j + 1) * h, f x) - simpsonRule f 1 (a + j * h) (a + (j + 1) * h) =
        -(h ^ 5 / 2880) * g ξ := by
    intro j hj
    have hsub := hsub (Finset.mem_range.1 hj)
    obtain ⟨ξ, hξ, heq⟩ := exists_integral_sub_simpsonRule_one_eq (hlt j).le (hf.mono hsub)
    refine ⟨ξ, hsub hξ, ?_⟩
    rw [heq, hf.iteratedDerivWithin_eq_of_subset le_rfl hsub (uniqueDiffOn_Icc (hlt j))
      (uniqueDiffOn_Icc hab') hξ]
    ring
  choose! ξ hξ heq using hpanel
  -- The mean of the values `g (ξ j)` is a value of the continuous `g` on `[a, b]`.
  obtain ⟨ζ, hζ, hζeq⟩ := ((isPreconnected_Icc.image g hg).ordConnected.convex (𝕜 := ℝ)).sum_mem
    (t := Finset.range n) (w := fun _ ↦ (n : ℝ)⁻¹) (z := fun j ↦ g (ξ j))
    (fun _ _ ↦ by positivity) (by simp [hn']) (fun j hj ↦ mem_image_of_mem g (hξ j hj))
  refine ⟨ζ, hζ, ?_⟩
  simp only [smul_eq_mul, ← Finset.mul_sum] at hζeq
  -- Split the error over the panels.
  rw [hb, ← sum_simpsonRule_error_adjacent_intervals fun k hk ↦
      (hf.mono (hsub hk)).continuousOn.intervalIntegrable_of_Icc (hlt k).le,
    Finset.sum_congr rfl heq, ← Finset.mul_sum, hζeq, add_sub_cancel_left]
  field_simp
  ring

end TauCeti
