/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Algebra.Order.Monovary
import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Topology.Instances.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Monovarying sums force an affine relation

Two real functions can vary together without being affinely related. Requiring their sums over
samples of arbitrarily large size to vary together is much stronger: either one function is
constant, or the other is a nonnegative affine function of it. In particular, two nonconstant
functions with this property differ by a positive affine transformation.

The sample sizes may range over any infinite set of natural numbers. Padding two samples with
the same observations extends the comparison to every size. Comparing samples made from two
pairs of observations then gives a quadratic polynomial nonnegative at every rational number.
Density and the discriminant criterion force all pairs of increments to be collinear.

This functional equation is the algebraic step in characterizations of exponential families:
log densities whose sample sums are monotone functions of a common statistic must share one
nonconstant log density as an affine coordinate.

## References

* J. Pfanzagl, *Parametric Statistical Theory*, de Gruyter (1994), Theorem 1.7.16,
  pp. 36–37, for the statistical characterization using monotone sufficient statistics.
-/

public section

open Finset

namespace TauCeti

variable {X : Type*} {f g : X → ℝ}

/-- Comparing sums at an infinite set of sample sizes suffices to compare them at every size.
The two smaller samples are padded with the same observations. -/
theorem monovary_sum_of_infinite {N : Set ℕ} (hN : N.Infinite)
    (h : ∀ n ∈ N, Monovary (fun x : Fin n → X ↦ ∑ i, f (x i))
      (fun x : Fin n → X ↦ ∑ i, g (x i))) (n : ℕ) :
    Monovary (fun x : Fin n → X ↦ ∑ i, f (x i))
      (fun x : Fin n → X ↦ ∑ i, g (x i)) := by
  intro x y hxy
  by_cases hn : n = 0
  · subst n
    simp
  obtain ⟨m, hm, hnm⟩ := hN.exists_gt n
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm.le
  have hpad := h (n + k) hm (i := Fin.addCases x (fun _ ↦ x ⟨0, Nat.pos_of_ne_zero hn⟩))
    (j := Fin.addCases y (fun _ ↦ x ⟨0, Nat.pos_of_ne_zero hn⟩))
  simpa [Fin.sum_univ_add] using hpad (by simpa [Fin.sum_univ_add] using hxy)

private theorem monovary_sum_nat_increments
    (h : ∀ n, Monovary (fun x : Fin n → X ↦ ∑ i, f (x i))
      (fun x : Fin n → X ↦ ∑ i, g (x i))) (a b c d : X) (m n : ℕ) :
    0 ≤ ((m : ℝ) * (f b - f a) + n * (f d - f c)) *
      (m * (g b - g a) + n * (g d - g c)) := by
  have hp := (h (m + n)).sub_mul_sub_nonneg
    (Fin.addCases (fun _ : Fin m ↦ a) (fun _ : Fin n ↦ c))
    (Fin.addCases (fun _ : Fin m ↦ b) (fun _ : Fin n ↦ d))
  simpa [Fin.sum_univ_add, mul_sub, ← sub_add_sub_comm] using hp

private theorem monovary_sum_int_increments
    (h : ∀ n, Monovary (fun x : Fin n → X ↦ ∑ i, f (x i))
      (fun x : Fin n → X ↦ ∑ i, g (x i))) (a b c d : X) (m : ℤ) (n : ℕ) :
    0 ≤ ((m : ℝ) * (f b - f a) + n * (f d - f c)) *
      (m * (g b - g a) + n * (g d - g c)) := by
  cases m with
  | ofNat m => exact monovary_sum_nat_increments h a b c d m n
  | negSucc m =>
    convert monovary_sum_nat_increments h b a c d (m + 1) n using 1
    push_cast
    ring

private theorem monovary_sum_rat_increments
    (h : ∀ n, Monovary (fun x : Fin n → X ↦ ∑ i, f (x i))
      (fun x : Fin n → X ↦ ∑ i, g (x i))) (a b c d : X) (q : ℚ) :
    0 ≤ ((q : ℝ) * (f b - f a) + (f d - f c)) *
      (q * (g b - g a) + (g d - g c)) := by
  have hp := monovary_sum_int_increments h a b c d q.num q.den
  have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hdiv := div_nonneg hp (sq_nonneg (q.den : ℝ))
  convert hdiv using 1
  rw [Rat.cast_def]
  field_simp

/-- If all sample sums of `f` and `g` vary together, every two pairs of their increments are
collinear. No nonconstancy assumption is needed. -/
theorem mul_sub_eq_mul_sub_of_monovary_sum
    (h : ∀ n, Monovary (fun x : Fin n → X ↦ ∑ i, f (x i))
      (fun x : Fin n → X ↦ ∑ i, g (x i))) (a b c d : X) :
    (f b - f a) * (g d - g c) = (g b - g a) * (f d - f c) := by
  have hp (t : ℝ) :
      0 ≤ (t * (f b - f a) + (f d - f c)) *
        (t * (g b - g a) + (g d - g c)) := by
    refine Rat.denseRange_cast.induction_on t (isClosed_le continuous_const (by fun_prop)) ?_
    exact monovary_sum_rat_increments h a b c d
  have hd := discrim_le_zero (a := (f b - f a) * (g b - g a))
    (b := (f b - f a) * (g d - g c) + (g b - g a) * (f d - f c))
    (c := (f d - f c) * (g d - g c)) (fun t ↦ by nlinarith only [hp t])
  dsimp [discrim] at hd
  nlinarith [sq_nonneg ((f b - f a) * (g d - g c) - (g b - g a) * (f d - f c))]

/-- A nonconstant real function determines every function whose sample sums vary together with
its own: the latter is a nonnegative affine function of the former. -/
theorem exists_mul_add_of_monovary_sum (hf : ∃ a b, f a ≠ f b)
    (h : ∀ n, Monovary (fun x : Fin n → X ↦ ∑ i, f (x i))
      (fun x : Fin n → X ↦ ∑ i, g (x i))) :
    ∃ r : ℝ, 0 ≤ r ∧ ∃ s : ℝ, ∀ x, g x = r * f x + s := by
  obtain ⟨a, b, hab⟩ := hf
  have hmul : 0 ≤ (f b - f a) * (g b - g a) := by
    simpa using (h 1).sub_mul_sub_nonneg (fun _ ↦ a) (fun _ ↦ b)
  have hne : f b - f a ≠ 0 := sub_ne_zero.mpr hab.symm
  refine ⟨(g b - g a) / (f b - f a), ?_,
    g a - (g b - g a) / (f b - f a) * f a, fun x ↦ ?_⟩
  · rcases mul_nonneg_iff.mp hmul with hp | hn
    · exact div_nonneg hp.2 hp.1
    · exact div_nonneg_of_nonpos hn.2 hn.1
  · have hx := mul_sub_eq_mul_sub_of_monovary_sum h a b a x
    apply (mul_left_cancel₀ hne)
    field_simp
    nlinarith [hx]

/-- It suffices that sample sums vary together for infinitely many sizes to force a nonnegative
affine relation with any nonconstant coordinate. -/
theorem exists_mul_add_of_monovary_sum_of_infinite {N : Set ℕ} (hN : N.Infinite)
    (hf : ∃ a b, f a ≠ f b)
    (h : ∀ n ∈ N, Monovary (fun x : Fin n → X ↦ ∑ i, f (x i))
      (fun x : Fin n → X ↦ ∑ i, g (x i))) :
    ∃ r : ℝ, 0 ≤ r ∧ ∃ s : ℝ, ∀ x, g x = r * f x + s :=
  exists_mul_add_of_monovary_sum hf (monovary_sum_of_infinite hN h)

/-- Complete characterization of functions with monovarying sample sums at an infinite set of
sizes. The constant case is necessary: every function monovaries with a constant function. -/
theorem monovary_sum_iff_of_infinite {N : Set ℕ} (hN : N.Infinite) :
    (∀ n ∈ N, Monovary (fun x : Fin n → X ↦ ∑ i, f (x i))
      (fun x : Fin n → X ↦ ∑ i, g (x i))) ↔
      (∀ x y, f x = f y) ∨ ∃ r : ℝ, 0 ≤ r ∧ ∃ s : ℝ, ∀ x, g x = r * f x + s := by
  constructor
  · intro h
    by_cases hf : ∃ a b, f a ≠ f b
    · exact Or.inr (exists_mul_add_of_monovary_sum_of_infinite hN hf h)
    · exact Or.inl (by simpa using hf)
  · rintro (hf | ⟨r, hr, s, hg⟩) n _
    · intro x y _
      exact le_of_eq (sum_congr rfl fun i _ ↦ hf (x i) (y i))
    · apply monovary_iff_forall_mul_nonneg.mpr
      intro x y
      simp_rw [hg, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      nlinarith [mul_nonneg hr (sq_nonneg ((∑ i, f (y i)) - ∑ i, f (x i)))]

end TauCeti
