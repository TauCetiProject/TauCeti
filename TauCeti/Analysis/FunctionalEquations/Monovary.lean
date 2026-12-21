/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Algebra.Order.Monovary
public import Mathlib.Topology.Algebra.Order.Archimedean
public import TauCeti.Algebra.Order.BigOperators.Fin
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Topology.Algebra.Order.Field

/-!
# Monovarying sums force an affine relation

Two functions with values in an Archimedean ordered field can vary together without being
affinely related. Requiring their sums over samples of arbitrarily large size to vary together
is much stronger: either one function is constant, or the other is affine in it with
nonnegative slope. In particular, two nonconstant functions with this property differ by an
affine transformation with positive slope.

The sample sizes may range over any infinite set of natural numbers. Padding two samples with
the same observations extends the comparison to every size. Comparing samples made from two
pairs of observations then gives a quadratic polynomial nonnegative at every rational number.
Density and the discriminant criterion force all pairs of increments to be collinear. This
discriminant argument is an alternative to the proof of Borges and Pfanzagl.

This functional equation is the algebraic step in characterizations of exponential families:
if log densities have sample sums that are monotone functions of a common statistic, and one of
them is nonconstant, all of them are affine in that one. If all of them are constant, a constant
statistic suffices.

## References

* R. Borges and J. Pfanzagl, *A characterization of the one parameter exponential family of
  distributions by monotonicity of likelihood ratios*, Z. Wahrscheinlichkeitstheorie verw.
  Gebiete 2 (1963), 111–117, for the affine characterization of monovarying sample sums.
* J. Pfanzagl, *Parametric Statistical Theory*, de Gruyter (1994), Theorem 1.7.16,
  pp. 36–37, for the statistical characterization using monotone sufficient statistics.
-/

public section

open Finset

namespace TauCeti

variable {X K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {f g : X → K}

private theorem monovary_sum_nat_increments
    (h : ∀ n, Monovary (fun x : Fin n → X ↦ ∑ i, f (x i))
      (fun x : Fin n → X ↦ ∑ i, g (x i))) (a b c d : X) (m n : ℕ) :
    0 ≤ ((m : K) * (f b - f a) + n * (f d - f c)) *
      (m * (g b - g a) + n * (g d - g c)) := by
  have hp := (h (m + n)).sub_mul_sub_nonneg
    (Fin.append (fun _ : Fin m ↦ a) (fun _ : Fin n ↦ c))
    (Fin.append (fun _ : Fin m ↦ b) (fun _ : Fin n ↦ d))
  simpa [Fin.sum_univ_add, mul_sub, ← sub_add_sub_comm] using hp

private theorem monovary_sum_int_increments
    (h : ∀ n, Monovary (fun x : Fin n → X ↦ ∑ i, f (x i))
      (fun x : Fin n → X ↦ ∑ i, g (x i))) (a b c d : X) (m : ℤ) (n : ℕ) :
    0 ≤ ((m : K) * (f b - f a) + n * (f d - f c)) *
      (m * (g b - g a) + n * (g d - g c)) := by
  cases m with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, Int.cast_natCast]
    exact monovary_sum_nat_increments h a b c d m n
  | negSucc m =>
    convert monovary_sum_nat_increments h b a c d (m + 1) n using 1
    push_cast
    ring

private theorem monovary_sum_rat_increments
    (h : ∀ n, Monovary (fun x : Fin n → X ↦ ∑ i, f (x i))
      (fun x : Fin n → X ↦ ∑ i, g (x i))) (a b c d : X) (q : ℚ) :
    0 ≤ ((q : K) * (f b - f a) + (f d - f c)) *
      (q * (g b - g a) + (g d - g c)) := by
  have hp := monovary_sum_int_increments h a b c d q.num q.den
  have hd : (q.den : K) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hdiv := div_nonneg hp (sq_nonneg (q.den : K))
  convert hdiv using 1
  rw [Rat.cast_def]
  field_simp

variable [Archimedean K] [TopologicalSpace K] [OrderTopology K]

/-- If all sample sums of `f` and `g` vary together, every two pairs of their increments are
collinear. No nonconstancy assumption is needed. -/
theorem sub_mul_sub_eq_sub_mul_sub_of_monovary_sum
    (h : ∀ n, Monovary (fun x : Fin n → X ↦ ∑ i, f (x i))
      (fun x : Fin n → X ↦ ∑ i, g (x i))) (a b c d : X) :
    (f b - f a) * (g d - g c) = (g b - g a) * (f d - f c) := by
  have hp (t : K) :
      0 ≤ (t * (f b - f a) + (f d - f c)) *
        (t * (g b - g a) + (g d - g c)) := by
    refine Rat.denseRange_cast.induction_on t (isClosed_le continuous_const (by fun_prop)) ?_
    exact monovary_sum_rat_increments h a b c d
  have hd := discrim_le_zero (a := (f b - f a) * (g b - g a))
    (b := (f b - f a) * (g d - g c) + (g b - g a) * (f d - f c))
    (c := (f d - f c) * (g d - g c)) (fun t ↦ by nlinarith only [hp t])
  dsimp [discrim] at hd
  nlinarith [sq_nonneg ((f b - f a) * (g d - g c) - (g b - g a) * (f d - f c))]

/-- The case of `exists_mul_add_of_monovary_sum_of_infinite` in which the sample sums vary
together at every size. -/
private theorem exists_mul_add_of_monovary_sum (hf : ∃ a b, f a ≠ f b)
    (h : ∀ n, Monovary (fun x : Fin n → X ↦ ∑ i, f (x i))
      (fun x : Fin n → X ↦ ∑ i, g (x i))) :
    ∃ r : K, 0 ≤ r ∧ ∃ s : K, ∀ x, g x = r * f x + s := by
  obtain ⟨a, b, hab⟩ := hf
  have hmul : 0 ≤ (f b - f a) * (g b - g a) := by
    simpa using (h 1).sub_mul_sub_nonneg (fun _ ↦ a) (fun _ ↦ b)
  have hne : f b - f a ≠ 0 := sub_ne_zero.mpr hab.symm
  refine ⟨(g b - g a) / (f b - f a), ?_,
    g a - (g b - g a) / (f b - f a) * f a, fun x ↦ ?_⟩
  · rcases mul_nonneg_iff.mp hmul with hp | hn
    · exact div_nonneg hp.2 hp.1
    · exact div_nonneg_of_nonpos hn.2 hn.1
  · have hx := sub_mul_sub_eq_sub_mul_sub_of_monovary_sum h a b a x
    apply (mul_left_cancel₀ hne)
    field_simp
    nlinarith [hx]

/-- If the sample sums of `f` and `g` vary together for infinitely many sizes and `f` is
nonconstant, then `g` is affine in `f` with nonnegative slope. Callers that know the comparison
at every size can take `N = Set.univ`. -/
theorem exists_mul_add_of_monovary_sum_of_infinite {N : Set ℕ} (hN : N.Infinite)
    (hf : ∃ a b, f a ≠ f b)
    (h : ∀ n ∈ N, Monovary (fun x : Fin n → X ↦ ∑ i, f (x i))
      (fun x : Fin n → X ↦ ∑ i, g (x i))) :
    ∃ r : K, 0 ≤ r ∧ ∃ s : K, ∀ x, g x = r * f x + s := by
  refine exists_mul_add_of_monovary_sum hf fun n ↦ ?_
  obtain ⟨m, hm, hnm⟩ := hN.exists_gt n
  exact Fin.monovary_sum_of_le hnm.le (h m hm)

/-- Complete characterization of functions with monovarying sample sums at an infinite set of
sizes. The constant case is necessary: every function monovaries with a constant function. -/
theorem monovary_sum_iff_of_infinite {N : Set ℕ} (hN : N.Infinite) :
    (∀ n ∈ N, Monovary (fun x : Fin n → X ↦ ∑ i, f (x i))
      (fun x : Fin n → X ↦ ∑ i, g (x i))) ↔
      (∀ x y, f x = f y) ∨ ∃ r : K, 0 ≤ r ∧ ∃ s : K, ∀ x, g x = r * f x + s := by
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
      have hdiff : (∑ i, g (y i)) - ∑ i, g (x i) = r * ((∑ i, f (y i)) - ∑ i, f (x i)) := by
        simp_rw [← sum_sub_distrib, hg, add_sub_add_right_eq_sub, ← mul_sub, mul_sum]
      rw [hdiff, mul_left_comm]
      exact mul_nonneg hr (mul_self_nonneg _)

end TauCeti
