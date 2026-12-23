/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Regular.SMul
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Symmetries of four-index arrays

For an array skew in the first pair and invariant under swapping pairs, the last pair is
also skew. Conversely, an array skew in both pairs which satisfies the first Bianchi identity is
invariant under swapping pairs, provided that doubling is injective on the coefficients. The first
Bianchi identity expresses an entry as a difference of crossed entries. When contracted against a
skew two-index array, the crossed entries contribute equally.

## References

* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open scoped BigOperators

namespace TauCeti.FourTensor

/-- Pair symmetry transfers skewness of the first pair to the last pair. -/
theorem antisymm_last_of_antisymm_first_of_swap_pairs {ι A : Type*} [AddCommGroup A]
    (R : ι → ι → ι → ι → A)
    (hfirst : ∀ a b c d, R a b c d = -R b a c d)
    (hpair : ∀ a b c d, R a b c d = R c d a b) (a b c d : ι) :
    R a b c d = -R a b d c := by
  rw [hpair a b c d, hfirst c d a b, hpair d c a b]

/-- **Pair interchange.** An array which is skew in its first pair and in its last pair and
satisfies the first Bianchi identity is unchanged when the two pairs are interchanged, if doubling
is injective on the coefficient group.

The argument abstracts that of
`CovariantDerivative.IsMetricCompatible.inner_curvatureTensor_swap_pairs` for the curvature of a
Riemannian metric, which is a special case. -/
theorem swap_pairs_of_antisymm_of_cyclic_eq_zero {ι A : Type*} [AddCommGroup A]
    (h2 : IsSMulRegular A 2) (R : ι → ι → ι → ι → A)
    (hfirst : ∀ a b c d, R a b c d = -R b a c d)
    (hlast : ∀ a b c d, R a b c d = -R a b d c)
    (hbianchi : ∀ a b c d, R a b c d + R b c a d + R c a b d = 0) (a b c d : ι) :
    R a b c d = R c d a b := by
  have h₁ := hbianchi a b c d
  have h₂ := hbianchi b a d c
  have h₃ := hbianchi c d a b
  have h₄ := hbianchi b c d a
  rw [hfirst b a d c, hlast a b d c] at h₂
  rw [hlast d a c b, hfirst d a b c, hlast a c d b, hfirst a c b d] at h₃
  rw [hlast b c d a, hlast c d b a, hlast d b c a] at h₄
  refine h2 ?_
  dsimp only
  linear_combination (norm := module) h₁ + h₂ - h₃ + h₄

/-- First Bianchi expresses a curvature component as the difference of the two crossed
components. -/
theorem eq_sub_of_swap_pairs_of_cyclic_eq_zero {ι A : Type*} [AddCommGroup A]
    (R : ι → ι → ι → ι → A)
    (hfirst : ∀ a b c d, R a b c d = -R b a c d)
    (hpair : ∀ a b c d, R a b c d = R c d a b)
    (hbianchi : ∀ a b c d, R a b c d + R b c a d + R c a b d = 0)
    (a b p q : ι) : R a b p q = R a p b q - R a q b p := by
  have hlast := antisymm_last_of_antisymm_first_of_swap_pairs R hfirst hpair
  have h := hbianchi a p b q
  rw [hpair p b a q, hlast a q p b, hfirst b a p q] at h
  rw [← sub_eq_add_neg, ← sub_eq_add_neg, sub_eq_zero] at h
  exact h.symm

/-- First Bianchi contracts crossed entries against a skew array to half of the
ordered-pair action, with external arguments in the ambient index type. -/
theorem two_mul_sum_crossed_mul_eq_sum_mul_of_skew {ι J K : Type*} [Fintype ι] [CommRing K]
    (R : J → J → J → J → K) (e : ι → J) (P : ι → ι → K)
    (hfirst : ∀ a b c d, R a b c d = -R b a c d)
    (hpair : ∀ a b c d, R a b c d = R c d a b)
    (hbianchi : ∀ a b c d, R a b c d + R b c a d + R c a b d = 0)
    (hP : ∀ a b, P a b = -P b a) (a b : J) :
    2 * (∑ d, ∑ f, R a (e d) b (e f) * P d f) =
      ∑ d, ∑ f, R a b (e d) (e f) * P d f := by
  have hpoint := eq_sub_of_swap_pairs_of_cyclic_eq_zero R hfirst hpair hbianchi a b
  have hswap : (∑ d, ∑ f, R a (e f) b (e d) * P d f) =
      -(∑ d, ∑ f, R a (e d) b (e f) * P d f) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [hP f d, mul_neg]
  simp only [hpoint, sub_mul, Finset.sum_sub_distrib, hswap]
  ring

end TauCeti.FourTensor
