/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Combinatorics.Tree.Plane.Fringe
public import TauCeti.Combinatorics.Tree.Plane.SimplyGenerated.Basic

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegrableOn
import TauCeti.Combinatorics.Tree.Plane.Enumeration

/-!
# Fringe subtrees of simply generated plane trees

For a weight sequence `w` and a plane tree `s` with at most `n` vertices, this file computes the
expected number of fringe subtrees equal to `s` in the simply generated tree with `n` vertices: it
is the weight of `s` times the sum of the weights of the words of length `n - |s|` with letter sum
`n - |s|`, divided by the partition function. By linearity this gives the expectation of every
additive functional, since a tree with `n` vertices has only finitely many possible fringe subtrees.

No assumption is made on the normalizer `partitionFunction w n`: when it is `0` or `∞`, both sides
of each formula are `0`.

## Main results

* `TauCeti.PlaneTree.lintegral_fringeCount_simplyGeneratedLaw`: the expected number of fringe
  subtrees equal to a given tree.
* `TauCeti.PlaneTree.lintegral_fringeSum_simplyGeneratedLaw` and
  `TauCeti.PlaneTree.integral_fringeSum_simplyGeneratedLaw`: the expectation of an additive
  functional, for toll functions with values in `[0, ∞]` and in a Banach space.

## References

* S. Janson, *Asymptotic normality of fringe subtrees and additive functionals in conditioned
  Galton–Watson trees*, arXiv:1312.1211v1 (2013), (4.4)–(4.7), p. 14, and Lemma 5.1, p. 16, for the
  expected number of fringe subtrees, and (1.5), p. 2, for additive functionals.
* I. Kortchemski, *random-trees-lean* v1.0.1, module `BGW.Tree.FringeWeight`, theorem
  `BGW.PlaneTree.tsum_weight_fringeSum`: an earlier Lean formalization of the weighted sum of an
  additive functional over the trees of a given size, in a different encoding of plane trees. The
  proofs here are not adapted from it.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.PlaneTree

/-- The expected number of fringe subtrees equal to `s` in the simply generated tree with `n`
vertices, for a tree `s` with at most `n` vertices. Both sides are `0` when the normalizer
`partitionFunction w n` is infinite; when it is `0`, so is the numerator. -/
theorem lintegral_fringeCount_simplyGeneratedLaw (w : ℕ → ℝ≥0∞) {n : ℕ} {s : PlaneTree Unit}
    (hs : s.size ≤ n) :
    ∫⁻ t, s.fringeCount t ∂simplyGeneratedLaw w n =
      s.weight w * (∑' x : {x : Fin (n - s.size) → ℕ // ∑ i, x i = n - s.size},
        ∏ i, w (x.val i)) / partitionFunction w n := by
  rw [← tsum_weight_mul_fringeCount w hs, lintegral_simplyGeneratedLaw]
  simp only [mul_comm]

/-- Under the simply generated law of size `n`, an additive functional is almost surely a finite
sum over the trees with at most `n` vertices. -/
private theorem ae_fringeSum_eq_sum {M : Type*} [AddCommMonoid M] (w : ℕ → ℝ≥0∞) (n : ℕ)
    (f : PlaneTree Unit → M) [Fintype {s : PlaneTree Unit // s.size ≤ n}] :
    ∀ᵐ t ∂simplyGeneratedLaw w n, fringeSum f t =
      ∑ s : {s : PlaneTree Unit // s.size ≤ n}, s.val.fringeCount t • f s.val := by
  filter_upwards [ae_size_eq_simplyGeneratedLaw w n] with t ht
  rw [fringeSum_eq_finsum, ← finsum_eq_sum_of_fintype,
    finsum_subtype_eq_finsum_cond (f := fun s ↦ s.fringeCount t • f s) (fun s ↦ s.size ≤ n)]
  refine finsum_congr fun s ↦ ?_
  by_cases hs : s.size ≤ n
  · simp [hs]
  · simp [hs, fringeCount_eq_zero_of_size_lt (ht.trans_lt (not_le.1 hs))]

/-- The expectation of an additive functional with a nonnegative toll function in the simply
generated tree with `n` vertices. -/
theorem lintegral_fringeSum_simplyGeneratedLaw (w : ℕ → ℝ≥0∞) (n : ℕ)
    (f : PlaneTree Unit → ℝ≥0∞) :
    ∫⁻ t, fringeSum f t ∂simplyGeneratedLaw w n =
      ∑' s : {s : PlaneTree Unit // s.size ≤ n},
        s.val.weight w * (∑' x : {x : Fin (n - s.val.size) → ℕ // ∑ i, x i = n - s.val.size},
          ∏ i, w (x.val i)) / partitionFunction w n * f s.val := by
  have := Fintype.ofFinite {s : PlaneTree Unit // s.size ≤ n}
  rw [lintegral_congr_ae (ae_fringeSum_eq_sum w n f), tsum_fintype,
    lintegral_finsetSum _ fun s _ ↦ measurable_from_top]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [nsmul_eq_mul]
  rw [lintegral_mul_const _ measurable_from_top,
    lintegral_fringeCount_simplyGeneratedLaw w s.property]

/-- The expectation of an additive functional in the simply generated tree with `n` vertices. The
sum has finitely many terms, so the toll function need not be bounded. -/
theorem integral_fringeSum_simplyGeneratedLaw {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (w : ℕ → ℝ≥0∞) (n : ℕ) (f : PlaneTree Unit → E) :
    ∫ t, fringeSum f t ∂simplyGeneratedLaw w n =
      ∑' s : {s : PlaneTree Unit // s.size ≤ n},
        (s.val.weight w * (∑' x : {x : Fin (n - s.val.size) → ℕ // ∑ i, x i = n - s.val.size},
          ∏ i, w (x.val i)) / partitionFunction w n).toReal • f s.val := by
  have := Fintype.ofFinite {s : PlaneTree Unit // s.size ≤ n}
  have hint (s : PlaneTree Unit) :
      Integrable (fun t ↦ (s.fringeCount t : ℝ)) (simplyGeneratedLaw w n) := by
    refine Integrable.of_bound measurable_from_top.aestronglyMeasurable (n : ℝ) ?_
    filter_upwards [ae_size_eq_simplyGeneratedLaw w n] with t ht
    simpa [ht] using s.fringeCount_le_size t
  have hae : ∀ᵐ t ∂simplyGeneratedLaw w n, fringeSum f t =
      ∑ s : {s : PlaneTree Unit // s.size ≤ n}, (s.val.fringeCount t : ℝ) • f s.val := by
    filter_upwards [ae_fringeSum_eq_sum w n f] with t ht
    simpa only [Nat.cast_smul_eq_nsmul] using ht
  rw [integral_congr_ae hae, tsum_fintype,
    integral_finsetSum _ fun s _ ↦ (hint s.val).smul_const _]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [integral_smul_const, ← lintegral_fringeCount_simplyGeneratedLaw w s.property,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ Nat.cast_nonneg _)
      measurable_from_top.aestronglyMeasurable]
  simp only [ENNReal.ofReal_natCast]

end TauCeti.PlaneTree
