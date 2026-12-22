/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Combinatorics.Tree.Plane.Fringe
public import TauCeti.MeasureTheory.Group.Convolution.Power
public import TauCeti.Probability.GaltonWatson.ConditionedTree
public import TauCeti.Probability.GaltonWatson.Tree

import TauCeti.Combinatorics.Tree.Plane.Enumeration
import TauCeti.Probability.Independence.ConvolutionPower

/-!
# Fringe subtrees of size-conditioned Bienaymé–Galton–Watson trees

Let `T_n` be the Bienaymé–Galton–Watson (BGW) tree with offspring law `ν` conditioned to have `n`
vertices, and let `S_m` be a sum of `m` independent numbers of law `ν`. For a plane tree `s` with
`k ≤ n` vertices, Janson's identity gives the expected number of vertices of `T_n` whose fringe
subtree is `s`:

`E[fringeCount s T_n] = n P(S_{n-k} = n - k) P(T = s) / P(S_n = n - 1)`.

It assumes nothing on the moments of `ν`. By linearity it gives the expectation of every additive
functional `∑_v f (T_{n,v})` of the conditioned tree, since a tree with `n` vertices has only
finitely many possible fringe subtrees.

## Main results

* `TauCeti.PlaneTree.lintegral_fringeCount_simplyGeneratedLaw`: the expected number of fringe
  subtrees equal to `s` in a simply generated tree.
* `MeasureTheory.Measure.lintegral_fringeCount`: Janson's identity.
* `MeasureTheory.Measure.lintegral_fringeSum` and `MeasureTheory.Measure.integral_fringeSum`: the
  expectation of an additive functional, for toll functions with values in `[0, ∞]` and in a
  Banach space.

## Implementation notes

`T_n` has law `MeasureTheory.Measure.sizeConditionedLaw ν n`. When no tree with `n` vertices has
positive probability, this is the zero measure and `P(S_n = n - 1) = 0` for `n ≥ 1`. The
identities then hold with both sides equal to `0`, so they do not assume that `T_n` exists.

## References

* S. Janson, *Asymptotic normality of fringe subtrees and additive functionals in conditioned
  Galton–Watson trees*, arXiv:1312.1211v1 (2013), Lemma
  5.1, p. 16, and (4.4)–(4.7), p. 14.
* I. Kortchemski, *random-trees-lean* v1.0.1, module `BGW.LocallyFinite.FringeLaw`, theorem
  `BGW.LocallyFinite.cond_uniformFringe_eq_tsum`: an earlier Lean formalization of the expectation
  of an additive functional divided by `n`, in a different encoding of plane trees. The proofs here
  are not adapted from it.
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
  rw [← tsum_weight_mul_fringeCount w hs, simplyGeneratedLaw_def, lintegral_smul_measure,
    lintegral_sum_measure, smul_eq_mul, ENNReal.div_eq_inv_mul]
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

end TauCeti.PlaneTree

namespace MeasureTheory.Measure

open TauCeti TauCeti.PlaneTree

/-- **Janson's fringe identity.** For a tree `s` with `k ≤ n` vertices, the expected number of
fringe subtrees equal to `s` in the BGW tree conditioned to have `n` vertices is
`n P(S_{n-k} = n - k) / P(S_n = n - 1) · P(T = s)`, where `S_m` is a sum of `m` independent
offspring numbers and `T` is the unconditioned BGW tree. -/
theorem lintegral_fringeCount (ν : Measure ℕ) [IsProbabilityMeasure ν] {n : ℕ}
    {s : PlaneTree Unit} (hs : s.size ≤ n) :
    ∫⁻ t, s.fringeCount t ∂ν.sizeConditionedLaw n =
      n * ν.convolutionPower (n - s.size) {n - s.size} / ν.convolutionPower n {n - 1} *
        bgwLaw ν {s.toLocallyFinite} := by
  have hn : 1 ≤ n := s.size_pos.trans_le hs
  have hZ : (n : ℝ≥0∞) * partitionFunction (fun k ↦ ν {k}) n = ν.convolutionPower n {n - 1} := by
    rw [mul_partitionFunction_eq_tsum_prod, convolutionPower_apply_singleton]
    exact (Equiv.subtypeEquivRight fun x ↦ by omega).tsum_eq
      fun x : {x : Fin n → ℕ // ∑ i, x i = n - 1} ↦ ∏ i, ν {x.val i}
  rw [sizeConditionedLaw_def, lintegral_fringeCount_simplyGeneratedLaw _ hs,
    ← convolutionPower_apply_singleton, ← hZ, bgwLaw_singleton, ← weight_def,
    ENNReal.mul_div_mul_left _ _ (Nat.cast_ne_zero.2 (by omega)) (ENNReal.natCast_ne_top n),
    ← ENNReal.mul_div_right_comm, mul_comm (s.weight _)]

section FringeSum

variable (ν : Measure ℕ) (n : ℕ)

/-- Under the size-conditioned law, an additive functional is almost surely a finite sum over the
trees with at most `n` vertices. -/
private theorem ae_fringeSum_eq_sum {M : Type*} [AddCommMonoid M] (f : PlaneTree Unit → M)
    [Fintype {s : PlaneTree Unit // s.size ≤ n}] :
    ∀ᵐ t ∂ν.sizeConditionedLaw n, fringeSum f t =
      ∑ s : {s : PlaneTree Unit // s.size ≤ n}, s.val.fringeCount t • f s.val := by
  rw [sizeConditionedLaw_def]
  filter_upwards [ae_size_eq_simplyGeneratedLaw _ n] with t ht
  rw [fringeSum_eq_finsum, ← finsum_eq_sum_of_fintype,
    finsum_subtype_eq_finsum_cond (f := fun s ↦ s.fringeCount t • f s) (fun s ↦ s.size ≤ n)]
  refine finsum_congr fun s ↦ ?_
  by_cases hs : s.size ≤ n
  · simp [hs]
  · simp [hs, fringeCount_eq_zero_of_size_lt (ht.trans_lt (not_le.1 hs))]

variable [IsProbabilityMeasure ν]

/-- The expectation of an additive functional with a nonnegative toll function under the BGW tree
conditioned to have `n` vertices. -/
theorem lintegral_fringeSum (f : PlaneTree Unit → ℝ≥0∞) :
    ∫⁻ t, fringeSum f t ∂ν.sizeConditionedLaw n =
      ∑' s : {s : PlaneTree Unit // s.size ≤ n},
        n * ν.convolutionPower (n - s.val.size) {n - s.val.size} /
          ν.convolutionPower n {n - 1} * bgwLaw ν {s.val.toLocallyFinite} * f s.val := by
  have := Fintype.ofFinite {s : PlaneTree Unit // s.size ≤ n}
  rw [lintegral_congr_ae (ae_fringeSum_eq_sum ν n f), tsum_fintype,
    lintegral_finsetSum _ fun s _ ↦ measurable_from_top]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [nsmul_eq_mul]
  rw [lintegral_mul_const _ measurable_from_top, lintegral_fringeCount ν s.property]

/-- The expectation of an additive functional under the BGW tree conditioned to have `n` vertices.
The sum has finitely many terms, so the toll function need not be bounded. -/
theorem integral_fringeSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : PlaneTree Unit → E) :
    ∫ t, fringeSum f t ∂ν.sizeConditionedLaw n =
      ∑' s : {s : PlaneTree Unit // s.size ≤ n},
        (n * ν.convolutionPower (n - s.val.size) {n - s.val.size} /
          ν.convolutionPower n {n - 1} * bgwLaw ν {s.val.toLocallyFinite}).toReal • f s.val := by
  have := Fintype.ofFinite {s : PlaneTree Unit // s.size ≤ n}
  have hint (s : PlaneTree Unit) :
      Integrable (fun t ↦ (s.fringeCount t : ℝ)) (ν.sizeConditionedLaw n) := by
    refine Integrable.of_bound measurable_from_top.aestronglyMeasurable (n : ℝ) ?_
    rw [sizeConditionedLaw_def]
    filter_upwards [ae_size_eq_simplyGeneratedLaw _ n] with t ht
    simpa [ht] using s.fringeCount_le_size t
  have hae : ∀ᵐ t ∂ν.sizeConditionedLaw n, fringeSum f t =
      ∑ s : {s : PlaneTree Unit // s.size ≤ n}, (s.val.fringeCount t : ℝ) • f s.val := by
    filter_upwards [ae_fringeSum_eq_sum ν n f] with t ht
    simpa only [Nat.cast_smul_eq_nsmul] using ht
  rw [integral_congr_ae hae, tsum_fintype,
    integral_finsetSum _ fun s _ ↦ (hint s.val).smul_const _]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [integral_smul_const, ← lintegral_fringeCount ν s.property,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ Nat.cast_nonneg _)
      measurable_from_top.aestronglyMeasurable]
  simp only [ENNReal.ofReal_natCast]

end FringeSum

end MeasureTheory.Measure
