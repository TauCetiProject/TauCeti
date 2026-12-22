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

import TauCeti.MeasureTheory.Group.Convolution.Countable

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

* `MeasureTheory.Measure.lintegral_fringeCount`: Janson's identity, a case of the formula
  `TauCeti.PlaneTree.lintegral_fringeCount_simplyGeneratedLaw` for simply generated trees.
* `MeasureTheory.Measure.lintegral_fringeSum` and `MeasureTheory.Measure.integral_fringeSum`: the
  expectation of an additive functional, for toll functions with values in `[0, ∞]` and in a
  Banach space. They are cases of `TauCeti.PlaneTree.lintegral_fringeSum_simplyGeneratedLaw` and
  `TauCeti.PlaneTree.integral_fringeSum_simplyGeneratedLaw`.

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
    rw [← bgwLaw_vertexCount, natCast_mul_bgwLaw_vertexCount ν hn]
  rw [sizeConditionedLaw_def, lintegral_fringeCount_simplyGeneratedLaw _ hs,
    ← convolutionPower_apply_singleton, ← hZ, bgwLaw_singleton, ← weight_def,
    ENNReal.mul_div_mul_left _ _ (Nat.cast_ne_zero.2 (by omega)) (ENNReal.natCast_ne_top n),
    ← ENNReal.mul_div_right_comm, mul_comm (s.weight _)]

/-- The expectation of an additive functional with a nonnegative toll function under the BGW tree
conditioned to have `n` vertices. -/
theorem lintegral_fringeSum (ν : Measure ℕ) [IsProbabilityMeasure ν] (n : ℕ)
    (f : PlaneTree Unit → ℝ≥0∞) :
    ∫⁻ t, fringeSum f t ∂ν.sizeConditionedLaw n =
      ∑' s : {s : PlaneTree Unit // s.size ≤ n},
        n * ν.convolutionPower (n - s.val.size) {n - s.val.size} /
          ν.convolutionPower n {n - 1} * bgwLaw ν {s.val.toLocallyFinite} * f s.val := by
  rw [sizeConditionedLaw_def, lintegral_fringeSum_simplyGeneratedLaw]
  refine tsum_congr fun s ↦ ?_
  rw [← lintegral_fringeCount_simplyGeneratedLaw _ s.property, ← sizeConditionedLaw_def,
    lintegral_fringeCount ν s.property]

/-- The expectation of an additive functional under the BGW tree conditioned to have `n` vertices.
The sum has finitely many terms, so the toll function need not be bounded. -/
theorem integral_fringeSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (n : ℕ) (f : PlaneTree Unit → E) :
    ∫ t, fringeSum f t ∂ν.sizeConditionedLaw n =
      ∑' s : {s : PlaneTree Unit // s.size ≤ n},
        (n * ν.convolutionPower (n - s.val.size) {n - s.val.size} /
          ν.convolutionPower n {n - 1} * bgwLaw ν {s.val.toLocallyFinite}).toReal • f s.val := by
  rw [sizeConditionedLaw_def, integral_fringeSum_simplyGeneratedLaw]
  refine tsum_congr fun s ↦ ?_
  rw [← lintegral_fringeCount_simplyGeneratedLaw _ s.property, ← sizeConditionedLaw_def,
    lintegral_fringeCount ν s.property]

end MeasureTheory.Measure
