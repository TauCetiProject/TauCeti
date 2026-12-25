/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Combinatorics.Tree.Plane.Fringe
public import TauCeti.MeasureTheory.Group.Convolution.Power
public import TauCeti.Probability.GaltonWatson.ConditionedTree.Basic
public import TauCeti.Probability.GaltonWatson.Tree

import TauCeti.Combinatorics.Tree.Plane.SimplyGenerated.Fringe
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

/-- For the weights `k ↦ ν {k}`, the expected number of fringe subtrees equal to `s` in a simply
generated tree, written with the convolution powers of `ν` and the law of the BGW tree. The factor
`n` comes from Kemperman's formula `n P(|T| = n) = P(S_n = n - 1)` for the partition function. -/
private theorem weight_mul_tsum_div_partitionFunction_eq (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {n : ℕ} (hn : 1 ≤ n) (s : PlaneTree Unit) :
    s.weight (fun k ↦ ν {k}) * (∑' x : {x : Fin (n - s.size) → ℕ // ∑ i, x i = n - s.size},
        ∏ i, ν {x.val i}) / partitionFunction (fun k ↦ ν {k}) n =
      n * ν.convolutionPower (n - s.size) {n - s.size} / ν.convolutionPower n {n - 1} *
        bgwLaw ν {s.toLocallyFinite} := by
  have hword (m : ℕ) : ∑' x : {x : Fin m → ℕ // ∑ i, x i = m}, ∏ i, ν {x.val i} =
      ν.convolutionPower m {m} := by
    rw [convolutionPower_apply_singleton]
    exact (Equiv.subtypeEquivRight fun x ↦ by rw [List.sum_ofFn]).tsum_eq
      fun x : {x : Fin m → ℕ // (List.ofFn x).sum = m} ↦ ∏ i, ν {x.val i}
  rw [hword, ← natCast_mul_bgwLaw_vertexCount ν hn,
    bgwLaw_vertexCount, bgwLaw_singleton, ← weight_def,
    ENNReal.mul_div_mul_left _ _ (Nat.cast_ne_zero.2 (by omega)) (ENNReal.natCast_ne_top n),
    ← ENNReal.mul_div_right_comm, mul_comm (s.weight _)]

/-- **Janson's fringe identity.** For a tree `s` with `k ≤ n` vertices, the expected number of
fringe subtrees equal to `s` in the BGW tree conditioned to have `n` vertices is
`n P(S_{n-k} = n - k) / P(S_n = n - 1) · P(T = s)`, where `S_m` is a sum of `m` independent
offspring numbers and `T` is the unconditioned BGW tree. -/
theorem lintegral_fringeCount (ν : Measure ℕ) [IsProbabilityMeasure ν] {n : ℕ}
    {s : PlaneTree Unit} (hs : s.size ≤ n) :
    ∫⁻ t, s.fringeCount t ∂ν.sizeConditionedLaw n =
      n * ν.convolutionPower (n - s.size) {n - s.size} / ν.convolutionPower n {n - 1} *
        bgwLaw ν {s.toLocallyFinite} := by
  rw [sizeConditionedLaw_def, lintegral_fringeCount_simplyGeneratedLaw _ hs,
    weight_mul_tsum_div_partitionFunction_eq ν (s.size_pos.trans_le hs)]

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
  rw [weight_mul_tsum_div_partitionFunction_eq ν (s.val.size_pos.trans_le s.property)]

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
  rw [weight_mul_tsum_div_partitionFunction_eq ν (s.val.size_pos.trans_le s.property)]

end MeasureTheory.Measure
