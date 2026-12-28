/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.ArySubtree
public import TauCeti.Probability.GaltonWatson.Thinning
public import TauCeti.Probability.GaltonWatson.Tree
import TauCeti.Probability.GaltonWatson.ChildCount

/-!
# `d`-ary subtrees of the Bienaymé–Galton–Watson tree

The Bienaymé–Galton–Watson (BGW) tree with offspring law `ν` contains a `d`-ary subtree at the root
when some set of its vertices contains the root and at least `d` children of each of its elements
(`TauCeti.LocallyFiniteTree.HasRootedArySubtree`). The probability that it does not is the least
`s ∈ [0, 1]` with `P(Bin(L, 1 - s) < d) = s`, where `L` has law `ν`. For `d = 1` the equation is
`f(s) = s`, with `f` the generating function of `ν`, and the theorem is the classical description of
the extinction probability. For `d ≥ 2` the function on the left need not be convex, and the
equation can have several solutions below `1`: for `ν = Bin(3, 9/10)` and `d = 2` they are `2/27`
and `7/27`.

The recursion over the children of the root makes the probability a fixed point. It is the least one
because the probability `q n` of having no `d`-ary subtree of height `n` satisfies `q 0 = 0` and
`q (n + 1) = g (q n)` for the increasing function `g(s) = P(Bin(L, 1 - s) < d)`, so that `q n` stays
below every fixed point of `g`, while `q n` increases to the probability in question.

## Main statements

* `MeasureTheory.Measure.one_sub_bgwLaw_real_hasRootedArySubtreeOfHeight_succ`: the recursion
  `q (n + 1) = P(Bin(L, 1 - q n) < d)`.
* `MeasureTheory.Measure.isLeast_bgwLaw_hasRootedArySubtree`: the probability that the BGW tree has
  no `d`-ary subtree at the root is the least `s ∈ [0, 1]` with `P(Bin(L, 1 - s) < d) = s`
  (Lyons–Peres, Theorem 5.29). No assumption is made on `ν`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Theorem 5.29, pp. 158–159.
* A. G. Pakes and F. M. Dekking, *On family trees and subtrees of simple branching processes*,
  J. Theoret. Probab. 4 (1991), 353–369.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability TauCeti.LocallyFiniteTree
open Filter unitInterval

namespace MeasureTheory.Measure

variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

/-- The probability that fewer than `d` children of the root of the BGW tree have their subtree in
the measurable set `A` is `P(Bin(L, p) < d)`, with `p` the probability of `A`. -/
private theorem one_sub_bgwLaw_real_le_childCount {A : Set LocallyFiniteTree}
    (hA : MeasurableSet A) (d : ℕ) :
    1 - (bgwLaw ν).real {T | d ≤ T.childCount A} =
      (thinLaw ⟨(bgwLaw ν).real A, measureReal_nonneg, measureReal_le_one⟩ ν).real
        (Set.Iio d) := by
  rw [← (isBGW_bgwLaw ν).map_childCount hA,
    map_measureReal_apply (measurable_childCount hA) .of_discrete,
    ← probReal_compl_eq_one_sub (measurableSet_le measurable_const (measurable_childCount hA))]
  congr 1
  ext T
  simp

/-- The probability that the BGW tree has no `d`-ary subtree of height `n + 1` at the root is
`P(Bin(L, p) < d)`, where `L` has law `ν` and `p` is the probability that it has one of
height `n`. -/
theorem one_sub_bgwLaw_real_hasRootedArySubtreeOfHeight_succ (d n : ℕ) :
    1 - (bgwLaw ν).real {T | T.HasRootedArySubtreeOfHeight d (n + 1)} =
      (thinLaw ⟨(bgwLaw ν).real {T | T.HasRootedArySubtreeOfHeight d n}, measureReal_nonneg,
        measureReal_le_one⟩ ν).real (Set.Iio d) := by
  simp only [hasRootedArySubtreeOfHeight_succ]
  exact one_sub_bgwLaw_real_le_childCount ν
    (measurableSet_setOf_hasRootedArySubtreeOfHeight d n) d

/-- The probability that the BGW tree has no `d`-ary subtree at the root is `P(Bin(L, p) < d)`,
where `L` has law `ν` and `p` is the probability that it has one. -/
theorem one_sub_bgwLaw_real_hasRootedArySubtree (d : ℕ) :
    1 - (bgwLaw ν).real {T | T.HasRootedArySubtree d} =
      (thinLaw ⟨(bgwLaw ν).real {T | T.HasRootedArySubtree d}, measureReal_nonneg,
        measureReal_le_one⟩ ν).real (Set.Iio d) := by
  have hset : {T : LocallyFiniteTree | T.HasRootedArySubtree d} =
      {T | d ≤ T.childCount {S | S.HasRootedArySubtree d}} :=
    Set.ext fun _ ↦ hasRootedArySubtree_iff_le_childCount
  conv_lhs => rw [hset]
  exact one_sub_bgwLaw_real_le_childCount ν (measurableSet_setOf_hasRootedArySubtree d) d

/-- The probabilities of a `d`-ary subtree of height `n` at the root of the BGW tree converge to the
probability of a `d`-ary subtree at the root. -/
theorem tendsto_bgwLaw_real_hasRootedArySubtreeOfHeight (d : ℕ) :
    Tendsto (fun n ↦ (bgwLaw ν).real {T | T.HasRootedArySubtreeOfHeight d n}) atTop
      (nhds ((bgwLaw ν).real {T | T.HasRootedArySubtree d})) := by
  rw [setOf_hasRootedArySubtree_eq_iInter]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iInter_atTop
    (fun n ↦ (measurableSet_setOf_hasRootedArySubtreeOfHeight d n).nullMeasurableSet)
    (antitone_setOf_hasRootedArySubtreeOfHeight d) ⟨0, measure_ne_top _ _⟩)

/-- **`d`-ary subtrees of the BGW tree** (Pakes–Dekking; Lyons–Peres, Theorem 5.29). The probability
that the BGW tree with offspring law `ν` has no `d`-ary subtree at the root is the least
`s ∈ [0, 1]` with `P(Bin(L, 1 - s) < d) = s`, where `L` has law `ν`. -/
theorem isLeast_bgwLaw_hasRootedArySubtree (d : ℕ) :
    IsLeast (Subtype.val '' {s : I | (thinLaw (σ s) ν).real (Set.Iio d) = s})
      (1 - (bgwLaw ν).real {T | T.HasRootedArySubtree d}) := by
  refine ⟨⟨σ ⟨(bgwLaw ν).real {T | T.HasRootedArySubtree d}, measureReal_nonneg,
    measureReal_le_one⟩, ?_, by simp⟩, ?_⟩
  · simpa using (one_sub_bgwLaw_real_hasRootedArySubtree ν d).symm
  rintro _ ⟨s, hs, rfl⟩
  refine le_of_tendsto' ((tendsto_bgwLaw_real_hasRootedArySubtreeOfHeight ν d).const_sub 1)
    fun n ↦ ?_
  -- the approximations stay below the fixed point `s`, since `P(Bin(L, p) < d)` decreases with `p`
  induction n with
  | zero => simpa using s.property.1
  | succ n ih =>
    rw [one_sub_bgwLaw_real_hasRootedArySubtreeOfHeight_succ, ← hs]
    have hle : σ s ≤ ⟨(bgwLaw ν).real {T | T.HasRootedArySubtreeOfHeight d n}, measureReal_nonneg,
        measureReal_le_one⟩ := Subtype.coe_le_coe.1 (by simpa using sub_le_comm.1 ih)
    have h := ENNReal.toReal_mono (measure_ne_top _ _)
      ((stochasticLE_thinLaw ν hle).measure_le measurableSet_Ici (IsUpperSet.Ici d))
    rw [← Set.compl_Ici, probReal_compl_eq_one_sub measurableSet_Ici,
      probReal_compl_eq_one_sub measurableSet_Ici]
    exact sub_le_sub_left h 1

end MeasureTheory.Measure
