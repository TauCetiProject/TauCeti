/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Connected.Basic
public import TauCeti.Probability.RandomField.Excursion.Upcrossings
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Order.Interval.Set.Basic
import TauCeti.Topology.ConnectedComponents

/-!
# Components of a one-dimensional excursion set

For `g : ℝ → ℝ`, a level `u` and `L : ℝ`, the *excursion set* of `g` above `u` in `[0, L]` is
`{t ∈ [0, L] | u ≤ g t}`, and `excursionComponents g u L` is the set of its connected components,
through Mathlib's `connectedComponentIn`.

If `g` is differentiable at every point of `[0, L]`, `g 0 ≠ u`, and the derivative of `g` does not
vanish at the points of `[0, L]` on the level `u`, then the excursion set has
`1_{g 0 ≥ u} + #upcrossings` components, where the upcrossings are those of
`TauCeti.LevelCrossing.upcrossings`. The left end of every component is either `0` or an
upcrossing: at a left end `a > 0` with `u < g a`, or with `g a = u` and a negative derivative, the
excursion set would extend to the left of `a`. Conversely, `0` (when `u ≤ g 0`) and every
upcrossing are left ends of their components, since `g < u` just before an upcrossing. So the map
sending a point to its component is a bijection from these points onto the components. No
finiteness is needed: both sides may be infinite. An upcrossing at `L` gives the one-point
component `{L}`.

The hypothesis `g 0 ≠ u` cannot be dropped: for `g t = t`, `u = 0` and `L = 1` the excursion set
`[0, 1]` has one component, but `0` is an upcrossing and `u ≤ g 0`.

## Main definitions

* `TauCeti.LevelCrossing.excursionComponents g u L`: the components of the excursion set, with
  `TauCeti.LevelCrossing.mem_excursionComponents`.

## Main results

* `TauCeti.LevelCrossing.encard_excursionComponents_eq_of_differentiableAt`: the component count
  for `g` differentiable at the points of `[0, L]`.
* `TauCeti.LevelCrossing.encard_excursionComponents_eq`: the same for `C¹` functions.

## References

The definition `excursionComponents` follows `MSSS/RandomFields/Excursion.lean` of B. Braams,
`lean-MSSS`, <https://github.com/bjbraams/lean-MSSS>.

* R. J. Adler and J. E. Taylor, *Random Fields and Geometry*, Springer Monographs in
  Mathematics, Springer, 2007, (11.1.5), p. 265.
-/

public section

open Filter Set Topology

namespace TauCeti

namespace LevelCrossing

/-- The connected components of the excursion set `{t ∈ [0, L] | u ≤ g t}` of `g` above the
level `u` in `[0, L]`. -/
def excursionComponents (g : ℝ → ℝ) (u L : ℝ) : Set (Set ℝ) :=
  {c | ∃ t ∈ {t ∈ Icc 0 L | u ≤ g t}, c = connectedComponentIn {t ∈ Icc 0 L | u ≤ g t} t}

variable {g : ℝ → ℝ} {u L : ℝ}

/-- The defining property of the components of the excursion set. -/
@[simp]
theorem mem_excursionComponents {c : Set ℝ} :
    c ∈ excursionComponents g u L ↔
      ∃ t ∈ {t ∈ Icc 0 L | u ≤ g t}, c = connectedComponentIn {t ∈ Icc 0 L | u ≤ g t} t := by
  rw [excursionComponents, mem_ofPred_eq]

/-- `0`, when it lies in the excursion set, and every upcrossing are the least points of their
components. -/
private theorem le_of_mem_connectedComponentIn {a s : ℝ}
    (ha : a ∈ {t ∈ {t ∈ Icc 0 L | u ≤ g t} | t = 0} ∪ upcrossings g u L)
    (hs : s ∈ connectedComponentIn {t ∈ Icc 0 L | u ≤ g t} a) : a ≤ s := by
  have hsS := connectedComponentIn_subset _ _ hs
  rcases ha with ⟨-, rfl⟩ | ha
  · exact hsS.1.1
  obtain ⟨haI, hga, ε, hε, hleft, -⟩ := mem_upcrossings.1 ha
  by_contra! hsa
  obtain ⟨r, hr⟩ := exists_between (max_lt hsa (by linarith : a - ε < a))
  have haC := mem_connectedComponentIn (show a ∈ {t ∈ Icc 0 L | u ≤ g t} from ⟨haI, hga.ge⟩)
  have hrC := isPreconnected_connectedComponentIn.Icc_subset hs haC
    ⟨(le_max_left _ _).trans hr.1.le, hr.2.le⟩
  exact (hleft r ⟨(le_max_right _ _).trans_lt hr.1, hr.2⟩).not_ge
    (connectedComponentIn_subset _ _ hrC).2

/-- The least point of the component of a point of the excursion set is `0` or an upcrossing. -/
private theorem sInf_mem_connectedComponentIn (hd : ∀ t ∈ Icc 0 L, DifferentiableAt ℝ g t)
    (hreg : ∀ t ∈ Icc 0 L, g t = u → deriv g t ≠ 0) {t : ℝ}
    (ht : t ∈ {t ∈ Icc 0 L | u ≤ g t}) :
    sInf (connectedComponentIn {t ∈ Icc 0 L | u ≤ g t} t) ∈
      ({t ∈ {t ∈ Icc 0 L | u ≤ g t} | t = 0} ∪ upcrossings g u L) ∩
        connectedComponentIn {t ∈ Icc 0 L | u ≤ g t} t := by
  set S := {t ∈ Icc 0 L | u ≤ g t}
  set c := connectedComponentIn S t
  have hS : IsClosed S :=
    ContinuousOn.preimage_isClosed_of_isClosed
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt) isClosed_Icc isClosed_Ici
  have hcS : c ⊆ S := connectedComponentIn_subset S t
  have hc : IsClosed c := hS.connectedComponentIn
  have hbdd : BddBelow c := ⟨0, fun s hs => (hcS hs).1.1⟩
  set a := sInf c
  have haC : a ∈ c := hc.csInf_mem ⟨t, mem_connectedComponentIn ht⟩ hbdd
  refine ⟨?_, haC⟩
  have haS := hcS haC
  -- The excursion set does not extend to the left of `a`.
  have hnot : ¬ (0 < a ∧ ∀ᶠ s in 𝓝[<] a, u ≤ g s) := by
    rintro ⟨ha0, hev⟩
    obtain ⟨b, hb, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hev
    set b' := max b 0
    have hIS : Ioc b' a ⊆ S := fun s hs => by
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · exact haS
      · exact ⟨⟨(le_max_right b 0).trans hs.1.le, hlt.le.trans haS.1.2⟩,
          hsub ⟨(le_max_left b 0).trans_lt hs.1, hlt⟩⟩
    have hsub' := ((isPreconnected_Ioc.union a (show a ∈ Ioc b' a from ⟨max_lt hb ha0, le_rfl⟩) haC
      isPreconnected_connectedComponentIn).subset_connectedComponentIn
      (Or.inr (mem_connectedComponentIn ht)) (union_subset hIS hcS))
    have hb' : b' < a := max_lt hb ha0
    have hm : (b' + a) / 2 ∈ c := hsub' (Or.inl ⟨by linarith, by linarith⟩)
    linarith [csInf_le hbdd hm, max_lt hb ha0]
  rcases eq_or_lt_of_le haS.1.1 with h0 | h0
  · exact Or.inl ⟨haS, h0.symm⟩
  right
  have hda := (hd a haS.1).hasDerivAt
  rcases lt_or_eq_of_le haS.2 with hgt | heq
  · exact absurd ⟨h0, (hda.continuousAt.eventually (lt_mem_nhds hgt)).filter_mono
      nhdsWithin_le_nhds |>.mono fun s hs => hs.le⟩ hnot
  rcases (hreg a haS.1 heq.symm).lt_or_gt with hneg | hpos
  · refine absurd ⟨h0, ?_⟩ hnot
    have := hda.neg.hasDerivWithinAt.eventually_nhdsLT_lt_of_pos (neg_pos.2 hneg)
    exact this.mono fun s hs => by rw [heq]; exact (neg_lt_neg_iff.1 hs).le
  · exact mem_upcrossings_of_hasDerivAt haS.1 heq.symm hda hpos

/-- **Components and upcrossings**: if `g` is differentiable at every point of `[0, L]`,
`0 ≤ L`, `g 0 ≠ u`, and the derivative of `g` does not vanish at the points of `[0, L]` on the
level `u`, then the excursion set `{t ∈ [0, L] | u ≤ g t}` has `1_{u ≤ g 0}` plus the number of
upcrossings of `u` in `[0, L]` connected components (both sides may be `⊤`). -/
theorem encard_excursionComponents_eq_of_differentiableAt
    (hd : ∀ t ∈ Icc 0 L, DifferentiableAt ℝ g t) (hL : 0 ≤ L) (h0 : g 0 ≠ u)
    (hreg : ∀ t ∈ Icc 0 L, g t = u → deriv g t ≠ 0) :
    (excursionComponents g u L).encard =
      (if u ≤ g 0 then 1 else 0) + (upcrossings g u L).encard := by
  set S := {t ∈ Icc 0 L | u ≤ g t}
  set A := {t ∈ S | t = 0} ∪ upcrossings g u L
  have hAS : A ⊆ S := union_subset (fun _ ht => ht.1) fun t ht =>
    ⟨upcrossings_subset_Icc g u L ht, (apply_eq_of_mem_upcrossings ht).ge⟩
  have himg : excursionComponents g u L = connectedComponentIn S '' A := by
    ext c
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨hA, hC⟩ := sInf_mem_connectedComponentIn hd hreg ht
      exact ⟨_, hA, (connectedComponentIn_eq hC).symm⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, hAS ha, rfl⟩
  have hinj : InjOn (connectedComponentIn S) A := fun a ha b hb hab => by
    refine le_antisymm (le_of_mem_connectedComponentIn ha ?_)
      (le_of_mem_connectedComponentIn hb ?_)
    · rw [hab]
      exact mem_connectedComponentIn (hAS hb)
    · rw [← hab]
      exact mem_connectedComponentIn (hAS ha)
  have hdisj : Disjoint {t ∈ S | t = 0} (upcrossings g u L) :=
    disjoint_left.2 fun t ht hu => h0 (ht.2 ▸ apply_eq_of_mem_upcrossings hu)
  rw [himg, hinj.encard_image, encard_union_eq hdisj]
  congr 1
  split_ifs with h
  · rw [show {t ∈ S | t = 0} = {0} from
      eq_singleton_iff_unique_mem.2 ⟨⟨⟨⟨le_rfl, hL⟩, h⟩, rfl⟩, fun t ht => ht.2⟩, encard_singleton]
  · rw [encard_eq_zero, eq_empty_iff_forall_notMem]
    rintro _ ⟨⟨-, ht⟩, rfl⟩
    exact h ht

/-- **Components and upcrossings** for a `C¹` function: if `0 ≤ L`, `g 0 ≠ u`, and the derivative
of `g` does not vanish at the points of `[0, L]` on the level `u`, then the excursion set
`{t ∈ [0, L] | u ≤ g t}` has `1_{u ≤ g 0}` plus the number of upcrossings of `u` in `[0, L]`
connected components. -/
theorem encard_excursionComponents_eq (hg : ContDiff ℝ 1 g) (hL : 0 ≤ L) (h0 : g 0 ≠ u)
    (hreg : ∀ t ∈ Icc 0 L, g t = u → deriv g t ≠ 0) :
    (excursionComponents g u L).encard =
      (if u ≤ g 0 then 1 else 0) + (upcrossings g u L).encard :=
  encard_excursionComponents_eq_of_differentiableAt
    (fun _ _ => (hg.differentiable one_ne_zero).differentiableAt) hL h0 hreg

end LevelCrossing

end TauCeti
