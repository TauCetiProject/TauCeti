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
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Order.Interval.Set.Basic
import TauCeti.Topology.ConnectedComponents

/-!
# Components of a one-dimensional excursion set

For `g : ℝ → ℝ`, a level `u` and `L : ℝ`, the *excursion set* of `g` above `u` in `[0, L]` is
`{t ∈ [0, L] | u ≤ g t}`, and `excursionComponents g u L` is the set of its connected components,
through Mathlib's `connectedComponentIn`.

If `0 ≤ L`, `g` is continuous on `[0, L]`, `g 0 ≠ u`, and the derivative of `g` does not
vanish at the points of `[0, L]` on the level `u`, then the excursion set has
`1_{g 0 ≥ u} + #upcrossings` components, where the upcrossings are those of
`TauCeti.LevelCrossing.upcrossings`. The left end of every component is either `0` or an
upcrossing: at a left end `a > 0` with `u < g a`, or with `g a = u` and a negative derivative, the
excursion set would extend to the left of `a`. Conversely, `0` (when `u ≤ g 0`) and every
upcrossing are left ends of their components, since `g < u` just before an upcrossing. So the map
sending a point to its component is a bijection from these points onto the components, and the
proof does not require a separate finiteness argument. An upcrossing at `L` gives the one-point
component `{L}`.

The hypothesis `g 0 ≠ u` cannot be dropped: for `g t = t`, `u = 0` and `L = 1` the excursion set
`[0, 1]` has one component, but `0` is an upcrossing and `u ≤ g 0`.

## Main definitions

* `TauCeti.LevelCrossing.excursionComponents g u L`: the components of the excursion set, with
  `TauCeti.LevelCrossing.mem_excursionComponents`.

## Main results

* `TauCeti.LevelCrossing.encard_excursionComponents_eq_of_continuousOn`: the component count
  for `g` continuous on `[0, L]`.
* `TauCeti.LevelCrossing.encard_excursionComponents_eq`: the same for `C¹` functions.
* `TauCeti.LevelCrossing.encard_excursionComponents_const`: the number of components for a constant
  function.
* `TauCeti.LevelCrossing.encard_excursionComponents_comp_const_sub`: reversing the interval does not
  change the number of components.
* `TauCeti.LevelCrossing.encard_levelSet_add_eq_two_mul_encard_upcrossings_add`: up to the values at
  the two ends of the interval, half of the points on the level are upcrossings.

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
  have haS : a ∈ {t ∈ Icc 0 L | u ≤ g t} := ⟨haI, hga.ge⟩
  have haC := mem_connectedComponentIn haS
  have hrC := isPreconnected_connectedComponentIn.Icc_subset hs haC
    ⟨(le_max_left _ _).trans hr.1.le, hr.2.le⟩
  exact (hleft r ⟨(le_max_right _ _).trans_lt hr.1, hr.2⟩).not_ge
    (connectedComponentIn_subset _ _ hrC).2

/-- The least point of the component of a point of the excursion set is `0` or an upcrossing. -/
private theorem sInf_mem_connectedComponentIn (hg : ContinuousOn g (Icc 0 L))
    (hreg : ∀ t ∈ Icc 0 L, g t = u → deriv g t ≠ 0) {t : ℝ}
    (ht : t ∈ {t ∈ Icc 0 L | u ≤ g t}) :
    sInf (connectedComponentIn {t ∈ Icc 0 L | u ≤ g t} t) ∈
      ({t ∈ {t ∈ Icc 0 L | u ≤ g t} | t = 0} ∪ upcrossings g u L) ∩
        connectedComponentIn {t ∈ Icc 0 L | u ≤ g t} t := by
  set S := {t ∈ Icc 0 L | u ≤ g t}
  set c := connectedComponentIn S t
  have hS : IsClosed S :=
    hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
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
    have hevS : ∀ᶠ s in 𝓝[<] a, s ∈ S := by
      filter_upwards [hev, Ioo_mem_nhdsLT ha0] with s hs hs0
      exact ⟨⟨hs0.1.le, hs0.2.le.trans haS.1.2⟩, hs⟩
    obtain ⟨s, hsS, hs⟩ := ((frequently_notMem_nhdsLT_of_isLeast_connectedComponentIn
      ⟨haC, fun s hs => csInf_le hbdd hs⟩).and_eventually hevS).exists
    exact hsS hs
  rcases eq_or_lt_of_le haS.1.1 with h0 | h0
  · exact Or.inl ⟨haS, h0.symm⟩
  right
  rcases lt_or_eq_of_le haS.2 with hgt | heq
  · have hleft : ContinuousWithinAt g (Iio a) a :=
      (hg a haS.1).mono_of_mem_nhdsWithin (Icc_mem_nhdsLT_of_mem ⟨h0, haS.1.2⟩)
    exact absurd ⟨h0, (hleft.eventually (lt_mem_nhds hgt)).mono fun _ hs => hs.le⟩ hnot
  have hne := hreg a haS.1 heq.symm
  have hda := (differentiableAt_of_deriv_ne_zero hne).hasDerivAt
  rcases hne.lt_or_gt with hneg | hpos
  · refine absurd ⟨h0, ?_⟩ hnot
    have := hda.neg.hasDerivWithinAt.eventually_nhdsLT_lt_of_pos (neg_pos.2 hneg)
    exact this.mono fun s hs => by rw [heq]; exact (neg_lt_neg_iff.1 hs).le
  · exact mem_upcrossings_of_hasDerivAt haS.1 heq.symm hda hpos

/-- **Components and upcrossings**: if `0 ≤ L`, `g` is continuous on `[0, L]`, `g 0 ≠ u`, and the
derivative of `g` does not vanish at the points of `[0, L]` on the level `u`, then the excursion
set `{t ∈ [0, L] | u ≤ g t}` has `1_{u ≤ g 0}` plus the number of upcrossings of `u` in `[0, L]`
connected components. -/
theorem encard_excursionComponents_eq_of_continuousOn
    (hg : ContinuousOn g (Icc 0 L)) (hL : 0 ≤ L) (h0 : g 0 ≠ u)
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
      obtain ⟨hA, hC⟩ := sInf_mem_connectedComponentIn hg hreg ht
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
  · have hzeroS : 0 ∈ S := ⟨⟨le_rfl, hL⟩, h⟩
    have hzero : {t ∈ S | t = 0} = {0} :=
      eq_singleton_iff_unique_mem.2 ⟨⟨hzeroS, rfl⟩, fun t ht => ht.2⟩
    rw [hzero, encard_singleton]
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
  encard_excursionComponents_eq_of_continuousOn hg.continuous.continuousOn hL h0 hreg

/-- The excursion set of a constant function `c` in `[0, L]`, `L ≥ 0`, has one component if `u ≤ c`
and none otherwise. -/
theorem encard_excursionComponents_const (c u : ℝ) (hL : 0 ≤ L) :
    (excursionComponents (fun _ ↦ c) u L).encard = if u ≤ c then 1 else 0 := by
  split_ifs with h
  · rw [encard_eq_one]
    refine ⟨Icc 0 L, ?_⟩
    ext s
    simp only [mem_excursionComponents, h, and_true, ofPred_mem_eq, mem_singleton_iff]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact isPreconnected_Icc.connectedComponentIn ht
    · rintro rfl
      have h0 := left_mem_Icc.2 hL
      exact ⟨0, h0, (isPreconnected_Icc.connectedComponentIn h0).symm⟩
  · rw [encard_eq_zero, eq_empty_iff_forall_notMem]
    rintro s hs
    obtain ⟨t, ht, -⟩ := mem_excursionComponents.1 hs
    exact h ht.2

/-! ### Reversal of the interval -/

/-- Reversing the interval `[0, L]` does not change the number of components of the excursion
set. -/
theorem encard_excursionComponents_comp_const_sub (g : ℝ → ℝ) (u L : ℝ) :
    (excursionComponents (fun t ↦ g (L - t)) u L).encard = (excursionComponents g u L).encard := by
  let ρ := Homeomorph.subLeft L
  have hS : {t ∈ Icc 0 L | u ≤ g (L - t)} = ρ '' {t ∈ Icc 0 L | u ≤ g t} := by
    ext t
    simp only [ρ, Homeomorph.coe_subLeft, mem_image, mem_ofPred_eq, mem_Icc]
    refine ⟨fun h ↦ ⟨L - t, ⟨⟨by linarith [h.1.2], by linarith [h.1.1]⟩, h.2⟩, by ring⟩, ?_⟩
    rintro ⟨s, h, rfl⟩
    exact ⟨⟨by linarith [h.1.2], by linarith [h.1.1]⟩, by simpa using h.2⟩
  have himg : excursionComponents (fun t ↦ g (L - t)) u L =
      image ρ '' excursionComponents g u L := by
    ext c
    simp only [mem_excursionComponents, hS, mem_image]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨_, ⟨t, ht, rfl⟩, ρ.image_connectedComponentIn ht⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨_, ⟨t, ht, rfl⟩, ρ.image_connectedComponentIn ht⟩
  rw [himg, (image_injective.2 ρ.injective).encard_image]

/-- **Upcrossings and level points.** Let `g` be continuous on `[0, L]`, with `g 0 ≠ u`, `g L ≠ u`
and a nonzero derivative at every point of `[0, L]` on the level `u`. Up to the values at the two
ends, half of these points are upcrossings: with `N` the number of points of `[0, L]` on the level
`u`, `N + 1_{u ≤ g L} = 2 #upcrossings + 1_{u ≤ g 0}`. -/
theorem encard_levelSet_add_eq_two_mul_encard_upcrossings_add (hg : ContinuousOn g (Icc 0 L))
    (hL : 0 ≤ L) (h0 : g 0 ≠ u) (hgL : g L ≠ u) (hreg : ∀ t ∈ Icc 0 L, g t = u → deriv g t ≠ 0) :
    {t ∈ Icc 0 L | g t = u}.encard + (if u ≤ g L then 1 else 0) =
      2 * (upcrossings g u L).encard + if u ≤ g 0 then 1 else 0 := by
  have hmaps : MapsTo (fun t ↦ L - t) (Icc 0 L) (Icc 0 L) := fun t ht ↦
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hder (t : ℝ) (ht : t ∈ Icc 0 L) (hgt : g t = u) : HasDerivAt g (deriv g t) t :=
    (differentiableAt_of_deriv_ne_zero (hreg t ht hgt)).hasDerivAt
  -- The downcrossings are the upcrossings of the reversed function.
  let D := {t ∈ Icc 0 L | g t = u ∧ deriv g t < 0}
  have hrev : upcrossings (fun t ↦ g (L - t)) u L = (fun t ↦ L - t) ⁻¹' D := by
    ext t
    refine ⟨fun h ↦ ?_, fun ⟨ht, hgt, hneg⟩ ↦ ?_⟩
    · have ht := hmaps (upcrossings_subset_Icc _ _ _ h)
      have hgt : g (L - t) = u := (mem_upcrossings.1 h).2.1
      have hnn := nonneg_of_hasDerivAt_of_mem_upcrossings ((hder _ ht hgt).comp_const_sub L t) h
      exact ⟨ht, hgt, (neg_nonneg.1 hnn).lt_of_ne (hreg _ ht hgt)⟩
    · refine mem_upcrossings_of_hasDerivAt (by simpa using hmaps ht) hgt
        ((hder _ ht hgt).comp_const_sub L t) (neg_pos.2 hneg)
  have hD : (upcrossings (fun t ↦ g (L - t)) u L).encard = D.encard := by
    rw [hrev]
    exact encard_preimage_of_bijective (Equiv.subLeft L).bijective D
  have hlevel : {t ∈ Icc 0 L | g t = u} = upcrossings g u L ∪ D := by
    ext t
    refine ⟨fun ⟨ht, hgt⟩ ↦ ?_, ?_⟩
    · rcases (hreg t ht hgt).lt_or_gt with h | h
      · exact Or.inr ⟨ht, hgt, h⟩
      · exact Or.inl (mem_upcrossings_of_hasDerivAt ht hgt (hder t ht hgt) h)
    · rintro (h | h)
      · exact ⟨upcrossings_subset_Icc _ _ _ h, apply_eq_of_mem_upcrossings h⟩
      · exact ⟨h.1, h.2.1⟩
  have hdisj : Disjoint (upcrossings g u L) D := disjoint_left.2 fun t ht hD ↦
    (nonneg_of_hasDerivAt_of_mem_upcrossings (hder t hD.1 hD.2.1) ht).not_gt hD.2.2
  -- Count the components of the excursion set from the left and from the right.
  have hleft := encard_excursionComponents_eq_of_continuousOn hg hL h0 hreg
  have hright := encard_excursionComponents_eq_of_continuousOn (g := fun t ↦ g (L - t)) (u := u)
    (hg.comp (by fun_prop) hmaps) hL (by simpa using hgL) fun t ht hgt ↦ by
      rw [deriv_comp_const_sub]
      exact neg_ne_zero.2 (hreg _ (hmaps ht) hgt)
  rw [encard_excursionComponents_comp_const_sub, hleft, hD, sub_zero] at hright
  rw [hlevel, encard_union_eq hdisj, add_assoc, add_comm D.encard, ← hright, two_mul]
  ring

end LevelCrossing

end TauCeti
