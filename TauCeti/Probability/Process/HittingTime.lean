/-
Copyright (c) 2026 Tau Ceti Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti Authors
-/
module

public import Mathlib.Probability.Process.HittingTime
public import TauCeti.Probability.Process.HittingTime.Basic
public import Mathlib.Probability.Process.Indistinguishable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Order.Cadlag
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Order.WithBot
import TauCeti.Probability.Process.StoppedValue.Basic
import TauCeti.Probability.Process.Version
import TauCeti.Topology.Order.LeftRight

/-!
# Closed- and open-set hitting times of continuous and right-continuous processes

For right-continuous paths (and in particular continuous paths), the first entrance into a closed
set is attained whenever it is finite, and is strictly after the starting time whenever the initial
value lies outside the target. At a finite first entrance into an arbitrary set the path lies in the
closure of the set (`IsRightContinuous.exists_hittingAfter_eq_and_mem_closure`). Hitting a clopen
set along an everywhere right-continuous adapted process on a second countable, conditionally
complete linear order with the order topology is a stopping time on any raw filtration, without
compact intervals, right continuity, or completion assumptions. Along such a process, the first
entrance into an open set happens strictly before time `t` on an event observed at time `t`, read
off a countable set of earlier times, so it is a stopping time for every right-continuous
filtration to which the process is adapted. In both cases the time axis may have gaps and a
greatest element: the process is observed along a countable dense set of times containing the times
isolated on the right, at which right-continuity gives no information. When a natural-valued
right-continuous path starts at or below `c` and jumps by at most one from earlier times, each
finite closed-ray hit is attained with exact value `c` and strictly precedes the next level hit.

If a path is bounded above on every interval `[a, t]`, its first entrance times after `a` into
`[c k, ∞)` tend to `⊤` when the levels `c k` tend to infinity, without any regularity of the path.
This applies to real càdlàg paths. A left-continuous path starting at or below a level stays at or
below it up to and including its first hit of the closed half-line above the level, provided that
its value at a time is at most its value at any time that this time covers, a condition which is
void on a densely ordered time axis. This also holds up to and including the first time at which the
path exceeds the level.

For general closed targets of continuous paths on a compact time interval, entrance is equivalent
to the minimum distance to the target being zero. Measuring that minimum on a second-countable
compact-interval time axis likewise gives a stopping time on the original filtration, without right
continuity or completion assumptions, whereas ambient almost-everywhere measurability holds for
almost-surely continuous processes via an indistinguishable continuous version. For ordered-valued
continuous paths, first entrance into a singleton coincides with first entrance into the
corresponding closed half-line when the initial state lies on the opposite side, and a path
starting in `[a, b]` remains in `[a, b]` up to its first exit from `(a, b)` (so the stopped path
stays in `[a, b]` thereafter) and hits `{a, b}` when that exit is finite.
Likewise, a continuous path in a pseudometric space starting in a closed ball lies on the sphere at
its first exit from the open ball, when that exit is finite.

A continuous path in a pseudometric space which starts at a distance at least `r` from a point stays
at such a distance up to and including its first entrance into the closed ball of radius `r` about
that point.

On a densely ordered time axis, a continuous path that starts in the closure of an arbitrary set `D`
is on the frontier of `D` at its first exit time from `D`, if that time is finite
(`Continuous.stoppedValue_hittingAfter_compl_mem_frontier`), and up to that time it stays in the
closure of `D` (`Continuous.mem_closure_of_le_hittingAfter_compl`).

Without topology or path-continuity hypotheses, post-composition and negation (including negated
shifted processes over a `SubtractionCommMonoid`) pull target sets back through preimages,
indistinguishable processes have a.e. equal hitting times, and entrance into a union of two sets
is the minimum of the two entrances (on a conditionally complete linear order).
Restrict the measure to the event that the entrance time is finite. For indistinguishable processes
the images of these measures under the position at this time, in the sense of `Measure.map`, are
equal (`ProbabilityTheory.Indistinguishable.map_restrict_stoppedValue_hittingAfter_eq`). They are
the laws of these positions if the positions are almost everywhere measurable.

## References

* Karatzas and Shreve, *Brownian Motion and Stochastic Calculus*, Chapter 1, §2.
* P. E. Protter, *Stochastic Integration and Differential Equations*, second edition, Springer,
  2005, Chapter I, §§1 and 3.
-/

public section

open Filter Set Metric MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace ProbabilityTheory.Indistinguishable

/-- Indistinguishable processes have almost everywhere equal first hitting times of any set after
any starting time. -/
theorem hittingAfter_ae_eq {ι Ω E : Type*} [Preorder ι] [InfSet ι] {_ : MeasurableSpace Ω}
    {P : Measure Ω} {X Y : ι → Ω → E} (h : X ≡ᵐ[P] Y) (s : Set E) (a : ι) :
    (fun ω ↦ Function.hittingAfter (X · ω) s a) =ᵐ[P]
      fun ω ↦ Function.hittingAfter (Y · ω) s a := by
  classical exact h.mono fun _ hω ↦ by simp only [Function.hittingAfter_def, hω]

/-- For indistinguishable processes, restrict the measure to the event that the first hitting time
of a set after a given starting time is finite, and take the image under the position at this time,
in the sense of `Measure.map`. The two results are equal. They are the laws of the positions on
this event if the positions are almost everywhere measurable, which the equality does not need. -/
theorem map_restrict_stoppedValue_hittingAfter_eq {ι Ω E : Type*} [Preorder ι] [InfSet ι]
    [Nonempty ι] [MeasurableSpace E] {_ : MeasurableSpace Ω} {P : Measure Ω} {X Y : ι → Ω → E}
    (h : X ≡ᵐ[P] Y) (s : Set E) (a : ι) :
    (P.restrict {ω | Function.hittingAfter (X · ω) s a ≠ ⊤}).map
        (stoppedValue X fun ω ↦ Function.hittingAfter (X · ω) s a) =
      (P.restrict {ω | Function.hittingAfter (Y · ω) s a ≠ ⊤}).map
        (stoppedValue Y fun ω ↦ Function.hittingAfter (Y · ω) s a) := by
  have hs : {ω | Function.hittingAfter (X · ω) s a ≠ ⊤} =ᵐ[P]
      {ω | Function.hittingAfter (Y · ω) s a ≠ ⊤} :=
    (h.hittingAfter_ae_eq s a).preimage {t | t ≠ ⊤}
  rw [Measure.restrict_congr_set hs]
  exact Measure.map_congr (ae_restrict_of_ae (h.mono fun ω hω ↦ by simp [stoppedValue, hω]))

end ProbabilityTheory.Indistinguishable

namespace MeasureTheory

/-- First entrance of `-X` into `s` equals first entrance of `X` into `Neg.neg ⁻¹' s`. -/
theorem hittingAfter_neg {Ω ι E : Type*} [Preorder ι] [InfSet ι] [Neg E]
    (X : ι → Ω → E) (s : Set E) (a : ι) :
    (fun ω ↦ Function.hittingAfter ((-X) · ω) s a) =
      fun ω ↦ Function.hittingAfter (X · ω) (Neg.neg ⁻¹' s) a :=
  rfl

/-- First entrance of `-x + (-X)` into `s` equals that of `x + X` into `Neg.neg ⁻¹' s`. -/
theorem hittingAfter_neg_const_add_neg {Ω ι E : Type*} [Preorder ι] [InfSet ι]
    [SubtractionCommMonoid E] (x : E) (X : ι → Ω → E) (s : Set E) (a : ι) :
    (fun ω ↦ Function.hittingAfter (fun t ↦ -x + (-X) t ω) s a) =
      fun ω ↦ Function.hittingAfter (fun t ↦ x + X t ω) (Neg.neg ⁻¹' s) a := by
  simp only [Pi.neg_apply, ← neg_add]; exact hittingAfter_comp (fun t ω ↦ x + X t ω) Neg.neg s a

end MeasureTheory

variable {Ω ι E : Type*} [ConditionallyCompleteLinearOrder ι]
  [TopologicalSpace ι] [OrderTopology ι]

/-- At a finite first entrance time of a right-continuous path into any set, the path lies in the
closure of the set. The returned time is at least the declared starting time. -/
theorem IsRightContinuous.exists_hittingAfter_eq_and_mem_closure [TopologicalSpace E] {f : ι → E}
    {s : Set E} {a : ι} (hf : IsRightContinuous f) (hfinite : Function.hittingAfter f s a ≠ ⊤) :
    ∃ u : ι, Function.hittingAfter f s a = u ∧ a ≤ u ∧ f u ∈ closure s := by
  classical
  have hex : ∃ u, a ≤ u ∧ f u ∈ s := by
    by_contra h
    exact hfinite (Function.hittingAfter_eq_top_iff.mpr (by simpa using h))
  let A := {u | a ≤ u ∧ f u ∈ s}
  have hne : A.Nonempty := hex
  have hbdd : BddBelow A := ⟨a, fun _ hu ↦ hu.1⟩
  let u₀ := sInf A
  refine ⟨u₀, by simp [Function.hittingAfter_def, hex, A, u₀], le_csInf hne fun _ hu ↦ hu.1, ?_⟩
  by_cases hmem : u₀ ∈ A
  · exact subset_closure hmem.2
  · have hA_sub : A ⊆ Ioi u₀ := fun v hv ↦
      lt_of_le_of_ne (csInf_le hbdd hv) fun h ↦ hmem (h ▸ hv)
    have : (𝓝[A] u₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (csInf_mem_closure hne hbdd)
    exact mem_closure_of_tendsto ((hf u₀).mono_left (nhdsWithin_mono u₀ hA_sub))
      (eventually_nhdsWithin_of_forall fun _ hv ↦ hv.2)

namespace IsClosed

variable [TopologicalSpace E] {X : ι → Ω → E} {s : Set E} {a t : ι} {ω : Ω}

/-- A right-continuous path attains its first entrance into a closed set whenever that entrance is
finite. The returned time is at least the declared starting time. -/
theorem exists_hittingAfter_eq_of_isRightContinuous (hs : IsClosed s)
    (hX : IsRightContinuous (X · ω)) (hfinite : Function.hittingAfter (X · ω) s a ≠ ⊤) :
    ∃ u : ι, Function.hittingAfter (X · ω) s a = u ∧ a ≤ u ∧ X u ω ∈ s := by
  simpa only [hs.closure_eq] using hX.exists_hittingAfter_eq_and_mem_closure hfinite

/-- At a finite closed-set entrance of a right-continuous path, the path lies in the target set. -/
theorem hittingAfter_mem_set_of_isRightContinuous_of_ne_top (hs : IsClosed s)
    (hX : IsRightContinuous (X · ω)) (hfinite : Function.hittingAfter (X · ω) s a ≠ ⊤) :
    X (Function.hittingAfter (X · ω) s a).untopA ω ∈ s := by
  have : Nonempty ι := ⟨a⟩
  obtain ⟨u, hu, -, hus⟩ := hs.exists_hittingAfter_eq_of_isRightContinuous hX hfinite
  simpa [hu] using hus

/-- For a right-continuous path and a closed target, entrance by time `t` means that an actual hit
occurs between the starting time and `t`, including both endpoints. -/
theorem hittingAfter_le_iff_of_isRightContinuous (hs : IsClosed s)
    (hX : IsRightContinuous (X · ω)) :
    Function.hittingAfter (X · ω) s a ≤ t ↔ ∃ u ∈ Icc a t, X u ω ∈ s := by
  constructor
  · intro h
    obtain ⟨u, hu, hau, hus⟩ := hs.exists_hittingAfter_eq_of_isRightContinuous hX
      (ne_top_of_le_ne_top WithTop.coe_ne_top h)
    exact ⟨u, ⟨hau, WithTop.coe_le_coe.mp (hu ▸ h)⟩, hus⟩
  · rintro ⟨u, hu, hus⟩
    exact (Function.hittingAfter_le_of_mem hu.1 hus).trans (WithTop.coe_le_coe.mpr hu.2)

/-- If a right-continuous path starts outside a closed set, its first entrance occurs strictly
after the starting time. -/
theorem lt_hittingAfter_of_isRightContinuous (hs : IsClosed s)
    (hX : IsRightContinuous (X · ω)) (ha : X a ω ∉ s) :
    (a : WithTop ι) < Function.hittingAfter (X · ω) s a := by
  refine lt_of_not_ge fun h ↦ ?_
  obtain ⟨u, hu, hus⟩ := (hs.hittingAfter_le_iff_of_isRightContinuous hX).mp h
  exact ha (le_antisymm hu.2 hu.1 ▸ hus)

end IsClosed

namespace IsRightContinuous

/-- If a natural-valued right-continuous path starts at most at `c` and jumps by at most one from
strictly earlier times in `[a, t)`, then at any finite hit of `Set.Ici c` its value equals `c`. -/
theorem apply_untopA_hittingAfter_Ici_of_le_add_one {X : ι → Ω → ℕ} {a : ι} {ω : Ω} {c : ℕ}
    (hrc : IsRightContinuous (X · ω)) (ha : X a ω ≤ c)
    (hjump : ∀ ⦃t⦄, a < t → ∃ s ∈ Ico a t, X t ω ≤ X s ω + 1)
    (hfin : Function.hittingAfter (X · ω) (Ici c) a ≠ ⊤) :
    X (Function.hittingAfter (X · ω) (Ici c) a).untopA ω = c := by
  have : Nonempty ι := ⟨a⟩
  obtain ⟨u, hu, hau, hcu⟩ :=
    isClosed_Ici.exists_hittingAfter_eq_of_isRightContinuous hrc hfin
  have huntop : (Function.hittingAfter (X · ω) (Ici c) a).untopA = u := by simp [hu]
  rw [huntop]
  refine le_antisymm ?_ hcu
  rcases hau.eq_or_lt with rfl | hau
  · exact ha
  · obtain ⟨s, ⟨has, hsu⟩, hfs⟩ := hjump hau
    have hlt : X s ω < c := not_le.mp <|
      Function.notMem_of_lt_hittingAfter has (hu ▸ WithTop.coe_lt_coe.mpr hsu)
    exact hfs.trans hlt

/-- If a natural-valued right-continuous path starts at most at `c` (`X a ω ≤ c`) and jumps by at
most one from strictly earlier times in `[a, t)`, then any finite hit of `Set.Ici c` strictly
precedes the hit of `Set.Ici (c + 1)`. -/
theorem hittingAfter_Ici_lt_hittingAfter_Ici_add_one_of_le_add_one {X : ι → Ω → ℕ}
    {a : ι} {ω : Ω} {c : ℕ}
    (hrc : IsRightContinuous (X · ω)) (ha : X a ω ≤ c)
    (hjump : ∀ ⦃t⦄, a < t → ∃ s ∈ Ico a t, X t ω ≤ X s ω + 1)
    (hfin : Function.hittingAfter (X · ω) (Ici c) a ≠ ⊤) :
    Function.hittingAfter (X · ω) (Ici c) a < Function.hittingAfter (X · ω) (Ici (c + 1)) a := by
  obtain ⟨u, hu, -, -⟩ :=
    isClosed_Ici.exists_hittingAfter_eq_of_isRightContinuous hrc hfin
  have hXu : X u ω = c := by
    have : Nonempty ι := ⟨a⟩
    simpa [hu] using hrc.apply_untopA_hittingAfter_Ici_of_le_add_one ha hjump hfin
  rw [hu]
  refine lt_of_not_ge fun hle ↦ ?_
  obtain ⟨v, ⟨hav, hvu⟩, hcv⟩ :=
    (isClosed_Ici.hittingAfter_le_iff_of_isRightContinuous hrc).mp hle
  rcases hvu.eq_or_lt with rfl | hvu
  · exact (Nat.lt_succ_self c).not_ge (hXu ▸ hcv)
  · exact Function.notMem_of_lt_hittingAfter hav (hu ▸ WithTop.coe_lt_coe.mpr hvu)
      (Nat.le_of_succ_le hcv)

end IsRightContinuous

section Levels

variable {κ : Type*} {l : Filter κ}

/-- If a path is bounded above on every interval `[a, t]`, then its first entrance times after `a`
into `[c k, ∞)`, for levels `c k` tending to infinity, tend to `⊤`. No regularity of the path is
needed. -/
theorem Function.tendsto_hittingAfter_Ici {β : Type*} [Preorder β] [NoTopOrder β] {f : ι → β}
    {a : ι} {c : κ → β} (hbdd : ∀ t, BddAbove (f '' Icc a t)) (hc : Tendsto c l atTop) :
    Tendsto (fun k ↦ hittingAfter f (Ici (c k)) a) l (𝓝 ⊤) := by
  refine (WithTop.tendsto_nhds_top_iff _).2 fun t ↦ ?_
  have hmiss (s : ι) : ∀ᶠ k in l, ∀ u ∈ Icc a s, f u ∉ Ici (c k) := by
    obtain ⟨M, hM⟩ := hbdd s
    filter_upwards [hc.eventually_gt_atTop M] with k hk u hu hcu
    exact hk.not_ge (hcu.trans (hM (mem_image_of_mem f hu)))
  by_cases ht : IsMax t
  · filter_upwards [hmiss t] with k hk
    have htop : hittingAfter f (Ici (c k)) a = ⊤ :=
      hittingAfter_eq_top_iff.2 fun u hu ↦ hk u ⟨hu, ht.isTop u⟩
    exact htop ▸ WithTop.coe_lt_top t
  · obtain ⟨s, hts⟩ := not_isMax_iff.1 ht
    filter_upwards [hmiss s] with k hk
    refine (WithTop.coe_lt_coe.2 hts).trans_le (not_lt.1 fun h ↦ ?_)
    obtain ⟨u, hu, hcu⟩ := hittingAfter_lt_iff.1 h
    exact hk u (Ico_subset_Icc_self hu) hcu

/-- The first times after `a` at which a real càdlàg path reaches levels tending to infinity
tend to `⊤`. -/
theorem IsCadlag.tendsto_hittingAfter_Ici {f : ι → ℝ} {c : κ → ℝ} (hf : IsCadlag f)
    (hc : Tendsto c l atTop) (a : ι) :
    Tendsto (fun k ↦ Function.hittingAfter f (Ici (c k)) a) l (𝓝 ⊤) :=
  Function.tendsto_hittingAfter_Ici
    (fun _ ↦ (isBounded_image_of_isCadlag_of_isCompact hf isCompact_Icc).bddAbove) hc

end Levels

/-- A left-continuous function `A` with `A t₀ ≤ s`, which is at a time at most its value at any time
that this time covers, is at most `s` on `[t₀, T]`, where `T = inf {t ≥ t₀ | s < A t}`. The
condition at the times covering another time is void on a densely ordered index
(`IsLeftContinuous.apply_le_of_le_hittingAfter_Ioi`). -/
theorem IsLeftContinuous.apply_le_of_le_hittingAfter_Ioi_of_covBy {α : Type*} [LinearOrder α]
    [TopologicalSpace α] [ClosedIicTopology α] {A : ι → α} {s : α} {t t₀ : ι}
    (hc : IsLeftContinuous A) (hcov : ∀ u v, u ⋖ v → A v ≤ A u) (h0 : A t₀ ≤ s) (ht : t₀ ≤ t)
    (h : t ≤ Function.hittingAfter A (Ioi s) t₀) : A t ≤ s := by
  rcases ht.eq_or_lt with rfl | ht
  · exact h0
  have hle {u : ι} (hu : t₀ ≤ u) (hut : u < t) : A u ≤ s := notMem_Ioi.1
    (Function.notMem_of_lt_hittingAfter hu ((WithTop.coe_lt_coe.2 hut).trans_le h))
  rcases eq_or_neBot (𝓝[<] t) with hbot | _
  · rcases nhdsLT_eq_bot_iff.1 hbot with hmin | ⟨u, hu⟩
    · exact absurd ht (hmin t₀).not_gt
    · exact (hcov u t hu).trans (hle (hu.le_of_lt ht) hu.lt)
  · exact le_of_tendsto (hc t)
      (mem_of_superset (Ioo_mem_nhdsLT ht) fun u hu ↦ hle hu.1.le hu.2)

/-- On a densely ordered index, a left-continuous function `A` with `A t₀ ≤ s` is at most `s` on
`[t₀, T]`, where `T = inf {t ≥ t₀ | s < A t}`. -/
theorem IsLeftContinuous.apply_le_of_le_hittingAfter_Ioi [DenselyOrdered ι] {α : Type*}
    [LinearOrder α] [TopologicalSpace α] [ClosedIicTopology α] {A : ι → α} {s : α} {t t₀ : ι}
    (hc : IsLeftContinuous A) (h0 : A t₀ ≤ s) (ht : t₀ ≤ t)
    (h : t ≤ Function.hittingAfter A (Ioi s) t₀) : A t ≤ s :=
  hc.apply_le_of_le_hittingAfter_Ioi_of_covBy
    (fun _ _ h ↦ (not_covBy_of_denselyOrdered h).elim) h0 ht h

/-- A left-continuous ordered-valued path whose value at a time is at most its value at any time
that this time covers, and which starts at most at a level, stays at most at that level up to and
including its first closed-level hit. The condition at the times covering another time is void on a
densely ordered index (`Continuous.le_of_le_hittingAfter_Ici`). It cannot be dropped in general,
since a path indexed by `ℕ` may jump over the level at its first hit. -/
theorem IsLeftContinuous.le_of_le_hittingAfter_Ici_of_covBy {β : Type*} [LinearOrder β]
    [TopologicalSpace β] [ClosedIicTopology β] {f : ι → β} {a t : ι} {C : β}
    (hf : IsLeftContinuous f) (hcov : ∀ s t, s ⋖ t → f t ≤ f s) (hat : a ≤ t) (hstart : f a ≤ C)
    (ht : (t : WithTop ι) ≤ Function.hittingAfter f (Ici C) a) : f t ≤ C :=
  hf.apply_le_of_le_hittingAfter_Ioi_of_covBy hcov hstart hat
    (ht.trans (Function.hittingAfter_set_antitone f a Ioi_subset_Ici_self))

/-- On a densely ordered index, a continuous ordered-valued path starting at most at a level stays
at most at that level up to and including its first closed-level hit. This is a pathwise statement,
with no stopping-time or measurability hypothesis. -/
theorem Continuous.le_of_le_hittingAfter_Ici [DenselyOrdered ι]
    {β : Type*} [LinearOrder β] [TopologicalSpace β] [OrderClosedTopology β]
    {X : ι → Ω → β} {a t : ι} {ω : Ω} {C : β} (hX : Continuous (X · ω))
    (hat : a ≤ t) (hstart : X a ω ≤ C)
    (ht : (t : WithTop ι) ≤ Function.hittingAfter (X · ω) (Set.Ici C) a) :
    X t ω ≤ C :=
  hX.isLeftContinuous.le_of_le_hittingAfter_Ici_of_covBy
    (fun _ _ h ↦ (not_covBy_of_denselyOrdered h).elim) hat hstart ht

/-- On a densely ordered index, let the path of `X` be continuous with `X a ω` in the closure of
the set `D`. If the path is outside `D` at some time after `a`, then its position at the first exit
time from `D` after `a` is on the frontier of `D`. -/
theorem Continuous.stoppedValue_hittingAfter_compl_mem_frontier [DenselyOrdered ι] [Nonempty ι]
    [TopologicalSpace E] {X : ι → Ω → E} {ω : Ω} (hX : Continuous (X · ω)) {D : Set E} {a : ι}
    (ha : X a ω ∈ closure D) (hfinite : Function.hittingAfter (X · ω) Dᶜ a ≠ ⊤) :
    stoppedValue X (fun ω ↦ Function.hittingAfter (X · ω) Dᶜ a) ω ∈ frontier D := by
  obtain ⟨r, hr, har, hrD⟩ := hX.isRightContinuous.exists_hittingAfter_eq_and_mem_closure hfinite
  rw [frontier_eq_closure_inter_closure,
    stoppedValue_of_eq (τ := fun ω ↦ Function.hittingAfter (X · ω) Dᶜ a) hr]
  refine ⟨?_, hrD⟩
  rcases har.eq_or_lt with rfl | har
  · exact ha
  have : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt ⟨a, har⟩
  refine mem_closure_of_tendsto (hX.continuousWithinAt (s := Iio r) (x := r)) ?_
  filter_upwards [Ioo_mem_nhdsLT har] with q hq
  have hqr : (q : WithTop ι) < r := WithTop.coe_lt_coe.2 hq.2
  exact notMem_compl_iff.1
    (Function.notMem_of_lt_hittingAfter (f := (X · ω)) hq.1.le (hqr.trans_eq hr.symm))

/-- On a densely ordered index, let the path of `X` be continuous with `X a ω` in the closure of
the set `D`. Then the path stays in the closure of `D` from the time `a` up to and including its
first exit time from `D` after `a`. -/
theorem Continuous.mem_closure_of_le_hittingAfter_compl [DenselyOrdered ι] [TopologicalSpace E]
    {X : ι → Ω → E} {ω : Ω} (hX : Continuous (X · ω)) {D : Set E} {a t : ι}
    (ha : X a ω ∈ closure D) (hat : a ≤ t)
    (ht : (t : WithTop ι) ≤ Function.hittingAfter (X · ω) Dᶜ a) : X t ω ∈ closure D := by
  have : Nonempty ι := ⟨a⟩
  rcases ht.lt_or_eq with h | h
  · exact subset_closure (notMem_compl_iff.1
      (Function.notMem_of_lt_hittingAfter (f := (X · ω)) hat h))
  · have hmem := hX.stoppedValue_hittingAfter_compl_mem_frontier ha
      (h ▸ WithTop.coe_ne_top : Function.hittingAfter (X · ω) Dᶜ a ≠ ⊤)
    rw [stoppedValue_of_eq (τ := fun ω ↦ Function.hittingAfter (X · ω) Dᶜ a) h.symm] at hmem
    exact frontier_subset_closure hmem

/-- On a densely ordered index, let the path of `X` be continuous with `X a ω` in the closure of
the set `D`. Stopped at its first exit time from `D` after `a`, the path stays in the closure of
`D` from the time `a` on. -/
theorem Continuous.stoppedProcess_hittingAfter_compl_mem_closure [DenselyOrdered ι] [Nonempty ι]
    [TopologicalSpace E] {X : ι → Ω → E} {ω : Ω} (hX : Continuous (X · ω)) {D : Set E} {a t : ι}
    (ha : X a ω ∈ closure D) (hat : a ≤ t) :
    stoppedProcess X (fun ω ↦ Function.hittingAfter (X · ω) Dᶜ a) t ω ∈ closure D := by
  have h := WithTop.coe_untopA_min t (Function.hittingAfter (X · ω) Dᶜ a)
  refine hX.mem_closure_of_le_hittingAfter_compl ha (WithTop.coe_le_coe.1 ?_)
    (h.trans_le (min_le_right _ _))
  rw [h]
  exact le_min (WithTop.coe_le_coe.2 hat) (Function.start_le_hittingAfter _ _ _)

section OrderedPath

variable [DenselyOrdered ι] {β : Type*} [LinearOrder β] [TopologicalSpace β] [OrderClosedTopology β]
  {X : ι → Ω → β} {ω : Ω}

/-- A continuous ordered-valued path starting above a level stays at least at that level up to and
including its first closed lower-level hit. -/
theorem Continuous.ge_of_le_hittingAfter_Iic {a t : ι} {C : β} (hX : Continuous (X · ω))
    (hat : a ≤ t) (hstart : C ≤ X a ω)
    (ht : (t : WithTop ι) ≤ Function.hittingAfter (X · ω) (Set.Iic C) a) : C ≤ X t ω :=
  hX.le_of_le_hittingAfter_Ici (β := βᵒᵈ) hat hstart ht

/-- A continuous path in a pseudometric space which starts at a distance at least `r` from `c` stays
at such a distance up to and including its first entrance into the closed ball of radius `r` about
`c`. -/
theorem Continuous.le_dist_of_le_hittingAfter_closedBall [PseudoMetricSpace E] {Y : ι → Ω → E}
    {a t : ι} {c : E} {r : ℝ} (hY : Continuous (Y · ω)) (hat : a ≤ t) (hstart : r ≤ dist (Y a ω) c)
    (ht : (t : WithTop ι) ≤ Function.hittingAfter (Y · ω) (closedBall c r) a) :
    r ≤ dist (Y t ω) c :=
  Continuous.ge_of_le_hittingAfter_Iic (X := fun s ω ↦ dist (Y s ω) c)
    (hY.dist continuous_const) hat hstart ht

/-- A continuous ordered-valued path starting at or below `C` hits `{C}` at the same time as it
hits `[C, ∞)`. -/
theorem Continuous.hittingAfter_singleton_eq_Ici {a : ι} {C : β} (hX : Continuous (X · ω))
    (hstart : X a ω ≤ C) :
    Function.hittingAfter (X · ω) {C} a = Function.hittingAfter (X · ω) (Set.Ici C) a := by
  refine le_antisymm ?_ (Function.hittingAfter_set_antitone (X · ω) a (singleton_subset_iff.mpr
    (mem_Ici.mpr le_rfl)))
  cases ht : Function.hittingAfter (X · ω) (Set.Ici C) a using WithTop.recTopCoe with
  | top => exact le_top
  | coe t =>
    obtain ⟨u, hu, hus⟩ :=
      (isClosed_Ici.hittingAfter_le_iff_of_isRightContinuous hX.isRightContinuous).mp ht.le
    obtain ⟨v, hv, hvC⟩ := intermediate_value_Icc hu.1 hX.continuousOn ⟨hstart, hus⟩
    exact (Function.hittingAfter_le_of_mem hv.1 hvC).trans (WithTop.coe_le_coe.mpr
      (hv.2.trans hu.2))

/-- A continuous ordered-valued path starting at or above `C` hits `{C}` at the same time as
`(-∞, C]`. -/
theorem Continuous.hittingAfter_singleton_eq_Iic {a : ι} {C : β} (hX : Continuous (X · ω))
    (hstart : C ≤ X a ω) :
    Function.hittingAfter (X · ω) {C} a = Function.hittingAfter (X · ω) (Set.Iic C) a :=
  hX.hittingAfter_singleton_eq_Ici (β := βᵒᵈ) hstart

/-- A continuous ordered-valued path starting in `[a, b]` remains in `[a, b]` up to and including
its first exit from `(a, b)`. -/
theorem Continuous.mem_Icc_of_le_hittingAfter_compl_Ioo {u t : ι} {a b : β}
    (hX : Continuous (X · ω)) (hut : u ≤ t) (hstart : X u ω ∈ Icc a b)
    (ht : (t : WithTop ι) ≤ Function.hittingAfter (X · ω) (Ioo a b)ᶜ u) : X t ω ∈ Icc a b :=
  ⟨hX.ge_of_le_hittingAfter_Iic hut hstart.1
      (ht.trans (Function.hittingAfter_set_antitone (X · ω) u fun _ hy h ↦ hy.not_gt h.1)),
    hX.le_of_le_hittingAfter_Ici hut hstart.2
      (ht.trans (Function.hittingAfter_set_antitone (X · ω) u fun _ hy h ↦ hy.not_gt h.2))⟩

/-- Stopping a continuous ordered-valued path at its first exit from `(a, b)` after `u` keeps it in
`[a, b]` at every time `t ≥ u`, provided it starts in `[a, b]` at `u`. -/
theorem Continuous.stoppedProcess_hittingAfter_compl_Ioo_mem_Icc [Nonempty ι] {u t : ι} {a b : β}
    (hX : Continuous (X · ω)) (hut : u ≤ t) (hstart : X u ω ∈ Icc a b) :
    MeasureTheory.stoppedProcess X (fun ω ↦ Function.hittingAfter (X · ω) (Ioo a b)ᶜ u) t ω ∈
      Icc a b := by
  set τ : Ω → WithTop ι := fun ω ↦ Function.hittingAfter (X · ω) (Ioo a b)ᶜ u
  by_cases ht : (t : WithTop ι) ≤ τ ω
  · rw [MeasureTheory.stoppedProcess_eq_of_le ht]
    exact hX.mem_Icc_of_le_hittingAfter_compl_Ioo hut hstart ht
  · rw [MeasureTheory.stoppedProcess_eq_of_ge (le_of_not_ge ht)]
    cases hs : τ ω with
    | top => exact absurd (hs ▸ le_of_not_ge ht) (not_le.mpr (WithTop.coe_lt_top t))
    | coe s =>
      simpa only [WithTop.untopA, WithTop.untopD_coe] using hX.mem_Icc_of_le_hittingAfter_compl_Ioo
        (WithTop.coe_le_coe.mp
          (hs ▸ (Function.start_le_hittingAfter _ _ _ : (u : WithTop ι) ≤ τ ω)))
        hstart hs.symm.le

/-- A continuous ordered-valued path starting in `[a, b]` evaluates to `a` or `b` at any finite
first exit time from `(a, b)`. -/
theorem Continuous.eval_untopA_hittingAfter_compl_Ioo_eq_or_eq [Nonempty ι] {u : ι} {a b : β}
    (hX : Continuous (X · ω)) (hstart : X u ω ∈ Icc a b)
    (hfin : Function.hittingAfter (X · ω) (Ioo a b)ᶜ u ≠ ⊤) :
    X (Function.hittingAfter (X · ω) (Ioo a b)ᶜ u).untopA ω = a ∨
      X (Function.hittingAfter (X · ω) (Ioo a b)ᶜ u).untopA ω = b := by
  obtain ⟨t, ht, hut, hts⟩ :=
    isOpen_Ioo.isClosed_compl.exists_hittingAfter_eq_of_isRightContinuous hX.isRightContinuous hfin
  have hmem := hX.mem_Icc_of_le_hittingAfter_compl_Ioo hut hstart ht.symm.le
  simp only [ht, WithTop.untopA, WithTop.untopD_coe]
  exact hmem.1.eq_or_lt.imp Eq.symm fun hlt ↦ hmem.2.eq_or_lt.resolve_right (hts ⟨hlt, ·⟩)

end OrderedPath

/-- A continuous path in a pseudometric space which starts at distance at most `r` from `c` is at
distance exactly `r` from `c` at any finite first exit time from the ball of radius `r` about
`c`. -/
theorem Continuous.dist_eval_untopA_hittingAfter_compl_ball [DenselyOrdered ι]
    [PseudoMetricSpace E] {X : ι → Ω → E} {ω : Ω} {u : ι} {c : E} {r : ℝ}
    (hX : Continuous (X · ω)) (hstart : dist (X u ω) c ≤ r)
    (hfin : Function.hittingAfter (X · ω) (ball c r)ᶜ u ≠ ⊤) :
    dist (X (Function.hittingAfter (X · ω) (ball c r)ᶜ u).untopA ω) c = r := by
  have hd : Continuous fun t ↦ dist (X t ω) c := hX.dist continuous_const
  have hball : (ball c r)ᶜ = (dist · c) ⁻¹' Ici r := by ext; simp
  have h : Function.hittingAfter (X · ω) (ball c r)ᶜ u =
      Function.hittingAfter (fun t ↦ dist (X t ω) c) {r} u := by
    rw [hball, hd.hittingAfter_singleton_eq_Ici (X := fun t ω ↦ dist (X t ω) c) hstart]
    exact (congrFun (hittingAfter_comp X (dist · c) (Ici r) u) ω).symm
  rw [h] at hfin ⊢
  exact isClosed_singleton.hittingAfter_mem_set_of_isRightContinuous_of_ne_top
    (X := fun t ω ↦ dist (X t ω) c) hd.isRightContinuous hfin

namespace MeasureTheory

omit [TopologicalSpace ι] [OrderTopology ι] in
/-- First entrance into a union of two sets is the minimum of the first entrances into each set,
pointwise on paths. -/
theorem hittingAfter_union_apply (X : ι → Ω → E) (s₁ s₂ : Set E) (a : ι) (ω : Ω) :
    Function.hittingAfter (X · ω) (s₁ ∪ s₂) a =
      min (Function.hittingAfter (X · ω) s₁ a) (Function.hittingAfter (X · ω) s₂ a) := by
  refine le_antisymm (le_min (Function.hittingAfter_set_antitone (X · ω) a subset_union_left)
    (Function.hittingAfter_set_antitone (X · ω) a subset_union_right))
    (le_of_forall_gt fun b hb ↦ ?_)
  cases b with
  | top =>
    rw [lt_top_iff_ne_top]; intro htop; rw [min_eq_top] at htop
    rw [Function.hittingAfter_eq_top_iff, Function.hittingAfter_eq_top_iff] at htop
    exact hb.ne_top (Function.hittingAfter_eq_top_iff.mpr fun j hj h ↦
      h.elim (htop.1 j hj) (htop.2 j hj))
  | coe d =>
    rcases Function.hittingAfter_lt_iff.mp hb with ⟨j, hj, h | h⟩
    · exact min_lt_iff.mpr (.inl (Function.hittingAfter_lt_iff.mpr ⟨j, hj, h⟩))
    · exact min_lt_iff.mpr (.inr (Function.hittingAfter_lt_iff.mpr ⟨j, hj, h⟩))

omit [TopologicalSpace ι] [OrderTopology ι] in
/-- First entrance into a union of two sets is the minimum of the first entrances into each set. -/
theorem hittingAfter_union (X : ι → Ω → E) (s₁ s₂ : Set E) (a : ι) :
    (fun ω ↦ Function.hittingAfter (X · ω) (s₁ ∪ s₂) a) =
      min (fun ω ↦ Function.hittingAfter (X · ω) s₁ a)
        (fun ω ↦ Function.hittingAfter (X · ω) s₂ a) :=
  funext fun ω ↦ hittingAfter_union_apply X s₁ s₂ a ω

/-- First entrance into a clopen set `s` by an adapted process with everywhere right-continuous
paths on a second countable, conditionally complete linear order with the order topology is a
stopping time on any raw filtration. The time axis may have gaps. Neither compact intervals,
right-continuity of the filtration, nor completeness is required. -/
theorem Adapted.isStoppingTime_hittingAfter_of_isClopen_of_isRightContinuous
    [SecondCountableTopology ι] [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ι mΩ} {X : ι → Ω → E} {s : Set E}
    (hX : Adapted ℱ X) (hrc : ∀ ω, IsRightContinuous (X · ω)) (hs : IsClopen s) (a : ι) :
    IsStoppingTime ℱ (fun ω ↦ Function.hittingAfter (X · ω) s a) := by
  obtain ⟨D, hDc, hD, hiso⟩ := TopologicalSpace.exists_countable_dense_forall_nhdsGT_eq_bot_mem ι
  intro t
  by_cases hat : a ≤ t
  · have heq : {ω | Function.hittingAfter (X · ω) s a ≤ t} =
        X t ⁻¹' s ∪ ⋃ q ∈ D ∩ Icc a t, X q ⁻¹' s := by
      ext ω
      simp only [mem_ofPred_eq, hs.isClosed.hittingAfter_le_iff_of_isRightContinuous (hrc ω),
        hD.exists_mem_Icc_apply_mem_iff_of_isOpen (fun u _ ↦ hiso u) hat (fun u _ ↦ hrc ω u)
          hs.isOpen, mem_union, mem_preimage, mem_iUnion, mem_inter_iff, exists_prop, and_assoc]
    rw [heq]
    exact (hX t hs.isOpen.measurableSet).union
      (.biUnion (hDc.mono inter_subset_left) fun q hq ↦
        (hX q).mono (ℱ.mono hq.2.2) le_rfl hs.isOpen.measurableSet)
  · have heq : {ω | Function.hittingAfter (X · ω) s a ≤ t} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, hs.isClosed.hittingAfter_le_iff_of_isRightContinuous (hrc ω),
        mem_empty_iff_false, iff_false, not_exists, not_and]
      exact fun u hu _ ↦ hat (hu.1.trans hu.2)
    rw [heq]
    exact @MeasurableSet.empty Ω (ℱ t)

section OpenHit

variable [SecondCountableTopology ι]
  [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {mΩ : MeasurableSpace Ω} {ℱ : Filtration ι mΩ} {X : ι → Ω → E} {U : Set E}

/-- An adapted process with everywhere right-continuous paths on a second countable, conditionally
complete linear order with the order topology enters an open set `U` from time `a` strictly before
time `t` on an event of `ℱ t`. The event is the union
of `{X q ∈ U}` over the times `q ∈ [a, t)` of a countable dense set containing the times isolated
on the right. No right continuity of the filtration is needed. -/
theorem Adapted.measurableSet_hittingAfter_lt_of_isOpen_of_isRightContinuous (hX : Adapted ℱ X)
    (hrc : ∀ ω, IsRightContinuous (X · ω)) (hU : IsOpen U) (a t : ι) :
    MeasurableSet[ℱ t] {ω | Function.hittingAfter (X · ω) U a < t} := by
  obtain ⟨D, hDc, hD, hiso⟩ := TopologicalSpace.exists_countable_dense_forall_nhdsGT_eq_bot_mem ι
  have heq : {ω | Function.hittingAfter (X · ω) U a < t} = ⋃ q ∈ D ∩ Ico a t, X q ⁻¹' U := by
    ext ω
    simp only [mem_ofPred_eq, Function.hittingAfter_lt_iff, mem_iUnion, mem_preimage,
      mem_inter_iff, exists_prop]
    constructor
    · rintro ⟨u, hu, hUu⟩
      obtain ⟨q, hqD, hq, hUq⟩ :=
        hD.exists_mem_Ico_apply_mem (hiso u) hu.2 (hrc ω u) (hU.mem_nhds hUu)
      exact ⟨q, ⟨hqD, hu.1.trans hq.1, hq.2⟩, hUq⟩
    · rintro ⟨q, ⟨-, hq⟩, hUq⟩
      exact ⟨q, hq, hUq⟩
  rw [heq]
  exact .biUnion (hDc.mono inter_subset_left) fun q hq ↦
    (hX q).mono (ℱ.mono hq.2.2.le) le_rfl hU.measurableSet

/-- First entrance into an open set by an adapted process with everywhere right-continuous paths
on a second countable, conditionally complete linear order with the order topology is a stopping
time for a right-continuous filtration. The time axis may have gaps and a greatest element. For a
raw filtration `ℱ`, apply it to `ℱ₊ = ℱ.rightCont`, to which the process stays adapted. -/
theorem Adapted.isStoppingTime_hittingAfter_of_isOpen_of_isRightContinuous
    [ℱ.IsRightContinuous] (hX : Adapted ℱ X)
    (hrc : ∀ ω, IsRightContinuous (X · ω)) (hU : IsOpen U) (a : ι) :
    IsStoppingTime ℱ (fun ω ↦ Function.hittingAfter (X · ω) U a) := by
  have hlt := hX.measurableSet_hittingAfter_lt_of_isOpen_of_isRightContinuous hrc hU a
  refine isStoppingTime_of_measurableSet_lt_of_isRightContinuous' hlt fun i hi ↦ ?_
  -- A time `i` isolated on the right is not a limit from the right, so an entrance time equal to
  -- `i` is attained.
  have hlim : ¬ Order.IsPredLimit i := fun h ↦
    (nhdsGT_eq_bot_iff.1 hi).elim (fun htop ↦ h.not_isMax htop.isMax) fun ⟨_, hib⟩ ↦
      h.isPredPrelimit _ hib
  have hattained {ω : Ω} (h : Function.hittingAfter (X · ω) U a = i) : a ≤ i ∧ X i ω ∈ U := by
    classical
    rw [Function.hittingAfter_def] at h
    split_ifs at h with hne
    · obtain rfl := WithTop.coe_inj.1 h
      exact csInf_mem_of_not_isPredLimit (s := {u | a ≤ u ∧ X u ω ∈ U}) hne
        ⟨a, fun _ hu ↦ hu.1⟩ hlim
    · exact absurd h.symm WithTop.coe_ne_top
  have heq : {ω | Function.hittingAfter (X · ω) U a = i} =
      {ω | Function.hittingAfter (X · ω) U a < i}ᶜ ∩ {ω | a ≤ i ∧ X i ω ∈ U} := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff]
    constructor
    · exact fun h ↦ ⟨h.not_lt, hattained h⟩
    · rintro ⟨hlt, hai, hUi⟩
      exact le_antisymm (Function.hittingAfter_le_of_mem hai hUi) (not_lt.mp hlt)
  rw [heq]
  refine (hlt i).compl.inter ?_
  by_cases hai : a ≤ i
  · simp only [hai, true_and]
    exact hX i hU.measurableSet
  · simp only [hai, false_and, ofPred_false, MeasurableSet.empty]

end OpenHit

section Stopping

variable [PseudoEMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [SecondCountableTopology ι] [CompactIccSpace ι]
  {mΩ : MeasurableSpace Ω} {ℱ : Filtration ι mΩ}
  {X : ι → Ω → E} {s : Set E}

/-- Closed-set entrance of an everywhere-continuous adapted process is a stopping time
on an arbitrary filtration. Neither right continuity nor completeness is required. -/
theorem Adapted.isStoppingTime_hittingAfter_of_isClosed (hX : Adapted ℱ X)
    (hc : ∀ ω, Continuous (X · ω)) (hs : IsClosed s) (a : ι) :
    IsStoppingTime ℱ (fun ω ↦ Function.hittingAfter (X · ω) s a) := by
  classical
  intro t
  by_cases hat : a ≤ t
  · let K := Icc a t
    have hK : K.Nonempty := nonempty_Icc.mpr hat
    let : Nonempty K := hK.to_subtype
    have hcont (ω : Ω) : Continuous (fun u : K ↦ infEDist (X u ω) s) :=
      continuous_infEDist.comp ((hc ω).comp continuous_subtypeVal)
    have hm : @Measurable Ω ℝ≥0∞ (ℱ t) _
        (fun ω ↦ ⨅ u : K, infEDist (X u ω) s) := by
      have hm' : @Measurable Ω ℝ≥0∞ (ℱ t) _
          (⨅ u : K, fun ω ↦ infEDist (X u ω) s) := by
        apply measurable_iInf_of_upperSemicontinuous
        · intro u
          exact continuous_infEDist.measurable.comp
            ((hX u).mono (ℱ.mono u.property.2) le_rfl)
        · exact fun ω ↦ (hcont ω).upperSemicontinuous
      convert hm' using 1
      exact funext fun ω ↦ (iInf_apply (f := fun (u : K) ω ↦
        infEDist (X u ω) s) (a := ω)).symm
    convert hm (measurableSet_singleton 0) using 1
    ext ω
    rw [mem_ofPred_eq, hs.hittingAfter_le_iff_of_isRightContinuous (hc ω).isRightContinuous]
    simp only [mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨u, hu, hus⟩
      exact le_antisymm ((iInf_le _ (⟨u, hu⟩ : K)).trans_eq
        (infEDist_zero_of_mem hus)) bot_le
    · intro hz
      obtain ⟨u, _, hmin⟩ := isCompact_univ.exists_isMinOn
        (Set.univ_nonempty : (Set.univ : Set K).Nonempty) (hcont ω).continuousOn
      have hu : infEDist (X u ω) s = 0 := by
        apply le_antisymm _ bot_le
        exact (le_iInf fun v ↦ hmin (mem_univ v)).trans_eq hz
      exact ⟨u, u.property, (mem_iff_infEDist_zero_of_closed hs).mpr hu⟩
  · have heq : {ω | Function.hittingAfter (X · ω) s a ≤ t} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq,
        hs.hittingAfter_le_iff_of_isRightContinuous (hc ω).isRightContinuous,
        mem_empty_iff_false, iff_false, not_exists, not_and]
      exact fun u hu _ ↦ hat (hu.1.trans hu.2)
    rw [heq]
    exact @MeasurableSet.empty Ω (ℱ t)

/-- First exit from an open domain, including an immediate exit when the initial state
is outside, is a stopping time for a continuous adapted process on a raw filtration. -/
theorem Adapted.isStoppingTime_hittingAfter_compl_of_isOpen (hX : Adapted ℱ X)
    (hc : ∀ ω, Continuous (X · ω)) {U : Set E} (hU : IsOpen U) (a : ι) :
    IsStoppingTime ℱ (fun ω ↦ Function.hittingAfter (X · ω) Uᶜ a) :=
  hX.isStoppingTime_hittingAfter_of_isClosed hc hU.isClosed_compl a

end Stopping

/-- Closed-set entrance of an everywhere-continuous process with measurable evaluations is
measurable on the ambient measurable space. -/
theorem measurable_hittingAfter_of_isClosed {E : Type*} [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology ι] [CompactIccSpace ι] {mΩ : MeasurableSpace Ω}
    {X : ι → Ω → E} {s : Set E} (hX : ∀ t, Measurable (X t))
    (hc : ∀ ω, Continuous (X · ω)) (hs : IsClosed s) (a : ι) :
    Measurable (fun ω ↦ Function.hittingAfter (X · ω) s a) :=
  let : PseudoMetricSpace E := TopologicalSpace.pseudoMetrizableSpacePseudoMetric E
  (Adapted.isStoppingTime_hittingAfter_of_isClosed (ℱ := Filtration.const ι mΩ le_rfl)
    hX hc hs a).measurable'

/-- Closed-set entrance of an almost-surely continuous process with almost everywhere strongly
measurable evaluations is almost everywhere measurable. -/
theorem aemeasurable_hittingAfter_of_isClosed {E : Type*} [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] [SecondCountableTopology ι] [CompactIccSpace ι]
    {_ : MeasurableSpace Ω} {P : Measure Ω} {X : ι → Ω → E} {s : Set E}
    (hX : ∀ t, AEStronglyMeasurable (X t) P) (hc : ∀ᵐ ω ∂P, Continuous (X · ω))
    (hs : IsClosed s) (a : ι) :
    AEMeasurable (fun ω ↦ Function.hittingAfter (X · ω) s a) P := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  obtain ⟨Y, hYm, hYc, hYX⟩ := TauCeti.Probability.exists_stronglyMeasurable_continuous_indist hX hc
  exact (measurable_hittingAfter_of_isClosed (fun t ↦ (hYm t).measurable) hYc hs
    a).aemeasurable.congr (hYX.hittingAfter_ae_eq s a)

end MeasureTheory
