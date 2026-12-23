/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Curve.OrientedReparametrization
import Mathlib.Topology.Order.AtTopBotIxx
import TauCeti.Data.EReal.Basic
import TauCeti.Topology.Order.Interval.Basic

/-!
# Endpoints and inextendibility of curves

Let `γ` be a curve on a parameter interval `s`, with values in a topological space `X`. A point `p`
is a *future endpoint* of `γ` on `s` if `γ x → p` as `x` runs up to the upper end of `s` inside `s`,
and a *past endpoint* if `γ x → p` as `x` runs down to the lower end. The curve is *future* or
*past inextendible* on `s` if it has no future or past endpoint in `X`.

The limits are taken along `atTop` and `atBot` on the subtype `s`, so that one definition covers
closed, half-open and open intervals with finite or infinite ends:

* if `s` has a greatest element `b`, then `γ b` is a future endpoint, the only one if `X` is `T₁`;
* if `b` is the least upper bound of `s` and `b ∉ s`, the limit is the one at `b` within `s`, for
  example along `𝓝[<] b` when `s = (a, b)` with `a < b`;
* if `s` contains a ray `[c, ∞)`, the limit is the one at `+∞`.

Every point is an endpoint of a curve on the empty interval, so uniqueness of endpoints needs a
nonempty parameter interval. If the parameter type is nonempty, as it is for `ℝ`, an inextendible
curve therefore has a nonempty parameter interval. This interval has no greatest, respectively
least, element, and if the curve is inextendible at both ends it is open.

The parameter type is any linear order, and endpoints are invariant under nondecreasing changes of
parameter between linear orders. Nonincreasing ones exchange future and past endpoints; the case of
`x ↦ -x` is stated for linearly ordered additive groups. The results on extended real ends and on
`TauCeti.IsOrientedReparametrization` are for `ℝ`.

## Main definitions

* `TauCeti.HasFutureEndpoint` and `TauCeti.HasPastEndpoint`.
* `TauCeti.IsFutureInextendible` and `TauCeti.IsPastInextendible`.

## Main results

* `TauCeti.HasFutureEndpoint.unique`: endpoints of curves on nonempty parameter sets are unique in
  Hausdorff spaces.
* `TauCeti.hasFutureEndpoint_congr_of_eqOn`: endpoints depend only on a final part of the curve.
* `TauCeti.hasFutureEndpoint_iff_tendsto_nhdsWithin`, `TauCeti.hasFutureEndpoint_Ioo_iff`,
  `TauCeti.hasFutureEndpoint_iff_tendsto_atTop` and `TauCeti.hasFutureEndpoint_ereal_iff`: the
  limits at finite, infinite and extended real ends.
* `ContinuousOn.exists_hasFutureEndpoint_iff_exists_continuousOn`: a continuous curve has a future
  endpoint iff it extends continuously to the end of its parameter interval.
* `Topology.IsClosedEmbedding.isFutureInextendible_comp_iff`: inextendibility in a closed subspace.
* `MonotoneOn.hasFutureEndpoint_comp_iff` and
  `TauCeti.IsOrientedReparametrization.isFutureInextendible_iff`: changes of parameter.
* `AntitoneOn.hasPastEndpoint_comp_iff` and `TauCeti.hasPastEndpoint_comp_neg_iff`: reversal.
* `TauCeti.exists_isOrientedReparametrization_Ioo_of_inextendible`: a curve inextendible at both
  ends has an oriented reparametrization on `(-1, 1)` without limits at `-1` and `1`.
-/

public section

open Filter Set Topology
open scoped Pointwise

namespace TauCeti

section LinearOrder

variable {α β X Y : Type*} [LinearOrder α] [LinearOrder β] [TopologicalSpace X]
  [TopologicalSpace Y] {γ δ : α → X} {s t : Set α} {p q : X} {b c : α}

/-! ### Definitions -/

/-- `p` is a *future endpoint* of the curve `γ` on the parameter interval `s` if `γ x` tends to `p`
as `x` runs up to the upper end of `s` inside `s`. -/
@[to_dual HasPastEndpoint /-- `p` is a *past endpoint* of the curve `γ` on the parameter interval
`s` if `γ x` tends to `p` as `x` runs down to the lower end of `s` inside `s`. -/]
def HasFutureEndpoint (γ : α → X) (s : Set α) (p : X) : Prop :=
  Tendsto (fun x : s ↦ γ x) atTop (𝓝 p)

/-- The curve `γ` on the parameter interval `s` is *future inextendible* if it has no future
endpoint. Then `s` has no greatest element, and it is nonempty if the parameter type is. -/
@[to_dual IsPastInextendible /-- The curve `γ` on the parameter interval `s` is *past inextendible*
if it has no past endpoint. Then `s` has no least element, and it is nonempty if the parameter type
is. -/]
def IsFutureInextendible (γ : α → X) (s : Set α) : Prop :=
  ∀ p, ¬HasFutureEndpoint γ s p

/-- Unfolding of the definition of a future endpoint. -/
@[to_dual hasPastEndpoint_iff /-- Unfolding of the definition of a past endpoint. -/]
theorem hasFutureEndpoint_iff :
    HasFutureEndpoint γ s p ↔ Tendsto (fun x : s ↦ γ x) atTop (𝓝 p) :=
  Iff.rfl

/-- A curve is future inextendible iff no point is a future endpoint. -/
@[to_dual isPastInextendible_iff
/-- A curve is past inextendible iff no point is a past endpoint. -/]
theorem isFutureInextendible_iff : IsFutureInextendible γ s ↔ ¬∃ p, HasFutureEndpoint γ s p :=
  not_exists.symm

/-- A curve with a future endpoint is not future inextendible. -/
@[to_dual HasPastEndpoint.not_isPastInextendible
/-- A curve with a past endpoint is not past inextendible. -/]
theorem HasFutureEndpoint.not_isFutureInextendible (h : HasFutureEndpoint γ s p) :
    ¬IsFutureInextendible γ s :=
  fun hγ ↦ hγ p h

/-- On a nonempty parameter set, `p` is a future endpoint iff every neighbourhood of `p` contains
all points of the curve from some parameter on. -/
@[to_dual hasPastEndpoint_iff_forall_mem_nhds
/-- On a nonempty parameter set, `p` is a past endpoint iff every neighbourhood of `p` contains all
points of the curve up to some parameter. -/]
theorem hasFutureEndpoint_iff_forall_mem_nhds (hs : s.Nonempty) :
    HasFutureEndpoint γ s p ↔ ∀ U ∈ 𝓝 p, ∃ a ∈ s, ∀ x ∈ s, a ≤ x → γ x ∈ U := by
  have := hs.to_subtype
  simp [hasFutureEndpoint_iff, tendsto_atTop']

/-! ### Uniqueness and the parameter interval -/

/-- **Uniqueness of future endpoints** of a curve on a nonempty parameter set in a Hausdorff
space. -/
@[to_dual /-- **Uniqueness of past endpoints** of a curve on a nonempty parameter set in a Hausdorff
space. -/]
theorem HasFutureEndpoint.unique [T2Space X] (hs : s.Nonempty) (hp : HasFutureEndpoint γ s p)
    (hq : HasFutureEndpoint γ s q) : p = q :=
  have := hs.to_subtype
  tendsto_nhds_unique hp hq

/-- Every point is a future endpoint of a curve on the empty interval. -/
@[to_dual (attr := simp) hasPastEndpoint_empty
/-- Every point is a past endpoint of a curve on the empty interval. -/]
theorem hasFutureEndpoint_empty (γ : α → X) (p : X) : HasFutureEndpoint γ ∅ p :=
  tendsto_of_isEmpty

/-- On an interval with greatest element `b`, a point is a future endpoint iff `γ b` specializes
to it. -/
@[to_dual hasPastEndpoint_iff_specializes /-- On an interval with least element `b`, a point is a
past endpoint iff `γ b` specializes to it. -/]
theorem hasFutureEndpoint_iff_specializes (hb : IsGreatest s b) :
    HasFutureEndpoint γ s p ↔ γ b ⤳ p := by
  rw [hasFutureEndpoint_iff_forall_mem_nhds ⟨b, hb.1⟩, specializes_iff_pure]
  refine ⟨fun h U hU ↦ ?_, fun h U hU ↦ ⟨b, hb.1, fun x hx hbx ↦ ?_⟩⟩
  · obtain ⟨a, ha, h⟩ := h U hU
    exact h b hb.1 (hb.2 ha)
  · rw [le_antisymm (hb.2 hx) hbx]
    exact h hU

/-- On an interval with greatest element `b`, the point `γ b` is a future endpoint. -/
@[to_dual hasPastEndpoint_of_isLeast
/-- On an interval with least element `b`, the point `γ b` is a past endpoint. -/]
theorem hasFutureEndpoint_of_isGreatest (γ : α → X) (hb : IsGreatest s b) :
    HasFutureEndpoint γ s (γ b) :=
  (hasFutureEndpoint_iff_specializes hb).2 specializes_rfl

/-- On an interval with greatest element `b`, the point `γ b` is the only future endpoint in a `T₁`
space. -/
@[to_dual hasPastEndpoint_iff_eq /-- On an interval with least element `b`, the point `γ b` is the
only past endpoint in a `T₁` space. -/]
theorem hasFutureEndpoint_iff_eq [T1Space X] (hb : IsGreatest s b) :
    HasFutureEndpoint γ s p ↔ γ b = p := by
  rw [hasFutureEndpoint_iff_specializes hb, specializes_iff_eq]

/-- The parameter interval of a future inextendible curve is nonempty, if the parameter type is. -/
@[to_dual
/-- The parameter interval of a past inextendible curve is nonempty, if the parameter type is. -/]
theorem IsFutureInextendible.nonempty [Nonempty α] (h : IsFutureInextendible γ s) :
    s.Nonempty := by
  refine ne_empty_iff_nonempty.1 ?_
  rintro rfl
  exact h _ (hasFutureEndpoint_empty γ (γ (Classical.arbitrary α)))

/-- The parameter interval of a future inextendible curve has no greatest element. -/
@[to_dual
/-- The parameter interval of a past inextendible curve has no least element. -/]
theorem IsFutureInextendible.not_isGreatest (h : IsFutureInextendible γ s) (b : α) :
    ¬IsGreatest s b :=
  fun hb ↦ h _ (hasFutureEndpoint_of_isGreatest γ hb)

/-- After every parameter of a future inextendible curve there is a later one. -/
@[to_dual IsPastInextendible.exists_lt
/-- Before every parameter of a past inextendible curve there is an earlier one. -/]
theorem IsFutureInextendible.exists_gt (h : IsFutureInextendible γ s) (hb : b ∈ s) :
    ∃ c ∈ s, b < c := by
  by_contra! hc
  exact h.not_isGreatest b ⟨hb, hc⟩

/-- **The parameter interval of a curve inextendible at both ends is open.** -/
theorem IsFutureInextendible.isOpen [TopologicalSpace α] [OrderClosedTopology α]
    (h : IsFutureInextendible γ s) (h' : IsPastInextendible γ s) (hs : s.OrdConnected) :
    IsOpen s := by
  refine isOpen_iff_mem_nhds.2 fun x hx ↦ ?_
  obtain ⟨c, hc, hxc⟩ := h.exists_gt hx
  obtain ⟨a, ha, hax⟩ := h'.exists_lt hx
  exact hs.mem_nhds ha hc hax hxc

/-! ### Restriction and concatenation -/

/-- **Future endpoints depend only on a final part of the curve**: the parameter intervals and the
curves may differ before a common parameter `c`. -/
@[to_dual hasPastEndpoint_congr_of_eqOn /-- **Past endpoints depend only on an initial part of the
curve**: the parameter intervals and the curves may differ after a common parameter `c`. -/]
theorem hasFutureEndpoint_congr_of_eqOn (hs : c ∈ s) (hst : s ∩ Ici c = t ∩ Ici c)
    (h : EqOn γ δ (s ∩ Ici c)) : HasFutureEndpoint γ s p ↔ HasFutureEndpoint δ t p := by
  have key : ∀ {γ δ : α → X} {s t : Set α}, c ∈ s → s ∩ Ici c = t ∩ Ici c →
      EqOn γ δ (s ∩ Ici c) → HasFutureEndpoint γ s p → HasFutureEndpoint δ t p := by
    intro γ δ s t hs hst h hp
    rw [hasFutureEndpoint_iff_forall_mem_nhds ⟨c, hs⟩] at hp
    refine (hasFutureEndpoint_iff_forall_mem_nhds ⟨c, (hst.subset ⟨hs, self_mem_Ici⟩).1⟩).2
      fun U hU ↦ ?_
    obtain ⟨a, ha, haU⟩ := hp U hU
    have hm : max a c ∈ s := by rcases max_choice a c with h | h <;> rwa [h]
    have hm' : max a c ∈ t := (hst.subset ⟨hm, le_max_right a c⟩).1
    refine ⟨_, hm', fun x hx hxm ↦ ?_⟩
    have hxs : x ∈ s ∩ Ici c := hst.superset ⟨hx, (le_max_right a c).trans hxm⟩
    rw [← h hxs]
    exact haU x hxs.1 ((le_max_left a c).trans hxm)
  exact ⟨key hs hst h, key (hst.subset ⟨hs, self_mem_Ici⟩).1 hst.symm (hst ▸ h.symm)⟩

/-- Future inextendibility depends only on a final part of the curve. -/
@[to_dual isPastInextendible_congr_of_eqOn
/-- Past inextendibility depends only on an initial part of the curve. -/]
theorem isFutureInextendible_congr_of_eqOn (hs : c ∈ s) (hst : s ∩ Ici c = t ∩ Ici c)
    (h : EqOn γ δ (s ∩ Ici c)) :
    IsFutureInextendible γ s ↔ IsFutureInextendible δ t :=
  forall_congr' fun _ ↦ not_congr (hasFutureEndpoint_congr_of_eqOn hs hst h)

/-- Future endpoints depend only on the values of the curve on the parameter interval. -/
@[to_dual _root_.Set.EqOn.hasPastEndpoint_iff
/-- Past endpoints depend only on the values of the curve on the parameter interval. -/]
theorem _root_.Set.EqOn.hasFutureEndpoint_iff (h : EqOn γ δ s) :
    HasFutureEndpoint γ s p ↔ HasFutureEndpoint δ s p :=
  tendsto_congr fun x ↦ h x.property

/-- Future inextendibility depends only on the values of the curve on the parameter interval. -/
@[to_dual _root_.Set.EqOn.isPastInextendible_iff
/-- Past inextendibility depends only on the values of the curve on the parameter interval. -/]
theorem _root_.Set.EqOn.isFutureInextendible_iff (h : EqOn γ δ s) :
    IsFutureInextendible γ s ↔ IsFutureInextendible δ s :=
  forall_congr' fun _ ↦ not_congr h.hasFutureEndpoint_iff

/-- Restriction to the parameters from `c` on does not change the future endpoints. -/
@[to_dual hasPastEndpoint_inter_Iic_iff
/-- Restriction to the parameters up to `c` does not change the past endpoints. -/]
theorem hasFutureEndpoint_inter_Ici_iff (hc : c ∈ s) :
    HasFutureEndpoint γ (s ∩ Ici c) p ↔ HasFutureEndpoint γ s p :=
  hasFutureEndpoint_congr_of_eqOn (c := c) ⟨hc, self_mem_Ici⟩ (by simp) (eqOn_refl _ _)

/-- Restriction to the parameters from `c` on does not change future inextendibility. -/
@[to_dual isPastInextendible_inter_Iic_iff
/-- Restriction to the parameters up to `c` does not change past inextendibility. -/]
theorem isFutureInextendible_inter_Ici_iff (hc : c ∈ s) :
    IsFutureInextendible γ (s ∩ Ici c) ↔ IsFutureInextendible γ s :=
  forall_congr' fun _ ↦ not_congr (hasFutureEndpoint_inter_Ici_iff hc)

/-- **Concatenation.** The future endpoints of a concatenation at `b` are those of the second
curve, on every parameter interval that contains some `c > b`. -/
theorem hasFutureEndpoint_if_le_iff (hc : c ∈ s) (hbc : b < c) :
    HasFutureEndpoint (fun x ↦ if x ≤ b then γ x else δ x) s p ↔ HasFutureEndpoint δ s p :=
  hasFutureEndpoint_congr_of_eqOn hc rfl fun _ hx ↦ ite_eq_right (hbc.trans_le hx.2).not_ge

/-- **Concatenation.** The past endpoints of a concatenation at `b` are those of the first curve,
on every parameter interval that contains some `c ≤ b`. -/
theorem hasPastEndpoint_if_le_iff (hc : c ∈ s) (hcb : c ≤ b) :
    HasPastEndpoint (fun x ↦ if x ≤ b then γ x else δ x) s p ↔ HasPastEndpoint γ s p :=
  hasPastEndpoint_congr_of_eqOn hc rfl fun _ hx ↦ ite_eq_left (hx.2.trans hcb)

/-! ### Maps of the target -/

/-- A map continuous at a future endpoint maps it to a future endpoint of the image curve. -/
@[to_dual
/-- A map continuous at a past endpoint maps it to a past endpoint of the image curve. -/]
theorem HasFutureEndpoint.map {f : X → Y} (h : HasFutureEndpoint γ s p) (hf : ContinuousAt f p) :
    HasFutureEndpoint (f ∘ γ) s (f p) :=
  hf.tendsto.comp h

/-- A curve whose image under a continuous map is future inextendible is future inextendible. -/
@[to_dual
/-- A curve whose image under a continuous map is past inextendible is past inextendible. -/]
theorem IsFutureInextendible.of_comp {f : X → Y} (hf : Continuous f)
    (h : IsFutureInextendible (f ∘ γ) s) : IsFutureInextendible γ s :=
  fun p hp ↦ h (f p) (hp.map hf.continuousAt)

/-- A closed embedding preserves and reflects future inextendibility, if the parameter type is
nonempty. This fails for open embeddings: a curve that leaves an open subset can have an endpoint in
its boundary. -/
@[to_dual _root_.Topology.IsClosedEmbedding.isPastInextendible_comp_iff
/-- A closed embedding preserves and reflects past inextendibility, if the parameter type is
nonempty. This fails for open embeddings: a curve that enters an open subset can have an endpoint in
its boundary. -/]
theorem _root_.Topology.IsClosedEmbedding.isFutureInextendible_comp_iff [Nonempty α]
    {f : X → Y} (hf : IsClosedEmbedding f) :
    IsFutureInextendible (f ∘ γ) s ↔ IsFutureInextendible γ s := by
  refine ⟨.of_comp hf.continuous, fun h y hy ↦ ?_⟩
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact (not_nonempty_empty h.nonempty).elim
  · have := hs.to_subtype
    obtain ⟨p, rfl⟩ := hf.isClosed_range.mem_of_tendsto hy (.of_forall fun x ↦ mem_range_self _)
    exact h p (hf.isInducing.tendsto_nhds_iff.2 hy)

/-- A curve on a nonempty parameter set that leaves every compact set towards its upper end is
future inextendible. -/
@[to_dual isPastInextendible_of_tendsto_cocompact
/-- A curve on a nonempty parameter set that leaves every compact set towards its lower end is past
inextendible. -/]
theorem isFutureInextendible_of_tendsto_cocompact [WeaklyLocallyCompactSpace X] (hs : s.Nonempty)
    (h : Tendsto (fun x : s ↦ γ x) atTop (cocompact X)) : IsFutureInextendible γ s :=
  have := hs.to_subtype
  fun p hp ↦ hp.not_tendsto (disjoint_nhds_cocompact p) h

/-! ### Changes of parameter -/

omit [LinearOrder β] in
/-- Let `φ` be nondecreasing for a total relation `r` on `t`. A property holds from some element of
`φ '' t` on iff its composite with `φ` holds from some element of `t` on, in the sense of `r`. -/
@[to_dual exists_forall_image_ge_iff /-- Let `φ` be nonincreasing for a total relation `r` on `t`. A
property holds up to some element of `φ '' t` iff its composite with `φ` holds from some element of
`t` on, in the sense of `r`. -/]
private theorem exists_forall_image_le_iff {φ : β → α} {t : Set β} {r : β → β → Prop}
    (hr : ∀ a b, r a b ∨ r b a) (hφ : ∀ a ∈ t, ∀ b ∈ t, r a b → φ a ≤ φ b) (P : α → Prop) :
    (∃ a ∈ t, ∀ x ∈ t, r a x → P (φ x)) ↔ ∃ a ∈ φ '' t, ∀ y ∈ φ '' t, a ≤ y → P y := by
  simp only [exists_mem_image, forall_mem_image]
  refine exists_congr fun a ↦ and_congr_right fun ha ↦
    ⟨fun h x hx hax ↦ ?_, fun h x hx hax ↦ h hx (hφ a ha x hx hax)⟩
  rcases hr a x with hle | hle
  · exact h x hx hle
  · rw [← hax.antisymm (hφ x hx a ha hle)]
    exact h a ha ((hr a a).elim id id)

/-- **Future endpoints are invariant under nondecreasing changes of parameter**, which may be
constant on some intervals. -/
@[to_dual _root_.MonotoneOn.hasPastEndpoint_comp_iff
/-- **Past endpoints are invariant under nondecreasing changes of parameter**, which may be constant
on some intervals. -/]
theorem _root_.MonotoneOn.hasFutureEndpoint_comp_iff {φ : β → α} {t : Set β}
    (hφ : MonotoneOn φ t) :
    HasFutureEndpoint (γ ∘ φ) t p ↔ HasFutureEndpoint γ (φ '' t) p := by
  rcases t.eq_empty_or_nonempty with rfl | ht
  · simp
  rw [hasFutureEndpoint_iff_forall_mem_nhds ht,
    hasFutureEndpoint_iff_forall_mem_nhds (ht.image φ)]
  exact forall₂_congr fun U _ ↦
    exists_forall_image_le_iff le_total (fun _ ha _ hb ↦ hφ ha hb) fun y ↦ γ y ∈ U

/-- **Future inextendibility is invariant under nondecreasing changes of parameter**, which may be
constant on some intervals. -/
@[to_dual _root_.MonotoneOn.isPastInextendible_comp_iff
/-- **Past inextendibility is invariant under nondecreasing changes of parameter**, which may be
constant on some intervals. -/]
theorem _root_.MonotoneOn.isFutureInextendible_comp_iff {φ : β → α} {t : Set β}
    (hφ : MonotoneOn φ t) :
    IsFutureInextendible (γ ∘ φ) t ↔ IsFutureInextendible γ (φ '' t) :=
  forall_congr' fun _ ↦ not_congr hφ.hasFutureEndpoint_comp_iff

/-- **Nonincreasing changes of parameter exchange past and future endpoints.** -/
@[to_dual _root_.AntitoneOn.hasFutureEndpoint_comp_iff
/-- **Nonincreasing changes of parameter exchange future and past endpoints.** -/]
theorem _root_.AntitoneOn.hasPastEndpoint_comp_iff {φ : β → α} {t : Set β}
    (hφ : AntitoneOn φ t) :
    HasPastEndpoint (γ ∘ φ) t p ↔ HasFutureEndpoint γ (φ '' t) p := by
  rcases t.eq_empty_or_nonempty with rfl | ht
  · simp
  rw [hasPastEndpoint_iff_forall_mem_nhds ht,
    hasFutureEndpoint_iff_forall_mem_nhds (ht.image φ)]
  exact forall₂_congr fun U _ ↦ exists_forall_image_le_iff (r := fun a b ↦ b ≤ a)
    (fun a b ↦ le_total b a) (fun _ ha _ hb ↦ hφ hb ha) fun y ↦ γ y ∈ U

/-- **Nonincreasing changes of parameter exchange past and future inextendibility.** -/
@[to_dual _root_.AntitoneOn.isFutureInextendible_comp_iff
/-- **Nonincreasing changes of parameter exchange future and past inextendibility.** -/]
theorem _root_.AntitoneOn.isPastInextendible_comp_iff {φ : β → α} {t : Set β}
    (hφ : AntitoneOn φ t) :
    IsPastInextendible (γ ∘ φ) t ↔ IsFutureInextendible γ (φ '' t) :=
  forall_congr' fun _ ↦ not_congr hφ.hasPastEndpoint_comp_iff

/-! ### Limits in the parameter -/

section Topology

variable [TopologicalSpace α] [OrderTopology α]

/-- **Finite ends.** If `b ∉ s` is the least upper bound of `s`, the future endpoints are the limits
at `b` within `s`. -/
@[to_dual hasPastEndpoint_iff_tendsto_nhdsWithin /-- **Finite ends.** If `b ∉ s` is the greatest
lower bound of `s`, the past endpoints are the limits at `b` within `s`. -/]
theorem hasFutureEndpoint_iff_tendsto_nhdsWithin (hb : IsLUB s b) (hbs : b ∉ s) :
    HasFutureEndpoint γ s p ↔ Tendsto γ (𝓝[s] b) (𝓝 p) := by
  have hlt : s ⊆ Iio b := fun x hx ↦ (hb.1 hx).lt_of_ne fun h ↦ hbs (h ▸ hx)
  have hcomap : comap ((↑) : s → α) (𝓝[<] b) = atTop :=
    comap_coe_nhdsLT_eq_atTop_iff.2 ⟨hlt, fun _ a ha ↦
      let ⟨c, hc, hac⟩ := (lt_isLUB_iff hb).1 ha
      ⟨c, hc, hac, hlt hc⟩⟩
  have hmap : map ((↑) : s → α) atTop = 𝓝[s] b := by
    rw [← hcomap, map_comap_setCoe_val, ← nhdsWithin_inter', inter_eq_right.2 hlt]
  rw [← hmap, tendsto_map'_iff, hasFutureEndpoint_iff, Function.comp_def]

/-- On `(a, b)`, `a < b`, the future endpoints are the limits from the left at `b`. -/
@[to_dual hasPastEndpoint_Ioo_iff
/-- On `(b, a)`, `b < a`, the past endpoints are the limits from the right at `b`. -/]
theorem hasFutureEndpoint_Ioo_iff [DenselyOrdered α] {a : α} (hab : a < b) :
    HasFutureEndpoint γ (Ioo a b) p ↔ Tendsto γ (𝓝[<] b) (𝓝 p) :=
  hasFutureEndpoint_iff.trans (tendsto_comp_coe_Ioo_atTop hab)

/-- On `(a, b)`, `a < b`, a curve is future inextendible iff it has no limit from the left at
`b`. -/
@[to_dual isPastInextendible_Ioo_iff
/-- On `(b, a)`, `b < a`, a curve is past inextendible iff it has no limit from the right at
`b`. -/]
theorem isFutureInextendible_Ioo_iff [DenselyOrdered α] {a : α} (hab : a < b) :
    IsFutureInextendible γ (Ioo a b) ↔ ¬∃ p, Tendsto γ (𝓝[<] b) (𝓝 p) := by
  simp only [isFutureInextendible_iff, hasFutureEndpoint_Ioo_iff hab]

/-- If `b` is the least upper bound of `s` and `γ` is continuous at `b` within `s`, then `γ b` is a
future endpoint. In particular the restriction of a continuous curve to a bounded open interval is
not inextendible. -/
@[to_dual hasPastEndpoint_of_continuousWithinAt /-- If `b` is the greatest lower bound of `s` and
`γ` is continuous at `b` within `s`, then `γ b` is a past endpoint. In particular the restriction
of a continuous curve to a bounded open interval is not inextendible. -/]
theorem hasFutureEndpoint_of_continuousWithinAt (hb : IsLUB s b)
    (h : ContinuousWithinAt γ s b) : HasFutureEndpoint γ s (γ b) := by
  by_cases hbs : b ∈ s
  · exact hasFutureEndpoint_of_isGreatest γ ⟨hbs, hb.1⟩
  · exact (hasFutureEndpoint_iff_tendsto_nhdsWithin hb hbs).2 h

/-- **Endpoints and extensions.** A curve that is continuous on `s` has a future endpoint iff it
extends continuously to the least upper bound `b` of `s`. If `b ∈ s`, both sides hold. -/
@[to_dual _root_.ContinuousOn.exists_hasPastEndpoint_iff_exists_continuousOn /-- **Endpoints and
extensions.** A curve that is continuous on `s` has a past endpoint iff it extends continuously to
the greatest lower bound `b` of `s`. If `b ∈ s`, both sides hold. -/]
theorem _root_.ContinuousOn.exists_hasFutureEndpoint_iff_exists_continuousOn
    (hγ : ContinuousOn γ s) (hb : IsLUB s b) :
    (∃ p, HasFutureEndpoint γ s p) ↔ ∃ δ, ContinuousOn δ (insert b s) ∧ EqOn δ γ s := by
  classical
  by_cases hbs : b ∈ s
  · exact iff_of_true ⟨γ b, hasFutureEndpoint_of_isGreatest γ ⟨hbs, hb.1⟩⟩
      ⟨γ, by rwa [insert_eq_of_mem hbs], eqOn_refl γ s⟩
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨Function.update γ b p, ?_, fun x hx ↦ ?_⟩, fun ⟨δ, hδ, h⟩ ↦ ⟨δ b, ?_⟩⟩
  · rw [continuousOn_update_iff, insert_sdiff_self_of_notMem hbs]
    exact ⟨hγ, fun _ ↦ (hasFutureEndpoint_iff_tendsto_nhdsWithin hb hbs).1 hp⟩
  · exact Function.update_of_ne (fun h : x = b ↦ hbs (h ▸ hx)) _ _
  · exact h.hasFutureEndpoint_iff.1 <| hasFutureEndpoint_of_continuousWithinAt hb <|
      (hδ b (mem_insert b s)).mono (subset_insert b s)

end Topology

/-- **Infinite ends.** If `s` contains a ray `[c, ∞)`, the future endpoints are the limits at
`+∞`. -/
@[to_dual hasPastEndpoint_iff_tendsto_atBot
/-- **Infinite ends.** If `s` contains a ray `(-∞, c]`, the past endpoints are the limits at
`-∞`. -/]
theorem hasFutureEndpoint_iff_tendsto_atTop (hc : Ici c ⊆ s) :
    HasFutureEndpoint γ s p ↔ Tendsto γ atTop (𝓝 p) := by
  rw [← hasFutureEndpoint_inter_Ici_iff (hc self_mem_Ici), inter_eq_right.2 hc,
    hasFutureEndpoint_iff, tendsto_comp_val_Ici_atTop]

end LinearOrder

section Neg

variable {α X : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α] [TopologicalSpace X]
  {γ : α → X} {s : Set α} {p : X}

private theorem antitoneOn_neg : AntitoneOn (fun x : α ↦ -x) s :=
  fun _ _ _ _ ↦ neg_le_neg

/-- **Reversal** of the parameter exchanges past and future endpoints. -/
theorem hasPastEndpoint_comp_neg_iff :
    HasPastEndpoint (fun x ↦ γ (-x)) (-s) p ↔ HasFutureEndpoint γ s p := by
  have h := (antitoneOn_neg (s := -s)).hasPastEndpoint_comp_iff (γ := γ) (p := p)
  rwa [image_neg_eq_neg, neg_neg] at h

/-- **Reversal** of the parameter exchanges future and past endpoints. -/
theorem hasFutureEndpoint_comp_neg_iff :
    HasFutureEndpoint (fun x ↦ γ (-x)) (-s) p ↔ HasPastEndpoint γ s p := by
  have h := (antitoneOn_neg (s := -s)).hasFutureEndpoint_comp_iff (γ := γ) (p := p)
  rwa [image_neg_eq_neg, neg_neg] at h

/-- **Reversal** of the parameter exchanges past and future inextendibility. -/
theorem isPastInextendible_comp_neg_iff :
    IsPastInextendible (fun x ↦ γ (-x)) (-s) ↔ IsFutureInextendible γ s :=
  forall_congr' fun _ ↦ not_congr hasPastEndpoint_comp_neg_iff

/-- **Reversal** of the parameter exchanges future and past inextendibility. -/
theorem isFutureInextendible_comp_neg_iff :
    IsFutureInextendible (fun x ↦ γ (-x)) (-s) ↔ IsPastInextendible γ s :=
  forall_congr' fun _ ↦ not_congr hasFutureEndpoint_comp_neg_iff

end Neg

section Real

variable {X : Type*} [TopologicalSpace X] {γ δ : ℝ → X} {s t : Set ℝ} {p : X}

/-- Limits of `γ` along a filter on `EReal` that contains an open interval are limits of
`γ ∘ EReal.toReal`. -/
private theorem tendsto_comap_coe_ereal_iff {a b : EReal} {l : Filter EReal} (hl : Ioo a b ∈ l) :
    Tendsto γ (comap ((↑) : ℝ → EReal) l) (𝓝 p) ↔ Tendsto (γ ∘ EReal.toReal) l (𝓝 p) := by
  rw [← EReal.image_coe_preimage_Ioo] at hl
  rw [← tendsto_comap'_iff (mem_of_superset hl (image_subset_range _ _))]
  exact tendsto_congr fun x ↦ by simp

/-- **Extended real ends.** On the open interval with ends `a < b` in `EReal`, the future endpoints
are the limits at `b` from below in `EReal`. -/
theorem hasFutureEndpoint_ereal_iff {a b : EReal} (hab : a < b) :
    HasFutureEndpoint γ {x : ℝ | a < x ∧ (x : EReal) < b} p ↔
      Tendsto γ (comap ((↑) : ℝ → EReal) (𝓝[<] b)) (𝓝 p) := by
  rw [tendsto_comap_coe_ereal_iff (Ioo_mem_nhdsLT hab), ← hasFutureEndpoint_Ioo_iff hab,
    ← EReal.image_coe_preimage_Ioo a b,
    ← (EReal.coe_strictMono.monotone.monotoneOn _).hasFutureEndpoint_comp_iff]
  exact EqOn.hasFutureEndpoint_iff fun x _ ↦ by simp

/-- **Extended real ends.** On the open interval with ends `a < b` in `EReal`, the past endpoints
are the limits at `a` from above in `EReal`. -/
theorem hasPastEndpoint_ereal_iff {a b : EReal} (hab : a < b) :
    HasPastEndpoint γ {x : ℝ | a < x ∧ (x : EReal) < b} p ↔
      Tendsto γ (comap ((↑) : ℝ → EReal) (𝓝[>] a)) (𝓝 p) := by
  rw [tendsto_comap_coe_ereal_iff (Ioo_mem_nhdsGT hab), ← hasPastEndpoint_Ioo_iff hab,
    ← EReal.image_coe_preimage_Ioo a b,
    ← (EReal.coe_strictMono.monotone.monotoneOn _).hasPastEndpoint_comp_iff]
  exact EqOn.hasPastEndpoint_iff fun x _ ↦ by simp

namespace IsOrientedReparametrization

/-- **Future endpoints are invariant under oriented reparametrization.** -/
theorem hasFutureEndpoint_iff (h : IsOrientedReparametrization γ s δ t) :
    HasFutureEndpoint γ s p ↔ HasFutureEndpoint δ t p := by
  rw [TauCeti.hasFutureEndpoint_iff, TauCeti.hasFutureEndpoint_iff, h.tendsto_atTop_iff]

/-- **Past endpoints are invariant under oriented reparametrization.** -/
theorem hasPastEndpoint_iff (h : IsOrientedReparametrization γ s δ t) :
    HasPastEndpoint γ s p ↔ HasPastEndpoint δ t p := by
  rw [TauCeti.hasPastEndpoint_iff, TauCeti.hasPastEndpoint_iff, h.tendsto_atBot_iff]

/-- **Future inextendibility is invariant under oriented reparametrization.** -/
theorem isFutureInextendible_iff (h : IsOrientedReparametrization γ s δ t) :
    IsFutureInextendible γ s ↔ IsFutureInextendible δ t :=
  forall_congr' fun _ ↦ not_congr h.hasFutureEndpoint_iff

/-- **Past inextendibility is invariant under oriented reparametrization.** -/
theorem isPastInextendible_iff (h : IsOrientedReparametrization γ s δ t) :
    IsPastInextendible γ s ↔ IsPastInextendible δ t :=
  forall_congr' fun _ ↦ not_congr h.hasPastEndpoint_iff

end IsOrientedReparametrization

/-- **Reduction to a bounded interval.** A curve that is inextendible at both ends of its parameter
interval has an oriented reparametrization on `(-1, 1)`, which has no limit at `-1` or at `1`. -/
theorem exists_isOrientedReparametrization_Ioo_of_inextendible (hs : s.OrdConnected)
    (hf : IsFutureInextendible γ s) (hp : IsPastInextendible γ s) :
    ∃ δ, IsOrientedReparametrization δ (Ioo (-1) 1) γ s ∧
      (¬∃ p, Tendsto δ (𝓝[>] (-1)) (𝓝 p)) ∧ ¬∃ p, Tendsto δ (𝓝[<] 1) (𝓝 p) := by
  obtain ⟨δ, hδ⟩ := exists_isOrientedReparametrization_Ioo hs (hf.isOpen hp hs) hf.nonempty γ
  have hlt : (-1 : ℝ) < 1 := by norm_num
  exact ⟨δ, hδ, (isPastInextendible_Ioo_iff hlt).1 (hδ.isPastInextendible_iff.2 hp),
    (isFutureInextendible_Ioo_iff hlt).1 (hδ.isFutureInextendible_iff.2 hf)⟩

end Real

end TauCeti
