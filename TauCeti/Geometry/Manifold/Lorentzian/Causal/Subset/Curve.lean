/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Curve.Endpoint.Basic
public import TauCeti.Geometry.Manifold.Lorentzian.Causal.Subset.Field
public import TauCeti.Geometry.Manifold.Lorentzian.Curve.Interval
import TauCeti.Geometry.Manifold.PiecewisePath.Endpoint
import TauCeti.Order.Interval.Set.OrdConnected
import TauCeti.Order.Interval.Set.Piecewise

/-!
# Causal curves in a subset of a manifold

Let `𝔤` be a time-oriented Lorentzian field on a subset `D` of a manifold. A *future causal curve in
`D`* on a parameter interval `J` is a locally Lipschitz curve with values in `D` and future-directed
causal velocity at almost every parameter. The interval may be open, closed or half-open, bounded or
not, and it may be a single point; every map on a one-point interval with value in `D` is such a
curve.

The curve is *past-inextendible in `D`* if it cannot be continued into the past inside `D`. This
depends on the lower end of `J`. If `J` has a least element `a`, no future causal curve in `D` on a
nontrivial interval ends at `γ a`; this can hold when `D` is not open, for example at the points of
an initial slice in the boundary of `D`. If `J` has no least element, `γ` has no past endpoint in
`D`.

On an open set of a manifold without boundary only the second possibility occurs. For the field of a
time-oriented Lorentzian metric on all of `M`, future causal curves and past-inextendible ones are
then the curves of `IsFutureCausalCurveOn` and of `TauCeti.IsPastInextendible`.

## Main definitions

In the namespace `TauCeti.Manifold.TimeOrientedLorentzianFieldOn`:

* `IsFutureCausalCurveIn`: future causal curves in `D` on an interval.
* `IsPastInextendibleIn`: past-inextendible curves in `D`.

## Main results

In the same namespace:

* `isFutureCausalCurveIn_iff_forall_Icc`: the description by closed subintervals.
* `isFutureCausalCurveIn_ofTimelikeVectorField_iff`: the comparison with the causal curves of a
  time-oriented Lorentzian metric.
* `isFutureCausalCurveIn_comp_iff` and `isPastInextendibleIn_comp_iff`: changes of parameter.
* `IsFutureCausalCurveIn.if_le` and `IsPastInextendibleIn.if_le`: concatenation.
* `IsPastInextendibleIn.restrict`: past-inextendible curves in `D` stay so in a smaller subset.
* `isPastInextendibleIn_congr_of_eqOn`: past-inextendibility depends only on an initial part of the
  curve.
* `isFutureCausalCurveIn_congr_field` and `isPastInextendibleIn_congr_field`: fields with the same
  future-directed causal vectors have the same curves.
* `exists_isFutureCausalCurveIn_Icc_of_mem_interior`: an interior point of `D` is the endpoint of a
  future causal curve in `D`.
* `isPastInextendibleIn_iff_of_isOpen`: past-inextendibility in open sets.
-/

public section

open Bundle Filter MeasureTheory Set
open scoped ContDiff Manifold Pointwise Topology

namespace TauCeti.Manifold.TimeOrientedLorentzianFieldOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Basic

variable [IsManifold I 1 M] {D D' : Set M} {𝔤 𝔥 : TimeOrientedLorentzianFieldOn I D}
  {γ δ : ℝ → M} {φ : ℝ → ℝ} {J s t : Set ℝ} {a b c : ℝ} {p : M}

/-- A *future causal curve in `D`* on the parameter interval `J`: a curve that maps `J` into `D`, is
locally Lipschitz on `J`, and is differentiable with future-directed causal velocity at almost every
parameter of `J`. The interval may be a single point. -/
structure IsFutureCausalCurveIn (𝔤 : TimeOrientedLorentzianFieldOn I D) (γ : ℝ → M) (J : Set ℝ) :
    Prop where
  /-- The parameter set is an interval. -/
  ordConnected : J.OrdConnected
  /-- The curve takes values in `D`. -/
  mapsTo : MapsTo γ J D
  /-- The curve is locally Lipschitz. -/
  isLocallyLipschitzCurveOn : IsLocallyLipschitzCurveOn I γ J
  /-- Almost every velocity exists and is future-directed causal. -/
  ae_isFutureCausal_curveVelocity : ∀ᵐ x ∂volume.restrict J,
    MDifferentiableAt 𝓘(ℝ, ℝ) I γ x ∧ 𝔤.IsFutureCausal (curveVelocity I γ x)

/-- A curve `γ` on the parameter interval `J` is *past-inextendible in `D`* if

* no future causal curve in `D` on a nontrivial interval `[a', a]` ends at `γ a`, in case `J` has a
  least element `a`;
* `γ` has no past endpoint in `D`, in case `J` has no least element. -/
structure IsPastInextendibleIn (𝔤 : TimeOrientedLorentzianFieldOn I D) (γ : ℝ → M) (J : Set ℝ) :
    Prop where
  /-- If `J` has a least element `a`, no future causal curve in `D` on a nontrivial interval ends at
  `γ a`. -/
  not_exists_of_isLeast : ∀ a, IsLeast J a →
    ¬∃ (δ : ℝ → M) (a' : ℝ), a' < a ∧ 𝔤.IsFutureCausalCurveIn δ (Icc a' a) ∧ δ a = γ a
  /-- If `J` has no least element, the curve has no past endpoint in `D`. -/
  not_hasPastEndpoint : (¬∃ a, IsLeast J a) → ∀ q ∈ D, ¬HasPastEndpoint γ J q

/-! ### Future causal curves -/

/-- **Description by closed subintervals.** A curve on an interval `J` is a future causal curve in
`D` iff it takes values in `D` and is locally Lipschitz with future-directed causal velocities on
every `[c, d]` with `c < d` in `J`. -/
theorem isFutureCausalCurveIn_iff_forall_Icc :
    𝔤.IsFutureCausalCurveIn γ J ↔ J.OrdConnected ∧ MapsTo γ J D ∧ ∀ c ∈ J, ∀ d ∈ J, c < d →
      IsLipschitzCurveWithVelocityIn {p : TangentBundle I M | 𝔤.IsFutureCausal p.snd} γ c d := by
  refine ⟨fun ⟨ho, hm, hl, hv⟩ ↦ ⟨ho, hm,
    (forall_isLipschitzCurveWithVelocityIn_iff ho).2 ⟨hl, ?_⟩⟩,
    fun ⟨ho, hm, h⟩ ↦ ?_⟩
  · simpa only [curveVelocityLift_apply, mem_ofPred_eq] using hv
  · obtain ⟨hl, hv⟩ := (forall_isLipschitzCurveWithVelocityIn_iff ho).1 h
    exact ⟨ho, hm, hl, by simpa only [curveVelocityLift_apply, mem_ofPred_eq] using hv⟩

/-- On `[a, b]`, `a < b`, a curve is a future causal curve in `D` iff it takes values in `D` and is
locally Lipschitz with future-directed causal velocities. -/
theorem isFutureCausalCurveIn_Icc_iff (hab : a < b) :
    𝔤.IsFutureCausalCurveIn γ (Icc a b) ↔ MapsTo γ (Icc a b) D ∧
      IsLipschitzCurveWithVelocityIn {p : TangentBundle I M | 𝔤.IsFutureCausal p.snd} γ a b := by
  rw [isFutureCausalCurveIn_iff_forall_Icc, and_iff_right ordConnected_Icc]
  exact and_congr_right' ⟨fun h ↦ h a (left_mem_Icc.2 hab.le) b (right_mem_Icc.2 hab.le) hab,
    fun h _ hc _ hd hcd ↦ h.mono hc.1 hcd hd.2⟩

/-- **One-point intervals.** Every map is a future causal curve in `D` on a one-point interval on
which it takes a value in `D`. -/
@[simp]
theorem isFutureCausalCurveIn_singleton_iff : 𝔤.IsFutureCausalCurveIn γ {a} ↔ γ a ∈ D := by
  rw [isFutureCausalCurveIn_iff_forall_Icc, and_iff_right ordConnected_singleton,
    mapsTo_singleton]
  refine and_iff_left ?_
  rintro c rfl d rfl h
  exact (lt_irrefl _ h).elim

/-- **Future causal curves depend only on the future-directed causal vectors**: fields on `D` with
the same future-directed causal vectors have the same future causal curves. -/
theorem isFutureCausalCurveIn_congr_field
    (h : ∀ x ∈ D, ∀ v : TangentSpace I x, 𝔤.IsFutureCausal v ↔ 𝔥.IsFutureCausal v) :
    𝔤.IsFutureCausalCurveIn γ J ↔ 𝔥.IsFutureCausalCurveIn γ J := by
  have hset : {p : TangentBundle I M | 𝔤.IsFutureCausal p.snd} =
      {p : TangentBundle I M | 𝔥.IsFutureCausal p.snd} :=
    Set.ext fun p ↦ ⟨fun hp ↦ (h _ hp.mem _).1 hp, fun hp ↦ (h _ hp.mem _).2 hp⟩
  simp only [isFutureCausalCurveIn_iff_forall_Icc, hset]

/-- The future causal curves of the restriction of a field to `D' ⊆ D` are the future causal curves
in `D` with values in `D'`. -/
theorem isFutureCausalCurveIn_restrict_iff (h : D' ⊆ D) :
    (𝔤.restrict h).IsFutureCausalCurveIn γ J ↔ MapsTo γ J D' ∧ 𝔤.IsFutureCausalCurveIn γ J := by
  refine ⟨fun hγ ↦ ⟨hγ.mapsTo, hγ.ordConnected, hγ.mapsTo.mono_right h,
    hγ.isLocallyLipschitzCurveOn, hγ.ae_isFutureCausal_curveVelocity.mono fun x hx ↦
      ⟨hx.1, ((isFutureCausal_restrict_iff h).1 hx.2).2⟩⟩, fun ⟨hm, hγ⟩ ↦ ⟨hγ.ordConnected, hm,
    hγ.isLocallyLipschitzCurveOn, ?_⟩⟩
  filter_upwards [hγ.ae_isFutureCausal_curveVelocity,
    ae_restrict_mem hγ.ordConnected.measurableSet] with x hx hxJ
  exact ⟨hx.1, (isFutureCausal_restrict_iff h).2 ⟨hm hxJ, hx.2⟩⟩

namespace IsFutureCausalCurveIn

/-- A future causal curve in `D` is continuous on its parameter interval. -/
theorem continuousOn (h : 𝔤.IsFutureCausalCurveIn γ J) : ContinuousOn γ J :=
  h.isLocallyLipschitzCurveOn.continuousOn

/-- **Restriction** of a future causal curve in `D` to a smaller interval. -/
theorem mono (h : 𝔤.IsFutureCausalCurveIn γ J) (hs : s.OrdConnected) (hsJ : s ⊆ J) :
    𝔤.IsFutureCausalCurveIn γ s :=
  ⟨hs, h.mapsTo.mono_left hsJ, h.isLocallyLipschitzCurveOn.mono hsJ,
    ae_restrict_of_ae_restrict_of_subset hsJ h.ae_isFutureCausal_curveVelocity⟩

/-- Restriction of a future causal curve in `D` to the parameters up to `c`. -/
theorem inter_Iic (h : 𝔤.IsFutureCausalCurveIn γ J) (c : ℝ) :
    𝔤.IsFutureCausalCurveIn γ (J ∩ Iic c) :=
  h.mono (h.ordConnected.inter ordConnected_Iic) inter_subset_left

/-- Being a future causal curve in `D` on an interval only depends on the values of the curve there.
-/
theorem congr (h : 𝔤.IsFutureCausalCurveIn γ J) (he : EqOn δ γ J) :
    𝔤.IsFutureCausalCurveIn δ J := by
  rw [isFutureCausalCurveIn_iff_forall_Icc] at h ⊢
  exact ⟨h.1, h.2.1.congr he.symm, fun c hc d hd hcd ↦
    (h.2.2 c hc d hd hcd).congr (he.mono (h.1.out hc hd))⟩

/-- **Concatenation** of a future causal curve in `D` on an interval ending at `b` with one on an
interval beginning at `b`. -/
theorem if_le (hγ : 𝔤.IsFutureCausalCurveIn γ s) (hδ : 𝔤.IsFutureCausalCurveIn δ t)
    (hs : IsGreatest s b) (ht : IsLeast t b) (hb : γ b = δ b) :
    𝔤.IsFutureCausalCurveIn (fun x ↦ if x ≤ b then γ x else δ x) (s ∪ t) := by
  rw [isFutureCausalCurveIn_iff_forall_Icc] at hγ hδ ⊢
  refine ⟨hγ.1.union hδ.1 ⟨b, hs.1, ht.1⟩, ?_, forall_Icc_ite_le (fun h he ↦ h.congr he)
    (fun h h' hb ↦ h.if_le h' hb) hγ.2.2 hδ.2.2 hs ht hb⟩
  rintro x (hx | hx)
  · simpa [hs.2 hx] using hγ.2.1 hx
  · simpa only [(eqOn_ite_le_Ici hb) (ht.2 hx)] using hδ.2.1 hx

end IsFutureCausalCurveIn

/-- **Change of parameter** of a future causal curve in `D`, by a function that is increasing and
bi-Lipschitz on every closed subinterval. -/
theorem isFutureCausalCurveIn_comp_iff
    (hφ : ∀ c ∈ t, ∀ d ∈ t, c < d → IsIncreasingBiLipschitzOn φ c d) :
    𝔤.IsFutureCausalCurveIn (γ ∘ φ) t ↔ 𝔤.IsFutureCausalCurveIn γ (φ '' t) := by
  have hb := fun c hc d hd hcd ↦ (hφ c hc d hd hcd).bijOn
  have hmono := strictMonoOn_of_forall_bijOn_Icc hb
  simp only [isFutureCausalCurveIn_iff_forall_Icc, ordConnected_image_iff_of_forall_bijOn_Icc hb,
    forall_mem_image, mapsTo_image_iff]
  refine and_congr_right' <| and_congr_right' <| forall₂_congr fun c hc ↦
    forall₂_congr fun d hd ↦ ?_
  rw [hmono.lt_iff_lt hc hd]
  exact forall_congr' fun hcd ↦ isLipschitzCurveWithVelocityIn_comp_iff (hφ c hc d hd hcd)
    fun _ _ _ hr hv ↦ IsFutureCausal.smul hr hv

/-- **Translation of the parameter** of a future causal curve in `D`. -/
theorem isFutureCausalCurveIn_comp_add_right_iff (c : ℝ) :
    𝔤.IsFutureCausalCurveIn (fun x ↦ γ (x + c)) t ↔
      𝔤.IsFutureCausalCurveIn γ ((fun x ↦ x + c) '' t) :=
  isFutureCausalCurveIn_comp_iff (φ := fun x ↦ x + c) fun _ _ _ _ h ↦
    ⟨h, 1, 1, one_pos, fun x _ y _ _ ↦ by simp⟩

/-- **Concatenation with matching parameters.** If a future causal curve `γ` in `D` ends at the
parameter `b`, and another one `δ` begins at the parameter `c` with `γ b = δ c`, then following `γ`
up to `b` and then `δ`, with its parameter translated by `c - b`, is a future causal curve in `D`.
-/
theorem IsFutureCausalCurveIn.if_le_add (hγ : 𝔤.IsFutureCausalCurveIn γ s)
    (hδ : 𝔤.IsFutureCausalCurveIn δ t) (hs : IsGreatest s b) (ht : IsLeast t c)
    (hb : γ b = δ c) :
    𝔤.IsFutureCausalCurveIn (fun x ↦ if x ≤ b then γ x else δ (x + (c - b)))
      (s ∪ (fun x ↦ x + (b - c)) '' t) := by
  have himage : (fun x ↦ x + (c - b)) '' ((fun x ↦ x + (b - c)) '' t) = t := by
    simp only [image_image, add_assoc, sub_add_sub_cancel', sub_self, add_zero, image_id']
  refine hγ.if_le ((isFutureCausalCurveIn_comp_add_right_iff (c - b)).2 ?_) hs ?_ (by simpa)
  · rwa [himage]
  · have hmono : MonotoneOn (fun x ↦ x + (b - c)) t := fun x _ y _ hxy ↦ by simpa using hxy
    simpa using hmono.map_isLeast ht

/-- **Reversal** of a future causal curve in `D` gives a future causal curve for the opposite field.
-/
theorem IsFutureCausalCurveIn.neg_comp_neg (h : 𝔤.IsFutureCausalCurveIn γ J) :
    (-𝔤).IsFutureCausalCurveIn (fun x ↦ γ (-x)) (-J) := by
  rw [isFutureCausalCurveIn_iff_forall_Icc] at h ⊢
  refine ⟨h.1.preimage_anti fun _ _ ↦ neg_le_neg, fun x hx ↦ h.2.1 hx, fun c hc d hd hcd ↦ ?_⟩
  simpa using (h.2.2 _ hd _ hc (neg_lt_neg hcd)).comp_neg
    (C' := {p : TangentBundle I M | (-𝔤).IsFutureCausal p.snd})
    fun x v hv ↦ isFutureCausal_neg_iff.2 (by simpa using hv)

/-- **Reversal exchanges the future causal curves of `𝔤` and `-𝔤`.** -/
theorem isFutureCausalCurveIn_neg_comp_neg_iff :
    (-𝔤).IsFutureCausalCurveIn (fun x ↦ γ (-x)) (-J) ↔ 𝔤.IsFutureCausalCurveIn γ J :=
  ⟨fun h ↦ by simpa using h.neg_comp_neg, fun h ↦ h.neg_comp_neg⟩

/-! ### Past-inextendible curves -/

/-- Whether a future causal curve in `D` on a nontrivial interval ends at a point does not depend on
the final parameter. -/
theorem exists_isFutureCausalCurveIn_Icc_iff (a b : ℝ) :
    (∃ (γ : ℝ → M) (a' : ℝ), a' < a ∧ 𝔤.IsFutureCausalCurveIn γ (Icc a' a) ∧ γ a = p) ↔
      ∃ (γ : ℝ → M) (b' : ℝ), b' < b ∧ 𝔤.IsFutureCausalCurveIn γ (Icc b' b) ∧ γ b = p := by
  have key : ∀ {a b : ℝ},
      (∃ (γ : ℝ → M) (a' : ℝ), a' < a ∧ 𝔤.IsFutureCausalCurveIn γ (Icc a' a) ∧ γ a = p) →
      ∃ (γ : ℝ → M) (b' : ℝ), b' < b ∧ 𝔤.IsFutureCausalCurveIn γ (Icc b' b) ∧ γ b = p := by
    rintro a b ⟨γ, a', ha, hγ, hp⟩
    refine ⟨fun x ↦ γ (x + (a - b)), a' - (a - b), by linarith,
      (isFutureCausalCurveIn_comp_add_right_iff _).2 ?_, by simpa⟩
    rwa [image_add_const_Icc, sub_add_cancel, add_sub_cancel]
  exact ⟨key, key⟩

/-- On an interval with least element `a`, a curve is past-inextendible in `D` iff no future causal
curve in `D` on a nontrivial interval ends at `γ a`. -/
theorem isPastInextendibleIn_iff_of_isLeast (ha : IsLeast J a) :
    𝔤.IsPastInextendibleIn γ J ↔
      ¬∃ (δ : ℝ → M) (a' : ℝ), a' < a ∧ 𝔤.IsFutureCausalCurveIn δ (Icc a' a) ∧ δ a = γ a :=
  ⟨fun h ↦ h.not_exists_of_isLeast a ha, fun h ↦
    ⟨fun _ hb ↦ ha.unique hb ▸ h, fun hJ ↦ (hJ ⟨a, ha⟩).elim⟩⟩

/-- On an interval without least element, a curve is past-inextendible in `D` iff it has no past
endpoint in `D`. -/
theorem isPastInextendibleIn_iff_of_not_isLeast (hJ : ∀ a, ¬IsLeast J a) :
    𝔤.IsPastInextendibleIn γ J ↔ ∀ q ∈ D, ¬HasPastEndpoint γ J q :=
  ⟨fun h ↦ h.not_hasPastEndpoint (not_exists.2 hJ), fun h ↦ ⟨fun a ha ↦ (hJ a ha).elim, fun _ ↦ h⟩⟩

/-- On `(a, b]`, `a < b`, a curve is past-inextendible in `D` iff it has no limit in `D` from the
right at `a`. -/
theorem isPastInextendibleIn_Ioc_iff (hab : a < b) :
    𝔤.IsPastInextendibleIn γ (Ioc a b) ↔ ¬∃ q ∈ D, Tendsto γ (𝓝[>] a) (𝓝 q) := by
  have hglb : IsGLB (Ioc a b) a := isGLB_Ioc hab
  have ha : a ∉ Ioc a b := fun h ↦ lt_irrefl _ h.1
  rw [isPastInextendibleIn_iff_of_not_isLeast fun c hc ↦ ha (hc.isGLB.unique hglb ▸ hc.1)]
  simp only [hasPastEndpoint_iff_tendsto_nhdsWithin hglb ha, nhdsWithin_Ioc_eq_nhdsGT hab,
    not_exists, not_and]

/-- On `(-∞, b]` a curve is past-inextendible in `D` iff it has no limit in `D` at `-∞`. -/
theorem isPastInextendibleIn_Iic_iff :
    𝔤.IsPastInextendibleIn γ (Iic b) ↔ ¬∃ q ∈ D, Tendsto γ atBot (𝓝 q) := by
  rw [isPastInextendibleIn_iff_of_not_isLeast fun c hc ↦ not_bddBelow_Iic b hc.bddBelow]
  simp only [hasPastEndpoint_iff_tendsto_atBot Subset.rfl, not_exists, not_and]

/-- **Past-inextendibility depends only on the future-directed causal vectors** of the field. -/
theorem isPastInextendibleIn_congr_field
    (h : ∀ x ∈ D, ∀ v : TangentSpace I x, 𝔤.IsFutureCausal v ↔ 𝔥.IsFutureCausal v) :
    𝔤.IsPastInextendibleIn γ J ↔ 𝔥.IsPastInextendibleIn γ J := by
  have key : ∀ {𝔤 𝔥 : TimeOrientedLorentzianFieldOn I D},
      (∀ x ∈ D, ∀ v : TangentSpace I x, 𝔤.IsFutureCausal v ↔ 𝔥.IsFutureCausal v) →
      𝔤.IsPastInextendibleIn γ J → 𝔥.IsPastInextendibleIn γ J := fun h hγ ↦
    ⟨by simpa only [isFutureCausalCurveIn_congr_field h] using hγ.not_exists_of_isLeast,
      hγ.not_hasPastEndpoint⟩
  exact ⟨key h, key fun x hx v ↦ (h x hx v).symm⟩

/-- **Past-inextendibility passes to smaller subsets**: a past-inextendible curve in `D` is
past-inextendible for the restriction of the field to `D' ⊆ D`. -/
theorem IsPastInextendibleIn.restrict (h : 𝔤.IsPastInextendibleIn γ J) (hD : D' ⊆ D) :
    (𝔤.restrict hD).IsPastInextendibleIn γ J where
  not_exists_of_isLeast a ha := fun ⟨δ, a', haa', hδ, hδa⟩ ↦
    h.not_exists_of_isLeast a ha
      ⟨δ, a', haa', ((isFutureCausalCurveIn_restrict_iff hD).1 hδ).2, hδa⟩
  not_hasPastEndpoint hJ q hq := h.not_hasPastEndpoint hJ q (hD hq)

/-- **Past-inextendibility depends only on an initial part of the curve**: the parameter intervals
and the curves may differ after a common parameter `c`. -/
theorem isPastInextendibleIn_congr_of_eqOn (hs : c ∈ s) (hst : s ∩ Iic c = t ∩ Iic c)
    (h : EqOn γ δ (s ∩ Iic c)) : 𝔤.IsPastInextendibleIn γ s ↔ 𝔤.IsPastInextendibleIn δ t := by
  have key : ∀ {s t : Set ℝ}, c ∈ s → s ∩ Iic c = t ∩ Iic c → ∀ {a}, IsLeast s a → IsLeast t a := by
    intro s t hs hst a ha
    refine ⟨(hst.subset ⟨ha.1, ha.2 hs⟩).1, fun x hx ↦ ?_⟩
    rcases le_total x c with hxc | hcx
    · exact ha.2 (hst.superset ⟨hx, hxc⟩).1
    · exact (ha.2 hs).trans hcx
  have ht : c ∈ t := (hst.subset ⟨hs, self_mem_Iic⟩).1
  by_cases hJ : ∃ a, IsLeast s a
  · obtain ⟨a, ha⟩ := hJ
    rw [isPastInextendibleIn_iff_of_isLeast ha,
      isPastInextendibleIn_iff_of_isLeast (key hs hst ha), h ⟨ha.1, ha.2 hs⟩]
  · have hJ' : ∀ a, ¬IsLeast t a := fun a ha ↦ hJ ⟨a, key ht hst.symm ha⟩
    rw [isPastInextendibleIn_iff_of_not_isLeast (not_exists.1 hJ),
      isPastInextendibleIn_iff_of_not_isLeast hJ']
    simp only [hasPastEndpoint_congr_of_eqOn hs hst h]

/-- Past-inextendibility only depends on the values of the curve on the parameter interval. -/
theorem _root_.Set.EqOn.isPastInextendibleIn_iff (h : EqOn γ δ J) :
    𝔤.IsPastInextendibleIn γ J ↔ 𝔤.IsPastInextendibleIn δ J := by
  rcases J.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
  · rw [isPastInextendibleIn_iff_of_not_isLeast (by simp [IsLeast]),
      isPastInextendibleIn_iff_of_not_isLeast (by simp [IsLeast])]
    simp
  · exact isPastInextendibleIn_congr_of_eqOn hc rfl (h.mono inter_subset_left)

/-- Restriction to the parameters up to `c` does not change past-inextendibility. -/
theorem isPastInextendibleIn_inter_Iic_iff (hc : c ∈ J) :
    𝔤.IsPastInextendibleIn γ (J ∩ Iic c) ↔ 𝔤.IsPastInextendibleIn γ J :=
  isPastInextendibleIn_congr_of_eqOn (c := c) ⟨hc, self_mem_Iic⟩ (by simp) (eqOn_refl _ _)

/-- **Concatenation.** Continuing a past-inextendible curve in `D` beyond the final parameter `b` of
its interval gives a past-inextendible curve in `D`. -/
theorem IsPastInextendibleIn.if_le (h : 𝔤.IsPastInextendibleIn γ s) (hs : IsGreatest s b)
    (ht : t ⊆ Ici b) : 𝔤.IsPastInextendibleIn (fun x ↦ if x ≤ b then γ x else δ x) (s ∪ t) := by
  refine (isPastInextendibleIn_congr_of_eqOn hs.1 ?_ fun x hx ↦ (ite_eq_left hx.2).symm).1 h
  refine (inter_subset_inter_left _ subset_union_left).antisymm ?_
  rintro x ⟨hx | hx, hxb⟩
  · exact ⟨hx, hxb⟩
  · exact ⟨le_antisymm hxb (ht hx) ▸ hs.1, hxb⟩

/-- **Change of parameter** by a strictly increasing function preserves past-inextendibility in
`D`. -/
theorem isPastInextendibleIn_comp_iff (hφ : StrictMonoOn φ t) :
    𝔤.IsPastInextendibleIn (γ ∘ φ) t ↔ 𝔤.IsPastInextendibleIn γ (φ '' t) := by
  by_cases hJ : ∃ a, IsLeast t a
  · obtain ⟨a, ha⟩ := hJ
    rw [isPastInextendibleIn_iff_of_isLeast ha,
      isPastInextendibleIn_iff_of_isLeast (hφ.monotoneOn.map_isLeast ha),
      exists_isFutureCausalCurveIn_Icc_iff a (φ a), Function.comp_apply]
  · have hJ' : ∀ b, ¬IsLeast (φ '' t) b := by
      rintro _ ⟨⟨a, ha, rfl⟩, h⟩
      exact hJ ⟨a, ha, fun x hx ↦ (hφ.le_iff_le ha hx).1 (h (mem_image_of_mem φ hx))⟩
    rw [isPastInextendibleIn_iff_of_not_isLeast (not_exists.1 hJ),
      isPastInextendibleIn_iff_of_not_isLeast hJ']
    simp only [hφ.monotoneOn.hasPastEndpoint_comp_iff]

/-! ### Open sets -/

/-- **Interior points are endpoints.** On a manifold without boundary, every interior point of `D`
is the endpoint of a future causal curve in `D` on a nontrivial interval `[a, b]`, with any given
`b`. -/
theorem exists_isFutureCausalCurveIn_Icc_of_mem_interior [I.Boundaryless] (hp : p ∈ interior D)
    (b : ℝ) : ∃ (γ : ℝ → M) (a : ℝ), a < b ∧ 𝔤.IsFutureCausalCurveIn γ (Icc a b) ∧ γ b = p := by
  let 𝔤' := 𝔤.restrict interior_subset
  obtain ⟨γ, a, hγ, hb⟩ := exists_isPiecewiseC1CurveWithVelocityIn_of_mem
    (𝔤'.isOpen_setOf_isFutureTimelike isOpen_interior)
    (𝔤'.isFutureTimelike_timeField ⟨p, hp⟩) b
  refine ⟨γ, a, hγ.lt, (isFutureCausalCurveIn_Icc_iff hγ.lt).2 ⟨fun x hx ↦ ?_,
    hγ.isLipschitzCurveWithVelocityIn.mono_set fun q hq ↦
      ((isFutureTimelike_restrict_iff interior_subset).1 hq).2.isFutureCausal⟩, hb⟩
  rcases hx.2.eq_or_lt with rfl | hxb
  · exact hb ▸ interior_subset hp
  · have h := hγ.right_mem x ⟨hx.1, hxb⟩
    rw [curveVelocityLiftWithin_apply] at h
    exact interior_subset (IsFutureTimelike.mem h)

/-- On a manifold without boundary, a past-inextendible curve in `D` whose parameter interval has a
least element starts outside the interior of `D`. -/
theorem IsPastInextendibleIn.notMem_interior_of_isLeast [I.Boundaryless]
    (h : 𝔤.IsPastInextendibleIn γ J) (ha : IsLeast J a) : γ a ∉ interior D :=
  fun hγ ↦ h.not_exists_of_isLeast a ha (exists_isFutureCausalCurveIn_Icc_of_mem_interior hγ a)

/-- **Past-inextendibility in open sets.** In an open subset `D` of a manifold without boundary, a
curve is past-inextendible iff it has no past endpoint in `D`. -/
theorem isPastInextendibleIn_iff_of_isOpen [I.Boundaryless] (hD : IsOpen D) :
    𝔤.IsPastInextendibleIn γ J ↔ ∀ q ∈ D, ¬HasPastEndpoint γ J q := by
  by_cases hJ : ∃ a, IsLeast J a
  · obtain ⟨a, ha⟩ := hJ
    refine ⟨fun h q hq hγ ↦ h.notMem_interior_of_isLeast ha ?_, fun h ↦ ?_⟩
    · -- The past endpoint of a curve that starts at `γ a` is `γ a`.
      have : T1Space M := I.t1Space M
      rwa [(hasPastEndpoint_iff_eq ha).1 hγ, hD.interior_eq]
    · rw [isPastInextendibleIn_iff_of_isLeast ha]
      rintro ⟨δ, a', haa', hδ, hδa⟩
      exact h _ (hδa ▸ hδ.mapsTo (right_mem_Icc.2 haa'.le)) (hasPastEndpoint_of_isLeast γ ha)
  · exact isPastInextendibleIn_iff_of_not_isLeast (not_exists.1 hJ)

/-- On a manifold without boundary, past-inextendibility in the whole manifold is the absence of a
past endpoint. -/
theorem isPastInextendibleIn_univ_iff [I.Boundaryless]
    {𝔤 : TimeOrientedLorentzianFieldOn I (univ : Set M)} :
    𝔤.IsPastInextendibleIn γ J ↔ IsPastInextendible γ J := by
  rw [isPastInextendibleIn_iff_of_isOpen isOpen_univ, isPastInextendible_iff]
  simp

end Basic

/-! ### Comparison with the causal curves of a Lorentzian metric -/

section Metric

variable [IsManifold I ∞ M] {k : ℕ∞ω} {g : LorentzianMetric I M k} {T : g.TimelikeVectorField}
  {D : Set M} {γ : ℝ → M} {J : Set ℝ} {a b : ℝ}

/-- **Comparison with the causal curves of a metric.** For the restriction to `D` of a Lorentzian
metric with a timelike vector field `T`, the future causal curves in `D` are the curves on intervals
with values in `D` that are future-directed causal for the time orientation `[T]`. -/
theorem isFutureCausalCurveIn_ofTimelikeVectorField_iff :
    (ofTimelikeVectorField T D).IsFutureCausalCurveIn γ J ↔ J.OrdConnected ∧ MapsTo γ J D ∧
      (LorentzianMetric.TimeOrientation.mk T).IsFutureCausalCurveOn γ J := by
  have huniv : (ofTimelikeVectorField T univ).IsFutureCausalCurveIn γ J ↔ J.OrdConnected ∧
      (LorentzianMetric.TimeOrientation.mk T).IsFutureCausalCurveOn γ J := by
    simp [isFutureCausalCurveIn_iff_forall_Icc,
      LorentzianMetric.TimeOrientation.isFutureCausalCurveOn_iff,
      LorentzianMetric.TimeOrientation.isFutureCausalCurve_iff_isLipschitzCurveWithVelocityIn]
  rw [← ofTimelikeVectorField_restrict T (subset_univ D), isFutureCausalCurveIn_restrict_iff,
    huniv]
  exact and_left_comm

/-- On `[a, b]`, `a < b`, the future causal curves in the whole manifold, for a Lorentzian metric
with a timelike vector field `T`, are the future-directed causal curves of the time orientation
`[T]`. -/
theorem isFutureCausalCurveIn_ofTimelikeVectorField_univ_Icc_iff (hab : a < b) :
    (ofTimelikeVectorField T univ).IsFutureCausalCurveIn γ (Icc a b) ↔
      (LorentzianMetric.TimeOrientation.mk T).IsFutureCausalCurve γ a b := by
  simp [isFutureCausalCurveIn_ofTimelikeVectorField_iff, ordConnected_Icc,
    LorentzianMetric.TimeOrientation.isFutureCausalCurveOn_Icc_iff hab]

end Metric

end TauCeti.Manifold.TimeOrientedLorentzianFieldOn
