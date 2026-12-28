/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Monotone.OrbitClosure
import TauCeti.Algebra.Order.Monoid.Submonoid
import TauCeti.Dynamics.Flow.Basic
import TauCeti.Dynamics.Flow.OmegaLimit
import TauCeti.Dynamics.OmegaLimit
import TauCeti.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Connected.Clopen

/-!
# The trichotomy for limit sets of strongly monotone semiflows

Call points related when the difference of their images belongs to a closed symmetric set.
For a strongly monotone semiflow extending to a flow on the ω-limit set
of a pseudo-ordered point, each full orbit closure there is ordered. The
trichotomy describes how different orbit closures can fit together. Its third alternative
distinguishes the points whose entire orbit is related to the whole limit set. All other
orbits approach this closed invariant subset in both time directions, through equilibria
in backward time.

For a precompact forward orbit, in the absence of equilibria the entire limit set is
strongly ordered.
This is the order property needed to project its image injectively along a subspace
meeting the cone only at zero.

## References

L. Feng, Y. Wang and J. Wu, *Semiflows "monotone with respect to high-rank cones" on a
Banach space*, SIAM J. Math. Anal. 49 (2017), arXiv:1603.05129, Theorem B and §4.
-/

open Filter Set Topology
open scoped omegaLimit

namespace Flow.IsStronglyMonotoneWrt

variable {X G : Type*} [TopologicalSpace X] [AddGroup G] [TopologicalSpace G] [ContinuousSub G]
  {φ : Flow (AddSubmonoid.nonneg ℝ) X} {e : X → G} {C : Set G} {x : X}

/-- If a limit point outside a compact set is related to the entire set, and the time maps
cover the set, then the late forward orbit is related to it too (Feng–Wang–Wu, Lemma 4.2).
This does not require pseudo-order or precompactness. -/
public theorem eventually_forall_sub_mem_of_mem_omegaLimit
    (hφ : IsStronglyMonotoneWrt φ e C) (he : Continuous e)
    {A : Set X} (hA : IsCompact A) (hcov : ∀ t, A ⊆ φ t '' A)
    {a : X} (ha : a ∈ ω atTop φ {x}) (haA : a ∉ A) (h : ∀ b ∈ A, e a - e b ∈ C) :
    ∀ᶠ t in atTop, ∀ b ∈ A, e (φ t x) - e b ∈ C := by
  let T : AddSubmonoid.nonneg ℝ := ⟨1, AddSubmonoid.mem_nonneg.2 zero_le_one⟩
  obtain ⟨U, V, hU, -, haU, hAV, hUV⟩ := hφ.exists_isOpen_forall_sub_mem he
    isCompact_singleton hA (disjoint_singleton_left.2 haA) (by simpa using h)
    (T := T) (Subtype.coe_lt_coe.1 (by simp [T]))
  obtain ⟨s, hs⟩ := (((mem_omegaLimit_singleton_iff_mapClusterPt _ _ _ _).1 ha).frequently
    (hU.eventually_mem (singleton_subset_iff.1 haU))).exists
  filter_upwards [eventually_ge_atTop (s + T)] with t ht b hb
  obtain ⟨r, rfl⟩ := exists_add_of_le ht
  obtain ⟨c, hc, rfl⟩ := hcov (T + r) hb
  rw [add_assoc, add_comm s, map_add]
  exact hUV _ hs _ (hAV hc) _ (le_add_of_nonneg_right (AddSubmonoid.mem_nonneg.1 r.property))

/-- Under the hypotheses of Feng–Wang–Wu's Lemma 4.2, every limit point is related to
the compact set if the relation is closed. -/
public theorem forall_sub_mem_of_mem_omegaLimit
    (hφ : IsStronglyMonotoneWrt φ e C) (he : Continuous e) (hC : IsClosed C)
    {A : Set X} (hA : IsCompact A) (hcov : ∀ t, A ⊆ φ t '' A)
    {a : X} (ha : a ∈ ω atTop φ {x}) (haA : a ∉ A) (h : ∀ b ∈ A, e a - e b ∈ C)
    {p : X} (hp : p ∈ ω atTop φ {x}) (b : X) (hb : b ∈ A) : e p - e b ∈ C := by
  have hc : IsClosed {y | e y - e b ∈ C} := hC.preimage (by fun_prop)
  exact hc.mem_of_mapClusterPt ((mem_omegaLimit_singleton_iff_mapClusterPt _ _ _ _).1 hp)
    ((hφ.eventually_forall_sub_mem_of_mem_omegaLimit he hA hcov ha haA h).mono
      fun _ ht ↦ ht b hb)

/-! ### Simultaneous limits

Work on the limit space itself, with `D` the closed set of related pairs. Use the same
argument for forward and backward limits (Feng–Wang–Wu, Lemmas 4.6 and 4.7).
-/

section LimitSpace

variable {Y : Type*} [TopologicalSpace Y] {ψ : Flow ℝ Y} {D : Set (Y × Y)}
  {a b p q : Y} {l : Filter ℝ}

/-- Properties of the induced relation used in the trichotomy argument. The last two
are Theorem A and Lemma 4.2, respectively. -/
private structure LimitOrder (ψ : Flow ℝ Y) (D : Set (Y × Y)) : Prop where
  closed : IsClosed D
  symm : ∀ ⦃a b⦄, (a, b) ∈ D → (b, a) ∈ D
  strong : ∀ ⦃a b⦄, a ≠ b → (a, b) ∈ D → ∀ ⦃t⦄, 0 < t → (ψ t a, ψ t b) ∈ interior D
  ordered : ∀ a, ∀ p ∈ closure (orbit ψ a), ∀ q ∈ closure (orbit ψ a), (p, q) ∈ D
  absorb : ∀ {A : Set Y}, IsClosed A → IsInvariant ψ A → ∀ {a}, a ∉ A →
    (∀ b ∈ A, (a, b) ∈ D) → ∀ b ∈ A, ∀ p, (b, p) ∈ D

namespace LimitOrder

private theorem later (H : LimitOrder ψ D) {s t : ℝ} (hst : s ≤ t)
    (h : (ψ s a, ψ s b) ∈ D) : (ψ t a, ψ t b) ∈ D := by
  rcases hst.eq_or_lt with rfl | hlt
  · exact h
  by_cases heq : ψ s a = ψ s b
  · obtain rfl := (ψ.toHomeomorph s).injective heq
    have ht := subset_closure (ψ.mem_orbit a t)
    exact H.ordered a _ ht _ ht
  simpa only [← map_add, sub_add_cancel] using
    interior_subset (H.strong heq h (sub_pos.2 hlt))

/-- A distinct related limit pair forces comparison one unit after frequent visits. -/
private theorem frequently_related (H : LimitOrder ψ D)
    (h : MapClusterPt (p, q) l fun t ↦ (ψ t a, ψ t b)) (hne : p ≠ q) (hr : (p, q) ∈ D) :
    ∃ᶠ t in l, (ψ (1 + t) a, ψ (1 + t) b) ∈ D := by
  have hc : Continuous (fun z : Y × Y ↦ (ψ 1 z.1, ψ 1 z.2)) := by fun_prop
  have hn : ∀ᶠ z : Y × Y in 𝓝 (p, q), (ψ 1 z.1, ψ 1 z.2) ∈ D :=
    hc.continuousAt (mem_interior_iff_mem_nhds.1 (H.strong hne hr zero_lt_one))
  simpa only [map_add] using h.frequently hn

/-- Comparison is open at distinct simultaneous limits, even with a relative time shift.
The comparison already holds one unit of time before taking the limit. -/
private theorem mem_interior_shift (H : LimitOrder ψ D) (hl : l = atTop ∨ l = atBot)
    (h : MapClusterPt (p, q) l fun t ↦ (ψ t a, ψ t b)) (r : ℝ)
    (hne : p ≠ ψ r q) (hr : (p, ψ r q) ∈ D) : (p, ψ r q) ∈ interior D := by
  have hshift : MapClusterPt (p, ψ r q) l fun t ↦ (ψ t a, ψ t (ψ r b)) := by
    have hc : Continuous (fun z : Y × Y ↦ (z.1, ψ r z.2)) := by fun_prop
    simpa only [Function.comp_def, ψ.apply_comm r] using h.continuousAt_comp hc.continuousAt
  have hf := H.frequently_related hshift hne hr
  have hc : Continuous (fun z : Y × Y ↦ (ψ (-1) z.1, ψ (-1) z.2)) := by fun_prop
  have hprev : (ψ (-1) p, ψ (-1) (ψ r q)) ∈ D := by
    refine H.closed.mem_of_mapClusterPt
      (hshift.continuousAt_comp (f := fun z ↦ (ψ (-1) z.1, ψ (-1) z.2)) hc.continuousAt) ?_
    simp only [Function.comp_apply, ← ψ.map_add (-1)]
    rcases hl with rfl | rfl
    · obtain ⟨s, hs⟩ := hf.exists
      filter_upwards [eventually_ge_atTop (1 + (1 + s))] with t ht
      exact H.later (le_neg_add_iff_add_le.2 ht) hs
    · refine Eventually.of_forall fun t ↦ ?_
      obtain ⟨s, hs, hs'⟩ := frequently_atBot.1 hf (-1 + (-1 + t))
      exact H.later (le_neg_add_iff_add_le.1 hs) hs'
  have hn : ψ (-1) p ≠ ψ (-1) (ψ r q) := (ψ.toHomeomorph (-1)).injective.ne hne
  simpa using H.strong hn hprev zero_lt_one

/-- The comparison of distinct backward limits persists up to time zero, also after
shifting the second orbit independently. -/
private theorem related_of_backward_limit (H : LimitOrder ψ D)
    (h : MapClusterPt (p, q) atBot fun t ↦ (ψ t a, ψ t b)) (s : ℝ)
    (hne : p ≠ ψ s q) (hr : (p, ψ s q) ∈ D) : (a, ψ s b) ∈ D := by
  have hc : Continuous (fun z : Y × Y ↦ (z.1, ψ s z.2)) := by fun_prop
  have hn : ∀ᶠ z : Y × Y in 𝓝 (p, q), (z.1, ψ s z.2) ∈ D :=
    hc.continuousAt (mem_interior_iff_mem_nhds.1 (H.mem_interior_shift (.inr rfl) h s hne hr))
  obtain ⟨t, ht, ht'⟩ := frequently_atBot.1 (h.frequently hn) 0
  rw [ψ.apply_comm s] at ht'
  simpa using H.later ht ht'

/-- If the second limiting orbit avoids the first limit point, comparison with that
orbit is constant. -/
private theorem all_or_none (H : LimitOrder ψ D) (hl : l = atTop ∨ l = atBot)
    (h : MapClusterPt (p, q) l fun t ↦ (ψ t a, ψ t b)) (hne : p ∉ ψ.orbit q)
    (hr : ∃ s, (p, ψ s q) ∈ D) : ∀ z ∈ closure (ψ.orbit q), (p, z) ∈ D := by
  have hc : IsClosed {z | (p, z) ∈ D} := H.closed.preimage (by fun_prop)
  have hopen : IsOpen {s | (p, ψ s q) ∈ D} := by
    refine isOpen_iff_mem_nhds.2 fun s hs ↦ ?_
    have hint := H.mem_interior_shift hl h s (fun e ↦ hne (e ▸ ψ.mem_orbit q s)) hs
    exact (continuous_const.prodMk (ψ.continuous_eval_const q)).continuousAt
      (mem_interior_iff_mem_nhds.1 hint)
  have hcl : IsClopen {s | (p, ψ s q) ∈ D} := ⟨hc.preimage (ψ.continuous_eval_const q), hopen⟩
  have hall := hcl.eq_univ hr
  refine closure_minimal (s := ψ.orbit q) ?_ hc
  intro z hz
  obtain ⟨s, rfl⟩ := ψ.mem_orbit_iff.1 hz
  exact Set.eq_univ_iff_forall.1 hall s

/-! ### The closed invariant subset in the third alternative -/

/-- Points whose entire orbit is related to every point of the limit space. -/
private def core (ψ : Flow ℝ Y) (D : Set (Y × Y)) : Set Y :=
  {p | ∀ t, ψ t p ∈ {z | ∀ q, (z, q) ∈ D}}

private theorem core_closed (H : LimitOrder ψ D) : IsClosed (core ψ D) := by
  apply isClosed_setOf_forall_apply_mem
  rw [ofPred_forall]
  exact isClosed_iInter fun q ↦ H.closed.preimage (by fun_prop)

private theorem core_of_related (H : LimitOrder ψ D) {A : Set Y}
    (hA : IsClosed A) (hi : IsInvariant ψ A) (ha : a ∉ A) (h : ∀ b ∈ A, (a, b) ∈ D) :
    A ⊆ core ψ D :=
  fun _ hb t ↦ H.absorb hA hi ha h _ (hi t hb)

private theorem interior_of_mem_core (H : LimitOrder ψ D) (hq : q ∈ core ψ D) (hne : p ≠ q) :
    (p, q) ∈ interior D := by
  have hn : ψ (-1) p ≠ ψ (-1) q := (ψ.toHomeomorph (-1)).injective.ne hne
  simpa using H.strong hn (H.symm (hq (-1) (ψ (-1) p))) zero_lt_one

/-- Every orbit closure outside the core contains the core (Feng–Wang–Wu, Proposition 4.4). -/
private theorem core_subset (H : LimitOrder ψ D) (ha : a ∉ core ψ D) :
    core ψ D ⊆ closure (ψ.orbit a) := by
  intro b hb
  by_contra hn
  have hi : IsInvariant ψ (closure (ψ.orbit a)) :=
    fun t ↦ (ψ.isInvariant_orbit a t).closure (ψ.continuous_toFun t)
  exact ha (H.core_of_related isClosed_closure hi hn
    (fun z _ ↦ by simpa using hb 0 z) (subset_closure (ψ.mem_orbit_self a)))

/-- If two unrelated orbits have the same backward limit along a filter, it is fixed
(Feng–Wang–Wu, Lemma 4.3(ii)). -/
private theorem fixed_of_common_limit (H : LimitOrder ψ D) (hab : (a, b) ∉ D)
    (h : MapClusterPt (p, p) atBot fun t ↦ (ψ t a, ψ t b)) : ∀ t, ψ t p = p := by
  have hn : ∀ᶠ s in 𝓝 (0 : ℝ), (a, ψ s b) ∉ D :=
    (continuous_const.prodMk (ψ.continuous_eval_const b)).continuousAt
      (H.closed.isOpen_compl.mem_nhds (by simpa using hab))
  obtain ⟨ε, hε, hε'⟩ := exists_Ico_subset_of_mem_nhds hn (exists_gt _)
  obtain ⟨δ, hδ, hd⟩ := exists_between hε
  refine apply_eq_self_of_forall_le hδ fun s hs hsδ ↦ ?_
  by_contra hne
  have hr := H.ordered p _ (subset_closure (ψ.mem_orbit_self p))
    _ (subset_closure (ψ.mem_orbit p s))
  exact hε' (mem_Ico.2 ⟨hs, hsδ.trans_lt hd⟩)
    (H.related_of_backward_limit h s (Ne.symm hne) hr)

/-- A point of the core in the second orbit closure forces the two backward limits to
coincide. Otherwise comparison would extend from near that point to the entire orbit. -/
private theorem eq_of_backward_limit (H : LimitOrder ψ D) (hne : (core ψ D).Nonempty)
    (hab : (a, b) ∉ D) (h : MapClusterPt (p, q) atBot fun t ↦ (ψ t a, ψ t b)) : p = q := by
  by_contra hpq
  have hn : (p, q) ∉ D := by
    intro hr
    apply hab
    simpa using H.related_of_backward_limit h 0 (by simpa using hpq) (by simpa using hr)
  have ho : p ∉ ψ.orbit q := fun hp ↦ hn (H.ordered q p (subset_closure hp)
    q (subset_closure (ψ.mem_orbit_self q)))
  obtain ⟨z, hz⟩ := hne
  have hzq := H.core_subset (a := q) (fun hq ↦ hn (H.symm (by simpa using hq 0 p))) hz
  have hpz : p ≠ z := fun he ↦ hn (by simpa [he] using hz 0 q)
  have hnear : {y | (p, y) ∈ D} ∈ 𝓝 z :=
    (continuous_const.prodMk continuous_id).continuousAt
      (mem_interior_iff_mem_nhds.1 (H.interior_of_mem_core hz hpz))
  obtain ⟨y, hy, hyo⟩ := mem_closure_iff_nhds.1 hzq _ hnear
  obtain ⟨s, rfl⟩ := ψ.mem_orbit_iff.1 hyo
  exact hn (H.all_or_none (.inr rfl) h ho ⟨s, hy⟩ q (subset_closure (ψ.mem_orbit_self q)))

private theorem related_of_mapClusterPt (H : LimitOrder ψ D)
    (h : MapClusterPt p l fun t ↦ ψ t a) : (a, p) ∈ D :=
  H.ordered a _ (subset_closure (ψ.mem_orbit_self a)) _
    (h.clusterPt.mem_closure_of_mem _ (mem_map.2 (Eventually.of_forall (ψ.mem_orbit a))))

variable [CompactSpace Y] [T2Space Y]

/-- Backward limits of either of two unrelated points are equilibria in the core whenever
the core is nonempty. -/
private theorem backward (H : LimitOrder ψ D) (hne : (core ψ D).Nonempty)
    (hab : (a, b) ∉ D) (hp : p ∈ ω atBot ψ {a}) : p ∈ core ψ D ∧ ∀ t, ψ t p = p := by
  obtain ⟨⟨r, q⟩, -, h, rfl⟩ := isCompact_univ.exists_mapClusterPt_of_comp
    (u := fun t ↦ (ψ t a, ψ t b)) (Eventually.of_forall fun _ ↦ mem_univ _)
    continuous_fst.continuousOn ((mem_omegaLimit_singleton_iff_mapClusterPt _ _ _ _).1 hp)
  obtain rfl := H.eq_of_backward_limit hne hab h
  have hf := H.fixed_of_common_limit hab h
  refine ⟨?_, hf⟩
  have hr := H.related_of_mapClusterPt (a := a) (p := r)
    (h.continuousAt_comp continuous_fst.continuousAt)
  have hq := H.related_of_mapClusterPt (a := b) (p := r)
    (h.continuousAt_comp continuous_snd.continuousAt)
  have hi : IsInvariant ψ {r} := fun t ↦ mapsTo_singleton.2 (mem_singleton_iff.2 (hf t))
  exact H.core_of_related isClosed_singleton hi (a := a)
    (fun he ↦ hab (mem_singleton_iff.1 he ▸ H.symm hq)) (by simpa using hr)
    (mem_singleton r)

/-- A point unrelated to `b` is eventually related to the negative orbit of `b`.
Advancing both points shows that the forward limit set is related to `b`. -/
private theorem forward (H : LimitOrder ψ D) (hne : (core ψ D).Nonempty)
    (hab : (a, b) ∉ D) : ω atTop ψ {a} ⊆ core ψ D := by
  have ha : a ∉ core ψ D := fun ha ↦ hab (by simpa using ha 0 b)
  have hsub : ω atBot ψ {b} ⊆ {z | (a, z) ∈ interior D} := by
    intro z hz
    have hzc := (H.backward hne (fun h ↦ hab (H.symm h)) hz).1
    exact H.interior_of_mem_core hzc (fun he ↦ ha (he ▸ hzc))
  have ho : IsOpen {z | (a, z) ∈ interior D} := isOpen_interior.preimage (by fun_prop)
  have hev := eventually_mapsTo_of_isOpen_of_omegaLimit_subset atBot ψ {b} ho hsub
  have hr : ∀ᶠ t in atTop, (ψ t a, b) ∈ D := by
    filter_upwards [tendsto_neg_atTop_atBot.eventually hev, eventually_ge_atTop 0] with t ht ht₀
    have h : (a, ψ (-t) b) ∈ D := interior_subset (ht (mem_singleton b))
    simpa using H.later ht₀ (a := a) (b := ψ (-t) b) (by simpa using h)
  have hb : b ∉ ω atTop ψ {a} := by
    intro h
    exact hab (H.related_of_mapClusterPt ((mem_omegaLimit_singleton_iff_mapClusterPt _ _ _ _).1 h))
  refine H.core_of_related (isClosed_omegaLimit _ _ _)
    (isInvariant_omegaLimit _ _ _ fun t ↦ tendsto_atTop_add_const_left _ t tendsto_id) hb ?_
  have hc : IsClosed {z | (z, b) ∈ D} := H.closed.preimage (by fun_prop)
  exact fun z hz ↦ H.symm (hc.mem_of_mapClusterPt
    ((mem_omegaLimit_singleton_iff_mapClusterPt _ _ _ _).1 hz) hr)

/-- Outside the core one can first shift along the orbit to find an unrelated pair.
Both limit sets are unchanged by the shift. -/
private theorem limits (H : LimitOrder ψ D) (hne : (core ψ D).Nonempty) (ha : a ∉ core ψ D) :
    ω atBot ψ {a} ⊆ core ψ D ∧ ω atTop ψ {a} ⊆ core ψ D ∧
      ∀ p ∈ ω atBot ψ {a}, ∀ t, ψ t p = p := by
  simp only [core, mem_ofPred_eq, not_forall] at ha
  obtain ⟨s, b, hab⟩ := ha
  have hbot := ψ.omegaLimit_image_eq atBot {a}
    (fun t ↦ tendsto_atBot_add_const_right _ t tendsto_id) s
  have htop := ψ.omegaLimit_image_eq atTop {a}
    (fun t ↦ tendsto_atTop_add_const_right _ t tendsto_id) s
  rw [← hbot, ← htop, image_singleton]
  exact ⟨fun _ hp ↦ (H.backward hne hab hp).1, H.forward hne hab,
    fun _ hp ↦ (H.backward hne hab hp).2⟩

/-! ### When the core is empty -/

omit [T2Space Y]

/-- Related points must then lie in one another's orbit closures. -/
private theorem mem_closure_of_related (H : LimitOrder ψ D) (hem : core ψ D = ∅)
    (hab : (a, b) ∈ D) : a ∈ closure (ψ.orbit b) := by
  by_contra ha
  obtain ⟨⟨p, q⟩, -, h⟩ := isCompact_univ.exists_mapClusterPt
    (u := fun t ↦ (ψ t a, ψ t b)) (f := atTop) (tendsto_principal.2 (by simp))
  have hp := (h.continuousAt_comp continuous_fst.continuousAt).clusterPt.mem_closure_of_mem
    (ψ.orbit a) (mem_map.2 (Eventually.of_forall (ψ.mem_orbit a)))
  have hq := (h.continuousAt_comp continuous_snd.continuousAt).clusterPt.mem_closure_of_mem
    (ψ.orbit b) (mem_map.2 (Eventually.of_forall (ψ.mem_orbit b)))
  have hi (z : Y) : IsInvariant ψ (closure (ψ.orbit z)) :=
    fun t ↦ (ψ.isInvariant_orbit z t).closure (ψ.continuous_toFun t)
  let := ψ.toAddAction
  have := ψ.continuousVAdd
  have hsub {z w : Y} (hz : z ∈ closure (ψ.orbit w)) :
      closure (ψ.orbit z) ⊆ closure (ψ.orbit w) :=
    AddAction.closure_orbit_subset_closure_orbit (M := ℝ) hz
  have hn : p ∉ closure (ψ.orbit q) := by
    intro hpq
    have hin := H.core_of_related isClosed_closure (hi p)
      (fun h' ↦ ha (hsub hq (hsub hpq h')))
      (fun z hz ↦ H.ordered a _ (subset_closure (ψ.mem_orbit_self a)) z (hsub hp hz))
    exact (hem ▸ hin (subset_closure (ψ.mem_orbit_self p)) : p ∈ (∅ : Set Y))
  have hpq : (p, q) ∈ D := by
    refine H.closed.mem_of_mapClusterPt h ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact H.later ht (by simpa using hab)
  have hall := H.all_or_none (.inl rfl) h (fun h' ↦ hn (subset_closure h'))
    ⟨0, by simpa using hpq⟩
  have hin := H.core_of_related isClosed_closure (hi q) hn hall
  exact (hem ▸ hin (subset_closure (ψ.mem_orbit_self q)) : q ∈ (∅ : Set Y))

/-- For an empty core, the orbit closure of a moving point is open as well as closed,
so it fills the connected limit space (Feng–Wang–Wu, Proposition 4.8). -/
private theorem ordered_of_moving [PreconnectedSpace Y] (H : LimitOrder ψ D)
    (hem : core ψ D = ∅) {s : ℝ} (ha : ψ s a ≠ a) : ∀ p q, (p, q) ∈ D := by
  have hint : (a, ψ s a) ∈ interior D := by
    have h := H.ordered a _ (subset_closure (ψ.mem_orbit a (-1))) _
      (subset_closure (ψ.mem_orbit_of_mem_orbit (-1) (ψ.mem_orbit a s)))
    simpa using H.strong ((ψ.toHomeomorph (-1)).injective.ne ha.symm) h zero_lt_one
  have hn : closure (ψ.orbit a) ∈ 𝓝 a := by
    have hnear : ∀ᶠ z in 𝓝 a, (z, ψ s a) ∈ D :=
      (continuous_id.prodMk continuous_const).continuousAt (mem_interior_iff_mem_nhds.1 hint)
    filter_upwards [hnear] with z hz
    simpa using H.mem_closure_of_related hem hz
  have ho : IsOpen (closure (ψ.orbit a)) := by
    refine isOpen_iff_mem_nhds.2 fun z hz ↦ ?_
    have haz := H.mem_closure_of_related hem
      (H.ordered a _ (subset_closure (ψ.mem_orbit_self a)) _ hz)
    obtain ⟨y, hy, hyo⟩ := mem_closure_iff_nhds.1 haz _ (interior_mem_nhds.2 hn)
    obtain ⟨t, rfl⟩ := ψ.mem_orbit_iff.1 hyo
    filter_upwards [(ψ.continuous_toFun t).continuousAt (mem_interior_iff_mem_nhds.1 hy)]
      with w hw
    simpa using (ψ.isInvariant_orbit a (-t)).closure (ψ.continuous_toFun (-t)) hw
  have hall := IsClopen.eq_univ ⟨isClosed_closure, ho⟩ (ψ.nonempty_orbit a).closure
  exact fun p q ↦ H.ordered a p (hall.symm ▸ mem_univ p) q (hall.symm ▸ mem_univ q)

end LimitOrder
end LimitSpace

/-! ### The trichotomy -/

variable [T2Space X] {K : Set X}

/-- The relation on the limit space satisfies the two orbit comparison properties. -/
private theorem limitOrder (hφ : IsStronglyMonotoneWrt φ e C) (he : Continuous e)
    (hC : IsClosed C) (hneg : ∀ v ∈ C, -v ∈ C) (hx : IsPseudoOrdered φ e C x)
    [CompactSpace (ω atTop φ {x})] (ψ : Flow ℝ (ω atTop φ {x}))
    (hψ : ∀ (t : AddSubmonoid.nonneg ℝ) (p : ω atTop φ {x}), (ψ t p : X) = φ t p) :
    LimitOrder ψ {z | e z.1 - e z.2 ∈ C} where
  closed := hC.preimage (by fun_prop)
  symm := by
    intro a b h
    simpa using hneg _ h
  strong := by
    intro a b hab h t ht
    have hint := hφ.sub_mem_interior (Subtype.val_injective.ne hab) h
      (t := ⟨t, AddSubmonoid.mem_nonneg.2 ht.le⟩) (Subtype.coe_lt_coe.1 (by simpa using ht))
    rw [← hψ, ← hψ] at hint
    have hc : Continuous (fun z : (ω atTop φ {x}) × (ω atTop φ {x}) ↦ e z.1 - e z.2) :=
      by fun_prop
    exact mem_interior_iff_mem_nhds.2 (hc.continuousAt (mem_interior_iff_mem_nhds.1 hint))
  ordered := hφ.sub_mem_of_mem_closure_orbit he hC hneg hx ψ hψ
  absorb := by
    intro A hA hi a ha h b hb p
    have hcov (t : AddSubmonoid.nonneg ℝ) : Subtype.val '' A ⊆ φ t '' (Subtype.val '' A) := by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨_, mem_image_of_mem _ (hi (-(t : ℝ)) hz), by rw [← hψ, map_apply_map_neg]⟩
    have hr : ∀ y ∈ Subtype.val '' A, e a - e y ∈ C := by
      rintro _ ⟨z, hz, rfl⟩
      exact h z hz
    have ha' : (a : X) ∉ Subtype.val '' A := fun h' ↦
      ha ((Subtype.val_injective.mem_set_image).1 h')
    simpa using hneg _ (hφ.forall_sub_mem_of_mem_omegaLimit he hC
      (hA.isCompact.image continuous_subtypeVal) hcov a.property ha' hr p.property _
      (mem_image_of_mem _ hb))

/-- **Feng–Wang–Wu's Theorem B.** For a precompact pseudo-ordered forward orbit whose
ω-limit set carries a flow extension, that limit set is ordered, is an unordered set of
equilibria, or has a proper nonempty closed ordered invariant subset containing both limit
sets of every point outside it, with only equilibria in their backward limit sets. -/
public theorem omegaLimit_trichotomy (hφ : IsStronglyMonotoneWrt φ e C) (he : Continuous e)
    (hC : IsClosed C) (hneg : ∀ v ∈ C, -v ∈ C) (hK : IsCompact K)
    (hxK : ∀ᶠ t in atTop, φ t x ∈ K) (hx : IsPseudoOrdered φ e C x)
    (ψ : Flow ℝ (ω atTop φ {x}))
    (hψ : ∀ (t : AddSubmonoid.nonneg ℝ) (p : ω atTop φ {x}), (ψ t p : X) = φ t p) :
    (∀ p ∈ ω atTop φ {x}, ∀ q ∈ ω atTop φ {x}, e p - e q ∈ C) ∨
      ((ω atTop φ {x}).Pairwise (fun p q ↦ e p - e q ∉ C) ∧ ∀ p t, ψ t p = p) ∨
      ∃ B : Set (ω atTop φ {x}), (∀ p ∈ B, ∀ q ∈ B, e p - e q ∈ C) ∧
        IsInvariant ψ B ∧ B.Nonempty ∧ IsClosed B ∧ B ≠ univ ∧
        ∀ p ∉ B, ω atBot ψ {p} ⊆ B ∧ ω atTop ψ {p} ⊆ B ∧
          ∀ q ∈ ω atBot ψ {p}, ∀ t, ψ t q = q := by
  have := isCompact_iff_compactSpace.1
    (TauCeti.isCompact_omegaLimit_of_eventually_mem φ atTop x hK hxK).1
  have H := hφ.limitOrder he hC hneg hx ψ hψ
  let D := {z : (ω atTop φ {x}) × (ω atTop φ {x}) | e z.1 - e z.2 ∈ C}
  by_cases hall : ∀ p q, (p, q) ∈ D
  · exact .inl fun p hp q hq ↦ hall ⟨p, hp⟩ ⟨q, hq⟩
  right
  rcases (LimitOrder.core ψ D).eq_empty_or_nonempty with hem | hne
  · have hpre (s : AddSubmonoid.nonneg ℝ) : IsPreconnected (Ici s) := by
      exact IsInducing.subtypeVal.isPreconnected_image.1
        ((image_subtype_val_Ici_Ici (a := (0 : ℝ)) s).symm ▸ isPreconnected_Ici)
    have := isPreconnected_iff_preconnectedSpace.1
      (φ.isConnected_omegaLimit_of_hasBasis atTop_basis (fun i _ ↦ hpre i) hK hxK).2
    have hf : ∀ p t, ψ t p = p := fun p t ↦ by
      by_contra hn
      exact hall (H.ordered_of_moving hem hn)
    refine .inl ⟨?_, hf⟩
    intro p hp q hq hpq h
    have hm := H.mem_closure_of_related hem (a := ⟨p, hp⟩) (b := ⟨q, hq⟩) h
    have heq : ψ.orbit ⟨q, hq⟩ = {⟨q, hq⟩} := by simp [orbit_eq_range, hf]
    rw [heq, closure_singleton, mem_singleton_iff] at hm
    exact hpq (congrArg Subtype.val hm)
  · refine .inr ⟨_, fun p hp q _ ↦ ?_, isInvariant_setOf_forall_apply_mem, hne,
      H.core_closed, ?_, fun _ hp ↦ H.limits hne hp⟩
    · simpa [D] using hp 0 q
    · exact fun h ↦ hall fun p q ↦ by
        have hp : p ∈ LimitOrder.core ψ D := eq_univ_iff_forall.1 h p
        simpa using hp 0 q

/-- A precompact pseudo-ordered forward orbit has an ordered ω-limit set if the semiflow
extends to a flow without fixed points there (Feng–Wang–Wu, corollary of Theorem B). -/
public theorem sub_mem_of_mem_omegaLimit (hφ : IsStronglyMonotoneWrt φ e C) (he : Continuous e)
    (hC : IsClosed C) (hneg : ∀ v ∈ C, -v ∈ C) (hK : IsCompact K)
    (hxK : ∀ᶠ t in atTop, φ t x ∈ K) (hx : IsPseudoOrdered φ e C x)
    (ψ : Flow ℝ (ω atTop φ {x}))
    (hψ : ∀ (t : AddSubmonoid.nonneg ℝ) (p : ω atTop φ {x}), (ψ t p : X) = φ t p)
    (hne : ∀ p, ∃ t, ψ t p ≠ p) :
    ∀ p ∈ ω atTop φ {x}, ∀ q ∈ ω atTop φ {x}, e p - e q ∈ C := by
  obtain ⟨hc, -, hne', -⟩ := TauCeti.isCompact_omegaLimit_of_eventually_mem φ atTop x hK hxK
  have := isCompact_iff_compactSpace.1 hc
  have hnf (p) (hf : ∀ t, ψ t p = p) : False :=
    (hne p).elim fun t ht ↦ ht (hf t)
  rcases hφ.omegaLimit_trichotomy he hC hneg hK hxK hx ψ hψ with h | ⟨-, hf⟩ |
    ⟨B, -, -, -, -, hB, hlim⟩
  · exact h
  · obtain ⟨p, hp⟩ := hne' inferInstance
    exact (hnf ⟨p, hp⟩ (hf _)).elim
  · obtain ⟨p, hp⟩ := (Set.ne_univ_iff_exists_notMem B).1 hB
    obtain ⟨q, hq⟩ := nonempty_omegaLimit atBot ψ {p} (singleton_nonempty p)
    exact (hnf q ((hlim p hp).2.2 q hq)).elim

/-- In the absence of equilibria, distinct points of the ω-limit set of a precompact
pseudo-ordered orbit are strongly related whenever the semiflow extends to a flow there. -/
public theorem pairwise_sub_mem_interior_omegaLimit
    (hφ : IsStronglyMonotoneWrt φ e C) (he : Continuous e)
    (hC : IsClosed C) (hneg : ∀ v ∈ C, -v ∈ C) (hK : IsCompact K)
    (hxK : ∀ᶠ t in atTop, φ t x ∈ K) (hx : IsPseudoOrdered φ e C x)
    (ψ : Flow ℝ (ω atTop φ {x}))
    (hψ : ∀ (t : AddSubmonoid.nonneg ℝ) (p : ω atTop φ {x}), (ψ t p : X) = φ t p)
    (hne : ∀ p, ∃ t, ψ t p ≠ p) :
    (ω atTop φ {x}).Pairwise fun p q ↦ e p - e q ∈ interior C := by
  let T : AddSubmonoid.nonneg ℝ := ⟨1, AddSubmonoid.mem_nonneg.2 zero_le_one⟩
  refine hφ.pairwise_sub_mem_interior
    (hφ.sub_mem_of_mem_omegaLimit he hC hneg hK hxK hx ψ hψ hne)
    (t := T) (Subtype.coe_lt_coe.1 (by simp [T])) fun p hp ↦ ?_
  exact ⟨_, (ψ (-(T : ℝ)) ⟨p, hp⟩).property, by rw [← hψ, map_apply_map_neg]⟩

end Flow.IsStronglyMonotoneWrt
