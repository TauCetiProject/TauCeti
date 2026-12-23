/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.DomainOfDependence

/-!
# Causal pasts across the initial slice

Extending a sound-cone field below the initial time allows one to work in an open spacetime.
The part of a causal past at or above that time is independent of the extension
(`causalPast_inter_Ici_prod`). In fact, a witness joining two events can always be taken on the
closed interval between their times.

Cutting a past-inextendible curve at the initial time preserves past-inextendibility in the
truncated domain. Consequently a domain of dependence can only grow when the spacetime is
extended to earlier times and the data set enlarged. On a slab one can also test dependence
on initial data by looking at the initial slice of the causal past.

We use the time-parametrised curves of `TauCeti.CompressibleEuler.IsPastCausalCurve` and
the domain of dependence convention of E. Minguzzi, *Lorentzian causality theory*, Definition 3.1.
-/

public section

open Set MeasureTheory

namespace TauCeti.CompressibleEuler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {κ κ' : ℝ × E → ℝ × E} {D Ω S S' : Set (ℝ × E)} {p q : ℝ × E}
  {J K : Set ℝ} {x : ℝ → E} {t₀ t₁ : ℝ}

/-- Restrict a past curve to a subinterval containing its endpoint. The domain and field
may change provided the retained graph stays in the new domain with unchanged cones. -/
theorem IsPastCausalCurve.restrict (hx : IsPastCausalCurve κ D p J x)
    (hK : K.OrdConnected) (hsub : K ⊆ J) (hp : p.1 ∈ K)
    (hmem : ∀ t ∈ K, (t, x t) ∈ Ω) (heq : ∀ t ∈ K, κ (t, x t) = κ' (t, x t)) :
    IsPastCausalCurve κ' Ω p K x := by
  have hmax : IsGreatest K p.1 := ⟨hp, fun _ ht ↦ hx.isGreatest.2 (hsub ht)⟩
  refine ⟨⟨hK, hmem, hx.locallyLipschitzOn.mono hsub, ?_⟩, hmax, hx.apply_fst⟩
  -- Off the final time there is a nontrivial interval to the right, even if K is not open.
  filter_upwards [hx.ae_norm_sub_le, Measure.ae_ne volume p.1] with t ht hne htK
  obtain ⟨hd, hv⟩ := ht (hsub htK)
  have hlt := lt_of_le_of_ne (hmax.2 htK) hne
  have hu := (uniqueDiffOn_Icc hlt t ⟨le_rfl, hlt.le⟩).mono (hK.out htK hp)
  exact ⟨hd.mono hsub, by rwa [derivWithin_subset hsub hu hd, ← heq t htK]⟩

/-- A past curve survives extension of the cone field to a larger domain. -/
theorem IsPastCausalCurve.mono (hx : IsPastCausalCurve κ D p J x) (hD : D ⊆ Ω)
    (heq : EqOn κ κ' D) : IsPastCausalCurve κ' Ω p J x :=
  hx.restrict hx.ordConnected Subset.rfl hx.isGreatest.1
    (fun t ht ↦ hD (hx.mem t ht)) (fun t ht ↦ heq (hx.mem t ht))

/-- The causal past of an event in a domain, including the event itself if it lies there. -/
def causalPast (κ : ℝ × E → ℝ × E) (D : Set (ℝ × E)) (p : ℝ × E) : Set (ℝ × E) :=
  {q | ∃ J x, IsPastCausalCurve κ D p J x ∧ q.1 ∈ J ∧ x q.1 = q.2}

/-- Membership witnessed by any past curve through the given event. -/
theorem mem_causalPast : q ∈ causalPast κ D p ↔
    ∃ J x, IsPastCausalCurve κ D p J x ∧ q.1 ∈ J ∧ x q.1 = q.2 := Iff.rfl

/-- It suffices to join the events on the closed interval between their times. -/
theorem mem_causalPast_iff_Icc : q ∈ causalPast κ D p ↔
    ∃ x, IsPastCausalCurve κ D p (Icc q.1 p.1) x ∧ x q.1 = q.2 := by
  constructor
  · rintro ⟨J, x, hx, ht, hq⟩
    have hs := hx.ordConnected.out ht hx.isGreatest.1
    exact ⟨x, hx.restrict ordConnected_Icc hs ⟨hx.isGreatest.2 ht, le_rfl⟩
      (fun t h ↦ hx.mem t (hs h)) (fun _ _ ↦ rfl), hq⟩
  · rintro ⟨x, hx, hq⟩
    exact ⟨_, x, hx, ⟨le_rfl, hx.isGreatest.1.1⟩, hq⟩

/-- Every event in the causal past belongs to the domain. -/
theorem causalPast_subset : causalPast κ D p ⊆ D := by
  rintro q ⟨J, x, hx, ht, hq⟩
  simpa only [hq, Prod.mk.eta] using hx.mem q.1 ht

/-- A singleton curve witnesses reflexivity precisely on the domain. -/
@[simp]
theorem self_mem_causalPast : p ∈ causalPast κ D p ↔ p ∈ D := by
  refine ⟨fun h ↦ causalPast_subset h, fun hp ↦ ?_⟩
  refine ⟨{p.1}, fun _ ↦ p.2, ⟨⟨ordConnected_singleton, ?_,
    (LipschitzWith.const _).locallyLipschitz.locallyLipschitzOn, ?_⟩,
    isGreatest_singleton, rfl⟩, rfl, rfl⟩
  · rintro t (rfl : t = p.1)
    exact hp
  · filter_upwards [Measure.ae_ne volume p.1] with t ht h
    exact (ht h).elim

/-- Restrict a past curve ending at or above the initial slice to that half-space. -/
theorem IsPastCausalCurve.inter_Ici (hx : IsPastCausalCurve κ' Ω p J x)
    (hD : Ω ∩ (Ici t₀ ×ˢ univ) = D) (heq : EqOn κ' κ D) (hp : t₀ ≤ p.1) :
    IsPastCausalCurve κ D p (J ∩ Ici t₀) x := by
  subst D
  have hm : ∀ t ∈ J ∩ Ici t₀, (t, x t) ∈ Ω ∩ (Ici t₀ ×ˢ univ) :=
    fun t h ↦ ⟨hx.mem t h.1, h.2, mem_univ _⟩
  exact hx.restrict (hx.ordConnected.inter ordConnected_Ici) inter_subset_left
    ⟨hx.isGreatest.1, hp⟩ hm (fun t h ↦ heq (hm t h))

/-- Cutting a field at the initial time cuts every causal past at the same time.
This applies in particular to any reflected extension agreeing with the original field on D. -/
theorem causalPast_inter_Ici_prod (hD : Ω ∩ (Ici t₀ ×ˢ univ) = D) (heq : EqOn κ' κ D) :
    causalPast κ' Ω p ∩ (Ici t₀ ×ˢ univ) = causalPast κ D p := by
  subst D
  ext q
  constructor
  · rintro ⟨hq, ht⟩
    obtain ⟨J, x, hx, hq, hxq⟩ := mem_causalPast.mp hq
    exact ⟨_, x, hx.inter_Ici rfl heq (le_trans ht.1 (hx.isGreatest.2 hq)), ⟨hq, ht.1⟩, hxq⟩
  · intro h
    refine ⟨?_, (causalPast_subset h).2⟩
    obtain ⟨J, x, hx, ht, hq⟩ := h
    exact ⟨J, x, hx.mono inter_subset_left heq.symm, ht, hq⟩

/-- A past curve reaching the lower time bound of its domain cannot be extended further. -/
theorem IsPastCausalCurve.isPastInextendible_of_mem (hx : IsPastCausalCurve κ D p J x)
    (hD : D ⊆ Ici t₀ ×ˢ univ) (ht : t₀ ∈ J) : IsPastInextendible κ D p J x := by
  rw [isPastInextendible_iff]
  intro K y hy hK _
  exact Subset.antisymm (fun t h ↦ hx.ordConnected.out ht hx.isGreatest.1
    ⟨(hD (hy.mem t h)).1, hy.isGreatest.2 h⟩) hK

/-- Past-inextendibility is preserved when the domain and curve are cut at the initial time. -/
theorem IsPastInextendible.inter_Ici (hi : IsPastInextendible κ' Ω p J x)
    (hx : IsPastCausalCurve κ' Ω p J x) (hD : Ω ∩ (Ici t₀ ×ˢ univ) = D)
    (heq : EqOn κ' κ D) (hp : t₀ ≤ p.1) : IsPastInextendible κ D p (J ∩ Ici t₀) x := by
  subst D
  by_cases ht : t₀ ∈ J
  · exact (hx.inter_Ici rfl heq hp).isPastInextendible_of_mem inter_subset_right ⟨ht, le_rfl⟩
  -- If the curve never reached the slice, the cut did not remove any part of it.
  have hs : J ⊆ Ici t₀ := fun t h ↦ le_of_not_ge fun hle ↦
    ht (hx.ordConnected.out h hx.isGreatest.1 ⟨hle, hp⟩)
  rw [inter_eq_self_of_subset_left hs, isPastInextendible_iff]
  exact fun K y hy ↦ isPastInextendible_iff.mp hi K y (hy.mono inter_subset_left heq.symm)

/-- Data determining an event still determine it after extending the field to earlier times
and enlarging the data set. No regularity or boundedness below the slice is required. -/
theorem futureDomainOfDependence_subset_of_inter_Ici_prod
    (hD : Ω ∩ (Ici t₀ ×ˢ univ) = D) (heq : EqOn κ' κ D) (hS : S ⊆ S') :
    futureDomainOfDependence κ D S ⊆ futureDomainOfDependence κ' Ω S' := by
  intro p h
  rw [mem_futureDomainOfDependence] at h ⊢
  obtain ⟨hp, h⟩ := h
  have hm : p ∈ Ω ∩ (Ici t₀ ×ˢ univ) := hD.symm ▸ hp
  refine ⟨hm.1, fun J x hx hi ↦ ?_⟩
  obtain ⟨t, ht, hs⟩ := h _ x (hx.inter_Ici hD heq hm.2.1) (hi.inter_Ici hx hD heq hm.2.1)
  exact ⟨t, ht.1, hS hs⟩

/-- On a slab with speeds bounded on closed subslabs, an event belongs to the domain of
dependence of initial data exactly when it lies in the slab and its entire causal past
on the initial slice lies in the data. -/
theorem mem_futureDomainOfDependence_slab_iff [FiniteDimensional ℝ E] {A : Set E}
    (hκ : ContinuousOn κ (Ico t₀ t₁ ×ˢ univ))
    (hc : ∀ q ∈ Ico t₀ t₁ ×ˢ (univ : Set E), 0 < (κ q).1)
    (hbdd : ∀ t₂ < t₁, ∃ M, ∀ q ∈ Icc t₀ t₂ ×ˢ (univ : Set E), (κ q).1 ≤ M ∧ ‖(κ q).2‖ ≤ M) :
    p ∈ futureDomainOfDependence κ (Ico t₀ t₁ ×ˢ univ) ({t₀} ×ˢ A) ↔
      p ∈ Ico t₀ t₁ ×ˢ (univ : Set E) ∧
        ∀ y, (t₀, y) ∈ causalPast κ (Ico t₀ t₁ ×ˢ univ) p → y ∈ A := by
  rw [mem_futureDomainOfDependence]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro h y hy
    obtain ⟨J, x, hx, ht, he⟩ := mem_causalPast.mp hy
    have hi := hx.isPastInextendible_of_mem (t₀ := t₀) (fun _ h ↦ ⟨h.1.1, h.2⟩) ht
    obtain ⟨t, _, htime, hA⟩ := h J x hx hi
    obtain rfl : t = t₀ := htime
    dsimp only at he hA
    exact he ▸ hA
  · intro h J x hx hi
    have ht := hi.left_mem_of_slab hκ hc hbdd hx
    exact ⟨t₀, ht, rfl, h _ (mem_causalPast.mpr ⟨J, x, hx, ht, rfl⟩)⟩

end TauCeti.CompressibleEuler
