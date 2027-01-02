/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.DomainOfDependence.Basic
import TauCeti.Analysis.PDE.CompressibleEuler.DomainOfDependence.InitialTime

/-!
# Causal pasts across the initial slice

Extending a sound-cone field below the initial time allows one to work in an open spacetime.
The part of a causal past at or above that time is independent of the extension
(`causalPast_inter_Ici_prod`). In fact, a witness joining two events can always be taken on the
closed interval between their times.

For domains above the initial slice, dependence on initial data forces every point of the
causal past on that slice to lie in the data, and the causal past of the event reaches every
time between the initial one and its own (`exists_mem_causalPast_fst_eq`). The first statement has
a converse for events in the domain when all past-inextendible curves ending there reach the slice.
In finite-dimensional space this gives `mem_futureDomainOfDependence_slab_iff` for a continuous
cone field with positive sound speed and with sound speed and flow velocity bounded on each closed
subslab.

We use the time-parametrised curves of `TauCeti.CompressibleEuler.IsPastCausalCurve` and
the domain of dependence convention of E. Minguzzi, *Lorentzian causality theory*, Definition 3.1.
-/

public section

open Set MeasureTheory

namespace TauCeti.CompressibleEuler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {κ κ' : ℝ × E → ℝ × E} {D Ω S : Set (ℝ × E)} {p q : ℝ × E}
  {t₀ t₁ : ℝ}

/-- The causal past of an event in a domain, including the event itself if it lies there. -/
def causalPast (κ : ℝ × E → ℝ × E) (D : Set (ℝ × E)) (p : ℝ × E) : Set (ℝ × E) :=
  {q | ∃ J x, IsPastCausalCurve κ D p J x ∧ q ∈ J.graphOn x}

/-- Membership witnessed by any past curve through the given event. -/
theorem mem_causalPast : q ∈ causalPast κ D p ↔
    ∃ J x, IsPastCausalCurve κ D p J x ∧ q.1 ∈ J ∧ x q.1 = q.2 := by
  simp only [causalPast, mem_ofPred_eq, Set.mem_graphOn]

/-- It suffices to join the events on the closed interval between their times. -/
theorem mem_causalPast_iff_Icc : q ∈ causalPast κ D p ↔
    ∃ x, IsPastCausalCurve κ D p (Icc q.1 p.1) x ∧ x q.1 = q.2 := by
  rw [mem_causalPast]
  constructor
  · rintro ⟨J, x, hx, ht, hq⟩
    have hs := hx.ordConnected.out ht hx.isGreatest.1
    exact ⟨x, hx.restrict ordConnected_Icc hs ⟨hx.isGreatest.2 ht, le_rfl⟩
      (fun t h ↦ hx.mem t (hs h)) (fun _ _ ↦ rfl), hq⟩
  · rintro ⟨x, hx, hq⟩
    exact ⟨_, x, hx, ⟨le_rfl, hx.isGreatest.1.1⟩, hq⟩

/-- Every event in the causal past belongs to the domain. -/
theorem causalPast_subset : causalPast κ D p ⊆ D := by
  intro q h
  obtain ⟨J, x, hx, ht, hq⟩ := mem_causalPast.mp h
  simpa only [hq, Prod.mk.eta] using hx.mem q.1 ht

/-- A singleton curve witnesses reflexivity precisely on the domain. -/
@[simp]
theorem self_mem_causalPast : p ∈ causalPast κ D p ↔ p ∈ D := by
  refine ⟨fun h ↦ causalPast_subset h, fun hp ↦ ?_⟩
  apply mem_causalPast.mpr
  refine ⟨{p.1}, fun _ ↦ p.2, ⟨⟨ordConnected_singleton, ?_,
    (LipschitzWith.const _).locallyLipschitz.locallyLipschitzOn, ?_⟩,
    isGreatest_singleton, rfl⟩, rfl, rfl⟩
  · rintro t (rfl : t = p.1)
    exact hp
  · filter_upwards [Measure.ae_ne volume p.1] with t ht h
    exact (ht h).elim

/-- Cutting a field at the initial time cuts every causal past at the same time.
This applies in particular to any reflected extension agreeing with the original field on D. -/
theorem causalPast_inter_Ici_prod (hD : Ω ∩ (Ici t₀ ×ˢ univ) = D) (heq : EqOn κ' κ D) :
    causalPast κ' Ω p ∩ (Ici t₀ ×ˢ univ) = causalPast κ D p := by
  subst D
  ext q
  constructor
  · rintro ⟨hq, ht⟩
    obtain ⟨J, x, hx, hq, hxq⟩ := mem_causalPast.mp hq
    apply mem_causalPast.mpr
    exact ⟨_, x, hx.inter_Ici rfl heq (le_trans ht.1 (hx.isGreatest.2 hq)), ⟨hq, ht.1⟩, hxq⟩
  · intro h
    refine ⟨?_, (causalPast_subset h).2⟩
    obtain ⟨J, x, hx, ht, hq⟩ := mem_causalPast.mp h
    exact mem_causalPast.mpr ⟨J, x, hx.mono inter_subset_left heq.symm, ht, hq⟩

/-- If initial data determine an event in a domain above the initial slice, they contain
the entire intersection of its causal past with that slice. -/
theorem causalPast_inter_singleton_prod_subset (hD : D ⊆ Ici t₀ ×ˢ univ)
    (hS : S ⊆ {t₀} ×ˢ univ) (hp : p ∈ futureDomainOfDependence κ D S) :
    causalPast κ D p ∩ ({t₀} ×ˢ univ) ⊆ S := by
  rintro ⟨t, y⟩ ⟨hy, ht⟩
  obtain rfl : t = t₀ := ht.1
  obtain ⟨J, x, hx, ht, he⟩ := mem_causalPast.mp hy
  obtain ⟨s, _, hs⟩ := (mem_futureDomainOfDependence.mp hp).2 J x hx
    (hx.isPastInextendible_of_mem hD ht)
  obtain rfl : s = t := (hS hs).1
  dsimp only at he
  exact he ▸ hs

/-- If `p` depends on a subset of the slice at the time `t₀`, then the causal past of `p` contains a
point at every time from `t₀` to the time of `p`. -/
theorem exists_mem_causalPast_fst_eq (hS : S ⊆ {t₀} ×ˢ univ)
    (hp : p ∈ futureDomainOfDependence κ D S) {t : ℝ} (ht : t ∈ Icc t₀ p.1) :
    ∃ q ∈ causalPast κ D p, q.1 = t := by
  obtain ⟨J, y, -, -, hy, hinext⟩ :=
    (isPastCausalCurve_singleton κ (futureDomainOfDependence_subset hp)).exists_isPastInextendible
  obtain ⟨s, hs, hsS⟩ := (mem_futureDomainOfDependence.1 hp).2 J y hy hinext
  obtain rfl : s = t₀ := (hS hsS).1
  exact ⟨(t, y t),
    mem_causalPast.2 ⟨J, y, hy, hy.ordConnected.out hs hy.isGreatest.1 ht, rfl⟩, rfl⟩

/-- For an event in the domain, initial data determine the event if they contain its causal past
on the initial slice and every past-inextendible curve ending at the event reaches that slice. -/
theorem mem_futureDomainOfDependence_of_causalPast_inter_subset (hp : p ∈ D)
    (hreach : ∀ J x, IsPastCausalCurve κ D p J x → IsPastInextendible κ D p J x → t₀ ∈ J)
    (hS : causalPast κ D p ∩ ({t₀} ×ˢ univ) ⊆ S) :
    p ∈ futureDomainOfDependence κ D S := by
  refine mem_futureDomainOfDependence.mpr ⟨hp, fun J x hx hi ↦ ?_⟩
  have ht := hreach J x hx hi
  exact ⟨t₀, ht, hS ⟨mem_causalPast.mpr ⟨J, x, hx, ht, rfl⟩, rfl, mem_univ _⟩⟩

/-- In finite-dimensional space, suppose the cone field is continuous on the slab, sound
speed is positive, and sound speed and flow velocity are bounded on each closed subslab.
An event belongs to the domain of dependence of initial data exactly when it lies in the
slab and its entire causal past on the initial slice lies in the data. -/
theorem mem_futureDomainOfDependence_slab_iff [FiniteDimensional ℝ E] {A : Set E}
    (hκ : ContinuousOn κ (Ico t₀ t₁ ×ˢ univ))
    (hc : ∀ q ∈ Ico t₀ t₁ ×ˢ (univ : Set E), 0 < (κ q).1)
    (hbdd : ∀ t₂ < t₁, ∃ M, ∀ q ∈ Icc t₀ t₂ ×ˢ (univ : Set E), (κ q).1 ≤ M ∧ ‖(κ q).2‖ ≤ M) :
    p ∈ futureDomainOfDependence κ (Ico t₀ t₁ ×ˢ univ) ({t₀} ×ˢ A) ↔
      p ∈ Ico t₀ t₁ ×ˢ (univ : Set E) ∧
        ∀ y, (t₀, y) ∈ causalPast κ (Ico t₀ t₁ ×ˢ univ) p → y ∈ A := by
  constructor
  · intro hp
    refine ⟨futureDomainOfDependence_subset hp, fun y hy ↦ ?_⟩
    have hD : Ico t₀ t₁ ×ˢ (univ : Set E) ⊆ Ici t₀ ×ˢ univ :=
      fun _ h ↦ ⟨h.1.1, h.2⟩
    have hS : {t₀} ×ˢ A ⊆ {t₀} ×ˢ univ := fun _ h ↦ ⟨h.1, mem_univ _⟩
    exact (causalPast_inter_singleton_prod_subset hD hS hp ⟨hy, rfl, mem_univ _⟩).2
  · rintro ⟨hp, h⟩
    refine mem_futureDomainOfDependence_of_causalPast_inter_subset (t₀ := t₀) hp
      (fun _ _ hx hi ↦ hi.left_mem_of_slab hκ hc hbdd hx) ?_
    rintro ⟨t, y⟩ ⟨hy, ht⟩
    obtain rfl : t = t₀ := ht.1
    exact ⟨rfl, h y hy⟩

end TauCeti.CompressibleEuler
