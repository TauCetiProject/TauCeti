/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Dynamics.Ergodic.Conservative
public import Mathlib.Topology.Bases
public import TauCeti.Topology.Sets.OuterInnerLimit

/-!
# Recurrence of a measurable family of subspaces

For almost every starting point, the inner limit of the successive sets lies
in the closure of the initial set. Apply Poincaré recurrence to each event
where the set misses a member of a countable basis.

For an equivariant family of closed submodules this gives a recurrence
condition on the powers of a single endomorphism.
-/

public section

open Set Filter TopologicalSpace

namespace MeasureTheory.Conservative

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X}
  [TopologicalSpace E] [SecondCountableTopology E]

/-- For a conservative map, almost every initial set contains the inner limit of
the iterates in its closure. Only the open hit events must be null-measurable. -/
theorem ae_innerLimit_subset_closure (ht : Conservative T μ) {D : X → Set E}
    (hm : ∀ U : Set E, IsOpen U → NullMeasurableSet {x | (U ∩ D x).Nonempty} μ) :
    ∀ᵐ x ∂μ, TauCeti.innerLimit atTop (fun n : ℕ ↦ D (T^[n] x)) ⊆ closure (D x) := by
  obtain ⟨B, hb, _, hB⟩ := exists_countable_basis E
  have hr : ∀ᵐ x ∂μ, ∀ U ∈ B, ¬(U ∩ D x).Nonempty →
      ∃ᶠ n in atTop, ¬(U ∩ D (T^[n] x)).Nonempty :=
    (ae_ball_iff hb).mpr fun U hu ↦ ht.ae_mem_imp_frequently_image_mem
      (hm _ (hB.isOpen hu)).compl
  filter_upwards [hr] with x hrx v hv
  by_contra hn
  obtain ⟨U, hu, hvU, hU⟩ := hB.mem_nhds_iff.mp (isClosed_closure.isOpen_compl.mem_nhds hn)
  have hmiss : ¬(U ∩ D x).Nonempty := fun ⟨_, ht, hw⟩ ↦ hU ht (subset_closure hw)
  have hit := TauCeti.mem_innerLimit_iff.mp hv U ((hB.isOpen hu).mem_nhds hvU)
  obtain ⟨n, h₁, w, hw, hU'⟩ := ((hrx U hu hmiss).and_eventually hit).exists
  exact h₁ ⟨w, hU', hw⟩

/-- For an equivariant family of almost surely closed submodules, almost every
initial submodule contains the inner limit of its successive images. -/
theorem ae_innerLimit_map_pow_subset {𝕜 : Type*} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    (ht : Conservative T μ) {D : X → Submodule 𝕜 E} {F : Module.End 𝕜 E}
    (hm : ∀ U : Set E, IsOpen U → NullMeasurableSet {x | (U ∩ (D x : Set E)).Nonempty} μ)
    (hc : ∀ᵐ x ∂μ, IsClosed (D x : Set E))
    (he : ∀ᵐ x ∂μ, D (T x) = (D x).map F) :
    ∀ᵐ x ∂μ, TauCeti.innerLimit atTop (fun n : ℕ ↦ ((D x).map (F ^ n) : Set E)) ⊆ D x := by
  have hi : ∀ᵐ x ∂μ, ∀ n : ℕ, D (T^[n] x) = (D x).map (F ^ n) := by
    rw [ae_all_iff]
    intro n
    induction n with
    | zero => exact Eventually.of_forall fun x ↦ by rw [pow_zero]; exact (D x).map_id.symm
    | succ n ih =>
      filter_upwards [ih, (ht.toQuasiMeasurePreserving.iterate n).ae he] with x hx h
      rw [Function.iterate_succ_apply', h, hx, ← Submodule.map_comp, pow_succ']
      rfl
  filter_upwards [hi, hc, ht.ae_innerLimit_subset_closure (D := fun x ↦ (D x : Set E)) hm]
    with x hx hclosed h
  simpa only [hx, hclosed.closure_eq] using h

end MeasureTheory.Conservative
