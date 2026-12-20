/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.AlgebraicSupport.Minimal

/-!
# Transverse returns inside algebraic support

Take a set of positive measure. There is a single base point in the
set for which the small returns are Zariski dense. In particular, one
can avoid a prescribed proper algebraic set when taking a sequence of
returns to the identity. The base point stays fixed along the sequence.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §3, pp. 356–358.
-/

public section

open TauCeti Filter MeasureTheory Set MulAction
open scoped Topology

namespace TauCeti

variable {G X ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MulAction G X] [MeasurableSpace X]
  {x : X} {c : G → ι → ℝ} {H : Subgroup G} {ν : Measure X}
  (hM : IsMinimalAlgebraicSupport c x ν (H : Set G)) (ha : HasAlgebraicTranslates c)
  (hs : ν (orbit H x)ᶜ = 0)

include hM ha hs

/-- The returns of a suitable point to a positive set are Zariski dense
in every neighborhood of the identity. No measurability of the test set
is necessary. -/
theorem exists_dense_returns {Q : Set X} (hq : ν Q ≠ 0) :
    ∃ y ∈ Q ∩ orbit H x, ∀ V ∈ 𝓝 (1 : G), ∀ S, IsAlgebraicSet c S →
      ¬ (H : Set G) ⊆ S → ∃ g ∈ H, g ∈ V ∧ g ∉ S ∧ g • y ∈ Q := by
  let π : G → X := fun g ↦ g • x
  let M := (H : Set G) ∩ π ⁻¹' Q
  have hp : ν (π '' M) ≠ 0 := by
    intro hn
    apply hq
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [show ∀ᵐ z ∂ν, z ∈ orbit H x from hs,
      measure_eq_zero_iff_ae_notMem.mp hn] with _ hz hx'
    obtain ⟨b, rfl⟩ := hz
    exact fun h ↦ hx' ⟨b.val, ⟨b.property, h⟩, rfl⟩
  obtain ⟨a, h⟩ := essentialLifts_nonempty π ν M (HereditarilyLindelofSpace.isLindelof _) hp
  obtain ⟨⟨haH, haQ⟩, h⟩ := (mem_essentialLifts_iff π ν M).mp h
  refine ⟨a • x, ⟨haQ, ⟨⟨a, haH⟩, rfl⟩⟩, fun V hv S hS hn ↦ ?_⟩
  let W := (· * a⁻¹) ⁻¹' V
  have hw : W ∈ 𝓝 a := (continuous_mul_const a⁻¹).continuousAt
    (by simpa using hv)
  let B := (· * a⁻¹) ⁻¹' S
  have hB : ν (π '' ((H : Set G) ∩ B)) = 0 := by
    by_contra hpos
    have hBalg := hS.preimage_mul_right ha a⁻¹
    have he := hM.minimal _ inter_subset_left (hM.algebraic.inter hBalg) hpos
    apply hn
    intro g hg
    have hga : g * a ∈ (H : Set G) ∩ B := by rw [he]; exact H.mul_mem hg haH
    simpa [B] using hga.2
  have hsub : ¬ M ∩ W ⊆ (H : Set G) ∩ B := fun h' ↦
    h _ hw (measure_mono_null (image_mono h') hB)
  obtain ⟨b, ⟨⟨hb, hbQ⟩, hbw⟩, hbad⟩ := not_subset.mp hsub
  refine ⟨b * a⁻¹, H.mul_mem hb (H.inv_mem haH), hbw, ?_, ?_⟩
  · exact fun hh ↦ hbad ⟨hb, by simpa [B] using hh⟩
  · rw [← mul_smul, inv_mul_cancel_right]
    exact hbQ

/-- Return to a positive set along a sequence outside a fixed algebraic obstruction.
The same point returns to the set under every element of the sequence. -/
theorem exists_returns_tendsto_one_notMem {Q : Set X} (hq : ν Q ≠ 0) {S : Set G}
    (hS : IsAlgebraicSet c S) (hn : ¬ (H : Set G) ⊆ S) :
    ∃ y ∈ Q ∩ orbit H x, ∃ g : ℕ → G, Tendsto g atTop (𝓝 1) ∧
      ∀ n, g n ∈ H ∧ g n ∉ S ∧ g n • y ∈ Q := by
  obtain ⟨y, hy, h⟩ := exists_dense_returns hM ha hs hq
  obtain ⟨V, hv⟩ := (𝓝 (1 : G)).exists_antitone_basis
  choose g hg hV h' using fun n ↦ h (V n) (hv.mem n) S hS hn
  exact ⟨y, hy, g, hv.tendsto hV, fun n ↦ ⟨hg n, h' n⟩⟩

end TauCeti
