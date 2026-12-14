/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.Dynamics.Ergodic.InducedMap.Kac
import Mathlib.Topology.Algebra.MulAction

/-!
# Returns to the support in a box

For almost every point, visits to a positive-measure box accumulate
at every point of the support inside the box. If two such trajectories
have equal visit times and their relative displacement converges, the
limit takes that support into itself.
-/

@[expose] public section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X} {B : Set X}

private theorem ae_frequently_visit [IsFiniteMeasure μ] (hT : Ergodic T μ)
    (hB : NullMeasurableSet B μ) (hp : μ B ≠ 0) :
    ∀ᵐ x ∂μ, ∃ᶠ n in atTop, T^[n] x ∈ B := by
  obtain ⟨C, hsub, hc, he⟩ := hB.exists_measurable_subset_ae_eq
  have hpC : μ C ≠ 0 := by rwa [measure_congr he]
  have h : ∀ᵐ x ∂μ, x ∈ ⋃ n, T^[n] ⁻¹' C := by
    have hm := MeasurableSet.iUnion fun n ↦ hT.measurable.iterate n hc
    rw [ae_iff]
    change μ (⋃ n, T^[n] ⁻¹' C)ᶜ = 0
    rw [measure_compl hm (measure_ne_top _ _),
      hT.measure_iUnion_preimage_iterate_eq_measure_univ hc hpC, tsub_self]
  have hr : ∀ᵐ x ∂μ, ∀ j : ℕ, T^[j] x ∈ ⋃ n, T^[n] ⁻¹' C :=
    ae_all_iff.mpr fun j ↦ (hT.toMeasurePreserving.iterate j).quasiMeasurePreserving.ae h
  filter_upwards [hr] with x hx
  rw [frequently_atTop]
  intro j
  obtain ⟨n, hn⟩ := mem_iUnion.mp (hx j)
  exact ⟨n + j, by omega, by rw [Function.iterate_add_apply]; exact hsub hn⟩

variable [TopologicalSpace X] {x y : X}

/-- Visits to `B` stay in the restricted support and accumulate everywhere in it. -/
structure ReturnsOn (μ : Measure X) (T : X → X) (B : Set X) (x : X) : Prop where
  /-- There are arbitrarily late visits. -/
  often : ∃ᶠ n in atTop, T^[n] x ∈ B
  /-- Each visit belongs to the support. -/
  mem : ∀ n : ℕ, T^[n] x ∈ B → T^[n] x ∈ (μ.restrict B).support
  /-- Every neighborhood of a support point receives arbitrarily late visits. -/
  dense : ∀ z ∈ (μ.restrict B).support, ∀ U ∈ 𝓝 z, ∃ᶠ n in atTop, T^[n] x ∈ U ∩ B

theorem ae_returnsOn [IsFiniteMeasure μ] [SecondCountableTopology X] [OpensMeasurableSpace X]
    (hT : Ergodic T μ) (hB : NullMeasurableSet B μ) (hp : μ B ≠ 0) :
    ∀ᵐ x ∂μ, ReturnsOn μ T B x := by
  have hs : ∀ᵐ x ∂μ, x ∈ B → x ∈ (μ.restrict B).support :=
    (ae_restrict_iff'₀ hB).mp Measure.support_mem_ae
  have hm : ∀ᵐ x ∂μ, ∀ j : ℕ, T^[j] x ∈ B → T^[j] x ∈ (μ.restrict B).support :=
    ae_all_iff.mpr fun j ↦ (hT.toMeasurePreserving.iterate j).quasiMeasurePreserving.ae hs
  have hv : ∀ᵐ x ∂μ, ∀ U ∈ countableBasis X, μ (U ∩ B) ≠ 0 →
      ∃ᶠ n in atTop, T^[n] x ∈ U ∩ B := by
    rw [ae_ball_iff (countable_countableBasis X)]
    intro U hu
    by_cases h : μ (U ∩ B) = 0
    · exact Eventually.of_forall fun _ hne ↦ (hne h).elim
    · have hmU := (isOpen_of_mem_countableBasis hu).measurableSet.nullMeasurableSet (μ := μ)
      exact (ae_frequently_visit hT (hmU.inter hB) h).mono fun _ hx _ ↦ hx
  filter_upwards [ae_frequently_visit hT hB hp, hm, hv] with x hx hmem hvisit
  refine ⟨hx, hmem, ?_⟩
  intro z hz U hu
  obtain ⟨W, hw, hzw, hwu⟩ := (isBasis_countableBasis X).mem_nhds_iff.mp hu
  have hwo := isOpen_of_mem_countableBasis hw
  have hpw := (Measure.mem_support_iff_forall _).mp hz W (hwo.mem_nhds hzw)
  rw [Measure.restrict_apply hwo.measurableSet] at hpw
  exact (hvisit W hw hpw.ne').mono fun _ hn ↦ ⟨hwu hn.1, hn.2⟩

namespace ReturnsOn

omit [TopologicalSpace X] [MeasurableSpace X] in
private theorem shift_often {s : Set X} (h : ∃ᶠ n in atTop, T^[n] x ∈ s) (k : ℕ) :
    ∃ᶠ n in atTop, T^[n] (T^[k] x) ∈ s := by
  rw [frequently_atTop] at h ⊢
  intro m
  obtain ⟨n, hn, hmem⟩ := h (m + k)
  refine ⟨n - k, by omega, ?_⟩
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
  exact hmem

/-- Every forward iterate has the same return property. -/
theorem iterate (h : ReturnsOn μ T B x) (k : ℕ) : ReturnsOn μ T B (T^[k] x) := by
  refine ⟨shift_often h.often k, ?_, fun z hz U hu ↦ shift_often (h.dense z hz U hu) k⟩
  intro n
  rw [← Function.iterate_add_apply]
  exact h.mem _

/-- A limiting displacement preserves the restricted support in the forward direction. -/
theorem mapsTo_support {G : Type*} [TopologicalSpace G] [SMul G X] [ContinuousSMul G X]
    (hx : ReturnsOn μ T B x) (hy : ReturnsOn μ T B y)
    (hB : ∀ n : ℕ, T^[n] x ∈ B → T^[n] y ∈ B)
    {g : ℕ → G} {c : G} (hg : ∀ n : ℕ, g n • T^[n] x = T^[n] y)
    (ht : Tendsto g atTop (𝓝 c)) :
    MapsTo (c • ·) (μ.restrict B).support (μ.restrict B).support := by
  intro z hz
  by_contra hn
  have ho : IsOpen (μ.restrict B).supportᶜ := Measure.isClosed_support.isOpen_compl
  have hu : {p : G × X | p.1 • p.2 ∈ (μ.restrict B).supportᶜ} ∈ 𝓝 (c, z) :=
    continuous_smul.continuousAt.preimage_mem_nhds (ho.mem_nhds hn)
  obtain ⟨U, hu, W, hw, hsub⟩ := mem_nhds_prod_iff.mp hu
  obtain ⟨n, ⟨hn, hnb⟩, hgn⟩ := ((hx.dense z hz W hw).and_eventually (ht hu)).exists
  have hbad : g n • T^[n] x ∈ (μ.restrict B).supportᶜ :=
    hsub (a := (g n, T^[n] x)) ⟨hgn, hn⟩
  rw [hg] at hbad
  exact hbad (hy.mem n (hB n hnb))

end ReturnsOn

end MeasureTheory
