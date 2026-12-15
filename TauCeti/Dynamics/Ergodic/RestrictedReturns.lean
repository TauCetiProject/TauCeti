/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.Dynamics.Ergodic.Conservative
import TauCeti.Dynamics.ForwardOrbit

/-!
# Returns to the support of a restricted measure

Let `T` be conservative and pre-ergodic, for example ergodic on a finite measure space.
For almost every point, visits to a fixed null-measurable set `B` of positive measure
accumulate at every point of the support of the restriction to `B`.
If a convergent sequence of displacements maps all sufficiently late visits into
this support, its limit maps the support into itself.
-/

@[expose] public section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X} {B : Set X}

variable [TopologicalSpace X] {x y : X}

/-- Visits to `B` stay in the restricted support and accumulate everywhere in it. -/
structure ReturnsOn (μ : Measure X) (T : X → X) (B : Set X) (x : X) : Prop where
  /-- There are arbitrarily late visits. -/
  often : ∃ᶠ n in atTop, T^[n] x ∈ B
  /-- Each visit belongs to the support. -/
  mem : ∀ n : ℕ, T^[n] x ∈ B → T^[n] x ∈ (μ.restrict B).support
  /-- Every neighborhood of a support point receives arbitrarily late visits. -/
  dense : ∀ z ∈ (μ.restrict B).support, ∀ U ∈ 𝓝 z, ∃ᶠ n in atTop, T^[n] x ∈ U ∩ B

/-- For a conservative and pre-ergodic map, almost every orbit visits `B` arbitrarily late.
These visits accumulate at every point of the support of `μ.restrict B`. -/
theorem Conservative.ae_returnsOn [SecondCountableTopology X] [OpensMeasurableSpace X]
    (hc : Conservative T μ) (he : PreErgodic T μ)
    (hB : NullMeasurableSet B μ) (hp : μ B ≠ 0) :
    ∀ᵐ x ∂μ, ReturnsOn μ T B x := by
  have hs : ∀ᵐ x ∂μ, x ∈ B → x ∈ (μ.restrict B).support :=
    (ae_restrict_iff'₀ hB).mp Measure.support_mem_ae
  have hm : ∀ᵐ x ∂μ, ∀ j : ℕ, T^[j] x ∈ B → T^[j] x ∈ (μ.restrict B).support :=
    ae_all_iff.mpr fun j ↦ (hc.toQuasiMeasurePreserving.iterate j).ae hs
  have hv : ∀ᵐ x ∂μ, ∀ U ∈ countableBasis X, μ (U ∩ B) ≠ 0 →
      ∃ᶠ n in atTop, T^[n] x ∈ U ∩ B := by
    rw [ae_ball_iff (countable_countableBasis X)]
    intro U hu
    exact eventually_imp_distrib_left.2 fun h ↦ hc.ae_frequently_image_mem he
      ((isOpen_of_mem_countableBasis hu).measurableSet.nullMeasurableSet.inter hB) h
  filter_upwards [hc.ae_frequently_image_mem he hB hp, hm, hv] with x hx hmem hvisit
  refine ⟨hx, hmem, ?_⟩
  intro z hz U hu
  obtain ⟨W, hw, hzw, hwu⟩ := (isBasis_countableBasis X).mem_nhds_iff.mp hu
  have hwo := isOpen_of_mem_countableBasis hw
  have hpw := (Measure.mem_support_iff_forall _).mp hz W (hwo.mem_nhds hzw)
  rw [Measure.restrict_apply hwo.measurableSet] at hpw
  exact (hvisit W hw hpw.ne').mono fun _ hn ↦ ⟨hwu hn.1, hn.2⟩

/-- For a finite ergodic measure, almost every orbit visits a fixed null-measurable set
of positive measure arbitrarily late. The visits accumulate throughout the support of
the restriction to this set. -/
theorem _root_.Ergodic.ae_returnsOn [IsFiniteMeasure μ] [SecondCountableTopology X]
    [OpensMeasurableSpace X] (hT : Ergodic T μ) (hB : NullMeasurableSet B μ) (hp : μ B ≠ 0) :
    ∀ᵐ x ∂μ, ReturnsOn μ T B x :=
  hT.toMeasurePreserving.conservative.ae_returnsOn hT.toPreErgodic hB hp

namespace ReturnsOn

/-- Every forward iterate has the same return property. -/
theorem iterate (h : ReturnsOn μ T B x) (k : ℕ) : ReturnsOn μ T B (T^[k] x) := by
  refine ⟨(Function.frequently_iterate_mem_iff k).2 h.often, ?_, fun z hz U hu ↦
    (Function.frequently_iterate_mem_iff k).2 (h.dense z hz U hu)⟩
  intro n
  rw [← Function.iterate_add_apply]
  exact h.mem _

/-- A limiting displacement maps the restricted support into itself if all sufficiently late
visits go into this support under the corresponding displacements. -/
theorem mapsTo_support_of_eventually {G : Type*} [TopologicalSpace G] [SMul G X]
    [ContinuousSMul G X] (hx : ReturnsOn μ T B x) {g : ℕ → G} {c : G}
    (hg : ∀ᶠ n in atTop, T^[n] x ∈ B → g n • T^[n] x ∈ (μ.restrict B).support)
    (ht : Tendsto g atTop (𝓝 c)) :
    MapsTo (c • ·) (μ.restrict B).support (μ.restrict B).support := by
  intro z hz
  by_contra hn
  have ho : IsOpen (μ.restrict B).supportᶜ := Measure.isClosed_support.isOpen_compl
  have hu : {p : G × X | p.1 • p.2 ∈ (μ.restrict B).supportᶜ} ∈ 𝓝 (c, z) :=
    continuous_smul.continuousAt.preimage_mem_nhds (ho.mem_nhds hn)
  obtain ⟨U, hu, W, hw, hsub⟩ := mem_nhds_prod_iff.mp hu
  obtain ⟨n, ⟨hn, hnb⟩, hgn, hmem⟩ :=
    ((hx.dense z hz W hw).and_eventually ((ht.eventually_mem hu).and hg)).exists
  have hbad : g n • T^[n] x ∈ (μ.restrict B).supportᶜ :=
    hsub (a := (g n, T^[n] x)) ⟨hgn, hn⟩
  exact hbad (hmem hnb)

/-- For matched visits, a limiting displacement maps the restricted support into itself. -/
theorem mapsTo_support {G : Type*} [TopologicalSpace G] [SMul G X] [ContinuousSMul G X]
    (hx : ReturnsOn μ T B x) (hy : ReturnsOn μ T B y)
    (hB : ∀ n : ℕ, T^[n] x ∈ B → T^[n] y ∈ B)
    {g : ℕ → G} {c : G} (hg : ∀ n : ℕ, g n • T^[n] x = T^[n] y)
    (ht : Tendsto g atTop (𝓝 c)) :
    MapsTo (c • ·) (μ.restrict B).support (μ.restrict B).support := by
  apply hx.mapsTo_support_of_eventually _ ht
  exact Eventually.of_forall fun n hn ↦ by rw [hg]; exact hy.mem n (hB n hn)

end ReturnsOn

end MeasureTheory
