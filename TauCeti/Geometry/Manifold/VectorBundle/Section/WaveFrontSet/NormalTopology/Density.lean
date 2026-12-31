/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart

/-!
# Distribution densities on a manifold with wave front set in a cone, and their normal topology

Let `M` be a manifold without boundary modelled on a finite-dimensional real inner product space
`E`, and let `Γ` be a set of covectors of `M`, typically a closed cone of nonzero covectors. A
*distribution density* on `M` is a continuous real-linear functional `T` on the compactly supported
smooth functions `TauCeti.BundleTest I ℝ (Bundle.Trivial M ℝ)`, with values in a field `𝕜` between
`ℝ` and `ℂ`; for `𝕜 = ℂ` these are the complex distribution densities. These are the objects that
are pushed forward along smooth maps (`TauCeti.BundleTest.cutoffPushforwardCLM`,
`TauCeti.BundleTest.pushforward`) and tensored (`TauCeti.BundleTest.tensorProduct`). This file
defines Hörmander's space `𝓓'_Γ` of the distribution densities on `M` whose wave front set lies in
`Γ` (`TauCeti.BundleTest.DensityWaveFrontSpace 𝕜 Γ`), with its *normal topology*.

As for scalar distributions (`TauCeti.BundleDistribution.ScalarWaveFrontSpace`), the topology is
read in charts, and both are instances of the space `TauCeti.BundleTest.ChartWaveFrontSpace` of
functionals with wave front set in `Γ` and the normal topology defined by readings in the
preferred charts. A distribution density `T` is read in the preferred chart `c_α` at each point
`α` as the complex distribution `T_α : φ ↦ T (φ ∘ c_α)` on the chart target
(`TauCeti.BundleTest.densityReading`), and `Γ` is read there as the set `Γ_α` of the pairs
`(c_α y, ξ ∘ D(c_α⁻¹)(c_α y))` for the covectors `ξ ∈ Γ` at points `y` of the chart domain
(`TauCeti.BundleDistribution.chartCone`). The wave front set of `T_α` lies in `Γ_α` when that of
`T` lies in `Γ` (`TauCeti.BundleTest.waveFrontSet_densityReading_subset_chartCone`), and a
distribution density is determined by its readings
(`TauCeti.BundleTest.eq_of_forall_densityReading_eq`). These readings
(`TauCeti.BundleTest.densityChartReadings`) define the normal topology of `𝓓'_Γ`: the coarsest
topology making all the readings continuous into the Euclidean spaces
`𝓓'_{Γ_α}(c_α(dom c_α))` with their normal topologies (`TauCeti.WaveFrontSpace`). Its API,
for instance the locality of continuity in the charts
(`TauCeti.BundleTest.ChartWaveFrontSpace.continuous_of_forall_exists_restrictCLM`), is that of
`TauCeti.BundleTest.ChartWaveFrontSpace`.

## Main declarations

* `TauCeti.BundleTest.densityReading`: the reading `T_α` of a distribution density in the
  preferred chart at `α`, with
  `TauCeti.BundleTest.waveFrontSet_densityReading_subset_chartCone`.
* `TauCeti.BundleTest.restrictCLM_densityReading_eq_zero`: a distribution density vanishing on a
  set has readings vanishing over it.
* `TauCeti.BundleTest.eq_of_forall_densityReading_eq`: a distribution density is determined by its
  readings.
* `TauCeti.BundleTest.densityChartReadings`: these readings, bundled.
* `TauCeti.BundleTest.DensityWaveFrontSpace`: the space `𝓓'_Γ` of distribution densities with
  its normal topology.
* `TauCeti.BundleTest.DensityWaveFrontSpace.continuous_of_forall_exists_isVanishingOn_sub`:
  continuity into `𝓓'_Γ` is local on `M`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §8.2 (the space `𝓓'_Γ`, Definition 8.2.2, and its definition on a manifold
  through local coordinates).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set (with a counterexample by Semyon Alesker)*, Studia Math. 232
  (2016), arXiv:1409.7662v2, §3 (the normal topology).
-/

public section

noncomputable section

open Bundle Filter Set Function TopologicalSpace InnerProductSpace
open scoped Manifold ContDiff Distributions Topology CompactConvergenceCLM

namespace TauCeti.BundleTest

open BundleDistribution

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]

/-! ### Readings in the preferred charts -/

/-- The **reading of a distribution density in the preferred chart** `c_α` at `α`: the complex
distribution `φ ↦ T (φ ∘ c_α)` on the target of `c_α`, the test function `φ` being extended by zero
through the chart. It is the component along `1` of `T` in the chart `c_α` and the trivial frame
(`Bundle.Trivialization.chartComponent`). -/
def densityReading (T : BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] 𝕜) (α : M) :
    𝓓'(⟨(scalarDensityChart I α).target, (scalarDensityChart I α).open_target⟩, ℂ) :=
  (trivializationAt ℝ (Trivial M ℝ) α).chartComponent (scalarDensityChart I α)
    (contMDiffOn_baseSetChart _ α) (by simp) T 1

theorem densityReading_def (T : BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] 𝕜) (α : M) :
    densityReading T α = (trivializationAt ℝ (Trivial M ℝ) α).chartComponent
      (scalarDensityChart I α) (contMDiffOn_baseSetChart _ α) (by simp) T 1 :=
  (rfl)

@[simp]
theorem densityReading_zero (α : M) :
    densityReading (0 : BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] 𝕜) α = 0 :=
  Trivialization.chartComponent_zero _ _ _ _ _

@[simp]
theorem densityReading_add (S T : BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] 𝕜) (α : M) :
    densityReading (S + T) α = densityReading S α + densityReading T α :=
  Trivialization.chartComponent_add _ _ _ _ _ _ _

@[simp]
theorem densityReading_sub (S T : BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] 𝕜) (α : M) :
    densityReading (S - T) α = densityReading S α - densityReading T α :=
  Trivialization.chartComponent_sub _ _ _ _ _ _ _

@[simp]
theorem densityReading_smul (a : 𝕜) (T : BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] 𝕜) (α : M) :
    densityReading (a • T) α = algebraMap 𝕜 ℂ a • densityReading T α :=
  Trivialization.chartComponent_smul _ _ _ _ _ _ _

/-- If a distribution density `S` on `M` vanishes on a set `O`, its reading in the preferred chart
`c_α` vanishes on every open set `B` of the chart target which `c_α` reads in `O`. -/
theorem restrictCLM_densityReading_eq_zero {S : BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] 𝕜}
    {O : Set M} (hS : IsVanishingOn ⇑S O) (α : M) {B : Opens E}
    (hB : ∀ w ∈ B, w ∈ (scalarDensityChart I α).target ∧ (scalarDensityChart I α).symm w ∈ O) :
    (Distribution.restrictCLM (densityReading S α) : 𝓓'(B, ℂ)) = 0 := by
  have h := Trivialization.isVanishingOn_chartComponent
    (t := trivializationAt ℝ (Trivial M ℝ) α) (scalarDensityChart I α)
    (contMDiffOn_baseSetChart _ α) (by simp) hS 1
  ext φ
  rw [Distribution.restrictCLM_apply, densityReading_def]
  refine h _ fun w hw ↦ ?_
  rw [TestFunction.coe_monoCLM_of_le le_rfl fun w hw ↦ (hB w hw).1] at hw
  exact hB w (φ.tsupport_subset hw)

/-- **A distribution density is determined by its readings in the preferred charts**: two
distribution densities whose readings agree in every preferred chart are equal. -/
theorem eq_of_forall_densityReading_eq {S T : BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] 𝕜}
    (h : ∀ α, densityReading S α = densityReading T α) : S = T := by
  refine sub_eq_zero.1 (DFunLike.coe_injective ((dsupport_eq_empty_iff _).1
    (eq_empty_of_forall_notMem fun α ↦ notMem_dsupport_iff.2 ⟨_,
      (scalarDensityChart I α).open_source, mem_baseSetChart_source _ α, ?_⟩)))
  -- The local representative of `S - T` in the preferred chart at `α` vanishes.
  have hloc : Distribution.IsVanishingOn ((trivializationAt ℝ (Trivial M ℝ) α).chartDistributionCLM
      (scalarDensityChart I α) (contMDiffOn_baseSetChart _ α) (by simp) (S - T))
      (scalarDensityChart I α).target := fun φ _ ↦ by
    refine ContinuousLinearMap.ext_ring ?_
    have hφ := congrArg (fun R ↦ R φ) (h α)
    simp only [densityReading_def, Trivialization.chartComponent_apply] at hφ
    simpa [Trivialization.chartDistributionCLM_apply_apply, sub_eq_zero] using
      (algebraMap 𝕜 ℂ).injective hφ
  exact (Trivialization.isVanishingOn_of_isVanishingOn_chartDistributionCLM _
    (contMDiffOn_baseSetChart _ α) (by simp) (contMDiffOn_baseSetChart_symm _ α)
    (scalarDensityChart I α).open_target hloc).mono fun x hx ↦
      ⟨hx, (scalarDensityChart I α).map_source hx⟩

/-- **The wave front set of a reading.** The wave front set of the reading of a distribution
density `T` in the preferred chart at `α` lies in the reading there of the wave front set of
`T`. -/
theorem waveFrontSet_densityReading_subset_chartCone
    (T : BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] 𝕜) (α : M) :
    (densityReading T α).waveFrontSet ⊆ chartCone I (waveFrontSet I T) α := by
  rintro ⟨z, ζ⟩ hp
  obtain ⟨hz, hζ, -⟩ := Distribution.mem_waveFrontSet_iff.1 hp
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ (scalarDensityChart I α).source, scalarDensityChart I α y = z :=
    ⟨_, (scalarDensityChart I α).map_target hz, (scalarDensityChart I α).right_inv hz⟩
  -- The covector `ξ = ⟪ζ, ·⟫ ∘ D c_α(y)` at `y` is read in `c_α` as `ζ`.
  set ξ : TangentSpace I y →L[ℝ] ℝ :=
    toDual ℝ E ζ ∘L mfderiv I 𝓘(ℝ, E) (scalarDensityChart I α) y
  have hread : (toDual ℝ E).symm (ξ ∘L mfderiv 𝓘(ℝ, E) I (scalarDensityChart I α).symm
      (scalarDensityChart I α y)) = ζ :=
    (scalarDensityChart I α).toDual_symm_comp_mfderiv_symm_toDual_comp_mfderiv
      (contMDiffOn_baseSetChart _ α) (contMDiffOn_baseSetChart_symm _ α) hy ζ
  have hmem : (scalarDensityChart I α y, (toDual ℝ E).symm (ξ ∘L mfderiv 𝓘(ℝ, E) I
      (scalarDensityChart I α).symm (scalarDensityChart I α y))) ∈
      (densityReading T α).waveFrontSet ∪
        Distribution.dsupport (densityReading T α) ×ˢ {0} := by
    rw [hread]
    exact Or.inl hp
  have h := mem_waveFrontSet_or_of_mem_chartComponent (T := T)
    (t := trivializationAt ℝ (Trivial M ℝ) α) (contMDiffOn_baseSetChart _ α)
    (contMDiffOn_baseSetChart_symm _ α) (by simp) hy hmem
  refine mem_chartCone_iff.2 ⟨TotalSpace.mk y ξ, h.resolve_right fun h0 ↦ hζ ?_, hy,
    Prod.ext rfl ((readCovector_def _ _ _).trans hread)⟩
  rw [← hread, h0.1]
  exact (toDual ℝ E).symm.map_eq_zero_iff.2 (ContinuousLinearMap.zero_comp _)

/-! ### The space `𝓓'_Γ` -/

variable (I 𝕜) in
/-- The **readings of distribution densities in the preferred charts**
(`TauCeti.BundleTest.densityReading`), which define the normal topology of
`TauCeti.BundleTest.DensityWaveFrontSpace`. -/
def densityChartReadings : ChartReadings I ℝ (Trivial M ℝ) 𝕜 where
  read α :=
    { toFun T := densityReading T α
      map_add' S T := densityReading_add S T α
      map_smul' a T := densityReading_smul a T α }
  waveFrontSet_read_subset := waveFrontSet_densityReading_subset_chartCone
  eq_of_forall_read_eq := eq_of_forall_densityReading_eq

@[simp]
theorem densityChartReadings_read (α : M) (T : BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] 𝕜) :
    (densityChartReadings I 𝕜).read α T = densityReading T α :=
  (rfl)

@[simp]
theorem densityReading_sum {ι : Type*} (s : Finset ι)
    (T : ι → BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] 𝕜) (α : M) :
    densityReading (∑ i ∈ s, T i) α = ∑ i ∈ s, densityReading (T i) α :=
  map_sum ((densityChartReadings I 𝕜).read α) T s

variable (𝕜) in
/-- **Hörmander's space `𝓓'_Γ`** of the distribution densities on `M` with values in `𝕜` whose wave
front set lies in `Γ`, with the *normal topology*: the coarsest topology for which the readings in
the preferred charts (`TauCeti.BundleTest.densityReading`) are continuous into the Euclidean spaces
`𝓓'_{Γ_α}` of the chart targets (`TauCeti.BundleTest.ChartWaveFrontSpace.readingCLM`). -/
abbrev DensityWaveFrontSpace (Γ : Set (CotangentBundle I M)) : Type _ :=
  ChartWaveFrontSpace (densityChartReadings I 𝕜) Γ

/-- **Continuity into `𝓓'_Γ` is local on `M`.** A map `f` into the space `𝓓'_Γ` of distribution
densities is continuous when, near every point of `M`, it differs from a continuous map `g` by
distribution densities which vanish on a fixed neighbourhood of that point. -/
theorem DensityWaveFrontSpace.continuous_of_forall_exists_isVanishingOn_sub {X : Type*}
    [TopologicalSpace X] {Γ : Set (CotangentBundle I M)} {f : X → DensityWaveFrontSpace 𝕜 Γ}
    (h : ∀ x : M, ∃ O ∈ 𝓝 x, ∃ g : X → DensityWaveFrontSpace 𝕜 Γ, Continuous g ∧
      ∀ a, IsVanishingOn ⇑((f a).toFunctional - (g a).toFunctional) O) : Continuous f := by
  refine ChartWaveFrontSpace.continuous_of_forall_exists_restrictCLM fun α z hz ↦ ?_
  obtain ⟨O, hO, g, hg, hfg⟩ := h ((scalarDensityChart I α).symm z)
  -- On the part `B` of the chart target read in the interior of `O`, the readings of `f a` and of
  -- `g a` agree.
  let B : Opens E := ⟨(scalarDensityChart I α).target ∩ (scalarDensityChart I α).symm ⁻¹'
    interior O, (scalarDensityChart I α).isOpen_inter_preimage_symm isOpen_interior⟩
  refine ⟨B, ⟨hz, mem_interior_iff_mem_nhds.2 hO⟩, inter_subset_left, ?_⟩
  refine ((TauCeti.WaveFrontSpace.restrictCLM (Ω' := B) subset_rfl).continuous.comp
    ((ChartWaveFrontSpace.readingCLM α).continuous.comp hg)).congr
      fun a ↦ TauCeti.WaveFrontSpace.ext ?_
  have h0 := restrictCLM_densityReading_eq_zero (hfg a) α (B := B)
    fun w hw ↦ ⟨hw.1, interior_subset hw.2⟩
  rw [densityReading_sub, map_sub, sub_eq_zero] at h0
  simpa only [Function.comp_apply, TauCeti.WaveFrontSpace.toDistribution_restrictCLM,
    ChartWaveFrontSpace.toDistribution_readingCLM, densityChartReadings_read] using h0.symm

end TauCeti.BundleTest
