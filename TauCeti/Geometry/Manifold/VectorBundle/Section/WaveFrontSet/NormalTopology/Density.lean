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
*distribution density* on `M` is a continuous linear functional `T` on the compactly supported
smooth functions `TauCeti.BundleTest I ℝ (Bundle.Trivial M ℝ)`. These are the objects that are
pushed forward along smooth maps (`TauCeti.BundleTest.cutoffPushforwardCLM`,
`TauCeti.BundleTest.pushforward`) and tensored (`TauCeti.BundleTest.tensorProduct`). This file
defines Hörmander's space `𝓓'_Γ` of the distribution densities on `M` whose wave front set lies in
`Γ` (`TauCeti.BundleTest.DensityWaveFrontSpace Γ`), with its *normal topology*.

As for scalar distributions (`TauCeti.BundleDistribution.ScalarWaveFrontSpace`), the topology is
read in charts. A distribution density `T` is read in the preferred chart `c_α` at each point `α`
as the complex distribution `T_α : φ ↦ T (φ ∘ c_α)` on the chart target
(`TauCeti.BundleTest.densityReading`), and `Γ` is read there as the set `Γ_α` of the pairs
`(c_α y, ξ ∘ D(c_α⁻¹)(c_α y))` for the covectors `ξ ∈ Γ` at points `y` of the chart domain
(`TauCeti.BundleDistribution.chartCone`). The wave front set of `T_α` lies in `Γ_α` when that of
`T` lies in `Γ` (`TauCeti.BundleTest.waveFrontSet_densityReading_subset_chartCone`), so `T_α` lies
in the Euclidean space `𝓓'_{Γ_α}(c_α(dom c_α))` with its normal topology (`TauCeti.WaveFrontSpace`).
The normal topology of `𝓓'_Γ` is the coarsest topology making all these readings continuous
(`TauCeti.BundleTest.DensityWaveFrontSpace.densityReadingCLM`): a net converges exactly when its
readings converge in the normal topologies of the charts
(`TauCeti.BundleTest.DensityWaveFrontSpace.tendsto_nhds_iff`). It is Hausdorff, since a
distribution density is determined by its readings
(`TauCeti.BundleTest.eq_of_forall_densityReading_eq`).

Continuity into `𝓓'_Γ` is local: a map into `𝓓'_Γ` is continuous as soon as, near each point of
each chart target, the restrictions of its readings are continuous
(`TauCeti.BundleTest.DensityWaveFrontSpace.continuous_of_forall_exists_restrictCLM`). This is the
form in which operations defined chart by chart from their Euclidean versions, such as the
pushforward along a smooth map, are shown to be continuous.

## Main declarations

* `TauCeti.BundleTest.densityReading`: the reading `T_α` of a distribution density in the
  preferred chart at `α`, with
  `TauCeti.BundleTest.waveFrontSet_densityReading_subset_chartCone`.
* `TauCeti.BundleTest.eq_of_forall_densityReading_eq`: a distribution density is determined by its
  readings.
* `TauCeti.BundleTest.DensityWaveFrontSpace`: the space `𝓓'_Γ` of distribution densities with
  its normal topology.
* `TauCeti.BundleTest.DensityWaveFrontSpace.densityReadingCLM`: the reading in the preferred
  chart at `α`, a continuous linear map `𝓓'_Γ → 𝓓'_{Γ_α}(c_α(dom c_α))`.
* `TauCeti.BundleTest.DensityWaveFrontSpace.continuous_iff`,
  `TauCeti.BundleTest.DensityWaveFrontSpace.tendsto_nhds_iff`: continuity and convergence are read
  in the charts.
* `TauCeti.BundleTest.DensityWaveFrontSpace.continuous_of_forall_exists_restrictCLM`: continuity
  into `𝓓'_Γ` is local in the charts.
* `TauCeti.BundleTest.DensityWaveFrontSpace.inclusionCLM`: the inclusion `𝓓'_Γ → 𝓓'_Γ'` for
  `Γ ⊆ Γ'`.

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

/-! ### Readings in the preferred charts -/

/-- The **reading of a distribution density in the preferred chart** `c_α` at `α`: the complex
distribution `φ ↦ T (φ ∘ c_α)` on the target of `c_α`, the test function `φ` being extended by zero
through the chart. It is the component along `1` of `T` in the chart `c_α` and the trivial frame
(`Bundle.Trivialization.chartComponent`). -/
def densityReading (T : BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] ℝ) (α : M) :
    𝓓'(⟨(scalarDensityChart I α).target, (scalarDensityChart I α).open_target⟩, ℂ) :=
  (trivializationAt ℝ (Trivial M ℝ) α).chartComponent (scalarDensityChart I α)
    (contMDiffOn_baseSetChart _ α) (by simp) T 1

theorem densityReading_def (T : BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] ℝ) (α : M) :
    densityReading T α = (trivializationAt ℝ (Trivial M ℝ) α).chartComponent
      (scalarDensityChart I α) (contMDiffOn_baseSetChart _ α) (by simp) T 1 :=
  (rfl)

@[simp]
theorem densityReading_zero (α : M) :
    densityReading (0 : BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] ℝ) α = 0 :=
  Trivialization.chartComponent_zero _ _ _ _ _

@[simp]
theorem densityReading_add (S T : BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] ℝ) (α : M) :
    densityReading (S + T) α = densityReading S α + densityReading T α :=
  Trivialization.chartComponent_add _ _ _ _ _ _ _

@[simp]
theorem densityReading_smul (a : ℝ) (T : BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] ℝ) (α : M) :
    densityReading (a • T) α = (a : ℂ) • densityReading T α :=
  Trivialization.chartComponent_smul _ _ _ _ _ _ _

theorem densityReading_sum {ι : Type*} (s : Finset ι)
    (T : ι → BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] ℝ) (α : M) :
    densityReading (∑ i ∈ s, T i) α = ∑ i ∈ s, densityReading (T i) α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, densityReading_add, ih]

/-- **A distribution density is determined by its readings in the preferred charts**: two
distribution densities whose readings agree in every preferred chart are equal. -/
theorem eq_of_forall_densityReading_eq {S T : BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] ℝ}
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
      Complex.ofReal_injective hφ
  exact (Trivialization.isVanishingOn_of_isVanishingOn_chartDistributionCLM _
    (contMDiffOn_baseSetChart _ α) (by simp) (contMDiffOn_baseSetChart_symm _ α)
    (scalarDensityChart I α).open_target hloc).mono fun x hx ↦
      ⟨hx, (scalarDensityChart I α).map_source hx⟩

/-- **The wave front set of a reading.** The wave front set of the reading of a distribution
density `T` in the preferred chart at `α` lies in the reading there of the wave front set of
`T`. -/
theorem waveFrontSet_densityReading_subset_chartCone
    (T : BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] ℝ) (α : M) :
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
    Prod.ext rfl hread⟩
  rw [← hread, h0.1]
  exact (toDual ℝ E).symm.map_eq_zero_iff.2 (ContinuousLinearMap.zero_comp _)

/-! ### The space `𝓓'_Γ` -/

/-- The distribution densities on `M` whose wave front set lies in `Γ`, as a submodule of the
distribution densities. -/
def densityWaveFrontSubmodule (Γ : Set (CotangentBundle I M)) :
    Submodule ℝ (BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] ℝ) where
  carrier := {T | waveFrontSet I T ⊆ Γ}
  add_mem' {S T} hS hT := (waveFrontSet_add_subset S T).trans (union_subset hS hT)
  zero_mem' := by simp
  smul_mem' a T hT := (waveFrontSet_smul_subset a T).trans hT

@[simp]
theorem mem_densityWaveFrontSubmodule {Γ : Set (CotangentBundle I M)}
    {T : BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] ℝ} :
    T ∈ densityWaveFrontSubmodule Γ ↔ waveFrontSet I T ⊆ Γ :=
  Iff.rfl

/-- **Hörmander's space `𝓓'_Γ`** of the distribution densities on `M` whose wave front set lies in
`Γ`, with the *normal topology*: the coarsest topology for which the readings in the preferred
charts are continuous into the Euclidean spaces `𝓓'_{Γ_α}` of the chart targets
(`TauCeti.BundleTest.DensityWaveFrontSpace.densityReadingCLM`). -/
def DensityWaveFrontSpace (Γ : Set (CotangentBundle I M)) : Type _ :=
  densityWaveFrontSubmodule Γ

namespace DensityWaveFrontSpace

variable {Γ Γ' : Set (CotangentBundle I M)}

instance : AddCommGroup (DensityWaveFrontSpace Γ) :=
  inferInstanceAs (AddCommGroup (densityWaveFrontSubmodule Γ))

instance : Module ℝ (DensityWaveFrontSpace Γ) :=
  inferInstanceAs (Module ℝ (densityWaveFrontSubmodule Γ))

/-- The underlying distribution density of an element of `𝓓'_Γ`. -/
def toDensity : DensityWaveFrontSpace Γ →ₗ[ℝ] BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] ℝ :=
  (densityWaveFrontSubmodule Γ).subtype

theorem toDensity_injective : Injective (toDensity : DensityWaveFrontSpace Γ → _) :=
  Subtype.val_injective

@[ext]
theorem ext {u v : DensityWaveFrontSpace Γ} (h : u.toDensity = v.toDensity) : u = v :=
  toDensity_injective h

/-- The wave front set of an element of `𝓓'_Γ` lies in `Γ`. -/
theorem waveFrontSet_toDensity_subset (u : DensityWaveFrontSpace Γ) :
    waveFrontSet I u.toDensity ⊆ Γ :=
  u.property

/-- A distribution density with wave front set in `Γ` as an element of `𝓓'_Γ`. -/
def mk (T : BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] ℝ) (hT : waveFrontSet I T ⊆ Γ) :
    DensityWaveFrontSpace Γ :=
  ⟨T, hT⟩

@[simp]
theorem toDensity_mk (T : BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] ℝ) (hT : waveFrontSet I T ⊆ Γ) :
    (mk T hT).toDensity = T :=
  (rfl)

@[simp]
theorem mk_toDensity (u : DensityWaveFrontSpace Γ) :
    mk u.toDensity u.waveFrontSet_toDensity_subset = u :=
  (rfl)

/-- The distribution densities in `𝓓'_Γ` are those with wave front set in `Γ`. -/
theorem range_toDensity :
    LinearMap.range (toDensity : DensityWaveFrontSpace Γ →ₗ[ℝ] _) = densityWaveFrontSubmodule Γ :=
  Submodule.range_subtype _

/-! ### Readings in charts and the normal topology -/

/-- The reading in the preferred chart at `α`, as a linear map into the Euclidean space
`𝓓'_{Γ_α}` of the chart target. Its continuous version for the normal topology is
`TauCeti.BundleTest.DensityWaveFrontSpace.densityReadingCLM`. -/
def densityReadingₗ (α : M) :
    DensityWaveFrontSpace Γ →ₗ[ℝ] TauCeti.WaveFrontSpace
      ⟨(scalarDensityChart I α).target, (scalarDensityChart I α).open_target⟩
      (chartCone I Γ α) where
  toFun u := TauCeti.WaveFrontSpace.mk (densityReading u.toDensity α)
    ((waveFrontSet_densityReading_subset_chartCone _ α).trans
      (chartCone_mono u.waveFrontSet_toDensity_subset α))
  map_add' u v := TauCeti.WaveFrontSpace.ext (by simp)
  map_smul' a u := TauCeti.WaveFrontSpace.ext (by
    ext φ
    simp [Complex.real_smul])

/-- The **normal topology** on `𝓓'_Γ`: the coarsest topology for which the readings in the
preferred charts are continuous for the normal topologies of the chart targets. -/
instance instTopologicalSpace : TopologicalSpace (DensityWaveFrontSpace Γ) :=
  .induced (LinearMap.pi fun α : M ↦ densityReadingₗ (Γ := Γ) α) inferInstance

/-- The **reading in the preferred chart** `c_α` at `α`, a continuous linear map from `𝓓'_Γ` to
the Euclidean space `𝓓'_{Γ_α}` of the chart target with its normal topology. -/
def densityReadingCLM (α : M) :
    DensityWaveFrontSpace Γ →L[ℝ] TauCeti.WaveFrontSpace
      ⟨(scalarDensityChart I α).target, (scalarDensityChart I α).open_target⟩
      (chartCone I Γ α) :=
  ⟨densityReadingₗ α, (continuous_apply α).comp
    (continuous_induced_dom (f := ⇑(LinearMap.pi fun α : M ↦ densityReadingₗ (Γ := Γ) α)))⟩

@[simp]
theorem toDistribution_densityReadingCLM (α : M) (u : DensityWaveFrontSpace Γ) :
    (densityReadingCLM α u).toDistribution = densityReading u.toDensity α :=
  TauCeti.WaveFrontSpace.toDistribution_mk _ _

/-- **Continuity into `𝓓'_Γ`** is continuity of the readings in all the preferred charts. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → DensityWaveFrontSpace Γ} :
    Continuous f ↔ ∀ α, Continuous fun x ↦ densityReadingCLM α (f x) :=
  continuous_induced_rng.trans continuous_pi_iff

/-- **Convergence in `𝓓'_Γ`** is convergence of the readings in all the preferred charts, for the
normal topologies of the chart targets. -/
theorem tendsto_nhds_iff {ι : Type*} {l : Filter ι} {f : ι → DensityWaveFrontSpace Γ}
    {u : DensityWaveFrontSpace Γ} :
    Tendsto f l (𝓝 u) ↔
      ∀ α, Tendsto (fun i ↦ densityReadingCLM α (f i)) l (𝓝 (densityReadingCLM α u)) := by
  rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
  rfl

instance : IsTopologicalAddGroup (DensityWaveFrontSpace Γ) :=
  isTopologicalAddGroup_induced (LinearMap.pi fun α : M ↦ densityReadingₗ (Γ := Γ) α)

/-- A distribution density is determined by its readings in the preferred charts
(`TauCeti.BundleTest.eq_of_forall_densityReading_eq`), so `𝓓'_Γ` is Hausdorff. -/
instance : T2Space (DensityWaveFrontSpace Γ) :=
  .of_injective_continuous (f := fun u α ↦ densityReadingCLM α u)
    (fun u v h ↦ ext (eq_of_forall_densityReading_eq fun α ↦ by
      simpa using congrArg TauCeti.WaveFrontSpace.toDistribution (congrFun h α)))
    (continuous_pi fun α ↦ (densityReadingCLM α).continuous)

/-- **Continuity into `𝓓'_Γ` is local in the charts.** A map into `𝓓'_Γ` is continuous when every
point `z` of every preferred chart target has an open neighbourhood `B` in the chart target on
which the restrictions of the readings are continuous, for the normal topology of `𝓓'` on `B` with
wave front sets in the part of `Γ_α` over `B`. -/
theorem continuous_of_forall_exists_restrictCLM {X : Type*} [TopologicalSpace X]
    {f : X → DensityWaveFrontSpace Γ}
    (h : ∀ α, ∀ z ∈ (scalarDensityChart I α).target, ∃ B : Opens E, z ∈ B ∧
      (B : Set E) ⊆ (scalarDensityChart I α).target ∧ Continuous fun x ↦
        TauCeti.WaveFrontSpace.restrictCLM (Ω' := B) (Γ' := chartCone I Γ α ∩ (B : Set E) ×ˢ univ)
          subset_rfl (densityReadingCLM α (f x))) :
    Continuous f := by
  refine continuous_iff.2 fun α ↦ ?_
  choose B hzB hB hcont using h α
  exact TauCeti.WaveFrontSpace.continuous_of_forall_restrictCLM
    (U := fun z : (scalarDensityChart I α).target ↦ B z z.property)
    (le_antisymm (iSup_le fun z ↦ hB z z.property) fun z hz ↦
      Opens.mem_iSup.2 ⟨⟨z, hz⟩, hzB z hz⟩)
    fun z ↦ hcont z z.property

/-- The inclusion `𝓓'_Γ → 𝓓'_Γ'` for `Γ ⊆ Γ'`, a continuous linear map. -/
def inclusionCLM (h : Γ ⊆ Γ') : DensityWaveFrontSpace Γ →L[ℝ] DensityWaveFrontSpace Γ' where
  toFun u := mk u.toDensity (u.waveFrontSet_toDensity_subset.trans h)
  map_add' _ _ := (rfl)
  map_smul' _ _ := (rfl)
  cont := continuous_iff.2 fun α ↦
    ((TauCeti.WaveFrontSpace.inclusionCLM (chartCone_mono h α)).restrictScalars ℝ ∘L
      densityReadingCLM α).continuous.congr fun u ↦ TauCeti.WaveFrontSpace.ext (by simp)

@[simp]
theorem toDensity_inclusionCLM (h : Γ ⊆ Γ') (u : DensityWaveFrontSpace Γ) :
    (inclusionCLM h u).toDensity = u.toDensity :=
  (rfl)

end DensityWaveFrontSpace

end TauCeti.BundleTest
