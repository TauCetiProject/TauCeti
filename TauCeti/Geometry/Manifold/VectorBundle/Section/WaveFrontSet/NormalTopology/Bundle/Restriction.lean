/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.ExtendByZero.WaveFrontSet
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.Bundle.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.Bundle.Pushforward
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.Restriction
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Gluing
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.Bundle.Pullback

/-!
# Restriction to open subsets in the normal topology

Let `V → M` be a smooth real vector bundle of finite rank over a manifold without boundary
modelled on a finite-dimensional real inner product space, let `𝕜` be a field between `ℝ` and `ℂ`,
and let `U` be an open subset of `M`. A continuous real-linear functional `T` on the tests of `V`,
with values in `𝕜`, restricts to the functional `T|_U` on the tests of `V|_U`, which pairs a test
of `V|_U` with `T` through its extension by zero (`TauCeti.BundleTest.restrictDualCLM`). The wave
front set of `T|_U` is the part `WF(T) ∩ T*U` of that of `T` over `U`
(`TauCeti.BundleTest.waveFrontSet_restrictDualCLM`). So restriction maps Hörmander's space `𝓓'_Γ`
of the functionals with wave front set in a set `Γ` of covectors
(`TauCeti.BundleTest.BundleDensityWaveFrontSpace`) to the corresponding space on `U` for
`Γ ∩ T*U`, written here as the preimage of `Γ` under `TauCeti.CotangentBundle.openInclusion`. This
file proves that

`𝓓'_Γ(M; V) →L[𝕜] 𝓓'_{Γ ∩ T*U}(U; V|_U)`, `T ↦ T|_U`,

is continuous for the normal topologies
(`TauCeti.BundleTest.BundleDensityWaveFrontSpace.restrictCLM`), and that for a closed cone `Γ` of
nonzero covectors and an open cover `(U i)` of `M` the restrictions to the `U i` determine the
normal topology of `𝓓'_Γ(M; V)`
(`TauCeti.BundleTest.BundleDensityWaveFrontSpace.isEmbedding_pi_restrictCLM`). So convergence and
continuity in the normal topology can be checked on the members of an open cover, for instance over
the domains of charts and of bundle trivializations.

The same holds for the distributional sections of `V` with values in `𝕜`, whose tests carry a
density factor (`TauCeti.BundleDistribution.BundleWaveFrontSpace F V 𝕜 Γ`). Their restriction
(`TauCeti.BundleDistribution.restrictCLM`) is continuous for the normal topologies,

`𝓓'_Γ(M; V) →L[𝕜] 𝓓'_{Γ ∩ T*U}(U; V|_U)`,

for every set `Γ` (`TauCeti.BundleDistribution.BundleWaveFrontSpace.restrictCLM`). For a closed
cone `Γ` of nonzero covectors and an open cover `(U i)` of `M`, the restrictions to the `U i` embed
`𝓓'_Γ(M; V)` in the product of the spaces for the `U i`
(`TauCeti.BundleDistribution.BundleWaveFrontSpace.isEmbedding_restrictCLM`). The image consists of
the compatible families, and compatible families glue for every `Γ`
(`TauCeti.BundleDistribution.BundleWaveFrontSpace.existsUnique_restrictCLM_eq`).

## The argument

The topology of the target is defined by the contractions `⟨T|_U, s⟩ : φ ↦ T|_U (φ s)` with the
smooth sections `s` of `V` over `U`, read in the preferred charts of `U`. Such a section need not
extend to `M`, but near each point of `U` it agrees with a smooth section `s'` of `V` over `M`. The
preferred chart of `U` at `α` is the restriction of that of `M`, so near the given point the
reading of `⟨T|_U, s⟩` is the reading of `⟨T, s'⟩`
(`TauCeti.BundleTest.restrictCLM_densityReading_smulSectionDualCLM_restrictDualCLM`), which is
continuous in `T`. Continuity is local in the charts, so this suffices.

Conversely, let `χ` be a smooth function with compact support in `U i`, equal to `1` near `x`. The
product `χ T`, extended by zero, is the pushforward of `T|_{U i}` along the inclusion of `U i` with
the cutoff `χ`, which is continuous for the normal topologies
(`TauCeti.BundleTest.BundleDensityWaveFrontSpace.cutoffPushforwardCLM`), and `T - χ T` vanishes
near `x`. So `T` depends continuously on its restrictions near every point, and continuity into
`𝓓'_Γ` is local on `M`
(`TauCeti.BundleTest.BundleDensityWaveFrontSpace.continuous_of_forall_exists_isVanishingOn_sub`).

For distributional sections, restriction is the pullback along the inclusion of `U`, so the normal
topology of `𝓓'_{Γ ∩ T*U}(U; V|_U)` is determined by the contractions with the restrictions to `U`
of the smooth sections `ε` of `V*` over `M`
(`TauCeti.BundleDistribution.BundleWaveFrontSpace.continuous_of_forall_contractCLM_dual_comp`).
Since `⟨T|_U, ε|_U⟩ = ⟨T, ε⟩|_U`
(`TauCeti.BundleDistribution.BundleWaveFrontSpace.contractCLM_restrictCLM`), continuity and locality
follow from the scalar case (`TauCeti.BundleDistribution.ScalarWaveFrontSpace.restrictCLM`,
`TauCeti.BundleDistribution.ScalarWaveFrontSpace.isInducing_restrictCLM`).

## Main declarations

* `TauCeti.BundleTest.BundleDensityWaveFrontSpace.restrictCLM`: restriction to an open subset, a
  continuous linear map for the normal topologies.
* `TauCeti.BundleTest.BundleDensityWaveFrontSpace.isEmbedding_pi_restrictCLM`: the restrictions to
  the members of an open cover embed `𝓓'_Γ` in the product of the spaces on these members.
* `TauCeti.BundleTest.BundleDensityWaveFrontSpace.continuous_iff_forall_continuous_restrictCLM`,
  `TauCeti.BundleTest.BundleDensityWaveFrontSpace.tendsto_nhds_iff_forall_restrictCLM`: continuity
  and convergence are those of the restrictions to the members of an open cover.
* `TauCeti.BundleDistribution.BundleWaveFrontSpace.restrictCLM`: restriction of distributional
  sections to an open subset, a continuous linear map for the normal topologies.
* `TauCeti.BundleDistribution.BundleWaveFrontSpace.isInducing_restrictCLM`,
  `TauCeti.BundleDistribution.BundleWaveFrontSpace.isEmbedding_restrictCLM`,
  `TauCeti.BundleDistribution.BundleWaveFrontSpace.continuous_iff_forall_continuous_restrictCLM`,
  `TauCeti.BundleDistribution.BundleWaveFrontSpace.continuous_clm_iff_forall_continuous_restrictCLM`,
  `TauCeti.BundleDistribution.BundleWaveFrontSpace.tendsto_nhds_iff_forall_restrictCLM`: the normal
  topology of distributional sections is induced by the restrictions to the members of an open
  cover, so continuity into it, continuity into continuous linear maps with values in it, and
  convergence in it are local on the cover.
* `TauCeti.BundleDistribution.BundleWaveFrontSpace.existsUnique_restrictCLM_eq`: compatible
  distributional sections over the members of an open cover glue uniquely.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distributions on manifolds and their restrictions) and §8.2 (the space
  `𝓓'_Γ` and its definition on a manifold through local coordinates).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set (with a counterexample by Semyon Alesker)*, Studia Math. 232
  (2016), arXiv:1409.7662v2, §3 (the normal topology) and Proposition 5.1 (pullbacks).
-/

public section

noncomputable section

open Bundle Filter Set Function TopologicalSpace
open scoped Manifold ContDiff Distributions Topology CompactConvergenceCLM

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

namespace BundleTest

open BundleDistribution

variable {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]

/-- On the source of the preferred chart `c_α`, the test on `M` extended from a test function `φ` on
the chart target is `φ ∘ c_α`. -/
private theorem chartTestCLM_trivial_apply (α : M)
    (φ : 𝓓(⟨(scalarDensityChart I α).target, (scalarDensityChart I α).open_target⟩, ℝ)) {x : M}
    (hx : x ∈ (scalarDensityChart I α).source) :
    (trivializationAt ℝ (Trivial M ℝ) α).chartTestCLM (scalarDensityChart I α)
      (contMDiffOn_baseSetChart _ α) (by simp)
      (TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)) φ) x =
      φ (scalarDensityChart I α x) := by
  rw [Trivialization.chartTestCLM_apply_of_mem _ _ _ _ _ hx]
  simp

omit [I.Boundaryless] [FiniteDimensional ℝ F] in
/-- The extension by zero of the test `φ s` of `V|_U` is `φ s` on `U`. -/
private theorem extendByZeroCLM_smulSectionCLM_apply {U : Opens M}
    (s : Cₛ^∞⟮I; F, (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V⟯)
    (φ : BundleTest I ℝ (Trivial U ℝ)) (x : U) :
    extendByZeroCLM (I := I) (F := F) (V := V) (smulSectionCLM s φ) x =
      φ x • (show V x from s x) :=
  (extendByZeroCLM_apply_of_mem _ x).trans (smulSectionCLM_apply (I := I) (F := F)
    (V := (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V) s φ x)

omit [FiniteDimensional ℝ F] in
/-- **Contractions of a restriction, read in a chart.** Let `s` be a smooth section of `V` over `U`
and `s'` one over `M` which agree on the part of `U` which the preferred chart of `U` at `α` reads
in `B`. On `B`, the contraction `⟨T|_U, s⟩` read in the chart of `U` is the contraction `⟨T, s'⟩`
read in the preferred chart of `M`. -/
theorem restrictCLM_densityReading_smulSectionDualCLM_restrictDualCLM {U : Opens M} (α : U)
    (T : BundleTest I F V →L_c[ℝ] 𝕜)
    (s : Cₛ^∞⟮I; F, (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V⟯) (s' : Cₛ^∞⟮I; F, V⟯)
    {B : Opens E} (hB : (B : Set E) ⊆ (scalarDensityChart I α).target)
    (hs : ∀ w ∈ B, s' ((scalarDensityChart I α).symm w) = s ((scalarDensityChart I α).symm w)) :
    (Distribution.restrictCLM (densityReading (smulSectionDualCLM s
        (restrictDualCLM (I := I) (F := F) (V := V) T)) α) : 𝓓'(B, ℂ)) =
      Distribution.restrictCLM (densityReading (smulSectionDualCLM s' T) (α : M)) := by
  have hB' : (B : Set E) ⊆ (scalarDensityChart I (α : M)).target :=
    fun w hw ↦ scalarDensityChart_opens_target_subset α (hB hw)
  ext φ
  rw [Distribution.restrictCLM_apply, Distribution.restrictCLM_apply, densityReading_def,
    densityReading_def, Trivialization.chartComponent_apply, Trivialization.chartComponent_apply,
    smulSectionDualCLM_apply, smulSectionDualCLM_apply]
  -- `restrictDualCLM_apply` is stated on the unbundled pullback, which `rw` does not see.
  erw [restrictDualCLM_apply]
  refine congrArg (fun t ↦ algebraMap 𝕜 ℂ (T t)) (BundleTest.ext fun x ↦ ?_)
  rw [smulSectionCLM_apply]
  by_cases hxU : x ∈ U
  · lift x to U using hxU
    refine (extendByZeroCLM_smulSectionCLM_apply s _ x).trans ?_
    by_cases hx : x ∈ (scalarDensityChart I α).source
    · have hx' := (mem_scalarDensityChart_opens_source_iff α).1 hx
      rw [chartTestCLM_trivial_apply α _ hx, chartTestCLM_trivial_apply (α : M) _ hx',
        TestFunction.coe_monoCLM_of_le le_rfl hB, TestFunction.coe_monoCLM_of_le le_rfl hB',
        ← scalarDensityChart_opens_apply]
      by_cases hxB : scalarDensityChart I α x ∈ B
      · have h := hs _ hxB
        rw [(scalarDensityChart I α).left_inv hx] at h
        exact congrArg _ h.symm
      · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hxB (φ.tsupport_subset h), zero_smul,
          zero_smul]
    · have hx' := mt (mem_scalarDensityChart_opens_source_iff α).2 hx
      rw [Trivialization.chartTestCLM_apply_of_notMem _ _ _ _ _ hx,
        Trivialization.chartTestCLM_apply_of_notMem _ _ _ _ _ hx', zero_smul,
        zero_smul]
  · rw [extendByZeroCLM_apply_of_notMem _ hxU]
    by_cases hx : x ∈ (scalarDensityChart I (α : M)).source
    · rw [chartTestCLM_trivial_apply (α : M) _ hx, TestFunction.coe_monoCLM_of_le le_rfl hB',
        image_eq_zero_of_notMem_tsupport (f := φ) fun h ↦
          hxU (mem_of_scalarDensityChart_mem_opens_target α hx (hB (φ.tsupport_subset h))),
        zero_smul]
    · rw [Trivialization.chartTestCLM_apply_of_notMem _ _ _ _ _ hx, zero_smul]

namespace BundleDensityWaveFrontSpace

variable [LindelofSpace M] {Γ : Set (CotangentBundle I M)}

variable (𝕜) in
/-- **Restriction to an open subset is continuous in the normal topology.** For an open subset `U`
of `M`, the restriction `T ↦ T|_U` (`TauCeti.BundleTest.restrictDualCLM`) of functionals on the
tests of `V` is a continuous linear map from `𝓓'_Γ` to the functionals on the tests of `V|_U` with
wave front set in `Γ ∩ T*U`, for the normal topologies. The set `Γ` is arbitrary. -/
def restrictCLM (U : Opens M) [LindelofSpace U] :
    BundleDensityWaveFrontSpace F V 𝕜 Γ →L[𝕜]
      BundleDensityWaveFrontSpace F ((⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V) 𝕜
        (CotangentBundle.openInclusion U ⁻¹' Γ) :=
  let A : BundleDensityWaveFrontSpace F V 𝕜 Γ →ₗ[𝕜]
      BundleDensityWaveFrontSpace F ((⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V) 𝕜
        (CotangentBundle.openInclusion U ⁻¹' Γ) :=
    { toFun u := mk (restrictDualCLM (I := I) (F := F) (V := V) u.toFunctional)
        ((waveFrontSet_restrictDualCLM u.toFunctional).trans_subset
          (preimage_mono u.waveFrontSet_toFunctional_subset))
      map_add' u v := ext (by simp only [map_add, toFunctional_mk])
      map_smul' a u := ext (by
        simp only [map_smul, toFunctional_mk, RingHom.id_apply]
        exact restrictDualCLM_smul a _) }
  ⟨A, continuous_iff.2 fun s ↦ ChartWaveFrontSpace.continuous_of_forall_exists_restrictCLM
    fun α z hz ↦ by
      -- A section `s'` of `V` on `M` which agrees with `s` near `x = c_α⁻¹ z`.
      set x := (scalarDensityChart I α).symm z
      obtain ⟨s', -, -, hs'⟩ :=
        ContMDiffSection.exists_eventuallyEq_isCompact_tsupport_subset_of_opens s
          (isCompact_singleton (x := x))
      rw [nhdsSet_singleton] at hs'
      obtain ⟨t, ht, hto, hxt⟩ := eventually_nhds_iff.1 hs'
      let B : Opens E := ⟨(scalarDensityChart I α).target ∩ (scalarDensityChart I α).symm ⁻¹' t,
        (scalarDensityChart I α).isOpen_inter_preimage_symm hto⟩
      have hB : (B : Set E) ⊆ (scalarDensityChart I α).target := inter_subset_left
      refine ⟨B, ⟨hz, hxt⟩, hB, ?_⟩
      refine ((TauCeti.WaveFrontSpace.restrictCLM (Ω' := B)
        (chartCone_inter_subset_chartCone_preimage_openInclusion α Γ hB)).continuous.comp
          ((ChartWaveFrontSpace.readingCLM (α : M)).continuous.comp
            (contractCLM s').continuous)).congr fun u ↦ TauCeti.WaveFrontSpace.ext ?_
      simp only [Function.comp_apply, TauCeti.WaveFrontSpace.toDistribution_restrictCLM,
        ChartWaveFrontSpace.toDistribution_readingCLM, densityChartReadings_read,
        toFunctional_contractCLM, A, toFunctional_mk]
      exact (restrictCLM_densityReading_smulSectionDualCLM_restrictDualCLM α u.toFunctional s s' hB
        fun w hw ↦ ht _ hw.2).symm⟩

-- Not `@[simp]`: `ContinuousMap.coe_mk` rewrites the pullback bundle in the type of the left-hand
-- side, so tagging this theorem is a `simpNF` violation.
/-- The restriction `TauCeti.BundleTest.BundleDensityWaveFrontSpace.restrictCLM` is
`TauCeti.BundleTest.restrictDualCLM`. -/
theorem toFunctional_restrictCLM (U : Opens M) [LindelofSpace U]
    (u : BundleDensityWaveFrontSpace F V 𝕜 Γ) :
    (restrictCLM 𝕜 U u).toFunctional =
      restrictDualCLM (I := I) (F := F) (V := V) u.toFunctional :=
  toFunctional_mk _ _

/-! ### The normal topology is local on an open cover -/

variable (hΓ : IsOpen (zeroSectionCompl (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) \ Γ))
  (hcone : ∀ p ∈ Γ, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ)
  (hΓ0 : ∀ p ∈ Γ, p.snd ≠ 0)

include hΓ hcone hΓ0 in
/-- For a compactly supported smooth function `χ` on `U`, there is a continuous linear map from the
functionals on the tests of `V|_U` with wave front set in `Γ ∩ T*U` to `𝓓'_Γ`, namely `T ↦ χ T`
extended by zero, which recovers a functional from its restriction to `U` on the tests supported
where `χ = 1`. It is the pushforward along the inclusion of `U` with the cutoff `χ`. -/
private theorem exists_extendCLM {U : Opens M} [LindelofSpace U] (χ : C^∞⟮I, U; ℝ⟯)
    (hχ : HasCompactSupport χ) :
    ∃ L : BundleDensityWaveFrontSpace F ((⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V) 𝕜
        (CotangentBundle.openInclusion U ⁻¹' Γ) →L[𝕜] BundleDensityWaveFrontSpace F V 𝕜 Γ,
      ∀ (u : BundleDensityWaveFrontSpace F V 𝕜 Γ) (r : BundleTest I F V),
        (∀ y, r y ≠ 0 → ∃ hy : y ∈ U, χ ⟨y, hy⟩ = 1) →
          (L (restrictCLM 𝕜 U u)).toFunctional r = u.toFunctional r := by
  let j : C^∞⟮I, U; I, M⟯ := ContMDiffMap.subtypeVal U
  let L := cutoffPushforwardCLM (V := V) (F := F) (𝕜 := 𝕜)
    (CotangentBundle.isOpen_zeroSectionCompl_diff_preimage_openInclusion U hΓ)
    (CotangentBundle.smul_mem_preimage_openInclusion U hcone)
    (CotangentBundle.snd_ne_zero_of_mem_preimage_openInclusion hΓ0) χ hχ j
  refine ⟨inclusionCLM (ContMDiffMap.covectorPushforward_subtypeVal_subset U _) ∘L L,
    fun u r hr ↦ ?_⟩
  have h1 : (L (restrictCLM 𝕜 U u)).toFunctional r =
      (restrictCLM 𝕜 U u).toFunctional (Pullback.cutoffCompCLM χ hχ j r) :=
    (DFunLike.congr_fun (toFunctional_cutoffPushforwardCLM _ _ _ χ hχ j _) r).trans
      (Pullback.cutoffPushforwardCLM_apply χ hχ j _ r)
  refine (DFunLike.congr_fun (toFunctional_inclusionCLM _ _) r).trans (h1.trans ?_)
  rw [toFunctional_restrictCLM]
  refine (restrictDualCLM_apply _ _).trans (congrArg _ (BundleTest.ext fun y ↦ ?_))
  by_cases hyU : y ∈ U
  · have hy : χ ⟨y, hyU⟩ • r y = r y := by
      by_cases hy : r y = 0
      · rw [hy, smul_zero]
      · obtain ⟨_, h⟩ := hr y hy
        rw [h, one_smul]
    exact (extendByZeroCLM_apply_of_mem _ ⟨y, hyU⟩).trans
      ((Pullback.cutoffCompCLM_apply χ hχ j r ⟨y, hyU⟩).trans hy)
  · exact (extendByZeroCLM_apply_of_notMem _ hyU).trans
      (not_not.1 fun h ↦ hyU (hr y (Ne.symm h)).1)

include hΓ hcone hΓ0 in
/-- **Continuity into `𝓓'_Γ` is local on an open cover.** Let `Γ` be a cone of nonzero covectors of
`M`, closed in the complement of the zero section, and let the open sets `U i` cover `M`. A map `f`
into `𝓓'_Γ` is continuous exactly when all the restrictions `a ↦ f a|_{U i}` are. -/
theorem continuous_iff_forall_continuous_restrictCLM {ι X : Type*} [tX : TopologicalSpace X]
    {U : ι → Opens M} [∀ i, LindelofSpace (U i)] (hU : ⨆ i, U i = ⊤)
    {f : X → BundleDensityWaveFrontSpace F V 𝕜 Γ} :
    Continuous f ↔ ∀ i, Continuous fun a ↦ restrictCLM 𝕜 (U i) (f a) := by
  refine ⟨fun hf i ↦ (restrictCLM 𝕜 (U i)).continuous.comp hf, fun hf ↦
    continuous_of_forall_exists_isVanishingOn_sub fun x ↦ ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, x ∈ U i := by simpa using hU.ge (Opens.mem_top x)
  obtain ⟨χ, hχc, hχ⟩ := (isCompact_singleton
    (x := (⟨x, hi⟩ : U i))).exists_contMDiffMap_one_nhds_hasCompactSupport I
  rw [nhdsSet_singleton] at hχ
  obtain ⟨t, ht, hto, hxt⟩ := eventually_nhds_iff.1 hχ
  obtain ⟨L, hL⟩ := exists_extendCLM (F := F) (V := V) (𝕜 := 𝕜) hΓ hcone hΓ0 χ hχc
  refine ⟨Subtype.val '' t, ((U i).isOpenEmbedding'.isOpenMap t hto).mem_nhds ⟨_, hxt, rfl⟩,
    fun a ↦ L (restrictCLM 𝕜 (U i) (f a)), L.continuous.comp (hf i),
    fun a ↦ isVanishingOn_iff.2 fun r hr ↦ ?_⟩
  refine sub_eq_zero.2 (hL (f a) r fun y hy ↦ ?_).symm
  obtain ⟨z, hz, rfl⟩ := hr (subset_closure hy)
  exact ⟨z.property, ht z hz⟩

include hΓ hcone hΓ0 in
/-- **The normal topology is local on an open cover.** Let `Γ` be a cone of nonzero covectors of
`M`, closed in the complement of the zero section, and let the open sets `U i` cover `M`. The
restrictions to the `U i` embed `𝓓'_Γ` in the product of the corresponding spaces on the `U i`: a
functional is determined by its restrictions, and the normal topology is the coarsest one for which
all the restrictions are continuous. -/
theorem isEmbedding_pi_restrictCLM {ι : Type*} {U : ι → Opens M} [∀ i, LindelofSpace (U i)]
    (hU : ⨆ i, U i = ⊤) :
    Topology.IsEmbedding fun (u : BundleDensityWaveFrontSpace F V 𝕜 Γ) i ↦
      restrictCLM 𝕜 (U i) u := by
  let Φ := fun (u : BundleDensityWaveFrontSpace F V 𝕜 Γ) i ↦ restrictCLM 𝕜 (U i) u
  refine ⟨⟨le_antisymm (continuous_iff_le_induced.1
    (continuous_pi fun i ↦ (restrictCLM 𝕜 (U i)).continuous)) ?_⟩, fun u v huv ↦ ext ?_⟩
  · exact continuous_id_iff_le.1 ((continuous_iff_forall_continuous_restrictCLM
      (tX := .induced Φ inferInstance) (f := id) hΓ hcone hΓ0 hU).2 fun i ↦
        continuous_iff_le_induced.2 (induced_compose (f := Φ) (g := fun p ↦ p i) ▸
          induced_mono (continuous_apply i).le_induced))
  · exact ext_restrictDualCLM hU fun i ↦ by
      simpa only [toFunctional_restrictCLM] using congrArg toFunctional (congrFun huv i)

include hΓ hcone hΓ0 in
/-- **Convergence in `𝓓'_Γ` is local on an open cover.** Let `Γ` be a cone of nonzero covectors of
`M`, closed in the complement of the zero section, and let the open sets `U i` cover `M`. A net
converges in `𝓓'_Γ` exactly when all its restrictions to the `U i` converge. -/
theorem tendsto_nhds_iff_forall_restrictCLM {ι κ : Type*} {U : ι → Opens M}
    [∀ i, LindelofSpace (U i)] (hU : ⨆ i, U i = ⊤) {l : Filter κ}
    {f : κ → BundleDensityWaveFrontSpace F V 𝕜 Γ} {u : BundleDensityWaveFrontSpace F V 𝕜 Γ} :
    Tendsto f l (𝓝 u) ↔
      ∀ i, Tendsto (fun a ↦ restrictCLM 𝕜 (U i) (f a)) l (𝓝 (restrictCLM 𝕜 (U i) u)) :=
  (isEmbedding_pi_restrictCLM hΓ hcone hΓ0 hU).tendsto_nhds_iff.trans tendsto_pi_nhds

end BundleDensityWaveFrontSpace

end BundleTest

namespace BundleDistribution.BundleWaveFrontSpace

open Topology
open TauCeti.DensityBundle (openHomBundle)

variable {𝕜 : Type} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]
  [LindelofSpace M] {Γ : Set (CotangentBundle I M)}

/-! ### Restriction to an open subset -/

section Restrict

variable {U : Opens M} [LindelofSpace U] {Γ' : Set (CotangentBundle I U)}
  (hΓ : CotangentBundle.openInclusion U ⁻¹' Γ ⊆ Γ')

/-- Restriction to `U` of the elements of `𝓓'_Γ(M; V)`, as a linear map. -/
private def restrictₗ : BundleWaveFrontSpace F V 𝕜 Γ →ₗ[𝕜]
    BundleWaveFrontSpace F ((⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V) 𝕜 Γ' where
  toFun u := mk (BundleDistribution.restrictCLM (I := I) (F := F) (V := V) u.toBundleDistribution)
    ((waveFrontSet_restrictCLM (U := U) u.toBundleDistribution).subset.trans
      ((preimage_mono u.waveFrontSet_toBundleDistribution_subset).trans hΓ))
  map_add' u v := ext (by simp)
  map_smul' a u := ext (by simp)

variable [MeasurableSpace E] [BorelSpace E]

/-- The contraction of `T|_U` with the restriction to `U` of a smooth section `ε` of `V*` is the
restriction to `U` of the contraction `⟨T, ε⟩`. -/
private theorem contractCLM_restrictₗ {ε : ∀ x, V x →L[ℝ] Trivial M ℝ x}
    (hε : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] Trivial M ℝ x) x (ε x)))
    (u : BundleWaveFrontSpace F V 𝕜 Γ) :
    contractCLM (V := (ContinuousMap.ofClass (ContMDiffMap.subtypeVal (n := ∞) (I := I) U)) *ᵖ V)
        (Pullback.contMDiff_dual_comp (ContMDiffMap.subtypeVal U) hε) (restrictₗ hΓ u) =
      ScalarWaveFrontSpace.restrictCLM hΓ (contractCLM hε u) := by
  refine BundleTest.ChartWaveFrontSpace.ext ((toFunctional_contractCLM _ _).trans ?_)
  simp only [ScalarWaveFrontSpace.toFunctional_restrictCLM, toFunctional_contractCLM]
  exact (congrArg _ (toBundleDistribution_mk _ _)).trans
    (mapCLM_restrictCLM (U := U) hε u.toBundleDistribution)

/-- **Restriction to an open subset** `U` is a continuous linear map from `𝓓'_Γ(M; V)` to
`𝓓'_Γ'(U; V|_U)`, for the normal topologies, for every set `Γ'` of covectors of `U` containing the
part of `Γ` over `U`. -/
def restrictCLM : BundleWaveFrontSpace F V 𝕜 Γ →L[𝕜]
    BundleWaveFrontSpace F ((⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V) 𝕜 Γ' :=
  ⟨restrictₗ hΓ, continuous_of_forall_contractCLM_dual_comp
    (f := ContMDiffMap.subtypeVal (n := ∞) (I := I) U) fun _ hε ↦
      (ScalarWaveFrontSpace.restrictCLM hΓ ∘L contractCLM hε).continuous.congr fun u ↦
        (contractCLM_restrictₗ hΓ hε u).symm⟩

-- A `↓` simp lemma: otherwise simp first rewrites the bundled inclusion inside the type of the
-- left-hand side, and the lemma no longer matches.
/-- The underlying distributional section of the restriction in `𝓓'_Γ'(U; V|_U)` is the restriction
`T|_U`. -/
@[simp↓]
theorem toBundleDistribution_restrictCLM (u : BundleWaveFrontSpace F V 𝕜 Γ) :
    (restrictCLM hΓ u).toBundleDistribution =
      BundleDistribution.restrictCLM (I := I) (F := F) (V := V) u.toBundleDistribution :=
  toBundleDistribution_mk _ _

-- Not `@[simp]`: simp rewrites the `ContinuousMap.ofClass` coercion inside the type of the
-- left-hand side.
/-- The contraction of `T|_U` with the restriction to `U` of a smooth section `ε` of `V*` is the
restriction to `U` of the contraction `⟨T, ε⟩`. -/
theorem contractCLM_restrictCLM {ε : ∀ x, V x →L[ℝ] Trivial M ℝ x}
    (hε : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] Trivial M ℝ x) x (ε x)))
    (u : BundleWaveFrontSpace F V 𝕜 Γ) :
    contractCLM (V := (ContinuousMap.ofClass (ContMDiffMap.subtypeVal (n := ∞) (I := I) U)) *ᵖ V)
        (Pullback.contMDiff_dual_comp (ContMDiffMap.subtypeVal U) hε) (restrictCLM hΓ u) =
      ScalarWaveFrontSpace.restrictCLM hΓ (contractCLM hε u) :=
  contractCLM_restrictₗ hΓ hε u

end Restrict

/-! ### Locality and gluing over an open cover -/

section Locality

variable [MeasurableSpace E] [BorelSpace E] {ι : Type*} {U : ι → Opens M}
  [∀ i, LindelofSpace (U i)] (hU : ⨆ i, U i = ⊤)
  (hΓ : IsOpen (zeroSectionCompl (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) \ Γ))
  (hcone : ∀ p ∈ Γ, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ)
  (hΓ0 : ∀ p ∈ Γ, p.snd ≠ 0)

include hU hΓ hcone hΓ0

/-- **The normal topology is induced by the restrictions to an open cover.** Let `Γ` be a cone of
nonzero covectors, closed in the complement of the zero section. The normal topology of
`𝓓'_Γ(M; V)` is the coarsest topology for which the restrictions to the members of an open cover of
`M` are continuous. -/
theorem isInducing_restrictCLM :
    IsInducing fun (u : BundleWaveFrontSpace F V 𝕜 Γ) i ↦ restrictCLM (U := U i) subset_rfl u := by
  have hΓU := ScalarWaveFrontSpace.isInducing_restrictCLM (𝕜 := 𝕜) hU hΓ hcone hΓ0
  -- The scalar statement, for the contractions with all the smooth sections of `V*`.
  have hscalar := (IsInducing.piMap fun _ ↦ hΓU).comp (isInducing_contractCLM F V 𝕜 Γ)
  -- The contraction with the restriction of `ε` to `U i`.
  let C (ε : {ε : ∀ x, V x →L[ℝ] Trivial M ℝ x // ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] Trivial M ℝ x) x (ε x))})
      (i : ι) := contractCLM (𝕜 := 𝕜) (Γ := CotangentBundle.openInclusion (U i) ⁻¹' Γ)
    (V := (ContinuousMap.ofClass (ContMDiffMap.subtypeVal (n := ∞) (I := I) (U i))) *ᵖ V)
    (Pullback.contMDiff_dual_comp (ContMDiffMap.subtypeVal (U i)) ε.property)
  refine .of_comp (g := fun v ε i ↦ C ε i (v i))
    (continuous_pi fun i ↦ (restrictCLM subset_rfl).continuous)
    (continuous_pi fun ε ↦ continuous_pi fun i ↦ (C ε i).continuous.comp (continuous_apply i)) ?_
  convert hscalar using 1
  exact funext fun u ↦ funext fun ε ↦ funext fun i ↦
    contractCLM_restrictCLM subset_rfl ε.property u

/-- **Continuity into `𝓓'_Γ(M; V)` is local on an open cover.** Let `Γ` be a cone of nonzero
covectors, closed in the complement of the zero section. A map into `𝓓'_Γ(M; V)` is continuous for
the normal topology exactly when its restrictions to the members of an open cover of `M` are. -/
theorem continuous_iff_forall_continuous_restrictCLM {X : Type*} [TopologicalSpace X]
    {f : X → BundleWaveFrontSpace F V 𝕜 Γ} :
    Continuous f ↔ ∀ i, Continuous fun x ↦ restrictCLM (U := U i) subset_rfl (f x) :=
  (isInducing_restrictCLM hU hΓ hcone hΓ0).continuous_iff.trans continuous_pi_iff

/-- **Convergence in `𝓓'_Γ(M; V)` is local on an open cover.** Let `Γ` be a cone of nonzero
covectors, closed in the complement of the zero section. A net converges in `𝓓'_Γ(M; V)` exactly
when its restrictions to the members of an open cover of `M` converge. -/
theorem tendsto_nhds_iff_forall_restrictCLM {κ : Type*} {l : Filter κ}
    {f : κ → BundleWaveFrontSpace F V 𝕜 Γ} {u : BundleWaveFrontSpace F V 𝕜 Γ} :
    Tendsto f l (𝓝 u) ↔ ∀ i, Tendsto (fun a ↦ restrictCLM (U := U i) subset_rfl (f a)) l
      (𝓝 (restrictCLM (U := U i) subset_rfl u)) :=
  (isInducing_restrictCLM hU hΓ hcone hΓ0).tendsto_nhds_iff.trans tendsto_pi_nhds

/-- **Continuity into continuous linear maps with values in `𝓓'_Γ(M; V)` is local on an open
cover.** Let `Γ` be a cone of nonzero covectors, closed in the complement of the zero section. A
family `Φ` of continuous linear maps into `𝓓'_Γ(M; V)` is continuous, for the topology of uniform
convergence on bounded sets, exactly when its compositions with the restrictions to the members of
an open cover of `M` are. -/
theorem continuous_clm_iff_forall_continuous_restrictCLM {X Z : Type*} [AddCommGroup Z]
    [Module 𝕜 Z] [TopologicalSpace Z] [TopologicalSpace X]
    {Φ : X → Z →L[𝕜] BundleWaveFrontSpace F V 𝕜 Γ} :
    Continuous Φ ↔ ∀ i, Continuous fun a ↦ (restrictCLM (U := U i) subset_rfl).comp (Φ a) :=
  ContinuousLinearMap.continuous_iff_forall_continuous_comp
    (G := fun i ↦ BundleWaveFrontSpace F
      ((⟨Subtype.val, continuous_subtypeVal⟩ : C(U i, M)) *ᵖ V) 𝕜
        (CotangentBundle.openInclusion (U i) ⁻¹' Γ))
    (L := fun i ↦ restrictCLM (U := U i) subset_rfl) (isInducing_restrictCLM hU hΓ hcone hΓ0)

/-- Let `Γ` be a cone of nonzero covectors, closed in the complement of the zero section. The
restrictions to the members of an open cover of `M` embed `𝓓'_Γ(M; V)` in the product of the spaces
of distributional sections on these open sets, for the normal topologies. The image is
described by `TauCeti.BundleDistribution.BundleWaveFrontSpace.existsUnique_restrictCLM_eq`. -/
theorem isEmbedding_restrictCLM :
    IsEmbedding fun (u : BundleWaveFrontSpace F V 𝕜 Γ) i ↦ restrictCLM (U := U i) subset_rfl u :=
  ⟨isInducing_restrictCLM hU hΓ hcone hΓ0, fun u v h ↦ ext <|
    BundleDistribution.eq_of_forall_restrictCLM_eq hU fun i ↦ by
      rw [← toBundleDistribution_restrictCLM subset_rfl,
        ← toBundleDistribution_restrictCLM subset_rfl, congrFun h i]⟩

omit hΓ hcone hΓ0 in
/-- **Gluing in `𝓓'_Γ(M; V)`.** Let the open sets `U i` cover `M`, and let `Γ` be a set of covectors
of `M`. Elements `u i` of the spaces of distributional sections over `U i` with wave front set in
the part of `Γ` over `U i`, which agree on the tests of `U i` and of `U j` extending by zero to the
same test of `M`, are the restrictions of a unique element of `𝓓'_Γ(M; V)`. -/
theorem existsUnique_restrictCLM_eq
    {u : ∀ i, BundleWaveFrontSpace F ((⟨Subtype.val, continuous_subtypeVal⟩ : C(U i, M)) *ᵖ V) 𝕜
      (CotangentBundle.openInclusion (U i) ⁻¹' Γ)}
    (hu : ∀ i j (s : BundleTest I (F →L[ℝ] ℝ) (openHomBundle (I := I) (V := V) (U := U i)))
      (s' : BundleTest I (F →L[ℝ] ℝ) (openHomBundle (I := I) (V := V) (U := U j))),
      testExtensionCLM (I := I) (F := F) (V := V) s = testExtensionCLM s' →
        (u i).toBundleDistribution s = (u j).toBundleDistribution s') :
    ∃! u₀ : BundleWaveFrontSpace F V 𝕜 Γ, ∀ i, restrictCLM subset_rfl u₀ = u i := by
  obtain ⟨T, hT, hT'⟩ := BundleDistribution.existsUnique_restrictCLM_eq hU hu
  have hTΓ : BundleTest.waveFrontSet I T ⊆ Γ :=
    waveFrontSet_subset_of_forall_waveFrontSet_restrictCLM_subset hU fun i ↦
      hT i ▸ (u i).waveFrontSet_toBundleDistribution_subset
  refine ⟨mk T hTΓ, fun i ↦ ext ?_, fun v hv ↦ ext ?_⟩
  · rw [toBundleDistribution_restrictCLM, toBundleDistribution_mk, hT i]
  · rw [toBundleDistribution_mk]
    exact hT' _ fun i ↦ by rw [← hv i, toBundleDistribution_restrictCLM]

end Locality

end BundleDistribution.BundleWaveFrontSpace

end TauCeti
