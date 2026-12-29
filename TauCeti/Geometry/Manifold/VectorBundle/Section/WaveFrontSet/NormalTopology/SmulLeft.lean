/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Distribution.Restriction
import TauCeti.Analysis.Distribution.SmulLeft

/-!
# Smooth multiples in `𝓓'_Γ(M)`, and locality of continuity on the manifold

Let `M` be a manifold without boundary modelled on a finite-dimensional real inner product space,
and `Γ` a set of covectors of `M`. Multiplying a scalar distribution by a smooth function `g` does
not enlarge its wave front set, so it acts on Hörmander's space `𝓓'_Γ(M)` of the scalar
distributions with values in a field `𝕜` between `ℝ` and `ℂ`
(`TauCeti.BundleDistribution.ScalarWaveFrontSpace`); this action is continuous for the normal
topology (`TauCeti.BundleDistribution.ScalarWaveFrontSpace.smulLeftCLM`). In a chart, the reading of
`g T` is the reading of `T` multiplied by `g` read in the chart, which near any point of the chart
target agrees with a smooth function on the whole model space, so continuity follows from that of
the Euclidean multiplication (`TauCeti.WaveFrontSpace.smulLeftCLM`).

With it, continuity into `𝓓'_Γ(M)` is a local property on `M`
(`TauCeti.BundleDistribution.ScalarWaveFrontSpace.continuous_of_forall_continuous_smulLeftCLM`): a
map `f` into `𝓓'_Γ(M)` is continuous as soon as every point of `M` has a smooth function `ρ`, equal
to `1` near it, for which `a ↦ ρ f(a)` is continuous. This is how operations on distributions that
are only described locally, for instance in local frames of a vector bundle, are shown to be
continuous for the normal topology. Equivalently, if `ρ x` is a smooth function equal to `1` near
`x`, for every `x`, the normal topology is the coarsest one making all the multiplications by the
`ρ x` continuous (`TauCeti.BundleDistribution.ScalarWaveFrontSpace.isInducing_smulLeftCLM`). So
continuity of continuous linear maps into `𝓓'_Γ(M)`, for the topology of uniform convergence on
bounded sets, is local on `M` as well
(`TauCeti.BundleDistribution.ScalarWaveFrontSpace.continuous_clm_of_forall_continuous_smulLeftCLM`);
this is how hypocontinuity of locally described bilinear operations is proved.

## Main declarations

* `TauCeti.BundleDistribution.ScalarWaveFrontSpace.smulLeftCLM`: multiplication by a smooth
  function, a continuous `𝕜`-linear map `𝓓'_Γ(M) → 𝓓'_Γ(M)`.
* `TauCeti.BundleDistribution.ScalarWaveFrontSpace.continuous_of_forall_continuous_smulLeftCLM`:
  continuity into `𝓓'_Γ(M)` is local on `M`.
* `TauCeti.BundleDistribution.ScalarWaveFrontSpace.isInducing_smulLeftCLM`: the normal topology is
  induced by multiplications by smooth functions equal to `1` near the points of `M`.
* `TauCeti.BundleDistribution.ScalarWaveFrontSpace.continuous_clm_of_forall_continuous_smulLeftCLM`:
  continuity into continuous linear maps with values in `𝓓'_Γ(M)` is local on `M`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §8.2 (the space `𝓓'_Γ` and its definition on a manifold through local
  coordinates).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set (with a counterexample by Semyon Alesker)*, Studia Math. 232
  (2016), arXiv:1409.7662v2, §3 (the normal topology).
-/

public section

noncomputable section

open Bundle Filter Set Function TopologicalSpace Topology
open scoped Manifold ContDiff Distributions Topology

namespace TauCeti.BundleDistribution.ScalarWaveFrontSpace

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {𝕜 : Type} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]
  {Γ : Set (CotangentBundle I M)}

/-- Near each point `z` of the target of the preferred chart at `α`, the reading of a smooth
multiple `g T` is the reading of `T` multiplied by one smooth function `g'` on the whole model
space, the same for every `T`. -/
private theorem exists_restrictCLM_chartReading_smulLeftDualCLM (g : C^∞⟮I, M; ℝ⟯) (α : M)
    {z : E} (hz : z ∈ (scalarDensityChart I α).target) :
    ∃ (B : Opens E) (_ : z ∈ B) (_ : (B : Set E) ⊆ (scalarDensityChart I α).target)
      (g' : E → ℝ) (_ : ContDiff ℝ ∞ g'), ∀ T : BundleDistribution I M ℝ (Trivial M ℝ) 𝕜,
        (Distribution.restrictCLM (chartReading (BundleTest.smulLeftDualCLM g T) α) :
          𝓓'(B, ℂ)) =
          Distribution.restrictCLM (Distribution.smulLeftCLM _ _ _ g' (T.chartReading α)) := by
  have hg := g.contDiffOn_comp_scalarDensityChart_symm α
  -- A smooth function on the model space agreeing with `g ∘ c_α⁻¹` near `z`.
  obtain ⟨g', hg', -, hgg'⟩ := hg.exists_contDiff_eventuallyEq_of_finiteDimensional (n := ⊤)
    ((scalarDensityChart I α).open_target.mem_nhds hz)
  obtain ⟨t, ht, hto, hzt⟩ := eventually_nhds_iff.1 hgg'
  let B : Opens E := ⟨t ∩ (scalarDensityChart I α).target,
    hto.inter (scalarDensityChart I α).open_target⟩
  have hB : B ≤ ⟨(scalarDensityChart I α).target, (scalarDensityChart I α).open_target⟩ :=
    fun _ hy ↦ hy.2
  refine ⟨B, ⟨hzt, hz⟩, inter_subset_right, g', hg', fun T ↦ ?_⟩
  rw [chartReading_smulLeftDualCLM, Distribution.restrictCLM_smulLeftCLMOfContDiffOn _ hB,
    Distribution.restrictCLM_smulLeftCLM, ← Distribution.smulLeftCLMOfContDiffOn_eq_smulLeftCLM hg',
    Distribution.smulLeftCLMOfContDiffOn_congr (Ω := B) _ hg'.contDiffOn
      fun y (hy : y ∈ (B : Set E)) ↦ (ht y hy.1).symm]

/-- Multiplication by a smooth function on `𝓓'_Γ(M)`, as a linear map. -/
private def smulLeftₗ (g : C^∞⟮I, M; ℝ⟯) :
    ScalarWaveFrontSpace 𝕜 Γ →ₗ[𝕜] ScalarWaveFrontSpace 𝕜 Γ where
  toFun u := BundleTest.ChartWaveFrontSpace.mk (BundleTest.smulLeftDualCLM g u.toFunctional)
    ((BundleTest.waveFrontSet_smulLeftDualCLM_subset g _).trans
      (inter_subset_left.trans u.waveFrontSet_toFunctional_subset))
  map_add' u v := BundleTest.ChartWaveFrontSpace.ext (by simp)
  map_smul' a u := BundleTest.ChartWaveFrontSpace.ext (DFunLike.ext _ _ fun _ ↦ by simp)

/-- **Multiplication by a smooth function** `g` on Hörmander's space `𝓓'_Γ(M)`, a continuous linear
map for the normal topology: `WF(g T) ⊆ WF(T)`, and in each chart the reading of `g T` is, near
each point, the reading of `T` multiplied by a smooth function. It is linear over the field of
values `𝕜`. -/
def smulLeftCLM (g : C^∞⟮I, M; ℝ⟯) : ScalarWaveFrontSpace 𝕜 Γ →L[𝕜] ScalarWaveFrontSpace 𝕜 Γ :=
  ⟨smulLeftₗ g, BundleTest.ChartWaveFrontSpace.continuous_of_forall_exists_restrictCLM
    fun α z hz ↦ by
    obtain ⟨B, hzB, hB, g', hg', hformula⟩ :=
      exists_restrictCLM_chartReading_smulLeftDualCLM (𝕜 := 𝕜) g α hz
    refine ⟨B, hzB, hB, ?_⟩
    refine (((TauCeti.WaveFrontSpace.restrictCLM (Ω' := B)
        (Γ' := chartCone I Γ α ∩ (B : Set E) ×ˢ univ) subset_rfl ∘L
          TauCeti.WaveFrontSpace.smulLeftCLM hg' inter_subset_left).restrictScalars ℝ ∘L
        BundleTest.ChartWaveFrontSpace.readingCLM
          (R := scalarChartReadings I 𝕜) α).continuous).congr
      fun u ↦ TauCeti.WaveFrontSpace.ext ?_
    simp only [smulLeftₗ, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_restrictScalars',
      Function.comp_apply, TauCeti.WaveFrontSpace.toDistribution_restrictCLM,
      TauCeti.WaveFrontSpace.toDistribution_smulLeftCLM,
      BundleTest.ChartWaveFrontSpace.toDistribution_readingCLM, scalarChartReadings_read]
    exact (hformula _).symm⟩

@[simp]
theorem toFunctional_smulLeftCLM (g : C^∞⟮I, M; ℝ⟯) (u : ScalarWaveFrontSpace 𝕜 Γ) :
    (smulLeftCLM g u).toFunctional = BundleTest.smulLeftDualCLM g u.toFunctional :=
  (rfl)

/-- **Continuity into `𝓓'_Γ(M)` is local on `M`.** A map `f` into `𝓓'_Γ(M)` is continuous when
every point of `M` has a smooth function `ρ`, equal to `1` near it, such that `a ↦ ρ f(a)` is
continuous. -/
theorem continuous_of_forall_continuous_smulLeftCLM {X : Type*} [tX : TopologicalSpace X]
    {f : X → ScalarWaveFrontSpace 𝕜 Γ}
    (h : ∀ x : M, ∃ ρ : C^∞⟮I, M; ℝ⟯, ρ =ᶠ[𝓝 x] 1 ∧ Continuous fun a ↦ smulLeftCLM ρ (f a)) :
    Continuous f := by
  refine BundleTest.ChartWaveFrontSpace.continuous_of_forall_exists_restrictCLM fun α z hz ↦ ?_
  obtain ⟨ρ, hρ, hcont⟩ := h ((scalarDensityChart I α).symm z)
  obtain ⟨s, hs, hso, hzs⟩ := eventually_nhds_iff.1 hρ
  -- On the part `B` of the chart target where `ρ ∘ c_α⁻¹ = 1`, the readings of `f a` and `ρ f(a)`
  -- agree.
  let B : Opens E := ⟨(scalarDensityChart I α).target ∩ (scalarDensityChart I α).symm ⁻¹' s,
    (scalarDensityChart I α).isOpen_inter_preimage_symm hso⟩
  have hB : B ≤ ⟨(scalarDensityChart I α).target, (scalarDensityChart I α).open_target⟩ :=
    fun _ hy ↦ hy.1
  refine ⟨B, ⟨hz, hzs⟩, inter_subset_left, ?_⟩
  refine (((TauCeti.WaveFrontSpace.restrictCLM (Ω' := B)
      (Γ' := chartCone I Γ α ∩ (B : Set E) ×ˢ univ) subset_rfl).restrictScalars ℝ ∘L
        BundleTest.ChartWaveFrontSpace.readingCLM α).continuous.comp hcont).congr
    fun a ↦ TauCeti.WaveFrontSpace.ext ?_
  simp only [ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_restrictScalars',
    Function.comp_apply, TauCeti.WaveFrontSpace.toDistribution_restrictCLM,
    BundleTest.ChartWaveFrontSpace.toDistribution_readingCLM, scalarChartReadings_read,
    toFunctional_smulLeftCLM,
    chartReading_smulLeftDualCLM, Distribution.restrictCLM_smulLeftCLMOfContDiffOn _ hB]
  rw [Distribution.smulLeftCLMOfContDiffOn_congr (Ω := B) _ (contDiffOn_const (c := (1 : ℝ)))
      fun y (hy : y ∈ (B : Set E)) ↦ hs _ hy.2,
    Distribution.smulLeftCLMOfContDiffOn_eq_smulLeftCLM contDiff_const,
    Distribution.smulLeftCLM_const, one_smul]

/-- **The normal topology of `𝓓'_Γ(M)` is local on `M`.** If `ρ x` is a smooth function equal to `1`
near `x`, for every point `x` of `M`, then the normal topology of `𝓓'_Γ(M)` is the coarsest topology
for which all the multiplications by the `ρ x` are continuous. -/
theorem isInducing_smulLeftCLM {ρ : M → C^∞⟮I, M; ℝ⟯} (hρ : ∀ x, ρ x =ᶠ[𝓝 x] 1) :
    IsInducing fun (u : ScalarWaveFrontSpace 𝕜 Γ) x ↦ smulLeftCLM (ρ x) u := by
  refine ⟨le_antisymm (continuous_iff_le_induced.1
    (continuous_pi fun x ↦ (smulLeftCLM (ρ x)).continuous)) ?_⟩
  -- The identity is continuous from the topology induced by the multiplications, by locality.
  -- The induced topology is passed by name, since the domain and the codomain of the identity
  -- are the same type with different topologies.
  let Φ : ScalarWaveFrontSpace 𝕜 Γ → M → ScalarWaveFrontSpace 𝕜 Γ := fun u x ↦ smulLeftCLM (ρ x) u
  exact continuous_id_iff_le.1 (continuous_of_forall_continuous_smulLeftCLM
    (tX := .induced Φ inferInstance) (f := id) fun x ↦ ⟨ρ x, hρ x,
      continuous_iff_le_induced.2 (induced_compose (f := Φ) (g := fun p ↦ p x) ▸
        induced_mono (continuous_apply x).le_induced)⟩)

/-- **Continuity into continuous linear maps with values in `𝓓'_Γ(M)` is local on `M`.** A family
`Φ` of continuous linear maps into `𝓓'_Γ(M)` is continuous, for the topology of uniform convergence
on bounded sets, as soon as every point of `M` has a smooth function `ρ`, equal to `1` near it, for
which `a ↦ ρ Φ(a)` is continuous. -/
theorem continuous_clm_of_forall_continuous_smulLeftCLM {D X : Type*} [AddCommGroup D]
    [Module 𝕜 D] [TopologicalSpace D] [TopologicalSpace X]
    {Φ : X → D →L[𝕜] ScalarWaveFrontSpace 𝕜 Γ}
    (h : ∀ x : M, ∃ ρ : C^∞⟮I, M; ℝ⟯, ρ =ᶠ[𝓝 x] 1 ∧
      Continuous fun a ↦ (smulLeftCLM ρ).comp (Φ a)) :
    Continuous Φ := by
  choose ρ hρ hcont using h
  exact (ContinuousLinearMap.continuous_iff_forall_continuous_comp
    (isInducing_smulLeftCLM hρ)).2 hcont

end TauCeti.BundleDistribution.ScalarWaveFrontSpace
