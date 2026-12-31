/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.NormalTopology
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Pullback
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Pi.Inducing
import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.ModelSpace

/-!
# Distributions on a manifold with wave front set in a cone, and their normal topology

Let `M` be a manifold without boundary modelled on a finite-dimensional real inner product space
`E`, and let `Γ` be a set of covectors of `M`, typically a closed cone of nonzero covectors. This
file defines Hörmander's space `𝓓'_Γ` of the continuous real-linear functionals `T` on the bundle
tests `TauCeti.BundleTest I F V`, with values in a field `𝕜` between `ℝ` and `ℂ`, whose wave front
set lies in `Γ`, with its *normal topology*, and specializes it to the space `𝓓'_Γ(M)` of the
scalar distributions on `M` with values in `𝕜`
(`TauCeti.BundleDistribution.ScalarWaveFrontSpace 𝕜 Γ`).

The topology is read in charts. The set `Γ` is read in the preferred chart `c_α` at each point `α`
as the set `Γ_α` of the pairs `(c_α y, ξ ∘ D(c_α⁻¹)(c_α y))` for the covectors `ξ ∈ Γ` at points `y`
of the chart domain (`TauCeti.BundleDistribution.chartCone`), a covector of `E` being identified
with a vector through the inner product. When `Γ` is a closed cone of nonzero covectors, `Γ_α` is a
closed cone of nonzero vectors over the chart target
(`TauCeti.BundleDistribution.isOpen_diff_chartCone`). A functional `T` is read in `c_α` as a complex
distribution `T_α` on the chart target, through readings (`TauCeti.BundleTest.ChartReadings`) which
are linear over `𝕜`, read the wave front set of `T` into `Γ_α`, and determine `T`. So `T_α` lies in
the Euclidean space `𝓓'_{Γ_α}(c_α(dom c_α))` with its normal topology (`TauCeti.WaveFrontSpace`)
when the wave front set of `T` lies in `Γ`. The normal topology of `𝓓'_Γ`
(`TauCeti.BundleTest.ChartWaveFrontSpace`) is the coarsest topology making all these readings
continuous (`TauCeti.BundleTest.ChartWaveFrontSpace.readingCLM`): a net converges in `𝓓'_Γ` exactly
when its readings converge in the normal topologies of the charts
(`TauCeti.BundleTest.ChartWaveFrontSpace.tendsto_nhds_iff`). This is how Hörmander transfers `𝓓'_Γ`
to manifolds. It makes `𝓓'_Γ` a Hausdorff topological vector space over `𝕜`, since a functional is
determined by its readings. The topology is induced by the readings in all the preferred charts
together (`TauCeti.BundleTest.ChartWaveFrontSpace.isInducing_pi_readingCLM`), so the topology of
bounded convergence of continuous linear maps into `𝓓'_Γ` is induced by composing with them
(`ContinuousLinearMap.isInducing_postcomp`): a family of such maps is continuous exactly when its
compositions with all the readings are
(`TauCeti.BundleTest.ChartWaveFrontSpace.continuous_clm_iff`). A scalar distribution is read as its
chart reading (`TauCeti.BundleDistribution.chartReading`,
`TauCeti.BundleDistribution.scalarChartReadings`), whose wave front set lies in `Γ_α`
(`TauCeti.BundleDistribution.waveFrontSet_chartReading_subset_chartCone`).

Continuity into `𝓓'_Γ` is local: a map into `𝓓'_Γ` is continuous as soon as, near each point of
each chart target, the restrictions of its readings are continuous
(`TauCeti.BundleTest.ChartWaveFrontSpace.continuous_of_forall_exists_restrictCLM`). This rests on
the corresponding Euclidean statement, that a map into `𝓓'_Γ(Ω)` is continuous when its
restrictions to the members of an open cover of `Ω` are
(`TauCeti.WaveFrontSpace.continuous_of_forall_restrictCLM`). It is the form in which the
operations of microlocal analysis on a manifold, defined chart by chart from their Euclidean
versions and continuous in the Euclidean normal topologies, such as the pullback along smooth
maps, are shown to be continuous on `𝓓'_Γ`: near a point of a chart target, the reading of the
result is a Euclidean operation applied to readings of the arguments.

## Main declarations

* `TauCeti.BundleDistribution.isOpen_diff_chartCone`,
  `TauCeti.BundleDistribution.smul_mem_chartCone`,
  `TauCeti.BundleDistribution.ne_zero_of_mem_chartCone`: the reading of a closed cone of nonzero
  covectors is a closed cone of nonzero vectors.
* `TauCeti.BundleDistribution.continuousOn_chartReadingCovector`: reading the covectors over the
  domain of a chart in that chart is continuous.
* `TauCeti.BundleDistribution.isOpen_diff_of_isOpen_diff_chartCone`: a set of covectors whose
  readings in the charts are closed is closed.
* `TauCeti.BundleTest.ChartReadings`: readings of functionals in the preferred charts.
* `TauCeti.BundleTest.ChartWaveFrontSpace`: the space `𝓓'_Γ` with the normal topology defined by
  such readings.
* `TauCeti.BundleTest.ChartWaveFrontSpace.equivWaveFrontSubmodule`,
  `TauCeti.BundleTest.ChartWaveFrontSpace.toFunctionalₗ`: `𝓓'_Γ` is linearly equivalent to the
  submodule of the functionals with wave front set in `Γ`.
* `TauCeti.BundleTest.ChartWaveFrontSpace.readingCLM`: the reading in the preferred chart at `α`,
  a continuous linear map `𝓓'_Γ → 𝓓'_{Γ_α}(c_α(dom c_α))`.
* `TauCeti.BundleTest.ChartWaveFrontSpace.isInducing_pi_readingCLM`,
  `TauCeti.BundleTest.ChartWaveFrontSpace.continuous_iff`,
  `TauCeti.BundleTest.ChartWaveFrontSpace.tendsto_nhds_iff`: the topology, continuity and
  convergence are read in the charts.
* `TauCeti.BundleTest.ChartWaveFrontSpace.continuous_clm_iff`,
  `TauCeti.BundleTest.ChartWaveFrontSpace.continuous_clm_iff_restrictScalars`: continuity into the
  continuous linear maps with values in `𝓓'_Γ`, over `ℝ` and over `𝕜`, is read in the charts.
* `TauCeti.BundleTest.ChartWaveFrontSpace.continuous_of_forall_exists_restrictCLM`: continuity
  into `𝓓'_Γ` is local in the charts.
* `TauCeti.BundleTest.ChartWaveFrontSpace.inclusionCLM`: the inclusion `𝓓'_Γ → 𝓓'_Γ'` for
  `Γ ⊆ Γ'`.
* `TauCeti.BundleTest.ChartWaveFrontSpace.supportedIn`: the members of `𝓓'_Γ` supported in a
  set.
* `TauCeti.BundleDistribution.ScalarWaveFrontSpace`: the space `𝓓'_Γ(M)` of scalar distributions
  with its normal topology.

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

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

namespace TauCeti.BundleDistribution

/-- Being `0` or a covector of a cone `Γ` at `x` is preserved by positive scaling. -/
theorem smul_eq_zero_or_mem {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {Γ : Set (CotangentBundle I M)}
    (hcone : ∀ p ∈ Γ, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ) {x : M}
    {a : TangentSpace I x →L[ℝ] ℝ} (h : a = 0 ∨ TotalSpace.mk x a ∈ Γ) {t : ℝ} (ht : 0 < t) :
    t • a = 0 ∨ TotalSpace.mk x (t • a) ∈ Γ :=
  h.imp (fun h ↦ by rw [h, smul_zero]) fun h ↦ hcone _ h t ht

/-! ### Covectors read in a chart -/

section ChartCone

omit [T2Space M] in
/-- The reading of a cone of covectors is a cone. -/
theorem smul_mem_chartCone {Γ : Set (CotangentBundle I M)}
    (hcone : ∀ p ∈ Γ, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ) {α : M} {q : E × E}
    (hq : q ∈ chartCone I Γ α) {t : ℝ} (ht : 0 < t) : (q.1, t • q.2) ∈ chartCone I Γ α := by
  obtain ⟨p, hp, hps, rfl⟩ := mem_chartCone_iff.1 hq
  exact mem_chartCone_iff.2 ⟨_, hcone p hp t ht, hps, Prod.ext rfl (readCovector_smul _ _ _ _)⟩

omit [T2Space M] in
/-- The reading of a set of nonzero covectors consists of nonzero vectors. -/
theorem ne_zero_of_mem_chartCone {Γ : Set (CotangentBundle I M)} (hΓ0 : ∀ p ∈ Γ, p.snd ≠ 0)
    {α : M} {q : E × E} (hq : q ∈ chartCone I Γ α) : q.2 ≠ 0 := by
  obtain ⟨p, hp, hps, rfl⟩ := mem_chartCone_iff.1 hq
  exact fun h0 ↦ hΓ0 p hp ((readCovector_eq_zero_iff hps).1 h0)

omit [T2Space M] in
/-- **The reading of a closed set of covectors is closed.** If `Γ` is closed in the complement of
the zero section of the cotangent bundle, then its reading in the preferred chart at `α` is closed
in `c_α(dom c_α) × (E \ {0})`. -/
theorem isOpen_diff_chartCone {Γ : Set (CotangentBundle I M)}
    (hΓ : IsOpen (zeroSectionCompl (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) \ Γ))
    (α : M) : IsOpen (((scalarDensityChart I α).target ×ˢ {0}ᶜ) \ chartCone I Γ α) := by
  have hc := mdifferentiable_scalarDensityChart (I := I) α
  refine isOpen_iff_mem_nhds.2 fun q ⟨⟨hz₀, hζ₀⟩, hnot⟩ ↦ ?_
  -- Write `q = (c y₀, ζ₀)`.
  obtain ⟨y₀, hy₀, hqy⟩ : ∃ y ∈ (scalarDensityChart I α).source, scalarDensityChart I α y = q.1 :=
    ⟨_, (scalarDensityChart I α).map_target hz₀, (scalarDensityChart I α).right_inv hz₀⟩
  -- The covector `ξ` at `y₀` read as `q.2` lies in the open set `O = T*M \ (0 ∪ Γ)`.
  obtain ⟨ξ, hξ⟩ := readCovector_surjective hy₀ q.2
  have hξ' : ξ ∘L mfderiv 𝓘(ℝ, E) I (scalarDensityChart I α).symm (scalarDensityChart I α y₀) =
      toDual ℝ E q.2 :=
    (toDual ℝ E).symm_apply_eq.1 ((readCovector_def _ _ _).symm.trans hξ)
  have hread : (scalarDensityChart I α y₀, readCovector I α y₀ ξ) = q :=
    Prod.ext hqy hξ
  have hmem : (TotalSpace.mk' (E →L[ℝ] ℝ) y₀ ξ : CotangentBundle I M) ∈
      zeroSectionCompl (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) \ Γ := by
    refine ⟨mem_zeroSectionCompl.2 fun h0 ↦ hζ₀ ?_, fun hΓξ ↦ hnot (mem_chartCone_iff.2
      ⟨_, hΓξ, hy₀, hread⟩)⟩
    have h0' : ξ = 0 := h0
    refine (toDual ℝ E).map_eq_zero_iff.1 (hξ'.symm.trans ?_)
    rw [h0']
    exact ContinuousLinearMap.zero_comp _
  have hcx : ContMDiffAt I 𝓘(ℝ, E) 1 (scalarDensityChart I α) y₀ :=
    ((contMDiffOn_baseSetChart (n := ∞) _ α).contMDiffAt
      ((scalarDensityChart I α).open_source.mem_nhds hy₀)).of_le (by simp)
  have h := CotangentBundle.eventually_mk_symm_comp_mfderiv_of_eventually hc hy₀ hcx
    (hΓ.mem_nhds hmem)
  -- Pass from covectors of `E` to vectors through the inner product.
  have hφ : Tendsto (fun w : E × E ↦ (w.1, toDual ℝ E w.2)) (𝓝 q)
      (𝓝 (scalarDensityChart I α y₀, ξ ∘L mfderiv 𝓘(ℝ, E) I (scalarDensityChart I α).symm
        (scalarDensityChart I α y₀))) :=
    (continuous_fst.prodMk ((toDual ℝ E).continuous.comp continuous_snd)).tendsto' _ _
      (Prod.ext hqy.symm hξ'.symm)
  filter_upwards [hφ.eventually h, (isOpen_compl_singleton.preimage continuous_snd).mem_nhds
    hζ₀] with ⟨z, ζ⟩ ⟨hzt, hO⟩ hζ
  refine ⟨⟨hzt, hζ⟩, fun hmem' ↦ hO.2 ?_⟩
  -- A covector of `Γ` read as `(z, ζ)` is the covector `ζ ∘ D c(c⁻¹ z)` at `c⁻¹ z`.
  obtain ⟨⟨y, η⟩, hp, hys, hpq⟩ := mem_chartCone_iff.1 hmem'
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hpq
  have hpull : (TotalSpace.mk' (E →L[ℝ] ℝ) ((scalarDensityChart I α).symm
      (scalarDensityChart I α y)) (toDual ℝ E (readCovector I α y η) ∘L
          mfderiv I 𝓘(ℝ, E) (scalarDensityChart I α) ((scalarDensityChart I α).symm
            (scalarDensityChart I α y))) : CotangentBundle I M) = ⟨y, η⟩ := by
    rw [readCovector_def, LinearIsometryEquiv.apply_symm_apply,
      (scalarDensityChart I α).left_inv hys]
    congr 1
    ext v
    exact congr_arg η congr($(hc.symm_comp_deriv hys) v)
  simpa only [hpull] using hp

omit [T2Space M] in
/-- **The reading of covectors in a chart is continuous** on the covectors over the chart
domain. -/
theorem continuousOn_chartReadingCovector (α : M) :
    ContinuousOn (chartReadingCovector I α) {p | p.proj ∈ (scalarDensityChart I α).source} := by
  set c := scalarDensityChart I α
  refine continuousOn_iff_continuous_domRestrict.2 (continuous_iff_continuousAt.2 fun z ↦ ?_)
  have hg : ContinuousAt (fun z : {p : CotangentBundle I M // p.proj ∈ c.source} ↦
      c z.val.proj) z :=
    ContinuousAt.comp (g := c) (f := fun z : {p : CotangentBundle I M // p.proj ∈ c.source} ↦
      z.val.proj) (c.continuousAt z.property)
      ((FiberBundle.continuous_proj _ _).comp continuous_subtypeVal).continuousAt
  have hf : ContMDiffAt 𝓘(ℝ, E) I 1 c.symm (c z.val.proj) :=
    ((contMDiffOn_baseSetChart_symm (I := I) (n := ∞) _ α).contMDiffAt
      (c.open_target.mem_nhds (c.map_source z.property))).of_le (by simp)
  -- On the chart domain a covector `p` lies over `c⁻¹ (c p.proj)`, so its pullback along `c⁻¹`
  -- depends continuously on `p`.
  have hcov := CotangentBundle.continuousAt_mk_comp_mfderiv (Ψ := Subtype.val)
    (g := fun z : {p : CotangentBundle I M // p.proj ∈ c.source} ↦ c z.val.proj) (f := c.symm)
    (fun z ↦ (c.left_inv z.property).symm) continuous_subtypeVal.continuousAt hg hf
  -- Read the pulled-back covector of `E` through `T*E ≃ E × E*`.
  have hsnd : ContinuousAt (fun z : {p : CotangentBundle I M // p.proj ∈ c.source} ↦
      readCovector I α z.val.proj z.val.snd) z := by
    have h := (toDual ℝ E).symm.continuous.continuousAt.comp
      ((continuous_snd.comp (CotangentBundle.modelSpaceDiffeomorph E).continuous).continuousAt.comp
        hcov)
    simp only [Function.comp_def, CotangentBundle.modelSpaceDiffeomorph_apply] at h
    simp only [readCovector_def]
    exact h
  exact (hg.prodMk hsnd).congr (.of_forall fun _ ↦ (chartReadingCovector_apply _ _).symm)

omit [T2Space M] in
/-- **Closedness of a set of covectors is read in the charts.** If the reading of `Γ` in the
preferred chart at every point `α` is closed in `c_α(dom c_α) × (E \ {0})`, then `Γ` is closed in
the complement of the zero section of the cotangent bundle. This is the converse of
`TauCeti.BundleDistribution.isOpen_diff_chartCone`. -/
theorem isOpen_diff_of_isOpen_diff_chartCone {Γ : Set (CotangentBundle I M)}
    (hΓ : ∀ α, IsOpen (((scalarDensityChart I α).target ×ˢ {0}ᶜ) \ chartCone I Γ α)) :
    IsOpen (zeroSectionCompl (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) \ Γ) := by
  refine isOpen_iff_mem_nhds.2 fun p₀ ⟨hp₀, hp₀C⟩ ↦ ?_
  -- Read the covectors near `p₀` in the preferred chart at `p₀.proj`.
  set c := scalarDensityChart I p₀.proj
  have hs : IsOpen {p : CotangentBundle I M | p.proj ∈ c.source} :=
    c.open_source.preimage (FiberBundle.continuous_proj _ _)
  have hp₀s : p₀.proj ∈ c.source := mem_baseSetChart_source _ p₀.proj
  have hmem (p : CotangentBundle I M) (hps : p.proj ∈ c.source) (hp : p.snd ≠ 0) (hpC : p ∉ Γ) :
      chartReadingCovector I p₀.proj p ∈ (c.target ×ˢ {0}ᶜ) \ chartCone I Γ p₀.proj := by
    rw [chartReadingCovector_apply]
    exact ⟨⟨c.map_source hps, mt (readCovector_eq_zero_iff hps).1 hp⟩, fun h ↦ hpC (by
      obtain ⟨ξ, hξ, hread⟩ := exists_of_mem_chartCone_of_mem_source hps h
      rwa [readCovector_injective hps hread] at hξ)⟩
  filter_upwards [hs.mem_nhds hp₀s, ((continuousOn_chartReadingCovector p₀.proj).continuousAt
    (hs.mem_nhds hp₀s)).preimage_mem_nhds
      ((hΓ p₀.proj).mem_nhds (hmem p₀ hp₀s (mem_zeroSectionCompl.1 hp₀) hp₀C))]
    with p hps hp
  rw [Set.mem_preimage, chartReadingCovector_apply] at hp
  exact ⟨mem_zeroSectionCompl.2 fun h0 ↦ hp.1.2 ((readCovector_eq_zero_iff hps).2 h0),
    fun hpC ↦ hp.2 (mem_chartCone_iff.2 ⟨p, hpC, hps, rfl⟩)⟩

end ChartCone

end TauCeti.BundleDistribution

/-! ### Spaces of functionals read in the preferred charts -/

namespace TauCeti.BundleTest

open BundleDistribution

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]

variable (I F V 𝕜) in
/-- **Readings in the preferred charts** of the continuous real-linear functionals `T` on the bundle
tests `TauCeti.BundleTest I F V` with values in a field `𝕜` between `ℝ` and `ℂ`: for each point
`α`, a `𝕜`-linear map `T ↦ T_α` to the complex distributions on the target of the preferred chart
`c_α` at `α`, such that the wave front set of `T_α` lies in the reading `Γ_α` of that of `T`
(`TauCeti.BundleDistribution.chartCone`), and such that a functional is determined by its readings.
They define the normal topology of `TauCeti.BundleTest.ChartWaveFrontSpace`. -/
structure ChartReadings where
  /-- The reading `T ↦ T_α` in the preferred chart at `α`, semilinear over the embedding `𝕜 → ℂ`. -/
  read (α : M) : (BundleTest I F V →L_c[ℝ] 𝕜) →ₛₗ[algebraMap 𝕜 ℂ]
    𝓓'(⟨(scalarDensityChart I α).target, (scalarDensityChart I α).open_target⟩, ℂ)
  /-- The wave front set of the reading of `T` lies in the reading of the wave front set of `T`. -/
  waveFrontSet_read_subset (T : BundleTest I F V →L_c[ℝ] 𝕜) (α : M) :
    (read α T).waveFrontSet ⊆ chartCone I (waveFrontSet I T) α
  /-- A functional is determined by its readings. -/
  eq_of_forall_read_eq {S T : BundleTest I F V →L_c[ℝ] 𝕜} (h : ∀ α, read α S = read α T) : S = T

variable (I F V 𝕜) in
/-- The continuous real-linear functionals on `TauCeti.BundleTest I F V` with values in `𝕜` whose
wave front set lies in `Γ`, as a `𝕜`-submodule. -/
def waveFrontSubmodule (Γ : Set (CotangentBundle I M)) :
    Submodule 𝕜 (BundleTest I F V →L_c[ℝ] 𝕜) where
  carrier := {T | waveFrontSet I T ⊆ Γ}
  add_mem' {S T} hS hT := (waveFrontSet_add_subset S T).trans (union_subset hS hT)
  zero_mem' := by simp
  smul_mem' a T hT := (waveFrontSet_smul_subset a T).trans hT

@[simp]
theorem mem_waveFrontSubmodule {Γ : Set (CotangentBundle I M)}
    {T : BundleTest I F V →L_c[ℝ] 𝕜} : T ∈ waveFrontSubmodule I F V 𝕜 Γ ↔ waveFrontSet I T ⊆ Γ :=
  Iff.rfl

/-- **Hörmander's space `𝓓'_Γ`** of the continuous linear functionals on the bundle tests
`TauCeti.BundleTest I F V` whose wave front set lies in `Γ`, with the *normal topology* defined by
the readings `R` in the preferred charts: the coarsest topology for which the readings are
continuous into the Euclidean spaces `𝓓'_{Γ_α}` of the chart targets
(`TauCeti.BundleTest.ChartWaveFrontSpace.readingCLM`). The readings only enter through this
topology. The scalar distributions and the distribution densities with their readings give
`TauCeti.BundleDistribution.ScalarWaveFrontSpace` and `TauCeti.BundleTest.DensityWaveFrontSpace`. -/
structure ChartWaveFrontSpace (R : ChartReadings I F V 𝕜) (Γ : Set (CotangentBundle I M)) where
  /-- A functional with wave front set in `Γ` as an element of `𝓓'_Γ`. -/
  mk ::
  /-- The underlying functional of an element of `𝓓'_Γ`. -/
  toFunctional : BundleTest I F V →L_c[ℝ] 𝕜
  /-- The wave front set of an element of `𝓓'_Γ` lies in `Γ`. -/
  waveFrontSet_toFunctional_subset : waveFrontSet I toFunctional ⊆ Γ

namespace ChartWaveFrontSpace

variable {R : ChartReadings I F V 𝕜} {Γ Γ' : Set (CotangentBundle I M)}

theorem toFunctional_injective : Injective (toFunctional : ChartWaveFrontSpace R Γ → _) :=
  fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl

@[ext]
theorem ext {u v : ChartWaveFrontSpace R Γ} (h : u.toFunctional = v.toFunctional) : u = v :=
  toFunctional_injective h

@[simp]
theorem mk_toFunctional (u : ChartWaveFrontSpace R Γ) :
    mk u.toFunctional u.waveFrontSet_toFunctional_subset = u :=
  (rfl)

/-- The bijection `u ↦ u.toFunctional` between `𝓓'_Γ` and the submodule of the functionals with
wave front set in `Γ`, through which `𝓓'_Γ` inherits its linear structure. It is public and exposed
because the instances below unfold it; use its linear version
`TauCeti.BundleTest.ChartWaveFrontSpace.equivWaveFrontSubmodule` instead. -/
@[expose] def equivWaveFrontSubmoduleAux :
    ChartWaveFrontSpace R Γ ≃ waveFrontSubmodule I F V 𝕜 Γ where
  toFun u := ⟨u.toFunctional, mem_waveFrontSubmodule.2 u.waveFrontSet_toFunctional_subset⟩
  invFun T := ⟨T, mem_waveFrontSubmodule.1 T.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `𝓓'_Γ` inherits its linear structure from the submodule of the functionals with wave front set
in `Γ`, through the bijection `u ↦ u.toFunctional`. Its linear version is
`TauCeti.BundleTest.ChartWaveFrontSpace.equivWaveFrontSubmodule`. -/
instance : AddCommGroup (ChartWaveFrontSpace R Γ) :=
  equivWaveFrontSubmoduleAux.addCommGroup

/-- `𝓓'_Γ` is a vector space over the field of values `𝕜`, and over any smaller field of scalars
`S`, in particular over `ℝ`. -/
instance {S : Type*} [Semiring S] [SMul S 𝕜] [Module S (BundleTest I F V →L_c[ℝ] 𝕜)]
    [IsScalarTower S 𝕜 (BundleTest I F V →L_c[ℝ] 𝕜)] : Module S (ChartWaveFrontSpace R Γ) :=
  AddEquiv.module S equivWaveFrontSubmoduleAux.addEquiv

@[simp]
theorem toFunctional_zero : (0 : ChartWaveFrontSpace R Γ).toFunctional = 0 :=
  (rfl)

@[simp]
theorem toFunctional_add (u v : ChartWaveFrontSpace R Γ) :
    (u + v).toFunctional = u.toFunctional + v.toFunctional :=
  (rfl)

@[simp]
theorem toFunctional_neg (u : ChartWaveFrontSpace R Γ) : (-u).toFunctional = -u.toFunctional :=
  (rfl)

@[simp]
theorem toFunctional_sub (u v : ChartWaveFrontSpace R Γ) :
    (u - v).toFunctional = u.toFunctional - v.toFunctional :=
  (rfl)

@[simp]
theorem toFunctional_smul {S : Type*} [Semiring S] [SMul S 𝕜]
    [Module S (BundleTest I F V →L_c[ℝ] 𝕜)] [IsScalarTower S 𝕜 (BundleTest I F V →L_c[ℝ] 𝕜)]
    (a : S) (u : ChartWaveFrontSpace R Γ) :
    (a • u).toFunctional = a • u.toFunctional :=
  (rfl)

/-- The scalar actions of `ℝ` and of the field of values `𝕜` on `𝓓'_Γ` are compatible. -/
instance : IsScalarTower ℝ 𝕜 (ChartWaveFrontSpace R Γ) :=
  ⟨fun a b u ↦ ext (by simp only [toFunctional_smul, smul_assoc])⟩

/-- `𝓓'_Γ` is linearly equivalent to the submodule of the functionals with wave front set in
`Γ`. -/
def equivWaveFrontSubmodule : ChartWaveFrontSpace R Γ ≃ₗ[𝕜] waveFrontSubmodule I F V 𝕜 Γ :=
  equivWaveFrontSubmoduleAux.addEquiv.linearEquiv 𝕜

@[simp]
theorem coe_equivWaveFrontSubmodule_apply (u : ChartWaveFrontSpace R Γ) :
    (equivWaveFrontSubmodule u : BundleTest I F V →L_c[ℝ] 𝕜) = u.toFunctional :=
  (rfl)

@[simp]
theorem equivWaveFrontSubmodule_symm_apply (T : waveFrontSubmodule I F V 𝕜 Γ) :
    (equivWaveFrontSubmodule (R := R)).symm T = mk T (mem_waveFrontSubmodule.1 T.property) :=
  (rfl)

/-- The underlying functional of an element of `𝓓'_Γ`, as a linear map. -/
def toFunctionalₗ : ChartWaveFrontSpace R Γ →ₗ[𝕜] (BundleTest I F V →L_c[ℝ] 𝕜) where
  toFun := toFunctional
  map_add' := toFunctional_add
  map_smul' := toFunctional_smul

@[simp]
theorem coe_toFunctionalₗ :
    ⇑(toFunctionalₗ : ChartWaveFrontSpace R Γ →ₗ[𝕜] _) = toFunctional :=
  (rfl)

/-- The functionals underlying the elements of `𝓓'_Γ` are exactly those with wave front set in
`Γ`. -/
theorem range_toFunctionalₗ :
    LinearMap.range (toFunctionalₗ : ChartWaveFrontSpace R Γ →ₗ[𝕜] _) =
      waveFrontSubmodule I F V 𝕜 Γ := by
  ext T
  exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ u.waveFrontSet_toFunctional_subset, fun hT ↦ ⟨mk T hT, rfl⟩⟩

@[simp]
theorem toFunctional_sum {ι : Type*} (s : Finset ι) (u : ι → ChartWaveFrontSpace R Γ) :
    (∑ i ∈ s, u i).toFunctional = ∑ i ∈ s, (u i).toFunctional :=
  map_sum toFunctionalₗ u s

/-! #### Readings in charts and the normal topology -/

/-- The reading in the preferred chart at `α`, as a linear map into the Euclidean space
`𝓓'_{Γ_α}` of the chart target. Its continuous version for the normal topology is
`TauCeti.BundleTest.ChartWaveFrontSpace.readingCLM`. -/
def readingₗ (α : M) :
    ChartWaveFrontSpace R Γ →ₗ[ℝ] TauCeti.WaveFrontSpace
      ⟨(scalarDensityChart I α).target, (scalarDensityChart I α).open_target⟩
      (chartCone I Γ α) where
  toFun u := TauCeti.WaveFrontSpace.mk (R.read α u.toFunctional)
    ((R.waveFrontSet_read_subset _ α).trans
      (chartCone_mono u.waveFrontSet_toFunctional_subset α))
  map_add' u v := TauCeti.WaveFrontSpace.ext (by simp)
  map_smul' a u := TauCeti.WaveFrontSpace.ext (by
    have h : R.read α (a • u.toFunctional) = (a : ℂ) • R.read α u.toFunctional := by
      rw [← algebraMap_smul 𝕜 a u.toFunctional, map_smulₛₗ, ← IsScalarTower.algebraMap_apply,
        Complex.coe_algebraMap]
    ext φ
    simp [h, Complex.real_smul])

/-- The **normal topology** on `𝓓'_Γ`: the coarsest topology for which the readings in the
preferred charts are continuous for the normal topologies of the chart targets. -/
instance instTopologicalSpace : TopologicalSpace (ChartWaveFrontSpace R Γ) :=
  .induced (LinearMap.pi fun α : M ↦ readingₗ (R := R) (Γ := Γ) α) inferInstance

/-- The **reading in the preferred chart** `c_α` at `α`, a continuous linear map from `𝓓'_Γ` to
the Euclidean space `𝓓'_{Γ_α}` of the chart target with its normal topology. -/
def readingCLM (α : M) :
    ChartWaveFrontSpace R Γ →L[ℝ] TauCeti.WaveFrontSpace
      ⟨(scalarDensityChart I α).target, (scalarDensityChart I α).open_target⟩
      (chartCone I Γ α) :=
  ⟨readingₗ α, (continuous_apply α).comp
    (continuous_induced_dom (f := ⇑(LinearMap.pi fun α : M ↦ readingₗ (R := R) (Γ := Γ) α)))⟩

@[simp]
theorem toDistribution_readingCLM (α : M) (u : ChartWaveFrontSpace R Γ) :
    (readingCLM α u).toDistribution = R.read α u.toFunctional :=
  TauCeti.WaveFrontSpace.toDistribution_mk _ _

/-- The normal topology of `𝓓'_Γ` is induced by the readings in all the preferred charts. -/
theorem isInducing_pi_readingCLM :
    Topology.IsInducing (ContinuousLinearMap.pi fun α : M ↦ readingCLM (R := R) (Γ := Γ) α) :=
  ⟨rfl⟩

/-- **Continuity into `𝓓'_Γ`** is continuity of the readings in all the preferred charts. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → ChartWaveFrontSpace R Γ} :
    Continuous f ↔ ∀ α, Continuous fun x ↦ readingCLM α (f x) :=
  continuous_induced_rng.trans continuous_pi_iff

/-- **Convergence in `𝓓'_Γ`** is convergence of the readings in all the preferred charts, for the
normal topologies of the chart targets. -/
theorem tendsto_nhds_iff {ι : Type*} {l : Filter ι} {f : ι → ChartWaveFrontSpace R Γ}
    {u : ChartWaveFrontSpace R Γ} :
    Tendsto f l (𝓝 u) ↔ ∀ α, Tendsto (fun i ↦ readingCLM α (f i)) l (𝓝 (readingCLM α u)) := by
  rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
  rfl

instance : IsTopologicalAddGroup (ChartWaveFrontSpace R Γ) :=
  isTopologicalAddGroup_induced (LinearMap.pi fun α : M ↦ readingₗ (R := R) (Γ := Γ) α)

/-- `𝓓'_Γ` is a real topological vector space, since its topology is induced by the linear
readings in the charts. -/
instance instContinuousSMul : ContinuousSMul ℝ (ChartWaveFrontSpace R Γ) :=
  continuousSMul_induced (LinearMap.pi fun α : M ↦ readingₗ (R := R) (Γ := Γ) α)

/-- The readings are homogeneous over the field of values `𝕜`. -/
@[simp]
theorem readingCLM_smul (α : M) (a : 𝕜) (u : ChartWaveFrontSpace R Γ) :
    readingCLM α (a • u) = algebraMap 𝕜 ℂ a • readingCLM α u :=
  TauCeti.WaveFrontSpace.ext (by simp [-algebraMap_smul])

/-- `𝓓'_Γ` is a topological vector space over the field of values `𝕜`. -/
instance instContinuousSMulValues : ContinuousSMul 𝕜 (ChartWaveFrontSpace R Γ) where
  continuous_smul := continuous_iff.2 fun α ↦ by
    simp only [readingCLM_smul]
    exact ((continuous_algebraMap 𝕜 ℂ).comp continuous_fst).smul
      ((readingCLM α).continuous.comp continuous_snd)

/-- **Continuity into continuous linear maps with values in `𝓓'_Γ`**, for the topology of uniform
convergence on bounded sets, is continuity of their compositions with the readings in all the
preferred charts, into the continuous linear maps with values in the Euclidean spaces `𝓓'_{Γ_α}`
of the chart targets. -/
theorem continuous_clm_iff {D X : Type*} [AddCommGroup D] [Module ℝ D] [TopologicalSpace D]
    [TopologicalSpace X] {Φ : X → D →L[ℝ] ChartWaveFrontSpace R Γ} :
    Continuous Φ ↔ ∀ α, Continuous fun x ↦ (readingCLM α).comp (Φ x) :=
  ContinuousLinearMap.continuous_iff_forall_continuous_comp isInducing_pi_readingCLM

/-- **Continuity into `𝕜`-linear maps with values in `𝓓'_Γ`**, for the topology of uniform
convergence on bounded sets, is read in the preferred charts, as for real-linear maps
(`TauCeti.BundleTest.ChartWaveFrontSpace.continuous_clm_iff`). The readings are real-linear, so they
are composed with the underlying real-linear maps. -/
theorem continuous_clm_iff_restrictScalars {D X : Type*} [AddCommGroup D] [Module ℝ D] [Module 𝕜 D]
    [IsScalarTower ℝ 𝕜 D] [TopologicalSpace D] [ContinuousSMul 𝕜 D] [TopologicalSpace X]
    {Φ : X → D →L[𝕜] ChartWaveFrontSpace R Γ} :
    Continuous Φ ↔ ∀ α, Continuous fun x ↦ (readingCLM α).comp ((Φ x).restrictScalars ℝ) := by
  let : NontriviallyNormedField 𝕜 := { non_trivial := NormedSpace.exists_lt_norm ℝ 𝕜 1 }
  exact (ContinuousLinearMap.isEmbedding_restrictScalars ℝ).continuous_iff.trans continuous_clm_iff

/-- A functional is determined by its readings in the preferred charts
(`TauCeti.BundleTest.ChartReadings.eq_of_forall_read_eq`), so `𝓓'_Γ` is Hausdorff. -/
instance : T2Space (ChartWaveFrontSpace R Γ) :=
  .of_injective_continuous (f := fun u α ↦ readingCLM α u)
    (fun u v h ↦ ext (R.eq_of_forall_read_eq fun α ↦ by
      simpa using congrArg TauCeti.WaveFrontSpace.toDistribution (congrFun h α)))
    (continuous_pi fun α ↦ (readingCLM α).continuous)

/-- **Continuity into `𝓓'_Γ` is local in the charts.** A map into `𝓓'_Γ` is continuous when every
point `z` of every preferred chart target has an open neighbourhood `B` in the chart target on
which the restrictions of the readings are continuous, for the normal topology of `𝓓'` on `B` with
wave front sets in the part of `Γ_α` over `B`. -/
theorem continuous_of_forall_exists_restrictCLM {X : Type*} [TopologicalSpace X]
    {f : X → ChartWaveFrontSpace R Γ}
    (h : ∀ α, ∀ z ∈ (scalarDensityChart I α).target, ∃ B : Opens E, z ∈ B ∧
      (B : Set E) ⊆ (scalarDensityChart I α).target ∧ Continuous fun x ↦
        TauCeti.WaveFrontSpace.restrictCLM (Ω' := B) (Γ' := chartCone I Γ α ∩ (B : Set E) ×ˢ univ)
          subset_rfl (readingCLM α (f x))) :
    Continuous f := by
  refine continuous_iff.2 fun α ↦ ?_
  choose B hzB hB hcont using h α
  exact TauCeti.WaveFrontSpace.continuous_of_forall_restrictCLM
    (U := fun z : (scalarDensityChart I α).target ↦ B z z.property)
    (le_antisymm (iSup_le fun z ↦ hB z z.property) fun z hz ↦
      Opens.mem_iSup.2 ⟨⟨z, hz⟩, hzB z hz⟩)
    fun z ↦ hcont z z.property

/-- The inclusion `𝓓'_Γ → 𝓓'_Γ'` for `Γ ⊆ Γ'`, a continuous linear map. -/
def inclusionCLM (h : Γ ⊆ Γ') : ChartWaveFrontSpace R Γ →L[𝕜] ChartWaveFrontSpace R Γ' where
  toFun u := mk u.toFunctional (u.waveFrontSet_toFunctional_subset.trans h)
  map_add' _ _ := (rfl)
  map_smul' _ _ := (rfl)
  cont := continuous_iff.2 fun α ↦
    ((TauCeti.WaveFrontSpace.inclusionCLM (chartCone_mono h α)).restrictScalars ℝ ∘L
      readingCLM α).continuous.congr fun u ↦ TauCeti.WaveFrontSpace.ext (by simp)

@[simp]
theorem toFunctional_inclusionCLM (h : Γ ⊆ Γ') (u : ChartWaveFrontSpace R Γ) :
    (inclusionCLM h u).toFunctional = u.toFunctional :=
  (rfl)

section SupportedIn

variable {C : Set M}

variable (R Γ C) in
/-- The members of `𝓓'_Γ` supported in `C`, with the topology induced by the normal topology. For
distribution densities, this is the carrier of the pushforward along a map proper on `C`. -/
def supportedIn : Submodule 𝕜 (ChartWaveFrontSpace R Γ) where
  carrier := {u | dsupport ⇑u.toFunctional ⊆ C}
  add_mem' {u v} hu hv := by
    simp only [mem_ofPred_eq, toFunctional_add] at hu hv ⊢
    exact (dsupport_add_subset _ _).trans (union_subset hu hv)
  zero_mem' := by simp [dsupport_zero]
  smul_mem' a u hu := by
    simp only [mem_ofPred_eq, toFunctional_smul] at hu ⊢
    exact (dsupport_smul_subset a _).trans hu

@[simp]
theorem mem_supportedIn {u : ChartWaveFrontSpace R Γ} :
    u ∈ supportedIn R Γ C ↔ dsupport ⇑u.toFunctional ⊆ C :=
  Iff.rfl

end SupportedIn

end ChartWaveFrontSpace

end TauCeti.BundleTest

/-! ### The space `𝓓'_Γ(M)` of scalar distributions -/

namespace TauCeti.BundleDistribution

variable {𝕜 : Type} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]

variable (I 𝕜) in
/-- The **readings of scalar distributions in the preferred charts**
(`TauCeti.BundleDistribution.chartReading`), which define the normal topology of
`TauCeti.BundleDistribution.ScalarWaveFrontSpace`. -/
def scalarChartReadings :
    BundleTest.ChartReadings I (ℝ →L[ℝ] ℝ)
      (fun x : M ↦ Trivial M ℝ x →L[ℝ] DensityBundle I M x) 𝕜 where
  read α :=
    { toFun T := chartReading T α
      map_add' S T := chartReading_add S T α
      map_smul' a T := chartReading_smul a T α }
  waveFrontSet_read_subset T α := waveFrontSet_chartReading_subset_chartCone T α
  eq_of_forall_read_eq h := ext_restrictCLM_chartReading (W := fun α ↦
    ⟨(scalarDensityChart I α).target, (scalarDensityChart I α).open_target⟩) (fun _ ↦ le_rfl)
    (fun α ↦ by
      have h := (scalarDensityChart I α).map_source (mem_baseSetChart_source _ α)
      rwa [coe_baseSetChart] at h)
    fun α ↦ congrArg _ (h α)

@[simp]
theorem scalarChartReadings_read (α : M) (T : BundleDistribution I M ℝ (Trivial M ℝ) 𝕜) :
    (scalarChartReadings I 𝕜).read α T = T.chartReading α :=
  (rfl)

variable (𝕜) in
/-- **Hörmander's space `𝓓'_Γ(M)`** of the scalar distributions on `M` with values in `𝕜` whose wave
front set lies in `Γ`, with the *normal topology*: the coarsest topology for which the readings in
the preferred charts (`TauCeti.BundleDistribution.chartReading`) are continuous into the Euclidean
spaces `𝓓'_{Γ_α}` of the chart targets (`TauCeti.BundleTest.ChartWaveFrontSpace.readingCLM`). -/
abbrev ScalarWaveFrontSpace (Γ : Set (CotangentBundle I M)) : Type _ :=
  BundleTest.ChartWaveFrontSpace (scalarChartReadings I 𝕜) Γ

end TauCeti.BundleDistribution
