/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.Pushforward
import TauCeti.Analysis.Normed.Module.Cone
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-!
# Continuity of the pushforward of distribution densities along a map proper on a fixed support

Let `f : X → Y` be a smooth map of manifolds without boundary modelled on finite-dimensional real
inner product spaces, and let `C ⊆ X` be a set on which `f` is proper: the part `C ∩ f⁻¹(K)` of `C`
over every compact `K ⊆ Y` is compact. Every distribution density `T` on `X` supported in `C`, with
values in a field `𝕜` between `ℝ` and `ℂ`, then has a pushforward `f_* T` to `Y`
(`TauCeti.BundleTest.pushforward`, `TauCeti.BundleTest.isProperOnSupport_of_dsupport_subset`),
`(f_* T) s = T (χ (s ∘ f))` with a cutoff `χ` equal to one near `supp T ∩ f⁻¹(supp s)`. Let `Γ` be a
cone of nonzero covectors of `X`, closed in the complement of the zero section, whose base points
lie in `C`. If the wave front set of `T` lies in `Γ`, that of `f_* T` lies in the fixed cone

`f_* (Γ, C) = {(f x, η) | x ∈ C, (x, η ∘ D f(x)) ∈ Γ, or η ≠ 0 and η ∘ D f(x) = 0}`

(`ContMDiffMap.covectorPushforward`,
`TauCeti.BundleTest.waveFrontSet_pushforward_subset_covectorPushforward`), which depends on `Γ` and
`C` but not on `T`. This file proves that the pushforward is continuous for the normal topologies
on this carrier (`TauCeti.BundleTest.DensityWaveFrontSpace.pushforwardCLM`):

`f_* : {u ∈ 𝓓'_Γ(X) | supp u ⊆ C} →L[𝕜] 𝓓'_{f_* (Γ, C)}(Y)`,

where the source is the subspace `TauCeti.BundleTest.ChartWaveFrontSpace.supportedIn` of the
space `TauCeti.BundleTest.DensityWaveFrontSpace 𝕜 Γ` of distribution densities. The target cone is
fixed in advance; it does not vary with the distribution density. Unlike the pushforward
`f_* (χ ·)` with one fixed cutoff (`TauCeti.BundleTest.DensityWaveFrontSpace.cutoffPushforwardCLM`),
the support of `u` need not be compact.

This is the manifold version of the continuity of the pushforward in the normal topology
(Brouder, Dang and Hélein, §6; `TauCeti.WaveFrontSpace.pushforwardCLM` on open subsets of
Euclidean spaces).

## The argument

Continuity into `𝓓'_{f_* (Γ, C)}(Y)` is continuity of the readings in the preferred charts `c_α`
of `Y`, for the Euclidean normal topologies of the chart targets
(`TauCeti.BundleTest.ChartWaveFrontSpace.continuous_iff`), and each of these is a family of
estimates involving the values of the reading of `f_* u` on test functions supported in one
compact set `K ⊆ c_α(dom c_α)`. On those test functions the reading of `f_* u` agrees with that of
`f_* (χ u)` for any cutoff `χ` equal to one near the compact set `C ∩ f⁻¹(c_α⁻¹(K))`, and
`f_* (χ ·)` is continuous into `𝓓'_{f_* (Γ, supp χ)}(Y)`.

The cone `f_* (Γ, supp χ)` may contain covectors outside `f_* (Γ, C)`: the covectors `(f x, η)`
with `η ≠ 0` and `η ∘ D f(x) = 0` at points `x ∈ supp χ` outside `C`. So a seminorm
`‖·‖_{φ,V,N}` of the reading of the target, whose data avoid the reading of `f_* (Γ, C)` over
`K = supp φ`, need not be a seminorm of the reading of `𝓓'_{f_* (Γ, supp χ)}(Y)`. It is one if
`χ` is supported in the set of points `x` with `f x ∉ c_α⁻¹(K)` or `η ∘ D f(x) ≠ 0` for every
nonzero covector `η` at `f x` read in `V`. That set is open: near a point it is read, through a
chart `c_β` of `X`, as the set of points `z` at which the transpose of the derivative of
`c_α ∘ f ∘ c_β⁻¹` vanishes on no nonzero vector of the closed cone `V`. It contains
`C ∩ f⁻¹(c_α⁻¹(K))` because the data of the seminorm avoid `f_* (Γ, C)`. The covectors of `Γ`
itself lie over `C`, so they contribute only covectors of `f_* (Γ, C)`.

## Main declarations

* `TauCeti.BundleTest.DensityWaveFrontSpace.pushforwardCLM`: the pushforward
  `f_* : supportedIn (densityChartReadings I 𝕜) Γ C →L[𝕜] 𝓓'_{f_* (Γ, C)}(Y)`.
* `TauCeti.BundleTest.DensityWaveFrontSpace.toFunctional_pushforwardCLM`: it is
  `TauCeti.BundleTest.pushforward`.
* `TauCeti.BundleTest.DensityWaveFrontSpace.pushforwardSupportedInCLM`: the pushforward as a map
  into the subspace of the distribution densities supported in `f(C)`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 8.2.13 (the wave front set of a pushforward along a map proper on the
  support) and §8.2 (the wave front set on a manifold, after Theorem 8.2.4).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set (with a counterexample by Semyon Alesker)*, Studia Math. 232
  (2016), arXiv:1409.7662v2, §3 (the normal topology) and §6 (continuity of the operations).
-/

public section

noncomputable section

open Bundle Filter Set Function TopologicalSpace InnerProductSpace
open scoped Manifold ContDiff Distributions Topology CompactConvergenceCLM

variable {E H X E' H' Y : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H X] [T2Space X] [IsManifold I ∞ X]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace Y] [ChartedSpace H' Y] [T2Space Y] [IsManifold J ∞ Y]
  {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]

namespace TauCeti.BundleTest

open BundleDistribution

/-! ### Continuity of the pushforward -/

namespace DensityWaveFrontSpace

open ChartWaveFrontSpace

variable {f : C^∞⟮I, X; J, Y⟯} {Γ : Set (CotangentBundle I X)} {C : Set X}

omit [I.Boundaryless] in
/-- **The pushforward agrees with a pushforward with a cutoff where the cutoff is one.** Let `T`
be supported in `C` and `χ` equal to one near `C ∩ f⁻¹(c_α⁻¹(K))` for a compact set `K` of the
target of the preferred chart `c_α` of `Y`. Then the readings in `c_α` of `f_* T` and `f_* (χ T)`
agree on the test functions supported in `K`. -/
private theorem isVanishingOn_densityReading_pushforward_sub
    {T : BundleTest I ℝ (Trivial X ℝ) →L_c[ℝ] 𝕜} (hT : IsProperOnSupport ⇑T f)
    (hTC : dsupport ⇑T ⊆ C) {χ : C^∞⟮I, X; ℝ⟯} (hχc : HasCompactSupport χ) (α : Y) {K : Set E'}
    (hχ : ∀ᶠ x in 𝓝ˢ (C ∩ f ⁻¹' ((scalarDensityChart J α).symm '' K)), χ x = 1) :
    Distribution.IsVanishingOn
      ⇑(densityReading (pushforward T f hT) α -
        densityReading (BundleTest.cutoffPushforwardCLM χ hχc f T) α)
      ((scalarDensityChart J α).target ∩
        (scalarDensityChart J α).symm ⁻¹' ((scalarDensityChart J α).symm '' K)) := by
  have hvan : IsVanishingOn ⇑(pushforward T f hT - BundleTest.cutoffPushforwardCLM χ hχc f T)
      ((scalarDensityChart J α).symm '' K) := isVanishingOn_iff.2 fun s hs ↦ by
    rw [_root_.sub_apply, pushforward_apply_eq_cutoffCompCLM hT s hχc (hχ.filter_mono (nhdsSet_mono
      (inter_subset_inter hTC (preimage_mono hs)))), cutoffPushforwardCLM_apply, sub_self]
  have h := Trivialization.isVanishingOn_chartComponent
    (t := trivializationAt ℝ (Trivial Y ℝ) α) (scalarDensityChart J α)
    (contMDiffOn_baseSetChart _ α) (by simp) hvan 1
  have hsub := map_sub ((densityChartReadings J 𝕜).read α) (pushforward T f hT)
    (BundleTest.cutoffPushforwardCLM χ hχc f T)
  simp only [densityChartReadings_read] at hsub
  rwa [← hsub, densityReading_def]

omit [T2Space X] in
/-- Over a compact subset `K` of the domain of the preferred chart `c_α` of `Y`, the points `x` at
which `η ∘ D f(x)` is nonzero for every nonzero covector `η` at `f x` read in a closed cone `V`
form, together with the points off `f⁻¹(K)`, an open set. -/
private theorem isOpen_setOf_comp_mfderiv_eq_zero_imp (α : Y) {K : Set Y} (hK : IsCompact K)
    (hKc : K ⊆ (scalarDensityChart J α).source) {V : Set E'} (hV : IsClosed V)
    (hVcone : ∀ t : ℝ, 0 < t → ∀ ζ ∈ V, t • ζ ∈ V) :
    IsOpen {x : X | f x ∈ K → ∀ η : TangentSpace J (f x) →L[ℝ] ℝ,
      readCovector J α (f x) η ∈ V → η ∘L mfderiv I J f x = 0 → η = 0} := by
  refine isOpen_iff_mem_nhds.2 fun x₀ hx₀ ↦ ?_
  by_cases hfx₀ : f x₀ ∈ K
  swap
  · -- Off the closed set `f⁻¹(K)` the condition is empty.
    filter_upwards [(hK.isClosed.isOpen_compl.preimage f.contMDiff.continuous).mem_nhds hfx₀]
      with x hx hxK using absurd hxK hx
  -- Near `x₀`, read the condition through the preferred chart `c_β` at `β = x₀`, as a condition
  -- on the transpose of the derivative of `Φ = c_α ∘ f ∘ c_β⁻¹`.
  set cβ := scalarDensityChart I x₀
  set D := f.chartPreimage cβ (scalarDensityChart J α)
  set Φ := scalarDensityChart J α ∘ f ∘ cβ.symm
  have hΦ : ContDiffOn ℝ ∞ Φ D := f.contDiffOn_chartPreimage (contMDiffOn_baseSetChart_symm _ x₀)
    (contMDiffOn_baseSetChart _ α)
  have hD : ContinuousOn (fun z ↦ (fderiv ℝ Φ z).adjoint) D :=
    ContinuousLinearMap.adjoint.continuous.comp_continuousOn
      (hΦ.continuousOn_fderiv_of_isOpen D.isOpen (by simp))
  have hS : IsOpen ((D : Set E) ∩ (fun z ↦ (fderiv ℝ Φ z).adjoint) ⁻¹'
      {L | ∀ ζ ∈ V, L ζ = 0 → ζ = 0}) :=
    hD.isOpen_inter_preimage D.isOpen
      (ContinuousLinearMap.isOpen_setOf_forall_mem_apply_eq_zero_imp hV hVcone)
  have hfO : IsOpen (f ⁻¹' (scalarDensityChart J α).source) :=
    (scalarDensityChart J α).open_source.preimage f.contMDiff.continuous
  have hx₀c : x₀ ∈ cβ.source := mem_baseSetChart_source _ x₀
  have hN : IsOpen (cβ.source ∩ f ⁻¹' (scalarDensityChart J α).source ∩
      cβ ⁻¹' ((D : Set E) ∩ (fun z ↦ (fderiv ℝ Φ z).adjoint) ⁻¹'
        {L | ∀ ζ ∈ V, L ζ = 0 → ζ = 0})) := by
    rw [inter_right_comm]
    exact (cβ.isOpen_inter_preimage hS).inter hfO
  refine Filter.mem_of_superset (hN.mem_nhds ⟨⟨hx₀c, hKc hfx₀⟩,
    f.map_mem_chartPreimage hx₀c (hKc hfx₀), fun ζ hζ h0 ↦ ?_⟩) ?_
  · -- At `x₀`, a vector `ζ ∈ V` killed by the transpose is the reading of a covector `η` with
    -- `η ∘ D f(x₀) = 0`, so `η = 0` and `ζ = 0`.
    obtain ⟨η, rfl⟩ := readCovector_surjective (hKc hfx₀) ζ
    rw [hx₀ hfx₀ η hζ ((adjoint_fderiv_readCovector_eq_zero_iff hx₀c (hKc hfx₀)
      f.contMDiff.continuous.continuousAt η).1 h0)]
    exact (readCovector_eq_zero_iff (hKc hfx₀)).2 rfl
  · rintro x ⟨⟨hxc, hfx⟩, -, hxS⟩ - η hη h0
    exact (readCovector_eq_zero_iff hfx).1
      (hxS _ hη ((adjoint_fderiv_readCovector_eq_zero_iff hxc hfx
        f.contMDiff.continuous.continuousAt η).2 h0))

omit [I.Boundaryless] in
/-- **A cutoff for a compact set of a chart target.** For a compact set `K` of the target of the
preferred chart `c_α` of `Y` and an open set `W` containing `C ∩ f⁻¹(c_α⁻¹(K))`, there is a
compactly supported smooth function `χ` supported in `W`, such that the readings in `c_α` of
`f_* T` and `f_* (χ T)` agree on the test functions supported in `K`, for every `T` supported in
`C`. -/
private theorem exists_cutoff_isVanishingOn_densityReading_pushforward_sub
    (hC : ∀ K : Set Y, IsCompact K → IsCompact (C ∩ f ⁻¹' K)) (α : Y) {K : Set E'}
    (hK : IsCompact K) (hKc : K ⊆ (scalarDensityChart J α).target) {W : Set X} (hW : IsOpen W)
    (hLW : C ∩ f ⁻¹' ((scalarDensityChart J α).symm '' K) ⊆ W) :
    ∃ χ : C^∞⟮I, X; ℝ⟯, ∃ hχc : HasCompactSupport χ, tsupport χ ⊆ W ∧
      ∀ (T : BundleTest I ℝ (Trivial X ℝ) →L_c[ℝ] 𝕜) (hT : IsProperOnSupport ⇑T f),
        dsupport ⇑T ⊆ C → Distribution.IsVanishingOn
          ⇑(densityReading (pushforward T f hT) α -
            densityReading (BundleTest.cutoffPushforwardCLM χ hχc f T) α) K := by
  have hKY : IsCompact ((scalarDensityChart J α).symm '' K) :=
    hK.image_of_continuousOn ((scalarDensityChart J α).continuousOn_symm.mono hKc)
  obtain ⟨σ, hσ, hσ1, hσc, hσW, -⟩ :=
    (hC _ hKY).exists_contMDiff_one_nhds_tsupport_subset I hW hLW
  refine ⟨⟨σ, hσ⟩, hσc, hσW, fun T hT hTC ↦ ?_⟩
  refine (isVanishingOn_densityReading_pushforward_sub hT hTC hσc α hσ1).mono ?_
  exact fun z hz ↦ ⟨hKc hz, mem_image_of_mem _ hz⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] [IsManifold I ∞ X] [T2Space Y] in
/-- **Data avoiding `f_* (Γ, C)` also avoid `f_* (Γ, K)`** when the covectors of `Γ` lie over `C`
and, at the points `x ∈ K` over `c_α⁻¹(L)`, `η ∘ D f(x)` is nonzero for every nonzero covector `η`
at `f x` read in `V`: the set `L × V` is then disjoint from the reading of `f_* (Γ, K)` in the
preferred chart `c_α` of `Y` if it is disjoint from that of `f_* (Γ, C)`. -/
private theorem disjoint_chartCone_covectorPushforward (α : Y) {K : Set X} {L V : Set E'}
    (hΓC : ∀ p ∈ Γ, p.proj ∈ C)
    (hLV : Disjoint (L ×ˢ V) (chartCone J (f.covectorPushforward C Γ) α))
    (hK : K ⊆ {x : X | f x ∈ (scalarDensityChart J α).symm '' L →
      ∀ η : TangentSpace J (f x) →L[ℝ] ℝ,
        readCovector J α (f x) η ∈ V → η ∘L mfderiv I J f x = 0 → η = 0}) :
    Disjoint (L ×ˢ V) (chartCone J (f.covectorPushforward K Γ) α) := by
  refine disjoint_left.2 fun ⟨w, ζ⟩ ⟨hqL, hqV⟩ hq ↦ ?_
  obtain ⟨⟨y, η⟩, hp, hys, hpq⟩ := mem_chartCone_iff.1 hq
  obtain ⟨x, hxK, rfl, h⟩ := ContMDiffMap.mem_covectorPushforward.1 hp
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpq
  rcases h with hΓx | ⟨hη0, h0⟩
  · exact disjoint_left.1 hLV ⟨hqL, hqV⟩ (mem_chartCone_iff.2
      ⟨_, ContMDiffMap.mem_covectorPushforward.2 ⟨x, hΓC _ hΓx, rfl, Or.inl hΓx⟩, hys, rfl⟩)
  · exact hη0 (hK hxK ⟨_, hqL, (scalarDensityChart J α).left_inv hys⟩ η hqV h0)

variable (hΓ : IsOpen (zeroSectionCompl (E →L[ℝ] ℝ) (fun x : X ↦ TangentSpace I x →L[ℝ] ℝ) \ Γ))
  (hcone : ∀ p ∈ Γ, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ)
  (hΓ0 : ∀ p ∈ Γ, p.snd ≠ 0)

include hΓ hcone hΓ0 in
/-- The reading in the preferred chart `c_α` of `Y` of the pushforward `f_* u` of the members of
`𝓓'_Γ(X)` supported in `C` depends continuously on `u`, as a distribution on the chart target:
near each point it is the reading of a pushforward `f_* (χ u)` with a cutoff. -/
private theorem continuous_densityReading_pushforward
    (hC : ∀ K : Set Y, IsCompact K → IsCompact (C ∩ f ⁻¹' K)) (α : Y) :
    Continuous fun u : ChartWaveFrontSpace.supportedIn (densityChartReadings I 𝕜) Γ C ↦
      densityReading (pushforward (u : DensityWaveFrontSpace 𝕜 Γ).toFunctional f
        (isProperOnSupport_of_dsupport_subset hC (mem_supportedIn.1 u.property))) α := by
  -- Compact neighbourhoods `K z` in the chart target of its points `z`.
  have hK (z : (scalarDensityChart J α).target) := exists_compact_subset
    (scalarDensityChart J α).open_target z.property
  choose K hK hzK hKc using hK
  refine Distribution.continuous_of_forall_restrictCLM
    (U := fun z : (scalarDensityChart J α).target ↦
      (⟨interior (K z), isOpen_interior⟩ : Opens E'))
    (le_antisymm (iSup_le fun z ↦ interior_subset.trans (hKc z)) fun z hz ↦
      Opens.mem_iSup.2 ⟨⟨z, hz⟩, hzK _⟩) fun z ↦ ?_
  -- On the tests supported in `K z`, the reading of `f_* u` is that of a pushforward with a cutoff.
  obtain ⟨χ, hχc, -, hχ⟩ := exists_cutoff_isVanishingOn_densityReading_pushforward_sub (𝕜 := 𝕜) hC α
    (hK z) (hKc z) isOpen_univ (subset_univ _)
  let B := ChartWaveFrontSpace.readingCLM α ∘L (cutoffPushforwardCLM hΓ hcone hΓ0 χ hχc f ∘L
    (ChartWaveFrontSpace.supportedIn (densityChartReadings I 𝕜) Γ C).subtypeL).restrictScalars ℝ
  refine ((Distribution.restrictCLM (n := ⊤) (F := ℂ)).continuous.comp
    (TauCeti.WaveFrontSpace.continuous_toDistribution.comp B.continuous)).congr fun u ↦ ?_
  ext ψ
  have h := hχ _ (isProperOnSupport_of_dsupport_subset hC (mem_supportedIn.1 u.property))
    (mem_supportedIn.1 u.property)
    (TestFunction.monoCLM ℝ ψ) (by
      rw [TestFunction.coe_monoCLM_of_le le_rfl (interior_subset.trans (hKc z))]
      exact ψ.tsupport_subset.trans interior_subset)
  simp only [Function.comp_apply, Distribution.restrictCLM_apply, B,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ChartWaveFrontSpace.toDistribution_readingCLM, densityChartReadings_read,
    Submodule.subtypeL_apply, toFunctional_cutoffPushforwardCLM]
  exact (sub_eq_zero.1 h).symm

include hΓ hcone hΓ0 in
/-- The decay estimates of the readings in the preferred chart `c_α` of `Y` of the pushforwards
`f_* u` of the members of `𝓓'_Γ(X)` supported in `C`, for the data `(φ, V, N)` of a seminorm of the
reading of `𝓓'_{f_* (Γ, C)}(Y)`, are bounded by a continuous function of `u`. -/
private theorem exists_continuous_decay_le
    (hC : ∀ K : Set Y, IsCompact K → IsCompact (C ∩ f ⁻¹' K))
    (hΓC : ∀ p ∈ Γ, p.proj ∈ C) (α : Y)
    (i : WaveFrontSeminormIndex
      ⟨(scalarDensityChart J α).target, (scalarDensityChart J α).open_target⟩
      (chartCone J (f.covectorPushforward C Γ) α)) :
    ∃ g : ChartWaveFrontSpace.supportedIn (densityChartReadings I 𝕜) Γ C → ℝ, Continuous g ∧
      (∀ u, 0 ≤ g u) ∧ ∀ u : supportedIn (densityChartReadings I 𝕜) Γ C, ∀ η ∈ i.cone,
        (1 + ‖η‖) ^ i.order *
        ‖(densityReading (pushforward (u : DensityWaveFrontSpace 𝕜 Γ).toFunctional f
          (isProperOnSupport_of_dsupport_subset hC (mem_supportedIn.1 u.property))) α).localFourier
            i.cutoff η‖ ≤ g u := by
  set L := tsupport i.cutoff
  have hLc : L ⊆ (scalarDensityChart J α).target := i.cutoff.tsupport_subset
  have hLY : (scalarDensityChart J α).symm '' L ⊆ (scalarDensityChart J α).source :=
    image_subset_iff.2 fun _ hz ↦ (scalarDensityChart J α).map_target (hLc hz)
  -- Write `c` for the chart `c_α`. The open set `W` of points `x` at which `f x ∉ c⁻¹(L)` or
  -- `η ∘ D f(x) ≠ 0` for every nonzero covector `η` read in `V` contains `C ∩ f⁻¹(c⁻¹(L))`,
  -- since the data of the seminorm avoid `f_* (Γ, C)`.
  set W := {x : X | f x ∈ (scalarDensityChart J α).symm '' L →
    ∀ η : TangentSpace J (f x) →L[ℝ] ℝ,
      readCovector J α (f x) η ∈ i.cone → η ∘L mfderiv I J f x = 0 → η = 0}
  have hW : IsOpen W := isOpen_setOf_comp_mfderiv_eq_zero_imp α
    (i.cutoff.hasCompactSupport.isCompact.image_of_continuousOn
      ((scalarDensityChart J α).continuousOn_symm.mono hLc))
    hLY i.isClosed_cone i.smul_mem_cone
  have hLW : C ∩ f ⁻¹' ((scalarDensityChart J α).symm '' L) ⊆ W :=
    fun x ⟨hxC, hxL⟩ _ η hη h0 ↦ by_contra fun hη0 ↦ by
    have hfx : f x ∈ (scalarDensityChart J α).source := hLY hxL
    obtain ⟨w, hwL, hw⟩ := hxL
    refine disjoint_left.1 i.disjoint (mk_mem_prod (?_ : scalarDensityChart J α (f x) ∈ L) hη)
      (mem_chartCone_iff.2 ⟨TotalSpace.mk (f x) η, ContMDiffMap.mem_covectorPushforward.2
        ⟨x, hxC, rfl, Or.inr ⟨hη0, h0⟩⟩, hfx, rfl⟩)
    rwa [← hw, (scalarDensityChart J α).right_inv (hLc hwL)]
  -- A cutoff `χ` equal to one near `C ∩ f⁻¹(c⁻¹(L))` and supported in `W`.
  obtain ⟨χ, hχc, hχW, hχ⟩ := exists_cutoff_isVanishingOn_densityReading_pushforward_sub (𝕜 := 𝕜)
    hC α i.cutoff.hasCompactSupport.isCompact hLc hW hLW
  -- The data of the seminorm also avoid the reading of the cone `f_* (Γ, supp χ)` of
  -- `f_* (χ ·)`: the covectors of `Γ` lie over `C`, and `χ` is supported in `W`.
  let i' : WaveFrontSeminormIndex
      ⟨(scalarDensityChart J α).target, (scalarDensityChart J α).open_target⟩
      (chartCone J (f.covectorPushforward (tsupport χ) Γ) α) :=
    { i with
      disjoint := disjoint_chartCone_covectorPushforward α hΓC i.disjoint hχW }
  let B := ChartWaveFrontSpace.readingCLM α ∘L (cutoffPushforwardCLM hΓ hcone hΓ0 χ hχc f ∘L
    (ChartWaveFrontSpace.supportedIn (densityChartReadings I 𝕜) Γ C).subtypeL).restrictScalars ℝ
  refine ⟨fun u ↦ TauCeti.WaveFrontSpace.seminorm i' (B u),
    (TauCeti.WaveFrontSpace.continuous_seminorm i').comp B.continuous, fun u ↦ apply_nonneg _ _,
    fun u η hη ↦ ?_⟩
  have h0 := Distribution.localFourier_eq_zero_of_isVanishingOn
    (hχ _ (isProperOnSupport_of_dsupport_subset hC (mem_supportedIn.1 u.property))
      (mem_supportedIn.1 u.property)) subset_rfl η
  rw [Distribution.localFourier_sub, sub_eq_zero] at h0
  rw [h0]
  simpa [B] using TauCeti.WaveFrontSpace.le_seminorm i' (B u) hη

include hΓ hcone hΓ0 in
/-- **Continuity of the pushforward along a map proper on a fixed support.** Let `f` be proper on
`C`: the part `C ∩ f⁻¹(K)` of `C` over every compact `K ⊆ Y` is compact. Let `Γ` be a cone of
nonzero covectors of `X`, closed in the complement of the zero section, whose base points lie in
`C`. Then the pushforward `T ↦ f_* T` (`TauCeti.BundleTest.pushforward`) is a continuous linear map
from the members of `𝓓'_Γ(X)` supported in `C` to `𝓓'_{f_* (Γ, C)}(Y)`, for the normal
topologies, where `f_* (Γ, C)` is the fixed cone `ContMDiffMap.covectorPushforward` of the
covectors `(f x, η)`, `x ∈ C`, with `(x, η ∘ D f(x)) ∈ Γ`, or `η ≠ 0` and `η ∘ D f(x) = 0`, which
contains the wave front set of every such pushforward by Hörmander's bound (Hörmander,
Theorem 8.2.13). -/
def pushforwardCLM (f : C^∞⟮I, X; J, Y⟯)
    (hC : ∀ K : Set Y, IsCompact K → IsCompact (C ∩ f ⁻¹' K)) (hΓC : ∀ p ∈ Γ, p.proj ∈ C) :
    ChartWaveFrontSpace.supportedIn (densityChartReadings I 𝕜) Γ C →L[𝕜]
      DensityWaveFrontSpace 𝕜 (f.covectorPushforward C Γ) :=
  let A : ChartWaveFrontSpace.supportedIn (densityChartReadings I 𝕜) Γ C →ₗ[𝕜]
      DensityWaveFrontSpace 𝕜 (f.covectorPushforward C Γ) :=
    { toFun u := ChartWaveFrontSpace.mk
        (pushforward (u : DensityWaveFrontSpace 𝕜 Γ).toFunctional f
          (isProperOnSupport_of_dsupport_subset hC (mem_supportedIn.1 u.property)))
        (waveFrontSet_pushforward_subset_covectorPushforward _ (mem_supportedIn.1 u.property)
          (u : DensityWaveFrontSpace 𝕜 Γ).waveFrontSet_toFunctional_subset)
      map_add' u v := ChartWaveFrontSpace.ext <| by
        simp only [Submodule.coe_add, ChartWaveFrontSpace.toFunctional_add]
        exact pushforward_add
          (isProperOnSupport_of_dsupport_subset hC (mem_supportedIn.1 u.property))
          (isProperOnSupport_of_dsupport_subset hC (mem_supportedIn.1 v.property)) _
      map_smul' a u := ChartWaveFrontSpace.ext <| by
        simp only [Submodule.coe_smul, ChartWaveFrontSpace.toFunctional_smul, RingHom.id_apply]
        exact pushforward_smul
          (isProperOnSupport_of_dsupport_subset hC (mem_supportedIn.1 u.property)) a _ }
  ⟨A, ChartWaveFrontSpace.continuous_iff.2 fun α ↦
    TauCeti.WaveFrontSpace.continuous_of_le
      (by simpa [A] using continuous_densityReading_pushforward (𝕜 := 𝕜) hΓ hcone hΓ0 (f := f) hC α)
      fun i ↦ by
        obtain ⟨g, hg, hg0, hgi⟩ := exists_continuous_decay_le (𝕜 := 𝕜) hΓ hcone hΓ0 hC hΓC α i
        exact ⟨g, hg, fun u ↦ TauCeti.WaveFrontSpace.seminorm_le_bound i _ (hg0 u)
          (by simpa [A] using hgi u)⟩⟩

include hΓ hcone hΓ0 in
/-- The pushforward `TauCeti.BundleTest.DensityWaveFrontSpace.pushforwardCLM` is
`TauCeti.BundleTest.pushforward`. -/
@[simp]
theorem toFunctional_pushforwardCLM (f : C^∞⟮I, X; J, Y⟯)
    (hC : ∀ K : Set Y, IsCompact K → IsCompact (C ∩ f ⁻¹' K)) (hΓC : ∀ p ∈ Γ, p.proj ∈ C)
    (u : ChartWaveFrontSpace.supportedIn (densityChartReadings I 𝕜) Γ C) :
    (pushforwardCLM hΓ hcone hΓ0 f hC hΓC u).toFunctional =
      pushforward (u : DensityWaveFrontSpace 𝕜 Γ).toFunctional f
        (isProperOnSupport_of_dsupport_subset hC (mem_supportedIn.1 u.property)) :=
  (rfl)

/-- **The pushforward, with the support of its values.** The pushforward
`TauCeti.BundleTest.DensityWaveFrontSpace.pushforwardCLM` along a map `f` proper on `C`, as a
continuous linear map from the members of `𝓓'_Γ(X)` supported in `C`, for a cone `Γ` whose covectors
all lie over `C`, to the members of `𝓓'_{f_* (Γ, C)}(Y)` supported in `f(C)`. In this form it can be
followed by the pushforward along a map proper on `f(C)`. -/
def pushforwardSupportedInCLM (f : C^∞⟮I, X; J, Y⟯)
    (hC : ∀ K : Set Y, IsCompact K → IsCompact (C ∩ f ⁻¹' K)) (hΓC : ∀ p ∈ Γ, p.proj ∈ C) :
    supportedIn (densityChartReadings I 𝕜) Γ C →L[𝕜]
      supportedIn (densityChartReadings J 𝕜) (f.covectorPushforward C Γ) (f '' C) :=
  (pushforwardCLM hΓ hcone hΓ0 f hC hΓC).codRestrict _ fun u ↦ mem_supportedIn.2 <| by
    rw [toFunctional_pushforwardCLM]
    exact (dsupport_pushforward_subset _).trans (image_mono (mem_supportedIn.1 u.property))

/-- The underlying element of `𝓓'_{f_* (Γ, C)}(Y)` is the pushforward
`TauCeti.BundleTest.DensityWaveFrontSpace.pushforwardCLM`. -/
@[simp]
theorem coe_pushforwardSupportedInCLM (f : C^∞⟮I, X; J, Y⟯)
    (hC : ∀ K : Set Y, IsCompact K → IsCompact (C ∩ f ⁻¹' K)) (hΓC : ∀ p ∈ Γ, p.proj ∈ C)
    (u : supportedIn (densityChartReadings I 𝕜) Γ C) :
    (pushforwardSupportedInCLM hΓ hcone hΓ0 f hC hΓC u : DensityWaveFrontSpace 𝕜 _) =
      pushforwardCLM hΓ hcone hΓ0 f hC hΓC u := by
  rw [pushforwardSupportedInCLM, ContinuousLinearMap.coe_codRestrict_apply]

end DensityWaveFrontSpace

end TauCeti.BundleTest
