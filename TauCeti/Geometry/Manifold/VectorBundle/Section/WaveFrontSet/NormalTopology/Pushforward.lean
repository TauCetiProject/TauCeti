/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.NormalTopology.SmoothMap
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.Density
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Pushforward
import TauCeti.Analysis.Distribution.WaveFrontSet.NormalTopology.ProperPushforward
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-!
# Continuity of the pushforward of distribution densities in the normal topology

Let `f : X → Y` be a smooth map of manifolds without boundary modelled on finite-dimensional real
inner product spaces, let `χ` be a compactly supported smooth function on `X`, and let `Γ` be a cone
of nonzero covectors of `X`, closed in the complement of the zero section. A distribution density
`T` on `X` is pushed forward along `f` with the cutoff `χ` as `f_* (χ T) : s ↦ T (χ (s ∘ f))`
(`TauCeti.BundleTest.cutoffPushforwardCLM`). If the wave front set of `T` lies in `Γ`, that of
`f_* (χ T)` lies in the fixed cone

`f_* (Γ, supp χ) = {(f x, η) | x ∈ supp χ, (x, η ∘ D f(x)) ∈ Γ, or η ≠ 0 and η ∘ D f(x) = 0}`

(`ContMDiffMap.covectorPushforward`,
`TauCeti.BundleTest.waveFrontSet_cutoffPushforwardCLM_subset_covectorPushforward`, from
`TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Pushforward`), which depends on `Γ`
and `supp χ` but not on `T`. The covectors `η ≠ 0` with `η ∘ D f(x) = 0` lie over critical
points of `f` and cannot be omitted. This file proves that the pushforward is continuous for the
normal topologies of Hörmander's spaces of distribution densities on the manifolds
(`TauCeti.BundleTest.DensityWaveFrontSpace.cutoffPushforwardCLM`):

`f_* (χ ·) : 𝓓'_Γ(X) →L[ℝ] 𝓓'_{f_* (Γ, supp χ)}(Y)`.

This is the manifold version of the continuity of the pushforward in the normal topology
(Brouder, Dang and Hélein, §6; `TauCeti.WaveFrontSpace.cutoffPushforwardCLM` on open subsets of
Euclidean spaces).

**Maps proper on a fixed support.** Let `C ⊆ X` be a set on which `f` is proper: the part
`C ∩ f⁻¹(K)` of `C` over every compact `K ⊆ Y` is compact. Every distribution density `T`
supported in `C` then has a pushforward `f_* T` (`TauCeti.BundleTest.pushforward`), without a
cutoff. If moreover `Γ` lies over `C`, the wave front set of `f_* T` lies in the fixed cone
`f_* (Γ, C)` (`TauCeti.BundleTest.waveFrontSet_pushforward_subset_covectorPushforward`), and the
pushforward is continuous for the normal topologies on the members of `𝓓'_Γ(X)` supported in `C`
(`TauCeti.BundleTest.DensityWaveFrontSpace.supportedIn`,
`TauCeti.BundleTest.DensityWaveFrontSpace.pushforwardCLM`):

`f_* : {u ∈ 𝓓'_Γ(X) | supp u ⊆ C} →L[ℝ] 𝓓'_{f_* (Γ, C)}(Y)`.

The target cone is fixed by `Γ` and `C`; it does not vary with the distribution. This is the
manifold version of `TauCeti.WaveFrontSpace.pushforwardCLM`.

## The argument

Continuity into `𝓓'_{f_* (Γ, supp χ)}(Y)` is checked near each point `z` of each preferred chart
target `c'(dom c')`
(`TauCeti.BundleTest.ChartWaveFrontSpace.continuous_of_forall_exists_restrictCLM`). Let
`y = c'⁻¹ z`. The points of `supp χ` over `y` form a compact set, which a finite smooth partition of
unity `ρ` splits among preferred charts `c_i` of `X` whose sources `f` maps into the source of `c'`.
The remaining piece `(1 - ∑ ρ) χ` of the cutoff vanishes near these points, so `f` maps its
support to a compact set missing `y`, and the pushforward with that cutoff vanishes on a
neighbourhood `B` of `z` read in `c'`, whatever `T` is. On `B` the reading of `f_* (χ T)` is thus
the sum of the readings of the pushforwards `f_* (ρ_i χ T)`, and each of them is the Euclidean
pushforward of the reading of `T` in `c_i` along `c' ∘ f ∘ c_i⁻¹`, with the cutoff
`(ρ_i χ) ∘ c_i⁻¹` (`TauCeti.BundleTest.chartComponent_cutoffPushforwardCLM_eq`). The Euclidean
pushforward is continuous for the normal topologies
(`TauCeti.WaveFrontSpace.cutoffPushforwardCLM`) and lands in the reading of
`f_* (Γ, supp χ)` by the chain rule
(`TauCeti.BundleTest.covectorPushforward_chartCone_subset_chartCone_covectorPushforward`).

For the pushforward along a map proper on `C`, the same splitting applies near `z` after a cutoff:
over a compact neighbourhood `K` of `y`, `f_* T` agrees with `f_* (χ T)` for a cutoff `χ` equal to
one near the compact set `C ∩ f⁻¹(K)`. The cone `f_* (Γ, supp χ)` is too large, since it records
the critical points of `f` in all of `supp χ`. So each piece `f_* (ρ_i χ T)` is read instead as
the Euclidean pushforward, along a map proper on `c_i (supp (ρ_i χ) ∩ C)`, of the reading of
`ρ_i χ T` in `c_i`, whose wave front set lies over that set
(`TauCeti.WaveFrontSpace.pushforwardCLM`); the cone is localized over the support of the cutoff by
`TauCeti.WaveFrontSpace.smulLeftCLM`.

## Main declarations

* `TauCeti.BundleTest.covectorPushforward_chartCone_subset_chartCone_covectorPushforward`: the
  pushed-forward cone, read in charts.
* `TauCeti.BundleTest.DensityWaveFrontSpace.cutoffPushforwardCLM`: the pushforward
  `𝓓'_Γ(X) →L[ℝ] 𝓓'_{f_* (Γ, supp χ)}(Y)`, with
  `TauCeti.BundleTest.DensityWaveFrontSpace.toFunctional_cutoffPushforwardCLM`.
* `TauCeti.BundleTest.DensityWaveFrontSpace.supportedIn`: the members of `𝓓'_Γ(X)` supported in
  a set `C`.
* `TauCeti.BundleTest.DensityWaveFrontSpace.pushforwardCLM`: the pushforward along a map proper on
  `C`, `{u ∈ 𝓓'_Γ(X) | supp u ⊆ C} →L[ℝ] 𝓓'_{f_* (Γ, C)}(Y)`, with
  `TauCeti.BundleTest.DensityWaveFrontSpace.toFunctional_pushforwardCLM`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 8.2.13 (the wave front set of a pushforward) and §8.2 (the wave front set
  on a manifold, after Theorem 8.2.4).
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

namespace TauCeti.BundleTest

open BundleDistribution

variable {f : C^∞⟮I, X; J, Y⟯}

omit [T2Space X] [T2Space Y] in
/-- **The pushed-forward cone in charts.** Let `A` be a set of points of the domain of the
coordinate expression `Φ = c_α ∘ f ∘ c_β⁻¹` of `f` in the preferred charts `c_β` of `X` and `c_α`
of `Y`, read by `c_β⁻¹` in a set `K`. Then the Euclidean pushforward over `A` along `Φ` of the
reading of `Γ` in `c_β` lies in the reading of `f_* (Γ, K)` in `c_α`. -/
theorem covectorPushforward_chartCone_subset_chartCone_covectorPushforward
    {Γ : Set (CotangentBundle I X)} {K : Set X} (β : X) (α : Y) {A : Set E}
    (hA : ∀ z ∈ A, z ∈ f.chartPreimage (scalarDensityChart I β) (scalarDensityChart J α) ∧
      (scalarDensityChart I β).symm z ∈ K) :
    covectorPushforward A (scalarDensityChart J α ∘ f ∘ (scalarDensityChart I β).symm)
        (chartCone I Γ β) ⊆ chartCone J (f.covectorPushforward K Γ) α := by
  rintro ⟨w, ζ⟩ hq
  obtain ⟨z, hzA, hzw, h⟩ := mem_covectorPushforward.1 hq
  obtain ⟨hzW, hzK⟩ := hA z hzA
  obtain ⟨hzc, hfz⟩ := f.mem_chartPreimage.1 hzW
  -- Write `z = c_β x`, and `ζ` as the reading of a covector `η` at `f x`.
  set x := (scalarDensityChart I β).symm z
  have hx : x ∈ (scalarDensityChart I β).source := (scalarDensityChart I β).map_target hzc
  have hcx : scalarDensityChart I β x = z := (scalarDensityChart I β).right_inv hzc
  obtain ⟨η, hη⟩ := readCovector_surjective hfz ζ
  rw [readCovector_def] at hη
  -- By the chain rule, `DΦ(z)ᵀ ζ` is the reading of `η ∘ D f(x)` in `c_β`.
  have hadj := adjoint_fderiv_toDual_symm_comp_mfderiv_symm_chart (f := f) hx hfz η
  rw [hη, hcx] at hadj
  refine mem_chartCone_iff.2 ⟨TotalSpace.mk (f x) η, ContMDiffMap.mem_covectorPushforward.2
    ⟨x, hzK, rfl, ?_⟩, hfz,
    Prod.ext (by simpa using hzw) ((readCovector_def _ _ _).trans hη)⟩
  rcases h with hΓ | ⟨hζ0, h0⟩
  · -- A covector of `Γ` read as `(c_β x, DΦ(z)ᵀ ζ)` is `η ∘ D f(x)` at `x`.
    left
    rw [hadj, ← hcx] at hΓ
    obtain ⟨⟨x', ξ⟩, hp, hx's, hpq⟩ := mem_chartCone_iff.1 hΓ
    rw [readCovector_def] at hpq
    have hx' : x' = x := (scalarDensityChart I β).injOn hx's hx (congrArg Prod.fst hpq)
    subst hx'
    have hξ : ξ = η ∘L mfderiv I J f x :=
      ((mdifferentiable_scalarDensityChart β).comp_mfderiv_symm_bijective hx).1
        ((toDual ℝ E).symm.injective (congrArg Prod.snd hpq))
    rwa [← hξ]
  · -- A nonzero `ζ` with `DΦ(z)ᵀ ζ = 0` is the reading of a nonzero `η` with `η ∘ D f(x) = 0`.
    right
    refine ⟨fun hη0 ↦ hζ0 ?_, ?_⟩
    · have hη0' : η = 0 := hη0
      rw [← hη, hη0']
      exact (toDual ℝ E').symm.map_eq_zero_iff.2 (ContinuousLinearMap.zero_comp _)
    · rw [h0, ← hcx] at hadj
      exact ((scalarDensityChart I β).toDual_symm_comp_mfderiv_symm_eq_zero_iff
        (contMDiffOn_baseSetChart _ β) (contMDiffOn_baseSetChart_symm _ β) hx).1 hadj.symm

/-! ### Continuity of the pushforward -/

namespace DensityWaveFrontSpace

omit [I.Boundaryless] [T2Space X] [J.Boundaryless] [T2Space Y] in
/-- Splitting the cutoff `χ` as `∑ ρ i χ + (1 - ∑ ρ i) χ` splits the pushforward `f_* (χ T)`
accordingly. -/
private theorem cutoffPushforwardCLM_eq_sum_add {ι : Type*} [Fintype ι] (ρ : ι → C^∞⟮I, X; ℝ⟯)
    {χ : C^∞⟮I, X; ℝ⟯} (hχ : HasCompactSupport χ) (T : BundleTest I ℝ (Trivial X ℝ) →L_c[ℝ] ℝ) :
    cutoffPushforwardCLM χ hχ f T = ∑ i, cutoffPushforwardCLM (ρ i * χ) hχ.mul_left f T +
      cutoffPushforwardCLM ((1 - ∑ i, ρ i) * χ) hχ.mul_left f T := by
  rw [← cutoffPushforwardCLM_sum_mul _ _ hχ, ← cutoffPushforwardCLM_add_mul _ _ hχ]
  simp only [add_sub_cancel, one_mul]

omit [I.Boundaryless] in
/-- If a distribution density `S` on `Y` vanishes on a set `O`, its reading in the preferred chart
`c_α` vanishes on every open set `B` of the chart target which `c_α` reads in `O`. -/
private theorem restrictCLM_densityReading_eq_zero {S : BundleTest J ℝ (Trivial Y ℝ) →L_c[ℝ] ℝ}
    {O : Set Y} (hS : IsVanishingOn ⇑S O) (α : Y) {B : Opens E'}
    (hB : ∀ w ∈ B, w ∈ (scalarDensityChart J α).target ∧ (scalarDensityChart J α).symm w ∈ O) :
    (Distribution.restrictCLM (densityReading S α) : 𝓓'(B, ℂ)) = 0 := by
  have h := Trivialization.isVanishingOn_chartComponent
    (t := trivializationAt ℝ (Trivial Y ℝ) α) (scalarDensityChart J α)
    (contMDiffOn_baseSetChart _ α) (by simp) hS 1
  ext φ
  rw [Distribution.restrictCLM_apply, densityReading_def]
  refine h _ fun w hw ↦ ?_
  rw [TestFunction.coe_monoCLM_of_le le_rfl fun w hw ↦ (hB w hw).1] at hw
  exact hB w (φ.tsupport_subset hw)

omit [I.Boundaryless] in
/-- If `f` maps the support of `ψ` away from the points read in `B` by the preferred chart `c_α`,
then the reading of `f_* (ψ T)` in `c_α` vanishes on `B`, for every `T`. -/
private theorem restrictCLM_densityReading_cutoffPushforwardCLM_eq_zero {ψ : C^∞⟮I, X; ℝ⟯}
    (hψ : HasCompactSupport ψ) (α : Y) {B : Opens E'}
    (hB : ∀ w ∈ B, w ∈ (scalarDensityChart J α).target ∧
      (scalarDensityChart J α).symm w ∉ f '' tsupport ψ)
    (T : BundleTest I ℝ (Trivial X ℝ) →L_c[ℝ] ℝ) :
    (Distribution.restrictCLM (densityReading (cutoffPushforwardCLM ψ hψ f T) α) :
      𝓓'(B, ℂ)) = 0 :=
  restrictCLM_densityReading_eq_zero ((isVanishingOn_compl_dsupport _).mono
    (compl_subset_compl.2 ((dsupport_cutoffPushforwardCLM_subset hψ).trans
      (image_mono inter_subset_left)))) α hB

variable {Γ : Set (CotangentBundle I X)}
  (hΓ : IsOpen (zeroSectionCompl (E →L[ℝ] ℝ) (fun x : X ↦ TangentSpace I x →L[ℝ] ℝ) \ Γ))
  (hcone : ∀ p ∈ Γ, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ)
  (hΓ0 : ∀ p ∈ Γ, p.snd ≠ 0)

include hΓ hcone hΓ0 in
/-- **One piece of the pushforward, in charts.** For a cutoff `ψ` supported in the source of the
preferred chart `c_β` of `X`, over the source of the preferred chart `c_α` of `Y`, and in the
support of `χ`, the restriction to `B` of the reading in `c_α` of `f_* (ψ u)` depends continuously
on `u ∈ 𝓓'_Γ(X)`, with values in the reading of `f_* (Γ, supp χ)`. It is the Euclidean pushforward
of the reading of `u` in `c_β`. -/
private theorem exists_restrictCLM_densityReading_cutoffPushforwardCLM {χ ψ : C^∞⟮I, X; ℝ⟯}
    (hψ : HasCompactSupport ψ) (hψχ : tsupport ψ ⊆ tsupport χ) (β : X) (α : Y)
    (hψc : tsupport ψ ⊆ (scalarDensityChart I β).source ∩ f ⁻¹' (scalarDensityChart J α).source)
    (B : Opens E') :
    ∃ P : DensityWaveFrontSpace Γ →L[ℝ] TauCeti.WaveFrontSpace B
        (chartCone J (f.covectorPushforward (tsupport χ) Γ) α ∩ (B : Set E') ×ˢ univ),
      ∀ u, (P u).toDistribution =
        Distribution.restrictCLM
          (densityReading (cutoffPushforwardCLM ψ hψ f u.toFunctional) α) := by
  obtain ⟨ψ', hψ', hψ'L⟩ :=
    f.exists_testFunction_eq_comp_symm (contMDiffOn_baseSetChart_symm _ β) hψ hψc
  have hWc : (f.chartPreimage (scalarDensityChart I β) (scalarDensityChart J α) : Set E) ⊆
      (scalarDensityChart I β).target := fun z hz ↦ (f.mem_chartPreimage.1 hz).1
  -- The reading of `Γ` in `c_β` is a closed cone over the domain `W` of `c_α ∘ f ∘ c_β⁻¹`.
  have hΓW : IsOpen (((f.chartPreimage (scalarDensityChart I β) (scalarDensityChart J α) :
      Set E) ×ˢ {0}ᶜ) \ chartCone I Γ β) := by
    rw [← inter_eq_left.2 (prod_mono hWc subset_rfl), inter_sdiff_assoc]
    exact ((Opens.isOpen _).prod isOpen_compl_singleton).inter (isOpen_diff_chartCone hΓ β)
  -- The Euclidean pushforward lands in the reading of `f_* (Γ, supp χ)`.
  have hcov : covectorPushforward (tsupport ψ') (scalarDensityChart J α ∘ f ∘
      (scalarDensityChart I β).symm) (chartCone I Γ β) ∩ (B : Set E') ×ˢ univ ⊆
      chartCone J (f.covectorPushforward (tsupport χ) Γ) α ∩ (B : Set E') ×ˢ univ := by
    refine inter_subset_inter_left _
      (covectorPushforward_chartCone_subset_chartCone_covectorPushforward β α fun z hz ↦ ?_)
    obtain ⟨x, hx, rfl⟩ := hψ'L hz
    refine ⟨ψ'.tsupport_subset hz, ?_⟩
    rw [(scalarDensityChart I β).left_inv (hψc hx).1]
    exact hψχ hx
  refine ⟨(TauCeti.WaveFrontSpace.restrictCLM hcov).restrictScalars ℝ ∘L
    (TauCeti.WaveFrontSpace.cutoffPushforwardCLM
      (Ω' := ⟨(scalarDensityChart J α).target, (scalarDensityChart J α).open_target⟩) ψ'
      (scalarDensityChart J α ∘ f ∘ (scalarDensityChart I β).symm)
      (f.contDiffOn_chartPreimage (contMDiffOn_baseSetChart_symm _ β)
        (contMDiffOn_baseSetChart _ α)) hΓW
      (fun _ hp _ ht ↦ smul_mem_chartCone hcone hp ht)
      (fun _ hp ↦ ne_zero_of_mem_chartCone hΓ0 hp)).restrictScalars ℝ ∘L
    (TauCeti.WaveFrontSpace.restrictCLM inter_subset_left).restrictScalars ℝ ∘L
    ChartWaveFrontSpace.readingCLM β, fun u ↦ ?_⟩
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    TauCeti.WaveFrontSpace.toDistribution_restrictCLM]
  refine (congrArg Distribution.restrictCLM
    (TauCeti.WaveFrontSpace.toDistribution_cutoffPushforwardCLM _ _ _ _ _ _)).trans ?_
  rw [TauCeti.WaveFrontSpace.toDistribution_restrictCLM,
    ChartWaveFrontSpace.toDistribution_readingCLM, densityChartReadings_read, densityReading_def,
    densityReading_def, chartComponent_cutoffPushforwardCLM_eq
    (t := trivializationAt ℝ (Trivial X ℝ) β) (t' := trivializationAt ℝ (Trivial Y ℝ) α)
    (contMDiffOn_baseSetChart _ β) (contMDiffOn_baseSetChart_symm _ β)
    (contMDiffOn_baseSetChart _ α) f (by simp) (by simp) hψ hψc hψ' u.toFunctional 1]

include hΓ hcone hΓ0 in
/-- **The pushforward, near a point of a chart.** Near each point `z` of the target of the
preferred chart `c_α` of `Y`, the restriction of the reading in `c_α` of `f_* (χ u)` depends
continuously on `u ∈ 𝓓'_Γ(X)`: on a neighbourhood of `z` it is a finite sum of Euclidean
pushforwards of readings of `u` in preferred charts of `X`. -/
private theorem exists_continuous_restrictCLM_densityReading_cutoffPushforwardCLM
    {χ : C^∞⟮I, X; ℝ⟯} (hχ : HasCompactSupport χ) (α : Y) {z : E'}
    (hz : z ∈ (scalarDensityChart J α).target) :
    ∃ B : Opens E', z ∈ B ∧ (B : Set E') ⊆ (scalarDensityChart J α).target ∧
      ∃ P : DensityWaveFrontSpace Γ →L[ℝ] TauCeti.WaveFrontSpace B
        (chartCone J (f.covectorPushforward (tsupport χ) Γ) α ∩ (B : Set E') ×ˢ univ),
        ∀ u, (P u).toDistribution = Distribution.restrictCLM
          (densityReading (cutoffPushforwardCLM χ hχ f u.toFunctional) α) := by
  have hfO : IsOpen (f ⁻¹' (scalarDensityChart J α).source) :=
    (scalarDensityChart J α).open_source.preimage f.contMDiff.continuous
  -- Split `χ` by finitely many functions `ρ i` supported in preferred charts of `X`, with a
  -- remainder `(1 - ∑ ρ) χ` whose support `f` maps away from `y = c_α⁻¹ z`, to a closed set.
  obtain ⟨n, c, ρ, hρ, hyZ⟩ := hχ.exists_tsupport_subset_notMem_image_tsupport_one_sub_sum_mul
    f.contMDiff.continuous (scalarDensityChart J α).open_source
    ((scalarDensityChart J α).map_target hz)
    (U := fun x ↦ (scalarDensityChart I x).source ∩ f ⁻¹' (scalarDensityChart J α).source)
    fun x hx ↦ inter_mem ((scalarDensityChart I x).open_source.mem_nhds
      (mem_baseSetChart_source _ x)) (hfO.mem_nhds hx)
  set σ : C^∞⟮I, X; ℝ⟯ := ∑ i, ρ i
  have hZ : IsClosed (f '' tsupport ⇑((1 - σ) * χ)) :=
    (hχ.mul_left.isCompact.image f.contMDiff.continuous).isClosed
  let B : Opens E' := ⟨(scalarDensityChart J α).target ∩
      (scalarDensityChart J α).symm ⁻¹' (f '' tsupport ⇑((1 - σ) * χ))ᶜ,
    (scalarDensityChart J α).isOpen_inter_preimage_symm hZ.isOpen_compl⟩
  refine ⟨B, ⟨hz, hyZ⟩, inter_subset_left, ?_⟩
  -- The pieces `ρ i χ` of the cutoff.
  have hpiece (i : Fin n) := exists_restrictCLM_densityReading_cutoffPushforwardCLM hΓ hcone hΓ0
    (f := f) (χ := χ) (ψ := ρ i * χ) hχ.mul_left
    (by rw [ContMDiffMap.coe_mul]; exact tsupport_mul_subset_right) (c i) α
    (by rw [ContMDiffMap.coe_mul]; exact tsupport_mul_subset_left.trans (hρ i).2) B
  choose P hP using hpiece
  refine ⟨∑ i, P i, fun u ↦ ?_⟩
  -- Split `f_* (χ u)` along `χ = ∑ ρ i χ + (1 - σ) χ`.
  rw [cutoffPushforwardCLM_eq_sum_add ρ hχ, densityReading_add, map_add,
    restrictCLM_densityReading_cutoffPushforwardCLM_eq_zero hχ.mul_left α (fun w hw ↦ hw)
      u.toFunctional, add_zero, densityReading_sum, map_sum]
  simp [hP]

include hΓ hcone hΓ0 in
/-- **Continuity of the pushforward in the normal topology.** Let `χ` be a compactly supported
smooth function on `X` and `Γ` a cone of nonzero covectors of `X`, closed in the complement of the
zero section. Then the pushforward `T ↦ f_* (χ T)` (`TauCeti.BundleTest.cutoffPushforwardCLM`) is
a continuous linear map from `𝓓'_Γ(X)` to `𝓓'_{f_* (Γ, supp χ)}(Y)`, for the normal topologies,
where `f_* (Γ, supp χ)` is the fixed cone `ContMDiffMap.covectorPushforward`, which contains the
wave front set of every such pushforward by Hörmander's bound (Hörmander, Theorem 8.2.13). -/
def cutoffPushforwardCLM (χ : C^∞⟮I, X; ℝ⟯) (hχ : HasCompactSupport χ) (f : C^∞⟮I, X; J, Y⟯) :
    DensityWaveFrontSpace Γ →L[ℝ] DensityWaveFrontSpace (f.covectorPushforward (tsupport χ) Γ) :=
  let A : DensityWaveFrontSpace Γ →ₗ[ℝ]
      DensityWaveFrontSpace (f.covectorPushforward (tsupport χ) Γ) :=
    { toFun u := ChartWaveFrontSpace.mk (BundleTest.cutoffPushforwardCLM χ hχ f u.toFunctional)
        (waveFrontSet_cutoffPushforwardCLM_subset_covectorPushforward hχ
          u.waveFrontSet_toFunctional_subset)
      map_add' u v := ChartWaveFrontSpace.ext (by simp)
      map_smul' a u := ChartWaveFrontSpace.ext (by simp) }
  ⟨A, ChartWaveFrontSpace.continuous_of_forall_exists_restrictCLM fun α z hz ↦ by
    obtain ⟨B, hzB, hB, P, hP⟩ :=
      exists_continuous_restrictCLM_densityReading_cutoffPushforwardCLM hΓ hcone hΓ0 (f := f)
        hχ α hz
    exact ⟨B, hzB, hB, P.continuous.congr fun u ↦ TauCeti.WaveFrontSpace.ext (by simp [A, hP])⟩⟩

include hΓ hcone hΓ0 in
@[simp]
theorem toFunctional_cutoffPushforwardCLM (χ : C^∞⟮I, X; ℝ⟯) (hχ : HasCompactSupport χ)
    (f : C^∞⟮I, X; J, Y⟯) (u : DensityWaveFrontSpace Γ) :
    (cutoffPushforwardCLM hΓ hcone hΓ0 χ hχ f u).toFunctional =
      BundleTest.cutoffPushforwardCLM χ hχ f u.toFunctional :=
  (rfl)

/-! ### The pushforward along a map proper on a fixed support -/

variable (Γ) in
/-- The members of `𝓓'_Γ(X)` supported in `C`, with the topology induced by the normal topology:
the carrier of the pushforward along a map proper on `C`
(`TauCeti.BundleTest.DensityWaveFrontSpace.pushforwardCLM`). -/
def supportedIn (C : Set X) : Submodule ℝ (DensityWaveFrontSpace Γ) where
  carrier := {u | dsupport ⇑u.toFunctional ⊆ C}
  add_mem' {u v} hu hv := by
    simp only [mem_ofPred_eq, ChartWaveFrontSpace.toFunctional_add] at hu hv ⊢
    exact (dsupport_add_subset _ _).trans (union_subset hu hv)
  zero_mem' := by simp [dsupport_zero]
  smul_mem' a u hu := by
    simp only [mem_ofPred_eq, ChartWaveFrontSpace.toFunctional_smul] at hu ⊢
    exact (dsupport_smul_subset a _).trans hu

@[simp]
theorem mem_supportedIn {C : Set X} {u : DensityWaveFrontSpace Γ} :
    u ∈ supportedIn Γ C ↔ dsupport ⇑u.toFunctional ⊆ C :=
  Iff.rfl

omit [T2Space X] [T2Space Y] in
/-- If `f` is proper on `C`, its coordinate expression `c_α ∘ f ∘ c_β⁻¹` in the preferred charts
`c_β` of `X` and `c_α` of `Y` is proper on `c_β (S ∩ C)` relative to the target of `c_α`, for a
closed set `S` in the source of `c_β` and over the source of `c_α`: its part over a compact `K` is
the image under `c_β` of the compact set `S ∩ C ∩ f⁻¹(c_α⁻¹(K))`. -/
private theorem isCompact_chartPreimage_inter_image_inter_preimage {C : Set X}
    (hC : ∀ K : Set Y, IsCompact K → IsCompact (C ∩ f ⁻¹' K)) {S : Set X} (hS : IsClosed S)
    (β : X) (α : Y)
    (hSc : S ⊆ (scalarDensityChart I β).source ∩ f ⁻¹' (scalarDensityChart J α).source)
    {K : Set E'} (hK : IsCompact K) (hKt : K ⊆ (scalarDensityChart J α).target) :
    IsCompact ((f.chartPreimage (scalarDensityChart I β) (scalarDensityChart J α) : Set E) ∩
      scalarDensityChart I β '' (S ∩ C) ∩
        (scalarDensityChart J α ∘ f ∘ (scalarDensityChart I β).symm) ⁻¹' K) := by
  set c := scalarDensityChart I β
  set c' := scalarDensityChart J α
  have heq : (f.chartPreimage c c' : Set E) ∩ c '' (S ∩ C) ∩ (c' ∘ f ∘ c.symm) ⁻¹' K =
      c '' (S ∩ (C ∩ f ⁻¹' (c'.symm '' K))) := by
    ext z
    simp only [mem_inter_iff, mem_image, mem_preimage, Function.comp_apply]
    constructor
    · rintro ⟨⟨-, x, ⟨hxS, hxC⟩, rfl⟩, hzK⟩
      rw [c.left_inv (hSc hxS).1] at hzK
      exact ⟨x, ⟨hxS, hxC, _, hzK, c'.left_inv (hSc hxS).2⟩, rfl⟩
    · rintro ⟨x, ⟨hxS, hxC, k, hk, hkx⟩, rfl⟩
      refine ⟨⟨f.map_mem_chartPreimage (hSc hxS).1 (hSc hxS).2, x, ⟨hxS, hxC⟩, rfl⟩, ?_⟩
      rw [c.left_inv (hSc hxS).1, ← hkx, c'.right_inv (hKt hk)]
      exact hk
  rw [heq]
  exact ((hC _ (hK.image_of_continuousOn (c'.continuousOn_symm.mono hKt))).inter_left
    hS).image_of_continuousOn (c.continuousOn.mono fun x hx ↦ (hSc hx.1).1)

omit [T2Space Y] in
/-- **The cut-off reading of a member of `𝓓'_Γ(X)` supported in `C`.** Let `ψ'` be a test
function on the domain `W` of `c_α ∘ f ∘ c_β⁻¹` supported in `c_β (supp ψ)`, for a cutoff `ψ`
supported in the source of `c_β`. Multiplying by `ψ'` the reading in `c_β` of the members `u` of
`𝓓'_Γ(X)` supported in `C`, restricted to `W`, is a continuous linear map into the distributions
on `W` supported in `c_β (supp ψ ∩ C)` with wave front set in the part of the reading of `Γ` over
`supp ψ'`. -/
private theorem exists_smulLeftCLM_readingCLM_supportedIn {C : Set X} {ψ : C^∞⟮I, X; ℝ⟯}
    (β : X) (α : Y) (hψc : tsupport ψ ⊆ (scalarDensityChart I β).source)
    {ψ' : 𝓓(f.chartPreimage (scalarDensityChart I β) (scalarDensityChart J α), ℝ)}
    (hψ'L : tsupport ψ' ⊆ scalarDensityChart I β '' tsupport ψ) :
    ∃ Q : supportedIn Γ C →L[ℝ] TauCeti.WaveFrontSpace.supportedIn
        (f.chartPreimage (scalarDensityChart I β) (scalarDensityChart J α))
        (chartCone I Γ β ∩ tsupport ψ' ×ˢ univ) (scalarDensityChart I β '' (tsupport ψ ∩ C)),
      ∀ u, (Q u).val.toDistribution = Distribution.smulLeftCLM
        ψ'.contDiff (Distribution.restrictCLM
          (densityReading (u : DensityWaveFrontSpace Γ).toFunctional β)) := by
  let R : DensityWaveFrontSpace Γ →L[ℝ] TauCeti.WaveFrontSpace (f.chartPreimage
      (scalarDensityChart I β) (scalarDensityChart J α)) (chartCone I Γ β ∩ tsupport ψ' ×ˢ univ) :=
    (TauCeti.WaveFrontSpace.smulLeftCLM ψ'.contDiff subset_rfl).restrictScalars ℝ ∘L
      (TauCeti.WaveFrontSpace.restrictCLM inter_subset_left).restrictScalars ℝ ∘L
        ChartWaveFrontSpace.readingCLM β
  have hRu (u : DensityWaveFrontSpace Γ) : (R u).toDistribution = Distribution.smulLeftCLM
      ψ'.contDiff (Distribution.restrictCLM (densityReading u.toFunctional β)) := by
    simp [R]
  -- A point of `supp ψ'` in the support of the reading is `c_β x` for some `x ∈ supp ψ ∩ supp u`.
  have hR (u : supportedIn Γ C) :
      R u ∈ TauCeti.WaveFrontSpace.supportedIn _ _
        (scalarDensityChart I β '' (tsupport ψ ∩ C)) := by
    refine TauCeti.WaveFrontSpace.mem_supportedIn.2 fun z hz ↦ ?_
    rw [hRu] at hz
    obtain ⟨hzψ, hzR⟩ := Distribution.dsupport_smulLeftCLM_subset_inter _ _ hz
    obtain ⟨x, hxψ, rfl⟩ := hψ'L hzψ
    rw [funext (Distribution.restrictCLM_apply (densityReading _ β)), densityReading_def] at hzR
    have hxu := (trivializationAt ℝ (Trivial X ℝ) β).dsupport_chartComponent_inter_target_subset
      (scalarDensityChart I β) (contMDiffOn_baseSetChart _ β) (by simp) _ 1
      ⟨Distribution.dsupport_comp_monoCLM_subset _ hzR,
        (scalarDensityChart I β).map_source (hψc hxψ)⟩
    rw [mem_preimage, (scalarDensityChart I β).left_inv (hψc hxψ)] at hxu
    exact ⟨x, ⟨hxψ, mem_supportedIn.1 u.property hxu⟩, rfl⟩
  exact ⟨{ toFun u := ⟨R u, hR u⟩
           map_add' u v := Subtype.ext (by simp)
           map_smul' a u := Subtype.ext (by simp)
           cont := (R.continuous.comp continuous_subtypeVal).subtype_mk _ },
    fun u ↦ hRu u⟩

include hΓ in
omit [T2Space X] [T2Space Y] in
/-- The part of the reading of `Γ` in the preferred chart `c_β` over a closed set `S`, over the
domain of the coordinate expression `c_α ∘ f ∘ c_β⁻¹`, is closed in that domain times
`E \ {0}`. -/
private theorem isOpen_chartPreimage_prod_sdiff_chartCone_inter (β : X) (α : Y) {S : Set E}
    (hS : IsClosed S) :
    IsOpen (((f.chartPreimage (scalarDensityChart I β) (scalarDensityChart J α) : Set E) ×ˢ
      {0}ᶜ) \ (chartCone I Γ β ∩ S ×ˢ univ)) := by
  have hWc : (f.chartPreimage (scalarDensityChart I β) (scalarDensityChart J α) : Set E) ⊆
      (scalarDensityChart I β).target := fun z hz ↦ (f.mem_chartPreimage.1 hz).1
  rw [sdiff_inter, ← inter_eq_left.2 (prod_mono hWc subset_rfl), inter_sdiff_assoc]
  exact (((Opens.isOpen _).prod isOpen_compl_singleton).inter (isOpen_diff_chartCone hΓ β)).union
    ((((Opens.isOpen _).prod isOpen_compl_singleton).inter
      (((scalarDensityChart I β).open_target).prod isOpen_compl_singleton)).sdiff
        (hS.prod isClosed_univ))

include hΓ hcone hΓ0 in
/-- **One piece of the pushforward along a map proper on `C`, in charts.** For a cutoff `ψ`
supported in the source of the preferred chart `c_β` of `X` and over the source of the preferred
chart `c_α` of `Y`, the restriction to `B` of the reading in `c_α` of `f_* (ψ u)` depends
continuously on the members `u` of `𝓓'_Γ(X)` supported in `C`, with values in the reading of the
fixed cone `f_* (Γ, C)`. It is the Euclidean pushforward of the reading of `ψ u` in `c_β`, a
distribution supported in `c_β (supp ψ ∩ C)` with wave front set over that set, along a map proper
on it. -/
private theorem exists_restrictCLM_densityReading_cutoffPushforwardCLM_supportedIn {C : Set X}
    (hC : ∀ K : Set Y, IsCompact K → IsCompact (C ∩ f ⁻¹' K)) (hΓC : ∀ p ∈ Γ, p.proj ∈ C)
    {ψ : C^∞⟮I, X; ℝ⟯} (hψ : HasCompactSupport ψ) (β : X) (α : Y)
    (hψc : tsupport ψ ⊆ (scalarDensityChart I β).source ∩ f ⁻¹' (scalarDensityChart J α).source)
    (B : Opens E') :
    ∃ P : supportedIn Γ C →L[ℝ] TauCeti.WaveFrontSpace B
        (chartCone J (f.covectorPushforward C Γ) α ∩ (B : Set E') ×ˢ univ),
      ∀ u : supportedIn Γ C, (P u).toDistribution = Distribution.restrictCLM
        (densityReading (BundleTest.cutoffPushforwardCLM ψ hψ f
          (u : DensityWaveFrontSpace Γ).toFunctional) α) := by
  set c := scalarDensityChart I β
  set c' := scalarDensityChart J α
  set W := f.chartPreimage c c'
  obtain ⟨ψ', hψ', hψ'L⟩ :=
    f.exists_testFunction_eq_comp_symm (contMDiffOn_baseSetChart_symm _ β) hψ hψc
  -- The reading `Γψ` of `Γ` in `c_β` over `supp ψ'`, with base points in `c_β (supp ψ ∩ C)`.
  set Γψ := chartCone I Γ β ∩ tsupport ψ' ×ˢ univ
  have hΓψC : ∀ p ∈ Γψ, p.1 ∈ c '' (tsupport ψ ∩ C) := by
    rintro p ⟨hp, hpψ, -⟩
    obtain ⟨x, hx, hxp⟩ := hψ'L hpψ
    obtain ⟨q, hq, hqs, hqp⟩ := mem_chartCone_iff.1 hp
    have hqx : q.proj = x := c.injOn hqs (hψc hx).1 ((congrArg Prod.fst hqp).trans hxp.symm)
    exact ⟨x, ⟨hx, hqx ▸ hΓC q hq⟩, hxp⟩
  have hconeψ : ∀ p ∈ Γψ, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γψ :=
    fun _ hp _ ht ↦ ⟨smul_mem_chartCone hcone hp.1 ht, hp.2.1, mem_univ _⟩
  have hΓψ0 : ∀ p ∈ Γψ, p.2 ≠ 0 := fun _ hp ↦ ne_zero_of_mem_chartCone hΓ0 hp.1
  obtain ⟨Q, hQ⟩ := exists_smulLeftCLM_readingCLM_supportedIn (Γ := Γ) (C := C) β α
    (fun x hx ↦ (hψc hx).1) hψ'L
  -- The Euclidean pushforward lands in the reading of `f_* (Γ, C)`.
  have hcov : covectorPushforward ((W : Set E) ∩ c '' (tsupport ψ ∩ C)) (c' ∘ f ∘ c.symm) Γψ ∩
      (B : Set E') ×ˢ univ ⊆ chartCone J (f.covectorPushforward C Γ) α ∩ (B : Set E') ×ˢ univ :=
    inter_subset_inter_left _ ((covectorPushforward_mono subset_rfl inter_subset_left).trans
      (covectorPushforward_chartCone_subset_chartCone_covectorPushforward β α
        fun z ⟨hzW, x, ⟨hxψ, hxC⟩, hxz⟩ ↦ ⟨hzW, by rwa [← hxz, c.left_inv (hψc hxψ).1]⟩))
  have hΦ := f.contDiffOn_chartPreimage (c := c) (c' := c') (contMDiffOn_baseSetChart_symm _ β)
    (contMDiffOn_baseSetChart _ α)
  refine ⟨(TauCeti.WaveFrontSpace.restrictCLM hcov).restrictScalars ℝ ∘L
    (TauCeti.WaveFrontSpace.pushforwardCLM (Ω' := ⟨c'.target, c'.open_target⟩) _ hΦ
      (fun K hK hKt ↦ isCompact_chartPreimage_inter_image_inter_preimage hC (isClosed_tsupport ψ)
        β α hψc hK hKt) hΓψC (isOpen_chartPreimage_prod_sdiff_chartCone_inter hΓ β α
          (isClosed_tsupport _)) hconeψ hΓψ0).restrictScalars ℝ ∘L Q, fun u ↦ ?_⟩
  -- The pushforward of `ψ' v` is the pushforward of `v` cut off by `ψ'`.
  have key (S : 𝓓'(W, ℂ)) (hS : S = Distribution.smulLeftCLM ψ'.contDiff
      (Distribution.restrictCLM (densityReading (u : DensityWaveFrontSpace Γ).toFunctional β)))
      (hp : Distribution.IsProperOnSupport S (c' ∘ f ∘ c.symm) ⟨c'.target, c'.open_target⟩) :
      Distribution.pushforward S _ hΦ hp = Distribution.cutoffPushforwardCLM ψ' _ hΦ
        (Distribution.restrictCLM
          (densityReading (u : DensityWaveFrontSpace Γ).toFunctional β)) := by
    subst hS
    exact Distribution.pushforward_smulLeftCLM ψ' _ hp
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    TauCeti.WaveFrontSpace.toDistribution_restrictCLM]
  rw [TauCeti.WaveFrontSpace.toDistribution_pushforwardCLM, key _ (hQ u), densityReading_def,
    densityReading_def, chartComponent_cutoffPushforwardCLM_eq
    (t := trivializationAt ℝ (Trivial X ℝ) β) (t' := trivializationAt ℝ (Trivial Y ℝ) α)
    (contMDiffOn_baseSetChart _ β) (contMDiffOn_baseSetChart_symm _ β)
    (contMDiffOn_baseSetChart _ α) f (by simp) (by simp) hψ hψc hψ' _ 1]

include hΓ hcone hΓ0 in
/-- **The pushforward along a map proper on `C`, near a point of a chart.** Near each point `z`
of the target of the preferred chart `c_α` of `Y`, the restriction of the reading in `c_α` of
`f_* u` depends continuously on the members `u` of `𝓓'_Γ(X)` supported in `C`. Over a compact
neighbourhood `K` of `c_α⁻¹ z`, `f_* u` is `f_* (χ u)` for a cutoff `χ` equal to one near the
compact set `C ∩ f⁻¹(K)`, which splits into pieces in preferred charts of `X`. -/
private theorem exists_continuous_restrictCLM_densityReading_pushforward {C : Set X}
    (hC : ∀ K : Set Y, IsCompact K → IsCompact (C ∩ f ⁻¹' K)) (hΓC : ∀ p ∈ Γ, p.proj ∈ C)
    (α : Y) {z : E'} (hz : z ∈ (scalarDensityChart J α).target) :
    ∃ B : Opens E', z ∈ B ∧ (B : Set E') ⊆ (scalarDensityChart J α).target ∧
      ∃ P : supportedIn Γ C →L[ℝ] TauCeti.WaveFrontSpace B
          (chartCone J (f.covectorPushforward C Γ) α ∩ (B : Set E') ×ˢ univ),
        ∀ u : supportedIn Γ C, (P u).toDistribution = Distribution.restrictCLM
          (densityReading (pushforward (u : DensityWaveFrontSpace Γ).toFunctional f
            (isProperOnSupport_of_dsupport_subset hC (mem_supportedIn.1 u.property))) α) := by
  set c' := scalarDensityChart J α
  have hy : c'.symm z ∈ c'.source := c'.map_target hz
  have hfO : IsOpen (f ⁻¹' c'.source) := c'.open_source.preimage f.contMDiff.continuous
  -- A compact neighbourhood `K` of `y = c_α⁻¹ z`, and a cutoff `χ` equal to one near `C ∩ f⁻¹(K)`.
  have := J.locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace H' Y
  obtain ⟨K, hKc, hKy⟩ := exists_compact_mem_nhds (c'.symm z)
  obtain ⟨χ, hχ, hχ1⟩ := (hC K hKc).exists_contMDiffMap_one_nhds_hasCompactSupport I
  -- Split `χ` by finitely many functions `ρ i` supported in preferred charts of `X`, with a
  -- remainder `(1 - ∑ ρ) χ` whose support `f` maps away from `y`, to a closed set.
  obtain ⟨n, c, ρ, hρ, hyZ⟩ := hχ.exists_tsupport_subset_notMem_image_tsupport_one_sub_sum_mul
    f.contMDiff.continuous c'.open_source hy
    (U := fun x ↦ (scalarDensityChart I x).source ∩ f ⁻¹' c'.source)
    fun x hx ↦ inter_mem ((scalarDensityChart I x).open_source.mem_nhds
      (mem_baseSetChart_source _ x)) (hfO.mem_nhds hx)
  set σ : C^∞⟮I, X; ℝ⟯ := ∑ i, ρ i
  have hZ : IsClosed (f '' tsupport ⇑((1 - σ) * χ)) :=
    (hχ.mul_left.isCompact.image f.contMDiff.continuous).isClosed
  let B : Opens E' := ⟨c'.target ∩ c'.symm ⁻¹' ((f '' tsupport ⇑((1 - σ) * χ))ᶜ ∩ interior K),
    c'.isOpen_inter_preimage_symm (hZ.isOpen_compl.inter isOpen_interior)⟩
  have hB (w : E') (hw : w ∈ B) : w ∈ c'.target ∧
      c'.symm w ∉ f '' tsupport ⇑((1 - σ) * χ) ∧ c'.symm w ∈ interior K := hw
  refine ⟨B, ⟨hz, hyZ, mem_interior_iff_mem_nhds.2 hKy⟩, inter_subset_left, ?_⟩
  -- The pieces `ρ i χ` of the cutoff.
  have hpiece (i : Fin n) :=
    exists_restrictCLM_densityReading_cutoffPushforwardCLM_supportedIn hΓ hcone hΓ0 hC hΓC
      (ψ := ρ i * χ) hχ.mul_left (c i) α
      (by rw [ContMDiffMap.coe_mul]; exact tsupport_mul_subset_left.trans (hρ i).2) B
  choose P hP using hpiece
  refine ⟨∑ i, P i, fun u ↦ ?_⟩
  set T := (u : DensityWaveFrontSpace Γ).toFunctional
  -- Over `interior K`, `f_* T` agrees with `f_* (χ T)`.
  have hvan : IsVanishingOn ⇑(pushforward T f
      (isProperOnSupport_of_dsupport_subset hC (mem_supportedIn.1 u.property)) -
        BundleTest.cutoffPushforwardCLM χ hχ f T) (interior K) := isVanishingOn_iff.2 fun s hs ↦ by
    rw [_root_.sub_apply, pushforward_apply_eq_cutoffCompCLM _ s hχ
      (hχ1.filter_mono (nhdsSet_mono (inter_subset_inter (mem_supportedIn.1 u.property)
        (preimage_mono (hs.trans interior_subset))))), BundleTest.cutoffPushforwardCLM_apply,
      sub_self]
  have hK := restrictCLM_densityReading_eq_zero hvan α (B := B)
    fun w hw ↦ ⟨(hB w hw).1, (hB w hw).2.2⟩
  have hsub (S S' : BundleTest J ℝ (Trivial Y ℝ) →L_c[ℝ] ℝ) :
      densityReading (S - S') α = densityReading S α - densityReading S' α := by
    simpa using map_sub ((densityChartReadings J).read α) S S'
  rw [hsub, map_sub, sub_eq_zero] at hK
  -- Split `f_* (χ T)` along `χ = ∑ ρ i χ + (1 - σ) χ`.
  rw [hK, cutoffPushforwardCLM_eq_sum_add ρ hχ, densityReading_add, map_add,
    restrictCLM_densityReading_cutoffPushforwardCLM_eq_zero hχ.mul_left α
      (fun w hw ↦ ⟨(hB w hw).1, (hB w hw).2.1⟩) T, add_zero, densityReading_sum, map_sum]
  simp [hP, T]

include hΓ hcone hΓ0 in
/-- **Continuity of the pushforward along a map proper on a fixed support.** Let `C ⊆ X` be a set
on which `f` is proper: the part `C ∩ f⁻¹(K)` of `C` over every compact `K ⊆ Y` is compact. Let `Γ`
be a cone of nonzero covectors of `X`, closed in the complement of the zero section, whose base
points lie in `C`. Then the pushforward `T ↦ f_* T` (`TauCeti.BundleTest.pushforward`) is a
continuous linear map from the members of `𝓓'_Γ(X)` supported in `C` to `𝓓'_{f_* (Γ, C)}(Y)`, for
the normal topologies, where `f_* (Γ, C)` is the fixed cone `ContMDiffMap.covectorPushforward`,
which contains the wave front set of every such pushforward by Hörmander's bound (Hörmander,
Theorem 8.2.13). Unlike the pushforward with a fixed cutoff
(`TauCeti.BundleTest.DensityWaveFrontSpace.cutoffPushforwardCLM`), the supports need not be
compact, and the target cone records critical points of `f` only over `C`. -/
def pushforwardCLM {C : Set X} (f : C^∞⟮I, X; J, Y⟯)
    (hC : ∀ K : Set Y, IsCompact K → IsCompact (C ∩ f ⁻¹' K)) (hΓC : ∀ p ∈ Γ, p.proj ∈ C) :
    supportedIn Γ C →L[ℝ] DensityWaveFrontSpace (f.covectorPushforward C Γ) :=
  let A : supportedIn Γ C →ₗ[ℝ] DensityWaveFrontSpace (f.covectorPushforward C Γ) :=
    { toFun u := ChartWaveFrontSpace.mk (pushforward (u : DensityWaveFrontSpace Γ).toFunctional f
          (isProperOnSupport_of_dsupport_subset hC (mem_supportedIn.1 u.property)))
        (waveFrontSet_pushforward_subset_covectorPushforward _ (mem_supportedIn.1 u.property)
          (u : DensityWaveFrontSpace Γ).waveFrontSet_toFunctional_subset)
      map_add' u v := ChartWaveFrontSpace.ext (by simp [pushforward_add
        (isProperOnSupport_of_dsupport_subset hC (mem_supportedIn.1 u.property))
        (isProperOnSupport_of_dsupport_subset hC (mem_supportedIn.1 v.property))])
      map_smul' a u := ChartWaveFrontSpace.ext (by simp [pushforward_smul
        (isProperOnSupport_of_dsupport_subset hC (mem_supportedIn.1 u.property)) a]) }
  ⟨A, ChartWaveFrontSpace.continuous_of_forall_exists_restrictCLM fun α z hz ↦ by
    obtain ⟨B, hzB, hB, P, hP⟩ :=
      exists_continuous_restrictCLM_densityReading_pushforward hΓ hcone hΓ0 (f := f) hC hΓC α hz
    exact ⟨B, hzB, hB, P.continuous.congr fun u ↦ TauCeti.WaveFrontSpace.ext (by simp [A, hP])⟩⟩

include hΓ hcone hΓ0 in
@[simp]
theorem toFunctional_pushforwardCLM {C : Set X} (f : C^∞⟮I, X; J, Y⟯)
    (hC : ∀ K : Set Y, IsCompact K → IsCompact (C ∩ f ⁻¹' K)) (hΓC : ∀ p ∈ Γ, p.proj ∈ C)
    (u : supportedIn Γ C) :
    (pushforwardCLM hΓ hcone hΓ0 f hC hΓC u).toFunctional =
      pushforward (u : DensityWaveFrontSpace Γ).toFunctional f
        (isProperOnSupport_of_dsupport_subset hC (mem_supportedIn.1 u.property)) :=
  (rfl)

end DensityWaveFrontSpace

end TauCeti.BundleTest
