/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.NormalTopology.SmoothMap
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.Density
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Pushforward
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart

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
`TauCeti.BundleTest.waveFrontSet_cutoffPushforwardCLM_subset_covectorPushforward`), which depends
on `Γ` and `supp χ` but not on `T`. The covectors `η ≠ 0` with `η ∘ D f(x) = 0` lie over critical
points of `f` and cannot be omitted. This file proves that the pushforward is continuous for the
normal topologies of Hörmander's spaces of distribution densities on the manifolds
(`TauCeti.BundleTest.DensityWaveFrontSpace.cutoffPushforwardCLM`):

`f_* (χ ·) : 𝓓'_Γ(X) →L[ℝ] 𝓓'_{f_* (Γ, supp χ)}(Y)`.

This is the manifold version of the continuity of the pushforward in the normal topology
(Brouder, Dang and Hélein, §6; `TauCeti.WaveFrontSpace.cutoffPushforwardCLM` on open subsets of
Euclidean spaces).

## The argument

Continuity into `𝓓'_{f_* (Γ, supp χ)}(Y)` is checked near each point `z` of each preferred chart
target `c'(dom c')`
(`TauCeti.BundleTest.DensityWaveFrontSpace.continuous_of_forall_exists_restrictCLM`). Let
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

## Main declarations

* `ContMDiffMap.covectorPushforward`: the cone `f_* (Γ, K)` of covectors of `Y` pushed forward
  from a cone `Γ` of covectors of `X` over a set `K`.
* `TauCeti.BundleTest.waveFrontSet_cutoffPushforwardCLM_subset_covectorPushforward`: Hörmander's
  bound for `f_* (χ T)` with the fixed cone.
* `TauCeti.BundleTest.covectorPushforward_chartCone_subset_chartCone_covectorPushforward`: the
  pushed-forward cone, read in charts.
* `TauCeti.BundleTest.DensityWaveFrontSpace.cutoffPushforwardCLM`: the pushforward
  `𝓓'_Γ(X) →L[ℝ] 𝓓'_{f_* (Γ, supp χ)}(Y)`, with
  `TauCeti.BundleTest.DensityWaveFrontSpace.toDensity_cutoffPushforwardCLM`.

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

namespace ContMDiffMap

/-- The **pushforward `f_* (Γ, K)` of a set `Γ` of covectors of `X` over a set `K`** along `f`: the
covectors `η` at points `f x`, `x ∈ K`, whose pullback `η ∘ D f(x)` lies in `Γ`, together with the
nonzero covectors `η` at such points with `η ∘ D f(x) = 0`. By Hörmander's bound it contains the
wave front set of the pushforward `f_* (χ T)` whenever `supp χ ⊆ K` and the wave front set of `T`
lies in `Γ` (`TauCeti.BundleTest.waveFrontSet_cutoffPushforwardCLM_subset_covectorPushforward`).
This is the manifold version of `TauCeti.covectorPushforward`. -/
def covectorPushforward (f : C^∞⟮I, X; J, Y⟯) (K : Set X) (Γ : Set (TauCeti.CotangentBundle I X)) :
    Set (TauCeti.CotangentBundle J Y) :=
  {p | ∃ x ∈ K, f x = p.proj ∧ (TotalSpace.mk x (p.snd ∘L mfderiv I J f x) ∈ Γ ∨
    (p.snd ≠ 0 ∧ p.snd ∘L mfderiv I J f x = 0))}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] [IsManifold I ∞ X]
  [FiniteDimensional ℝ E'] [J.Boundaryless] [T2Space Y] [IsManifold J ∞ Y] in
theorem mem_covectorPushforward {f : C^∞⟮I, X; J, Y⟯} {K : Set X}
    {Γ : Set (TauCeti.CotangentBundle I X)} {p : TauCeti.CotangentBundle J Y} :
    p ∈ f.covectorPushforward K Γ ↔ ∃ x ∈ K, f x = p.proj ∧
      (TotalSpace.mk x (p.snd ∘L mfderiv I J f x) ∈ Γ ∨
        (p.snd ≠ 0 ∧ p.snd ∘L mfderiv I J f x = 0)) :=
  Iff.rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] [IsManifold I ∞ X]
  [FiniteDimensional ℝ E'] [J.Boundaryless] [T2Space Y] [IsManifold J ∞ Y] in
/-- `f_* (Γ, K)` is monotone in `K` and in `Γ`. -/
theorem covectorPushforward_mono {f : C^∞⟮I, X; J, Y⟯} {K K' : Set X}
    {Γ Γ' : Set (TauCeti.CotangentBundle I X)} (hK : K ⊆ K') (hΓ : Γ ⊆ Γ') :
    f.covectorPushforward K Γ ⊆ f.covectorPushforward K' Γ' := fun _ ⟨x, hx, hxp, h⟩ ↦
  ⟨x, hK hx, hxp, h.imp_left fun h ↦ hΓ h⟩

end ContMDiffMap

namespace TauCeti.BundleTest

open BundleDistribution

variable {f : C^∞⟮I, X; J, Y⟯}

/-- **Hörmander's bound with a fixed cone.** If the wave front set of a distribution density `T`
lies in `Γ`, the wave front set of its pushforward `f_* (χ T)` lies in `f_* (Γ, supp χ)`. -/
theorem waveFrontSet_cutoffPushforwardCLM_subset_covectorPushforward {χ : C^∞⟮I, X; ℝ⟯}
    (hχ : HasCompactSupport χ) {T : BundleTest I ℝ (Trivial X ℝ) →L_c[ℝ] ℝ}
    {Γ : Set (CotangentBundle I X)} (hT : waveFrontSet I T ⊆ Γ) :
    waveFrontSet J (cutoffPushforwardCLM χ hχ f T) ⊆ f.covectorPushforward (tsupport χ) Γ := by
  intro p hp
  obtain ⟨x, hx, hxp, h⟩ := waveFrontSet_cutoffPushforwardCLM_subset hχ f T hp
  exact ⟨x, hx.1, hxp, h.symm.imp (fun h ↦ hT h) fun h ↦ ⟨(mem_waveFrontSet_iff.1 hp).1, h⟩⟩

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
  obtain ⟨η, hη⟩ := exists_toDual_symm_comp_mfderiv_symm_eq hfz ζ
  -- By the chain rule, `DΦ(z)ᵀ ζ` is the reading of `η ∘ D f(x)` in `c_β`.
  have hadj := adjoint_fderiv_toDual_symm_comp_mfderiv_symm_chart (f := f) hx hfz η
  rw [hη, hcx] at hadj
  refine mem_chartCone_iff.2 ⟨TotalSpace.mk (f x) η, ⟨x, hzK, rfl, ?_⟩, hfz,
    Prod.ext (by simpa using hzw) hη⟩
  rcases h with hΓ | ⟨hζ0, h0⟩
  · -- A covector of `Γ` read as `(c_β x, DΦ(z)ᵀ ζ)` is `η ∘ D f(x)` at `x`.
    left
    rw [hadj, ← hcx] at hΓ
    obtain ⟨⟨x', ξ⟩, hp, hx's, hpq⟩ := mem_chartCone_iff.1 hΓ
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
  conv_lhs => rw [← smulLeftDualCLM_one T, ← add_sub_cancel (∑ i, ρ i) 1, smulLeftDualCLM_add,
    _root_.add_apply, smulLeftDualCLM_sum, _root_.sum_apply, map_add, map_sum]
  simp only [cutoffPushforwardCLM_smulLeftDualCLM]

omit [I.Boundaryless] in
/-- If `f` maps the support of `ψ` away from the points read in `B` by the preferred chart `c_α`,
then the reading of `f_* (ψ T)` in `c_α` vanishes on `B`, for every `T`. -/
private theorem restrictCLM_densityReading_cutoffPushforwardCLM_eq_zero {ψ : C^∞⟮I, X; ℝ⟯}
    (hψ : HasCompactSupport ψ) (α : Y) {B : Opens E'}
    (hB : ∀ w ∈ B, w ∈ (scalarDensityChart J α).target ∧
      (scalarDensityChart J α).symm w ∉ f '' tsupport ψ)
    (T : BundleTest I ℝ (Trivial X ℝ) →L_c[ℝ] ℝ) :
    (Distribution.restrictCLM (densityReading (cutoffPushforwardCLM ψ hψ f T) α) :
      𝓓'(B, ℂ)) = 0 := by
  have hvan : IsVanishingOn ⇑(cutoffPushforwardCLM ψ hψ f T) (f '' tsupport ψ)ᶜ :=
    (isVanishingOn_compl_dsupport _).mono (compl_subset_compl.2
      ((dsupport_cutoffPushforwardCLM_subset hψ).trans (image_mono inter_subset_left)))
  have h := Trivialization.isVanishingOn_chartComponent
    (t := trivializationAt ℝ (Trivial Y ℝ) α) (scalarDensityChart J α)
    (contMDiffOn_baseSetChart _ α) (by simp) hvan 1
  ext φ
  rw [Distribution.restrictCLM_apply, densityReading_def]
  refine h _ fun w hw ↦ ?_
  rw [TestFunction.coe_monoCLM_of_le le_rfl fun w hw ↦ (hB w hw).1] at hw
  exact hB w (φ.tsupport_subset hw)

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
        Distribution.restrictCLM (densityReading (cutoffPushforwardCLM ψ hψ f u.toDensity) α) := by
  obtain ⟨ψ', hψ', hψ'L⟩ :=
    exists_testFunction_eq_comp_symm (contMDiffOn_baseSetChart_symm _ β) f hψ hψc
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
    densityReadingCLM β, fun u ↦ ?_⟩
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    TauCeti.WaveFrontSpace.toDistribution_restrictCLM]
  refine (congrArg Distribution.restrictCLM
    (TauCeti.WaveFrontSpace.toDistribution_cutoffPushforwardCLM _ _ _ _ _ _)).trans ?_
  rw [TauCeti.WaveFrontSpace.toDistribution_restrictCLM, toDistribution_densityReadingCLM,
    densityReading_def, densityReading_def, chartComponent_cutoffPushforwardCLM_eq
    (t := trivializationAt ℝ (Trivial X ℝ) β) (t' := trivializationAt ℝ (Trivial Y ℝ) α)
    (contMDiffOn_baseSetChart _ β) (contMDiffOn_baseSetChart_symm _ β)
    (contMDiffOn_baseSetChart _ α) f (by simp) (by simp) hψ hψc hψ' u.toDensity 1]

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
          (densityReading (cutoffPushforwardCLM χ hχ f u.toDensity) α) := by
  have := I.locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace H X
  have hfO : IsOpen (f ⁻¹' (scalarDensityChart J α).source) :=
    (scalarDensityChart J α).open_source.preimage f.contMDiff.continuous
  -- The points of `supp χ` over `y = c_α⁻¹ z` lie in the interior of a compact `L ⊆ f⁻¹(dom c_α)`,
  -- on which a finite partition of unity `ρ` is subordinate to the preferred charts of `X`.
  have hy := (scalarDensityChart J α).map_target hz
  obtain ⟨L, hL, hKL, hLO⟩ := exists_compact_between
    (hχ.inter_right (isClosed_singleton.preimage f.contMDiff.continuous)) hfO
    fun x hx ↦ by rwa [mem_preimage, mem_singleton_iff.1 hx.2]
  obtain ⟨ι, _, fs, hfs⟩ := hL.exists_smoothBumpCovering_isSubordinate (I := I)
    (U := fun x ↦ (scalarDensityChart I x).source ∩ f ⁻¹' (scalarDensityChart J α).source)
    fun x hx ↦ inter_mem ((scalarDensityChart I x).open_source.mem_nhds
      (mem_baseSetChart_source _ x)) (hfO.mem_nhds (hLO hx))
  set ρ := fs.toSmoothPartitionOfUnity
  have hρ := hfs.toSmoothPartitionOfUnity
  set σ : C^∞⟮I, X; ℝ⟯ := ∑ i, ρ i
  -- The remainder `(1 - σ) χ` vanishes on the interior of `L`, so `f` maps its support away
  -- from `y`, to a closed set.
  have hZ : IsClosed (f '' tsupport ⇑((1 - σ) * χ)) :=
    (hχ.mul_left.isCompact.image f.contMDiff.continuous).isClosed
  have hyZ : (scalarDensityChart J α).symm z ∉ f '' tsupport ⇑((1 - σ) * χ) := by
    rintro ⟨x, hx, hxy⟩
    rw [ContMDiffMap.coe_mul] at hx
    have hxL : x ∈ interior L := hKL ⟨tsupport_mul_subset_right hx, hxy⟩
    refine (notMem_tsupport_iff_eventuallyEq.2 ?_) (tsupport_mul_subset_left hx)
    filter_upwards [isOpen_interior.mem_nhds hxL] with w hw
    have h1 := ρ.sum_eq_one (interior_subset hw)
    rw [finsum_eq_sum_of_fintype] at h1
    simp [σ, h1]
  let B : Opens E' := ⟨(scalarDensityChart J α).target ∩
      (scalarDensityChart J α).symm ⁻¹' (f '' tsupport ⇑((1 - σ) * χ))ᶜ,
    (scalarDensityChart J α).isOpen_inter_preimage_symm hZ.isOpen_compl⟩
  refine ⟨B, ⟨hz, hyZ⟩, inter_subset_left, ?_⟩
  -- The pieces `ρ i χ` of the cutoff.
  have hpiece (i : ι) := exists_restrictCLM_densityReading_cutoffPushforwardCLM hΓ hcone hΓ0
    (f := f) (χ := χ) (ψ := ρ i * χ) hχ.mul_left
    (by rw [ContMDiffMap.coe_mul]; exact tsupport_mul_subset_right) (fs.c i) α
    (by rw [ContMDiffMap.coe_mul]; exact tsupport_mul_subset_left.trans (hρ i)) B
  choose P hP using hpiece
  refine ⟨∑ i, P i, fun u ↦ ?_⟩
  -- Split `f_* (χ u)` along `χ = ∑ ρ i χ + (1 - σ) χ`.
  rw [cutoffPushforwardCLM_eq_sum_add ρ hχ, densityReading_add, map_add,
    restrictCLM_densityReading_cutoffPushforwardCLM_eq_zero hχ.mul_left α (fun w hw ↦ hw)
      u.toDensity, add_zero, densityReading_sum, map_sum, _root_.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ hP i u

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
    { toFun u := mk (BundleTest.cutoffPushforwardCLM χ hχ f u.toDensity)
        (waveFrontSet_cutoffPushforwardCLM_subset_covectorPushforward hχ
          u.waveFrontSet_toDensity_subset)
      map_add' u v := ext (by simp)
      map_smul' a u := ext (by simp) }
  ⟨A, continuous_of_forall_exists_restrictCLM fun α z hz ↦ by
    obtain ⟨B, hzB, hB, P, hP⟩ :=
      exists_continuous_restrictCLM_densityReading_cutoffPushforwardCLM hΓ hcone hΓ0 (f := f)
        hχ α hz
    exact ⟨B, hzB, hB, P.continuous.congr fun u ↦ TauCeti.WaveFrontSpace.ext (by simp [A, hP])⟩⟩

include hΓ hcone hΓ0 in
@[simp]
theorem toDensity_cutoffPushforwardCLM (χ : C^∞⟮I, X; ℝ⟯) (hχ : HasCompactSupport χ)
    (f : C^∞⟮I, X; J, Y⟯) (u : DensityWaveFrontSpace Γ) :
    (cutoffPushforwardCLM hΓ hcone hΓ0 χ hχ f u).toDensity =
      BundleTest.cutoffPushforwardCLM χ hχ f u.toDensity :=
  toDensity_mk _ _

end DensityWaveFrontSpace

end TauCeti.BundleTest
