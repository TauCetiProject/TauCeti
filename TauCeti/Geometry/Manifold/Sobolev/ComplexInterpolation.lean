/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.ComplexMethod
public import TauCeti.Geometry.Manifold.Sobolev.Completion
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.PiLp

/-!
# Complex interpolation of the Sobolev spaces of a compact manifold

Let `M` be a manifold modelled on `ℝⁿ` and `ψᵢ` finitely many cutoffs in charts `eᵢ` whose
readings `ψᵢ ∘ eᵢ` on `M` add up to `1`. The Sobolev space `H^s(M)` of these data
(`TauCeti.chartSobolevSpace`) is the closure of the chart readings `(ψᵢ · (u ∘ eᵢ⁻¹))ᵢ` of the
smooth functions in the Hilbert sum `⨁ᵢ H^s(ℝⁿ)`. This file proves that the scale `H^s(M)` is
stable under Calderón's complex interpolation: for real orders `s₀`, `s₁` and `0 ≤ θ ≤ 1`,

`[H^{s₀}(M), H^{s₁}(M)]_θ = H^{s_θ}(M)`, `s_θ = (1 - θ) s₀ + θ s₁`,

with equivalent norms (`TauCeti.chartSobolevComplexMethodEquiv`). Here `(H^{s₀}(M), H^{s₁}(M))` is
the compatible couple of both spaces included in `H^{min s₀ s₁}(M)`
(`TauCeti.chartSobolevCouple`), and the isomorphism is compatible with these inclusions. In
membership form, an element of `H^{s₀}(M) + H^{s₁}(M)` lies in `[H^{s₀}(M), H^{s₁}(M)]_θ` exactly
when it lies in `H^{s_θ}(M)`
(`TauCeti.exists_complexMethodSpace_toSum_eq_iff_mem_range_chartSobolevInclusion`). Through the
interpolation of operators (`TauCeti.CompatibleCouple.ComplexMethodSpace.map`), this passes bounds
proved at two orders, for instance at the integer orders of the powers of an elliptic operator, to
every intermediate real order.

## The argument

This is the Euclidean identity `[H^{s₀}(ℝⁿ), H^{s₁}(ℝⁿ)]_θ = H^{s_θ}(ℝⁿ)`
(`TauCeti.CompatibleCouple.besselPotentialSpaceComplexMethodEquiv`) transported to `M` along
retractions (Bergh–Löfström, Theorem 6.4.2), as in Triebel's construction of function spaces on
manifolds. Choose cutoffs `χᵢ` in the charts `eᵢ` equal to `1` on the supports of the `ψᵢ`
(`TestFunction.exists_forall_eq_one_of_mem_tsupport`). The **reconstruction**
(`TauCeti.chartSobolevReconstruction`)

`(wᵢ)ᵢ ↦ ∑ᵢ (χᵢ wᵢ) ∘ eᵢ`, `⨁ᵢ H^s(ℝⁿ) → H^s(M)`,

built from the pullbacks from the charts (`TauCeti.chartSobolevPullback`), is a left inverse of the
inclusion `H^s(M) ⊆ ⨁ᵢ H^s(ℝⁿ)` (`TauCeti.chartSobolevReconstruction_coe`): on a smooth function
`u` it gives `∑ᵢ (ψᵢ ∘ eᵢ) u = u`. The same `χᵢ` serve for every order `s`, and the
reconstructions of different orders commute with the inclusions
(`TauCeti.chartSobolevInclusion_chartSobolevReconstruction`). So `(H^{s₀}(M), H^{s₁}(M))` is a
retract of the couple `(⨁ᵢ H^{s₀}(ℝⁿ), ⨁ᵢ H^{s₁}(ℝⁿ))`, whose interpolation spaces are computed
coordinatewise (`TauCeti.CompatibleCouple.ComplexMethodSpace.ofPiLp`,
`TauCeti.CompatibleCouple.ComplexMethodSpace.piLpProj`), and the open mapping theorem turns the
resulting continuous bijection `H^{s_θ}(M) → [H^{s₀}(M), H^{s₁}(M)]_θ` into an isomorphism.

## Main declarations

* `TauCeti.chartSobolevCouple`: the compatible couple `(H^{s₀}(M), H^{s₁}(M))`.
* `TauCeti.chartSobolevComplexMethodEquiv`: the isomorphism
  `[H^{s₀}(M), H^{s₁}(M)]_θ ≃L[ℂ] H^{s_θ}(M)`.
* `TauCeti.exists_complexMethodSpace_toSum_eq_iff_mem_range_chartSobolevInclusion`: membership in
  `[H^{s₀}(M), H^{s₁}(M)]_θ` is membership in `H^{s_θ}(M)`.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223, Springer,
  1976, Theorem 6.4.2 (interpolation of retracts) and Theorem 6.4.5 (7).
* H. Triebel, *Theory of Function Spaces II*, Birkhäuser, 1992, Chapter 7 (function spaces on
  manifolds, defined through localization in charts, and their interpolation).
* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 4, §3
  (Sobolev spaces on compact manifolds through a partition of unity and charts).
-/

public section

noncomputable section

open Set OpenPartialHomeomorph TauCeti.CompatibleCouple
open scoped ContDiff Manifold Distributions SchwartzMap BesselPotentialSpace ENNReal

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))

/-! ### The couple `(H^{s₀}(M), H^{s₁}(M))` -/

section Couple

variable (s₀ s₁ : ℝ)

/-- The compatible couple `(H^{s₀}(M), H^{s₁}(M))` of the Sobolev spaces of the cutoffs `ψᵢ` in the
charts `eᵢ`, both included in `H^{min s₀ s₁}(M)` (`TauCeti.chartSobolevInclusion`). -/
def chartSobolevCouple :
    CompatibleCouple ℂ (chartSobolevSpace he ψ s₀) (chartSobolevSpace he ψ s₁)
      (chartSobolevSpace he ψ (min s₀ s₁)) where
  embed₀ := chartSobolevInclusion he ψ (min_le_left s₀ s₁)
  embed₁ := chartSobolevInclusion he ψ (min_le_right s₀ s₁)
  embed₀_injective := chartSobolevInclusion_injective he ψ _
  embed₁_injective := chartSobolevInclusion_injective he ψ _

variable {s₀ s₁}

@[simp]
theorem chartSobolevCouple_embed₀_apply (x : chartSobolevSpace he ψ s₀) :
    (chartSobolevCouple he ψ s₀ s₁).embed₀ x = chartSobolevInclusion he ψ (min_le_left s₀ s₁) x :=
  (rfl)

@[simp]
theorem chartSobolevCouple_embed₁_apply (x : chartSobolevSpace he ψ s₁) :
    (chartSobolevCouple he ψ s₀ s₁).embed₁ x = chartSobolevInclusion he ψ (min_le_right s₀ s₁) x :=
  (rfl)

end Couple

/-! ### The couple as a retract of `(⨁ᵢ H^{s₀}(ℝⁿ), ⨁ᵢ H^{s₁}(ℝⁿ))` -/

section Retract

variable {s₀ s₁ : ℝ}

variable (n ι s₀ s₁) in
/-- The couple `(⨁ᵢ H^{s₀}(ℝⁿ), ⨁ᵢ H^{s₁}(ℝⁿ))` of Hilbert sums of Bessel-potential spaces,
embedded coordinatewise in the tempered distributions. -/
private abbrev besselPotentialPiLpCouple :=
  (besselPotentialSpace (CoordinateSpace n) ℂ s₀ 2 s₁ 2).piLp ι 2 2

/-- The inclusions `H^{sⱼ}(M) ⊆ ⨁ᵢ H^{sⱼ}(ℝⁿ)` agree on `H^{s₀}(M) ∩ H^{s₁}(M)`. -/
private theorem fstToSum_subtypeL_eq (x : (chartSobolevCouple he ψ s₀ s₁).inter) :
    (besselPotentialPiLpCouple n ι s₀ s₁).fstToSum ((chartSobolevSpace he ψ s₀).subtypeL
        ((chartSobolevCouple he ψ s₀ s₁).interFst x)) =
      (besselPotentialPiLpCouple n ι s₀ s₁).sndToSum ((chartSobolevSpace he ψ s₁).subtypeL
        ((chartSobolevCouple he ψ s₀ s₁).interSnd x)) := by
  refine sumSpace_ext _ (funext fun k ↦ ?_)
  have h := congrArg (fun y : chartSobolevSpace he ψ (min s₀ s₁) ↦ (y.val k).toDistr)
    ((chartSobolevCouple he ψ s₀ s₁).embed₀_interFst x)
  simpa [sumSpaceEmbed_fstToSum, sumSpaceEmbed_sndToSum, LinearMap.coe_rangeClosureMap_apply,
    BesselPotentialSpace.toDistr_inclusion] using h

variable [T2Space M] (χ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))

/-- The reconstructions `⨁ᵢ H^{sⱼ}(ℝⁿ) → H^{sⱼ}(M)` agree on the intersection
`⨁ᵢ H^{s₀}(ℝⁿ) ∩ ⨁ᵢ H^{s₁}(ℝⁿ)`. -/
private theorem fstToSum_chartSobolevReconstruction_eq
    (y : (besselPotentialPiLpCouple n ι s₀ s₁).inter) :
    (chartSobolevCouple he ψ s₀ s₁).fstToSum (chartSobolevReconstruction he ψ χ s₀
        ((besselPotentialPiLpCouple n ι s₀ s₁).interFst y)) =
      (chartSobolevCouple he ψ s₀ s₁).sndToSum (chartSobolevReconstruction he ψ χ s₁
        ((besselPotentialPiLpCouple n ι s₀ s₁).interSnd y)) := by
  refine sumSpace_ext _ ?_
  simp only [sumSpaceEmbed_fstToSum, sumSpaceEmbed_sndToSum, chartSobolevCouple_embed₀_apply,
    chartSobolevCouple_embed₁_apply, chartSobolevInclusion_chartSobolevReconstruction]
  congr 1
  ext1 k
  refine BesselPotentialSpace.ext ?_
  simpa [BesselPotentialSpace.toDistr_inclusion] using
    congrFun ((besselPotentialPiLpCouple n ι s₀ s₁).embed₀_interFst y) k

/-- The map `⨁ᵢ H^{s₀}(ℝⁿ) + ⨁ᵢ H^{s₁}(ℝⁿ) → H^{s₀}(M) + H^{s₁}(M)` induced by the
reconstructions. -/
private abbrev sumLiftChartSobolevReconstruction :
    (besselPotentialPiLpCouple n ι s₀ s₁).SumSpace →L[ℂ] (chartSobolevCouple he ψ s₀ s₁).SumSpace :=
  (besselPotentialPiLpCouple n ι s₀ s₁).sumLift
    ((chartSobolevCouple he ψ s₀ s₁).fstToSum.comp (chartSobolevReconstruction he ψ χ s₀))
    ((chartSobolevCouple he ψ s₀ s₁).sndToSum.comp (chartSobolevReconstruction he ψ χ s₁))
    (fstToSum_chartSobolevReconstruction_eq he ψ χ)

/-- The map `⨁ᵢ H^{s₀}(ℝⁿ) + ⨁ᵢ H^{s₁}(ℝⁿ) → H^{s₀}(M) + H^{s₁}(M)` induced by the reconstructions,
read in `H^{min s₀ s₁}(M)`, is the reconstruction of any tuple of `⨁ᵢ H^{min s₀ s₁}(ℝⁿ)` with the
same distributions. -/
private theorem sumSpaceEmbed_sumLiftChartSobolevReconstruction
    (w : (besselPotentialPiLpCouple n ι s₀ s₁).SumSpace)
    (Y : PiLp 2 fun _ : ι ↦ H^{min s₀ s₁}(CoordinateSpace n))
    (hY : ∀ k, (Y k).toDistr = (besselPotentialPiLpCouple n ι s₀ s₁).sumSpaceEmbed w k) :
    (chartSobolevCouple he ψ s₀ s₁).sumSpaceEmbed (sumLiftChartSobolevReconstruction he ψ χ w) =
      chartSobolevReconstruction he ψ χ (min s₀ s₁) Y := by
  obtain ⟨y₀, y₁, rfl⟩ :=
    (besselPotentialPiLpCouple n ι s₀ s₁).exists_fstToSum_add_sndToSum_eq w
  have hY' : Y = PiLp.piMap 2 (fun _ ↦ BesselPotentialSpace.inclusion (min_le_left s₀ s₁)) y₀ +
      PiLp.piMap 2 (fun _ ↦ BesselPotentialSpace.inclusion (min_le_right s₀ s₁)) y₁ := by
    ext1 k
    refine BesselPotentialSpace.ext ?_
    simpa [sumSpaceEmbed_fstToSum, sumSpaceEmbed_sndToSum,
      BesselPotentialSpace.toDistr_inclusion] using hY k
  have h₀ : sumLiftChartSobolevReconstruction he ψ χ
      ((besselPotentialPiLpCouple n ι s₀ s₁).fstToSum y₀) = _ :=
    sumLift_fstToSum (W := (chartSobolevCouple he ψ s₀ s₁).SumSpace) _ _ _ _ y₀
  have h₁ : sumLiftChartSobolevReconstruction he ψ χ
      ((besselPotentialPiLpCouple n ι s₀ s₁).sndToSum y₁) = _ :=
    sumLift_sndToSum (W := (chartSobolevCouple he ψ s₀ s₁).SumSpace) _ _ _ _ y₁
  simp [h₀, h₁, hY', sumSpaceEmbed_fstToSum, sumSpaceEmbed_sndToSum]

end Retract

/-! ### Complex interpolation -/

section ComplexMethod

variable [T2Space M] {s₀ s₁ θ : ℝ}

private theorem inv_two_eq (hθ : θ ∈ Icc 0 1) :
    (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 - θ) * 2⁻¹ + ENNReal.ofReal θ * 2⁻¹ := by
  rw [← add_mul, ← ENNReal.ofReal_add (by linarith [hθ.2]) hθ.1, sub_add_cancel,
    ENNReal.ofReal_one, one_mul]

variable (χ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))

/-- The continuous inclusion `H^{s_θ}(M) → [H^{s₀}(M), H^{s₁}(M)]_θ`: an element of `H^{s_θ}(M)`
is read in `⨁ᵢ H^{s_θ}(ℝⁿ) = ⨁ᵢ [H^{s₀}(ℝⁿ), H^{s₁}(ℝⁿ)]_θ`, sent to
`[⨁ᵢ H^{s₀}(ℝⁿ), ⨁ᵢ H^{s₁}(ℝⁿ)]_θ` and reconstructed. -/
private def toChartSobolevComplexMethod (hθ : θ ∈ Icc 0 1) :
    chartSobolevSpace he ψ ((1 - θ) * s₀ + θ * s₁) →L[ℂ]
      (chartSobolevCouple he ψ s₀ s₁).ComplexMethodSpace θ :=
  ComplexMethodSpace.map θ (chartSobolevReconstruction he ψ χ s₀)
      (chartSobolevReconstruction he ψ χ s₁) (fstToSum_chartSobolevReconstruction_eq he ψ χ) ∘L
    ComplexMethodSpace.ofPiLp (ι := ι) hθ (inv_two_eq hθ) (fun h ↦ absurd h (by simp)) ∘L
      PiLp.piMap 2 (fun _ ↦ ((besselPotentialSpaceComplexMethodEquiv (CoordinateSpace n) ℂ s₀ s₁
        hθ).symm.toContinuousLinearEquiv : H^{(1 - θ) * s₀ + θ * s₁}(CoordinateSpace n) →L[ℂ] _)) ∘L
        (chartSobolevSpace he ψ ((1 - θ) * s₀ + θ * s₁)).subtypeL

/-- An element `u` of `[H^{s₀}(M), H^{s₁}(M)]_θ` is, in `H^{min s₀ s₁}(M)`, the reconstruction of
any tuple of `⨁ᵢ H^{min s₀ s₁}(ℝⁿ)` with the distributions of its chart readings. -/
private theorem sumSpaceEmbed_toSum_eq_chartSobolevReconstruction
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hχ : ∀ i, ∀ y ∈ tsupport (ψ i), χ i y = 1)
    (u : (chartSobolevCouple he ψ s₀ s₁).ComplexMethodSpace θ)
    (Y : PiLp 2 fun _ : ι ↦ H^{min s₀ s₁}(CoordinateSpace n))
    (hY : ∀ k, (Y k).toDistr =
      (besselPotentialPiLpCouple n ι s₀ s₁).sumSpaceEmbed
        (ComplexMethodSpace.toSum (ComplexMethodSpace.map θ
          (chartSobolevSpace he ψ s₀).subtypeL (chartSobolevSpace he ψ s₁).subtypeL
          (fstToSum_subtypeL_eq he ψ) u)) k) :
    (chartSobolevCouple he ψ s₀ s₁).sumSpaceEmbed (ComplexMethodSpace.toSum u) =
      chartSobolevReconstruction he ψ χ (min s₀ s₁) Y := by
  rw [← ComplexMethodSpace.leftInverse_map _ _ (fstToSum_subtypeL_eq he ψ)
      (chartSobolevReconstruction he ψ χ s₀) (chartSobolevReconstruction he ψ χ s₁)
      (fstToSum_chartSobolevReconstruction_eq he ψ χ)
      (fun x ↦ chartSobolevReconstruction_coe he ψ χ hψ hχ x)
      (fun x ↦ chartSobolevReconstruction_coe he ψ χ hψ hχ x) u,
    ComplexMethodSpace.toSum_map]
  exact sumSpaceEmbed_sumLiftChartSobolevReconstruction he ψ χ _ Y hY

/-- The inclusion `H^{s_θ}(M) → [H^{s₀}(M), H^{s₁}(M)]_θ` lies over the inclusion
`H^{s_θ}(M) ⊆ H^{min s₀ s₁}(M)`. -/
private theorem sumSpaceEmbed_toSum_toChartSobolevComplexMethod
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hχ : ∀ i, ∀ y ∈ tsupport (ψ i), χ i y = 1) (hθ : θ ∈ Icc 0 1)
    (h : min s₀ s₁ ≤ (1 - θ) * s₀ + θ * s₁) (x : chartSobolevSpace he ψ ((1 - θ) * s₀ + θ * s₁)) :
    (chartSobolevCouple he ψ s₀ s₁).sumSpaceEmbed
        (ComplexMethodSpace.toSum (toChartSobolevComplexMethod he ψ χ hθ x)) =
      chartSobolevInclusion he ψ h x := by
  rw [toChartSobolevComplexMethod, ContinuousLinearMap.comp_apply, ComplexMethodSpace.toSum_map,
    sumSpaceEmbed_sumLiftChartSobolevReconstruction he ψ χ _
      (PiLp.piMap 2 (fun _ ↦ BesselPotentialSpace.inclusion h) x)
      fun k ↦ by simp [BesselPotentialSpace.toDistr_inclusion]]
  simp [← chartSobolevInclusion_chartSobolevReconstruction,
    chartSobolevReconstruction_coe he ψ χ hψ hχ]

private theorem bijective_toChartSobolevComplexMethod
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hχ : ∀ i, ∀ y ∈ tsupport (ψ i), χ i y = 1) (hθ : θ ∈ Icc 0 1) :
    Function.Bijective (toChartSobolevComplexMethod he ψ (s₀ := s₀) (s₁ := s₁) χ hθ) := by
  have h : min s₀ s₁ ≤ (1 - θ) * s₀ + θ * s₁ :=
    Convex.min_le_combo s₀ s₁ (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 θ)
  refine ⟨fun x y hxy ↦ chartSobolevInclusion_injective he ψ h ?_, fun u ↦ ?_⟩
  · rw [← sumSpaceEmbed_toSum_toChartSobolevComplexMethod he ψ χ hψ hχ hθ h,
      ← sumSpaceEmbed_toSum_toChartSobolevComplexMethod he ψ χ hψ hχ hθ h, hxy]
  -- The chart readings of `u` lie in `⨁ᵢ [H^{s₀}(ℝⁿ), H^{s₁}(ℝⁿ)]_θ = ⨁ᵢ H^{s_θ}(ℝⁿ)`.
  set v := ComplexMethodSpace.map θ (chartSobolevSpace he ψ s₀).subtypeL
    (chartSobolevSpace he ψ s₁).subtypeL (fstToSum_subtypeL_eq he ψ) u
  set X : PiLp 2 fun _ : ι ↦ H^{(1 - θ) * s₀ + θ * s₁}(CoordinateSpace n) := WithLp.toLp 2 fun k ↦
    besselPotentialSpaceComplexMethodEquiv (CoordinateSpace n) ℂ s₀ s₁ hθ
      (ComplexMethodSpace.piLpProj 2 2 k v)
  have hX (k : ι) : (PiLp.piMap 2 (fun _ ↦ BesselPotentialSpace.inclusion h) X k).toDistr =
      (besselPotentialPiLpCouple n ι s₀ s₁).sumSpaceEmbed
        (ComplexMethodSpace.toSum v) k := by
    simp [X, BesselPotentialSpace.toDistr_inclusion, sumSpaceEmbed_sumProj]
  refine ⟨chartSobolevReconstruction he ψ χ _ X, ComplexMethodSpace.ext <| sumSpace_ext _ ?_⟩
  rw [sumSpaceEmbed_toSum_toChartSobolevComplexMethod he ψ χ hψ hχ hθ h,
    chartSobolevInclusion_chartSobolevReconstruction,
    sumSpaceEmbed_toSum_eq_chartSobolevReconstruction he ψ χ hψ hχ u _ hX]

variable (s₀ s₁) in
/-- **Complex interpolation of the Sobolev spaces of a compact manifold.** For a chart partition
`ψᵢ`, real orders `s₀`, `s₁` and `0 ≤ θ ≤ 1`, Calderón's complex interpolation space
`[H^{s₀}(M), H^{s₁}(M)]_θ` of the couple `TauCeti.chartSobolevCouple` is the Sobolev space
`H^{s_θ}(M)`, `s_θ = (1 - θ) s₀ + θ s₁`, with equivalent norms. The isomorphism is compatible with
the inclusions into `H^{min s₀ s₁}(M)`
(`TauCeti.chartSobolevInclusion_chartSobolevComplexMethodEquiv`). -/
def chartSobolevComplexMethodEquiv (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hθ : θ ∈ Icc 0 1) :
    (chartSobolevCouple he ψ s₀ s₁).ComplexMethodSpace θ ≃L[ℂ]
      chartSobolevSpace he ψ ((1 - θ) * s₀ + θ * s₁) :=
  have hb := bijective_toChartSobolevComplexMethod he ψ
    (TestFunction.exists_forall_eq_one_of_mem_tsupport ψ).choose hψ
    (TestFunction.exists_forall_eq_one_of_mem_tsupport ψ).choose_spec (s₀ := s₀) (s₁ := s₁) hθ
  (ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.2 hb.1)
    (LinearMap.range_eq_top.2 hb.2)).symm

/-- The inverse of `TauCeti.chartSobolevComplexMethodEquiv` lies over the inclusion
`H^{s_θ}(M) ⊆ H^{min s₀ s₁}(M)`. -/
@[simp]
theorem sumSpaceEmbed_toSum_chartSobolevComplexMethodEquiv_symm_apply
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1) (hθ : θ ∈ Icc 0 1)
    (x : chartSobolevSpace he ψ ((1 - θ) * s₀ + θ * s₁)) :
    (chartSobolevCouple he ψ s₀ s₁).sumSpaceEmbed
        (ComplexMethodSpace.toSum ((chartSobolevComplexMethodEquiv he ψ s₀ s₁ hψ hθ).symm x)) =
      chartSobolevInclusion he ψ
        (Convex.min_le_combo s₀ s₁ (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 θ)) x :=
  sumSpaceEmbed_toSum_toChartSobolevComplexMethod he ψ _ hψ
    (TestFunction.exists_forall_eq_one_of_mem_tsupport ψ).choose_spec hθ _ x

/-- `TauCeti.chartSobolevComplexMethodEquiv` is compatible with the inclusions into
`H^{min s₀ s₁}(M)`: it does not change the element of `H^{min s₀ s₁}(M)` represented. -/
@[simp]
theorem chartSobolevInclusion_chartSobolevComplexMethodEquiv
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1) (hθ : θ ∈ Icc 0 1)
    (h : min s₀ s₁ ≤ (1 - θ) * s₀ + θ * s₁)
    (u : (chartSobolevCouple he ψ s₀ s₁).ComplexMethodSpace θ) :
    chartSobolevInclusion he ψ h (chartSobolevComplexMethodEquiv he ψ s₀ s₁ hψ hθ u) =
      (chartSobolevCouple he ψ s₀ s₁).sumSpaceEmbed (ComplexMethodSpace.toSum u) := by
  conv_rhs => rw [← (chartSobolevComplexMethodEquiv he ψ s₀ s₁ hψ hθ).symm_apply_apply u]
  exact (sumSpaceEmbed_toSum_chartSobolevComplexMethodEquiv_symm_apply he ψ hψ hθ _).symm

/-- **Complex interpolation of the Sobolev spaces of a compact manifold**, membership form: for a
chart partition and `0 ≤ θ ≤ 1`, an element `w` of `H^{s₀}(M) + H^{s₁}(M)` lies in
`[H^{s₀}(M), H^{s₁}(M)]_θ` exactly when, as an element of `H^{min s₀ s₁}(M)`, it lies in
`H^{s_θ}(M)`, where `s_θ = (1 - θ) s₀ + θ s₁`. -/
theorem exists_complexMethodSpace_toSum_eq_iff_mem_range_chartSobolevInclusion
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1) (hθ : θ ∈ Icc 0 1)
    {w : (chartSobolevCouple he ψ s₀ s₁).SumSpace} :
    (∃ v : (chartSobolevCouple he ψ s₀ s₁).ComplexMethodSpace θ,
        ComplexMethodSpace.toSum v = w) ↔
      (chartSobolevCouple he ψ s₀ s₁).sumSpaceEmbed w ∈
        range (chartSobolevInclusion he ψ
          (Convex.min_le_combo s₀ s₁ (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 θ))) := by
  refine ⟨?_, fun ⟨x, hx⟩ ↦ ⟨(chartSobolevComplexMethodEquiv he ψ s₀ s₁ hψ hθ).symm x,
    sumSpace_ext _ ?_⟩⟩
  · rintro ⟨v, rfl⟩
    exact ⟨_, chartSobolevInclusion_chartSobolevComplexMethodEquiv he ψ hψ hθ _ v⟩
  · rw [sumSpaceEmbed_toSum_chartSobolevComplexMethodEquiv_symm_apply he ψ hψ hθ, hx]

end ComplexMethod

end TauCeti
