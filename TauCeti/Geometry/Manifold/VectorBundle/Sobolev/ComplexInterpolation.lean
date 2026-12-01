/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.ComplexMethod
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.PiLp

/-!
# Complex interpolation of the Sobolev spaces of a vector bundle

Let `M` be a manifold modelled on `ℝⁿ` and `E → M` a smooth complex vector bundle with model fibre
`V` and a basis `(b_k)` of `V`. Read the smooth sections of `E` through finitely many cutoffs `ψᵢ`
in charts `eᵢ` whose readings `ψᵢ ∘ eᵢ` on `M` add up to `1`, trivializations `tᵢ` of `E`, and
smooth functions `ρᵢ` supported in their base sets and equal to `1` on `eᵢ⁻¹(supp ψᵢ)`. The Sobolev
space `H^s(M; E)` of these data (`TauCeti.sectionChartSobolevSpace`) is the closure of the chart
readings `(ψᵢ · (ρᵢ b_k*(tᵢ u) ∘ eᵢ⁻¹))ᵢₖ` of the smooth sections in the Hilbert sum
`⨁ᵢₖ H^s(ℝⁿ)`. This file proves that the scale `H^s(M; E)` is stable under Calderón's complex
interpolation: for real orders `s₀`, `s₁` and `0 ≤ θ ≤ 1`,

`[H^{s₀}(M; E), H^{s₁}(M; E)]_θ = H^{s_θ}(M; E)`, `s_θ = (1 - θ) s₀ + θ s₁`,

with equivalent norms (`TauCeti.sectionChartSobolevComplexMethodEquiv`). Here
`(H^{s₀}(M; E), H^{s₁}(M; E))` is the compatible couple of both spaces included in
`H^{min s₀ s₁}(M; E)` (`TauCeti.sectionChartSobolevCouple`), and the isomorphism is compatible with
these inclusions. In membership form, an element of `H^{s₀}(M; E) + H^{s₁}(M; E)` lies in
`[H^{s₀}(M; E), H^{s₁}(M; E)]_θ` exactly when it lies in `H^{s_θ}(M; E)`
(`TauCeti.exists_complexMethodSpace_toSum_eq_iff_mem_range_sectionChartSobolevInclusion`).
Through the interpolation of operators (`TauCeti.CompatibleCouple.ComplexMethodSpace.map`), this
passes bounds proved at two orders, for instance at the integer orders of the powers of an
elliptic operator between bundles, to every intermediate real order. It is the bundle form of
`TauCeti.chartSobolevComplexMethodEquiv`, the case of functions.

## The argument

This is the Euclidean identity `[H^{s₀}(ℝⁿ), H^{s₁}(ℝⁿ)]_θ = H^{s_θ}(ℝⁿ)`
(`TauCeti.CompatibleCouple.besselPotentialSpaceComplexMethodEquiv`) transported to `E` along
retractions (Bergh–Löfström, Theorem 6.4.2), as in Triebel's construction of function spaces on
manifolds. Choose cutoffs `χᵢ` in the charts `eᵢ` equal to `1` on the supports of the `ψᵢ`
(`TestFunction.exists_forall_eq_one_of_mem_tsupport`). The **reconstruction**
(`TauCeti.sectionChartSobolevReconstruction`)

`(wᵢₖ)ᵢₖ ↦ ∑ᵢₖ ((χᵢ wᵢₖ) ∘ eᵢ) ρᵢ tᵢ⁻¹ b_k`, `⨁ᵢₖ H^s(ℝⁿ) → H^s(M; E)`,

is a left inverse of the inclusion `H^s(M; E) ⊆ ⨁ᵢₖ H^s(ℝⁿ)`
(`TauCeti.sectionChartSobolevReconstruction_coe`). The same `χᵢ` serve for every order `s`, and the
reconstructions of different orders commute with the inclusions
(`TauCeti.sectionChartSobolevInclusion_sectionChartSobolevReconstruction`). So
`(H^{s₀}(M; E), H^{s₁}(M; E))` is a retract of the couple `(⨁ᵢₖ H^{s₀}(ℝⁿ), ⨁ᵢₖ H^{s₁}(ℝⁿ))`,
whose interpolation spaces are computed coordinatewise
(`TauCeti.CompatibleCouple.ComplexMethodSpace.ofPiLp`,
`TauCeti.CompatibleCouple.ComplexMethodSpace.piLpProj`), and the open mapping theorem turns the
resulting continuous bijection `H^{s_θ}(M; E) → [H^{s₀}(M; E), H^{s₁}(M; E)]_θ` into an
isomorphism.

## Main declarations

* `TauCeti.sectionChartSobolevCouple`: the compatible couple `(H^{s₀}(M; E), H^{s₁}(M; E))`.
* `TauCeti.sectionChartSobolevComplexMethodEquiv`: the isomorphism
  `[H^{s₀}(M; E), H^{s₁}(M; E)]_θ ≃L[ℂ] H^{s_θ}(M; E)`.
* `TauCeti.exists_complexMethodSpace_toSum_eq_iff_mem_range_sectionChartSobolevInclusion`:
  membership in `[H^{s₀}(M; E), H^{s₁}(M; E)]_θ` is membership in `H^{s_θ}(M; E)`.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223, Springer,
  1976, Theorem 6.4.2 (interpolation of retracts) and Theorem 6.4.5 (7).
* H. Triebel, *Theory of Function Spaces II*, Birkhäuser, 1992, Chapter 7 (function spaces on
  manifolds, defined through localization in charts, and their interpolation).
* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 4, §3
  (Sobolev spaces of sections of vector bundles over compact manifolds, defined through charts,
  local frames and a partition of unity).
-/

public section

noncomputable section

open Bundle Set OpenPartialHomeomorph TauCeti.CompatibleCouple
open scoped ContDiff Manifold Distributions SchwartzMap BesselPotentialSpace ENNReal

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ V)

/-! ### The couple `(H^{s₀}(M; E), H^{s₁}(M; E))` -/

section Couple

variable (s₀ s₁ : ℝ)

/-- The compatible couple `(H^{s₀}(M; E), H^{s₁}(M; E))` of the Sobolev spaces of sections of `E`
read through the cutoffs `ψᵢ` in the charts `eᵢ`, the trivializations `tᵢ` with cutoffs `ρᵢ` and
the basis `(b_k)`, both included in `H^{min s₀ s₁}(M; E)`
(`TauCeti.sectionChartSobolevInclusion`). -/
def sectionChartSobolevCouple :
    CompatibleCouple ℂ (sectionChartSobolevSpace he ψ t ρ hρ b s₀)
      (sectionChartSobolevSpace he ψ t ρ hρ b s₁)
      (sectionChartSobolevSpace he ψ t ρ hρ b (min s₀ s₁)) where
  embed₀ := sectionChartSobolevInclusion he ψ t ρ hρ b (min_le_left s₀ s₁)
  embed₁ := sectionChartSobolevInclusion he ψ t ρ hρ b (min_le_right s₀ s₁)
  embed₀_injective := sectionChartSobolevInclusion_injective he ψ t ρ hρ b _
  embed₁_injective := sectionChartSobolevInclusion_injective he ψ t ρ hρ b _

variable {s₀ s₁}

@[simp]
theorem sectionChartSobolevCouple_embed₀_apply (x : sectionChartSobolevSpace he ψ t ρ hρ b s₀) :
    (sectionChartSobolevCouple he ψ t ρ hρ b s₀ s₁).embed₀ x =
      sectionChartSobolevInclusion he ψ t ρ hρ b (min_le_left s₀ s₁) x :=
  (rfl)

@[simp]
theorem sectionChartSobolevCouple_embed₁_apply (x : sectionChartSobolevSpace he ψ t ρ hρ b s₁) :
    (sectionChartSobolevCouple he ψ t ρ hρ b s₀ s₁).embed₁ x =
      sectionChartSobolevInclusion he ψ t ρ hρ b (min_le_right s₀ s₁) x :=
  (rfl)

end Couple

/-! ### The couple as a retract of `(⨁ᵢₖ H^{s₀}(ℝⁿ), ⨁ᵢₖ H^{s₁}(ℝⁿ))` -/

section Retract

variable {s₀ s₁ : ℝ}

variable (n ι κ s₀ s₁) in
/-- The couple `(⨁ᵢₖ H^{s₀}(ℝⁿ), ⨁ᵢₖ H^{s₁}(ℝⁿ))` of Hilbert sums of Bessel-potential spaces,
embedded coordinatewise in the tempered distributions. -/
private abbrev besselPotentialPiLpCouple :=
  (besselPotentialSpace (CoordinateSpace n) ℂ s₀ 2 s₁ 2).piLp (ι × κ) 2 2

/-- The inclusions `H^{sⱼ}(M; E) ⊆ ⨁ᵢₖ H^{sⱼ}(ℝⁿ)` agree on `H^{s₀}(M; E) ∩ H^{s₁}(M; E)`. -/
private theorem fstToSum_subtypeL_eq (x : (sectionChartSobolevCouple he ψ t ρ hρ b s₀ s₁).inter) :
    (besselPotentialPiLpCouple n ι κ s₀ s₁).fstToSum
        ((sectionChartSobolevSpace he ψ t ρ hρ b s₀).subtypeL
          ((sectionChartSobolevCouple he ψ t ρ hρ b s₀ s₁).interFst x)) =
      (besselPotentialPiLpCouple n ι κ s₀ s₁).sndToSum
        ((sectionChartSobolevSpace he ψ t ρ hρ b s₁).subtypeL
          ((sectionChartSobolevCouple he ψ t ρ hρ b s₀ s₁).interSnd x)) := by
  refine sumSpace_ext _ (funext fun ik ↦ ?_)
  have h := congrArg
    (fun y : sectionChartSobolevSpace he ψ t ρ hρ b (min s₀ s₁) ↦ (y.val ik).toDistr)
    ((sectionChartSobolevCouple he ψ t ρ hρ b s₀ s₁).embed₀_interFst x)
  simpa [sumSpaceEmbed_fstToSum, sumSpaceEmbed_sndToSum, LinearMap.coe_rangeClosureMap_apply,
    BesselPotentialSpace.toDistr_inclusion] using h

variable [T2Space M] (χ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))

/-- The reconstructions `⨁ᵢₖ H^{sⱼ}(ℝⁿ) → H^{sⱼ}(M; E)` agree on the intersection
`⨁ᵢₖ H^{s₀}(ℝⁿ) ∩ ⨁ᵢₖ H^{s₁}(ℝⁿ)`. -/
private theorem fstToSum_sectionChartSobolevReconstruction_eq
    (y : (besselPotentialPiLpCouple n ι κ s₀ s₁).inter) :
    (sectionChartSobolevCouple he ψ t ρ hρ b s₀ s₁).fstToSum
        (sectionChartSobolevReconstruction he ψ t ρ hρ b χ s₀
          ((besselPotentialPiLpCouple n ι κ s₀ s₁).interFst y)) =
      (sectionChartSobolevCouple he ψ t ρ hρ b s₀ s₁).sndToSum
        (sectionChartSobolevReconstruction he ψ t ρ hρ b χ s₁
          ((besselPotentialPiLpCouple n ι κ s₀ s₁).interSnd y)) := by
  refine sumSpace_ext _ ?_
  simp only [sumSpaceEmbed_fstToSum, sumSpaceEmbed_sndToSum,
    sectionChartSobolevCouple_embed₀_apply, sectionChartSobolevCouple_embed₁_apply,
    sectionChartSobolevInclusion_sectionChartSobolevReconstruction]
  congr 1
  ext1 ik
  refine BesselPotentialSpace.ext ?_
  simpa [BesselPotentialSpace.toDistr_inclusion] using
    congrFun ((besselPotentialPiLpCouple n ι κ s₀ s₁).embed₀_interFst y) ik

/-- The map `⨁ᵢₖ H^{s₀}(ℝⁿ) + ⨁ᵢₖ H^{s₁}(ℝⁿ) → H^{s₀}(M; E) + H^{s₁}(M; E)` induced by the
reconstructions. -/
private abbrev sumLiftSectionChartSobolevReconstruction :
    (besselPotentialPiLpCouple n ι κ s₀ s₁).SumSpace →L[ℂ]
      (sectionChartSobolevCouple he ψ t ρ hρ b s₀ s₁).SumSpace :=
  (besselPotentialPiLpCouple n ι κ s₀ s₁).sumLift
    ((sectionChartSobolevCouple he ψ t ρ hρ b s₀ s₁).fstToSum.comp
      (sectionChartSobolevReconstruction he ψ t ρ hρ b χ s₀))
    ((sectionChartSobolevCouple he ψ t ρ hρ b s₀ s₁).sndToSum.comp
      (sectionChartSobolevReconstruction he ψ t ρ hρ b χ s₁))
    (fstToSum_sectionChartSobolevReconstruction_eq he ψ t ρ hρ b χ)

/-- The map `⨁ᵢₖ H^{s₀}(ℝⁿ) + ⨁ᵢₖ H^{s₁}(ℝⁿ) → H^{s₀}(M; E) + H^{s₁}(M; E)` induced by the
reconstructions, read in `H^{min s₀ s₁}(M; E)`, is the reconstruction of any tuple of
`⨁ᵢₖ H^{min s₀ s₁}(ℝⁿ)` with the same distributions. -/
private theorem sumSpaceEmbed_sumLiftSectionChartSobolevReconstruction
    (w : (besselPotentialPiLpCouple n ι κ s₀ s₁).SumSpace)
    (Y : PiLp 2 fun _ : ι × κ ↦ H^{min s₀ s₁}(CoordinateSpace n))
    (hY : ∀ ik, (Y ik).toDistr = (besselPotentialPiLpCouple n ι κ s₀ s₁).sumSpaceEmbed w ik) :
    (sectionChartSobolevCouple he ψ t ρ hρ b s₀ s₁).sumSpaceEmbed
        (sumLiftSectionChartSobolevReconstruction he ψ t ρ hρ b χ w) =
      sectionChartSobolevReconstruction he ψ t ρ hρ b χ (min s₀ s₁) Y := by
  obtain ⟨y₀, y₁, rfl⟩ :=
    (besselPotentialPiLpCouple n ι κ s₀ s₁).exists_fstToSum_add_sndToSum_eq w
  have hY' : Y = PiLp.piMap 2 (fun _ ↦ BesselPotentialSpace.inclusion (min_le_left s₀ s₁)) y₀ +
      PiLp.piMap 2 (fun _ ↦ BesselPotentialSpace.inclusion (min_le_right s₀ s₁)) y₁ := by
    ext1 ik
    refine BesselPotentialSpace.ext ?_
    simpa [sumSpaceEmbed_fstToSum, sumSpaceEmbed_sndToSum,
      BesselPotentialSpace.toDistr_inclusion] using hY ik
  have h₀ : sumLiftSectionChartSobolevReconstruction he ψ t ρ hρ b χ
      ((besselPotentialPiLpCouple n ι κ s₀ s₁).fstToSum y₀) = _ :=
    sumLift_fstToSum (W := (sectionChartSobolevCouple he ψ t ρ hρ b s₀ s₁).SumSpace) _ _ _ _ y₀
  have h₁ : sumLiftSectionChartSobolevReconstruction he ψ t ρ hρ b χ
      ((besselPotentialPiLpCouple n ι κ s₀ s₁).sndToSum y₁) = _ :=
    sumLift_sndToSum (W := (sectionChartSobolevCouple he ψ t ρ hρ b s₀ s₁).SumSpace) _ _ _ _ y₁
  simp [h₀, h₁, hY', sumSpaceEmbed_fstToSum, sumSpaceEmbed_sndToSum]

end Retract

/-! ### Complex interpolation -/

section ComplexMethod

variable [T2Space M] {s₀ s₁ θ : ℝ}

variable (χ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))

/-- The continuous inclusion `H^{s_θ}(M; E) → [H^{s₀}(M; E), H^{s₁}(M; E)]_θ`: an element of
`H^{s_θ}(M; E)` is read in `⨁ᵢₖ H^{s_θ}(ℝⁿ) = ⨁ᵢₖ [H^{s₀}(ℝⁿ), H^{s₁}(ℝⁿ)]_θ`, sent to
`[⨁ᵢₖ H^{s₀}(ℝⁿ), ⨁ᵢₖ H^{s₁}(ℝⁿ)]_θ` and reconstructed. -/
private def toSectionChartSobolevComplexMethod (hθ : θ ∈ Icc 0 1) :
    sectionChartSobolevSpace he ψ t ρ hρ b ((1 - θ) * s₀ + θ * s₁) →L[ℂ]
      (sectionChartSobolevCouple he ψ t ρ hρ b s₀ s₁).ComplexMethodSpace θ :=
  ComplexMethodSpace.map θ (sectionChartSobolevReconstruction he ψ t ρ hρ b χ s₀)
      (sectionChartSobolevReconstruction he ψ t ρ hρ b χ s₁)
      (fstToSum_sectionChartSobolevReconstruction_eq he ψ t ρ hρ b χ) ∘L
    ComplexMethodSpace.ofPiLp (ι := ι × κ) hθ
      (by rw [← add_mul, ← ENNReal.ofReal_add (by linarith [hθ.2]) hθ.1, sub_add_cancel,
        ENNReal.ofReal_one, one_mul])
      (fun h ↦ absurd h (by simp)) ∘L
      PiLp.piMap 2 (fun _ ↦ ((besselPotentialSpaceComplexMethodEquiv (CoordinateSpace n) ℂ s₀ s₁
        hθ).symm.toContinuousLinearEquiv : H^{(1 - θ) * s₀ + θ * s₁}(CoordinateSpace n) →L[ℂ] _)) ∘L
        (sectionChartSobolevSpace he ψ t ρ hρ b ((1 - θ) * s₀ + θ * s₁)).subtypeL

/-- An element `u` of `[H^{s₀}(M; E), H^{s₁}(M; E)]_θ` is, in `H^{min s₀ s₁}(M; E)`, the
reconstruction of any tuple of `⨁ᵢₖ H^{min s₀ s₁}(ℝⁿ)` with the distributions of its chart
readings. -/
private theorem sumSpaceEmbed_toSum_eq_sectionChartSobolevReconstruction
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hχ : ∀ i, ∀ y ∈ tsupport (ψ i), χ i y = 1)
    (u : (sectionChartSobolevCouple he ψ t ρ hρ b s₀ s₁).ComplexMethodSpace θ)
    (Y : PiLp 2 fun _ : ι × κ ↦ H^{min s₀ s₁}(CoordinateSpace n))
    (hY : ∀ ik, (Y ik).toDistr =
      (besselPotentialPiLpCouple n ι κ s₀ s₁).sumSpaceEmbed
        (ComplexMethodSpace.toSum (ComplexMethodSpace.map θ
          (sectionChartSobolevSpace he ψ t ρ hρ b s₀).subtypeL
          (sectionChartSobolevSpace he ψ t ρ hρ b s₁).subtypeL
          (fstToSum_subtypeL_eq he ψ t ρ hρ b) u)) ik) :
    (sectionChartSobolevCouple he ψ t ρ hρ b s₀ s₁).sumSpaceEmbed (ComplexMethodSpace.toSum u) =
      sectionChartSobolevReconstruction he ψ t ρ hρ b χ (min s₀ s₁) Y := by
  rw [← ComplexMethodSpace.leftInverse_map _ _ (fstToSum_subtypeL_eq he ψ t ρ hρ b)
      (sectionChartSobolevReconstruction he ψ t ρ hρ b χ s₀)
      (sectionChartSobolevReconstruction he ψ t ρ hρ b χ s₁)
      (fstToSum_sectionChartSobolevReconstruction_eq he ψ t ρ hρ b χ)
      (fun x ↦ sectionChartSobolevReconstruction_coe he ψ t ρ hρ b χ hψ hρψ hχ x)
      (fun x ↦ sectionChartSobolevReconstruction_coe he ψ t ρ hρ b χ hψ hρψ hχ x) u,
    ComplexMethodSpace.toSum_map]
  exact sumSpaceEmbed_sumLiftSectionChartSobolevReconstruction he ψ t ρ hρ b χ _ Y hY

/-- The inclusion `H^{s_θ}(M; E) → [H^{s₀}(M; E), H^{s₁}(M; E)]_θ` lies over the inclusion
`H^{s_θ}(M; E) ⊆ H^{min s₀ s₁}(M; E)`. -/
private theorem sumSpaceEmbed_toSum_toSectionChartSobolevComplexMethod
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hχ : ∀ i, ∀ y ∈ tsupport (ψ i), χ i y = 1) (hθ : θ ∈ Icc 0 1)
    (h : min s₀ s₁ ≤ (1 - θ) * s₀ + θ * s₁)
    (x : sectionChartSobolevSpace he ψ t ρ hρ b ((1 - θ) * s₀ + θ * s₁)) :
    (sectionChartSobolevCouple he ψ t ρ hρ b s₀ s₁).sumSpaceEmbed
        (ComplexMethodSpace.toSum (toSectionChartSobolevComplexMethod he ψ t ρ hρ b χ hθ x)) =
      sectionChartSobolevInclusion he ψ t ρ hρ b h x := by
  rw [toSectionChartSobolevComplexMethod, ContinuousLinearMap.comp_apply,
    ComplexMethodSpace.toSum_map,
    sumSpaceEmbed_sumLiftSectionChartSobolevReconstruction he ψ t ρ hρ b χ _
      (PiLp.piMap 2 (fun _ ↦ BesselPotentialSpace.inclusion h) x)
      fun ik ↦ by simp [BesselPotentialSpace.toDistr_inclusion]]
  simp [← sectionChartSobolevInclusion_sectionChartSobolevReconstruction,
    sectionChartSobolevReconstruction_coe he ψ t ρ hρ b χ hψ hρψ hχ]

private theorem bijective_toSectionChartSobolevComplexMethod
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hχ : ∀ i, ∀ y ∈ tsupport (ψ i), χ i y = 1) (hθ : θ ∈ Icc 0 1) :
    Function.Bijective
      (toSectionChartSobolevComplexMethod he ψ t ρ hρ b (s₀ := s₀) (s₁ := s₁) χ hθ) := by
  have h : min s₀ s₁ ≤ (1 - θ) * s₀ + θ * s₁ :=
    Convex.min_le_combo s₀ s₁ (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 θ)
  refine ⟨fun x y hxy ↦ sectionChartSobolevInclusion_injective he ψ t ρ hρ b h ?_, fun u ↦ ?_⟩
  · rw [← sumSpaceEmbed_toSum_toSectionChartSobolevComplexMethod he ψ t ρ hρ b χ hψ hρψ hχ hθ h,
      ← sumSpaceEmbed_toSum_toSectionChartSobolevComplexMethod he ψ t ρ hρ b χ hψ hρψ hχ hθ h, hxy]
  -- The chart readings of `u` lie in `⨁ᵢₖ [H^{s₀}(ℝⁿ), H^{s₁}(ℝⁿ)]_θ = ⨁ᵢₖ H^{s_θ}(ℝⁿ)`.
  set v := ComplexMethodSpace.map θ (sectionChartSobolevSpace he ψ t ρ hρ b s₀).subtypeL
    (sectionChartSobolevSpace he ψ t ρ hρ b s₁).subtypeL (fstToSum_subtypeL_eq he ψ t ρ hρ b) u
  set X : PiLp 2 fun _ : ι × κ ↦ H^{(1 - θ) * s₀ + θ * s₁}(CoordinateSpace n) :=
    WithLp.toLp 2 fun ik ↦ besselPotentialSpaceComplexMethodEquiv (CoordinateSpace n) ℂ s₀ s₁ hθ
      (ComplexMethodSpace.piLpProj 2 2 ik v)
  have hX (ik : ι × κ) : (PiLp.piMap 2 (fun _ ↦ BesselPotentialSpace.inclusion h) X ik).toDistr =
      (besselPotentialPiLpCouple n ι κ s₀ s₁).sumSpaceEmbed (ComplexMethodSpace.toSum v) ik := by
    simp [X, BesselPotentialSpace.toDistr_inclusion, sumSpaceEmbed_sumProj]
  refine ⟨sectionChartSobolevReconstruction he ψ t ρ hρ b χ _ X,
    ComplexMethodSpace.ext <| sumSpace_ext _ ?_⟩
  rw [sumSpaceEmbed_toSum_toSectionChartSobolevComplexMethod he ψ t ρ hρ b χ hψ hρψ hχ hθ h,
    sectionChartSobolevInclusion_sectionChartSobolevReconstruction,
    sumSpaceEmbed_toSum_eq_sectionChartSobolevReconstruction he ψ t ρ hρ b χ hψ hρψ hχ u _ hX]

variable (s₀ s₁) in
/-- **Complex interpolation of the Sobolev spaces of a vector bundle.** For sections of `E` read
through a chart partition `ψᵢ`, trivializations `tᵢ` with cutoffs `ρᵢ = 1` on `eᵢ⁻¹(supp ψᵢ)` and
a basis `(b_k)`, real orders `s₀`, `s₁` and `0 ≤ θ ≤ 1`, Calderón's complex interpolation space
`[H^{s₀}(M; E), H^{s₁}(M; E)]_θ` of the couple `TauCeti.sectionChartSobolevCouple` is the Sobolev
space `H^{s_θ}(M; E)`, `s_θ = (1 - θ) s₀ + θ s₁`, with equivalent norms. The isomorphism is
compatible with the inclusions into `H^{min s₀ s₁}(M; E)`
(`TauCeti.sectionChartSobolevInclusion_sectionChartSobolevComplexMethodEquiv`). -/
def sectionChartSobolevComplexMethodEquiv
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (hθ : θ ∈ Icc 0 1) :
    (sectionChartSobolevCouple he ψ t ρ hρ b s₀ s₁).ComplexMethodSpace θ ≃L[ℂ]
      sectionChartSobolevSpace he ψ t ρ hρ b ((1 - θ) * s₀ + θ * s₁) :=
  have hb := bijective_toSectionChartSobolevComplexMethod he ψ t ρ hρ b
    (TestFunction.exists_forall_eq_one_of_mem_tsupport ψ).choose hψ hρψ
    (TestFunction.exists_forall_eq_one_of_mem_tsupport ψ).choose_spec (s₀ := s₀) (s₁ := s₁) hθ
  (ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.2 hb.1)
    (LinearMap.range_eq_top.2 hb.2)).symm

/-- The inverse of `TauCeti.sectionChartSobolevComplexMethodEquiv` lies over the inclusion
`H^{s_θ}(M; E) ⊆ H^{min s₀ s₁}(M; E)`. -/
@[simp]
theorem sumSpaceEmbed_toSum_sectionChartSobolevComplexMethodEquiv_symm_apply
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (hθ : θ ∈ Icc 0 1)
    (x : sectionChartSobolevSpace he ψ t ρ hρ b ((1 - θ) * s₀ + θ * s₁)) :
    (sectionChartSobolevCouple he ψ t ρ hρ b s₀ s₁).sumSpaceEmbed
        (ComplexMethodSpace.toSum
          ((sectionChartSobolevComplexMethodEquiv he ψ t ρ hρ b s₀ s₁ hψ hρψ hθ).symm x)) =
      sectionChartSobolevInclusion he ψ t ρ hρ b
        (Convex.min_le_combo s₀ s₁ (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 θ)) x :=
  sumSpaceEmbed_toSum_toSectionChartSobolevComplexMethod he ψ t ρ hρ b _ hψ hρψ
    (TestFunction.exists_forall_eq_one_of_mem_tsupport ψ).choose_spec hθ _ x

/-- `TauCeti.sectionChartSobolevComplexMethodEquiv` is compatible with the inclusions into
`H^{min s₀ s₁}(M; E)`: it does not change the element of `H^{min s₀ s₁}(M; E)` represented. -/
@[simp]
theorem sectionChartSobolevInclusion_sectionChartSobolevComplexMethodEquiv
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (hθ : θ ∈ Icc 0 1)
    (h : min s₀ s₁ ≤ (1 - θ) * s₀ + θ * s₁)
    (u : (sectionChartSobolevCouple he ψ t ρ hρ b s₀ s₁).ComplexMethodSpace θ) :
    sectionChartSobolevInclusion he ψ t ρ hρ b h
        (sectionChartSobolevComplexMethodEquiv he ψ t ρ hρ b s₀ s₁ hψ hρψ hθ u) =
      (sectionChartSobolevCouple he ψ t ρ hρ b s₀ s₁).sumSpaceEmbed
        (ComplexMethodSpace.toSum u) := by
  conv_rhs =>
    rw [← (sectionChartSobolevComplexMethodEquiv he ψ t ρ hρ b s₀ s₁ hψ hρψ hθ).symm_apply_apply u]
  exact (sumSpaceEmbed_toSum_sectionChartSobolevComplexMethodEquiv_symm_apply he ψ t ρ hρ b hψ hρψ
    hθ _).symm

/-- **Complex interpolation of the Sobolev spaces of a vector bundle**, membership form: for
sections read through a chart partition, trivializations with cutoffs `ρᵢ = 1` on
`eᵢ⁻¹(supp ψᵢ)` and a basis, and for `0 ≤ θ ≤ 1`, an element `w` of
`H^{s₀}(M; E) + H^{s₁}(M; E)` lies in `[H^{s₀}(M; E), H^{s₁}(M; E)]_θ` exactly when, as an element
of `H^{min s₀ s₁}(M; E)`, it lies in `H^{s_θ}(M; E)`, where `s_θ = (1 - θ) s₀ + θ s₁`. -/
theorem exists_complexMethodSpace_toSum_eq_iff_mem_range_sectionChartSobolevInclusion
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (hθ : θ ∈ Icc 0 1)
    {w : (sectionChartSobolevCouple he ψ t ρ hρ b s₀ s₁).SumSpace} :
    (∃ v : (sectionChartSobolevCouple he ψ t ρ hρ b s₀ s₁).ComplexMethodSpace θ,
        ComplexMethodSpace.toSum v = w) ↔
      (sectionChartSobolevCouple he ψ t ρ hρ b s₀ s₁).sumSpaceEmbed w ∈
        range (sectionChartSobolevInclusion he ψ t ρ hρ b
          (Convex.min_le_combo s₀ s₁ (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 θ))) := by
  refine ⟨?_, fun ⟨x, hx⟩ ↦
    ⟨(sectionChartSobolevComplexMethodEquiv he ψ t ρ hρ b s₀ s₁ hψ hρψ hθ).symm x,
      sumSpace_ext _ ?_⟩⟩
  · rintro ⟨v, rfl⟩
    exact ⟨_, sectionChartSobolevInclusion_sectionChartSobolevComplexMethodEquiv he ψ t ρ hρ b hψ
      hρψ hθ _ v⟩
  · rw [sumSpaceEmbed_toSum_sectionChartSobolevComplexMethodEquiv_symm_apply he ψ t ρ hρ b hψ hρψ
      hθ, hx]

end ComplexMethod

end TauCeti
