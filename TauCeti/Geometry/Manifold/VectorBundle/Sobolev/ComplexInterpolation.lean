/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.ComplexMethod.Retract
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity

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
and the interpolation of such retracts
(`TauCeti.CompatibleCouple.besselPotentialRangeClosureComplexMethodEquiv`) gives the isomorphism.
The same theorem gives the case of functions.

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
      (sectionChartSobolevSpace he ψ t ρ hρ b (min s₀ s₁)) :=
  besselPotentialRangeClosure (sectionChartReading he ψ t ρ hρ b)
    (piMap_inclusion_sectionChartReading he ψ t ρ hρ b) s₀ s₁

variable {s₀ s₁}

@[simp]
theorem sectionChartSobolevCouple_embed₀_apply (x : sectionChartSobolevSpace he ψ t ρ hρ b s₀) :
    (sectionChartSobolevCouple he ψ t ρ hρ b s₀ s₁).embed₀ x =
      sectionChartSobolevInclusion he ψ t ρ hρ b (min_le_left s₀ s₁) x :=
  besselPotentialRangeClosure_embed₀_apply _ _ x

@[simp]
theorem sectionChartSobolevCouple_embed₁_apply (x : sectionChartSobolevSpace he ψ t ρ hρ b s₁) :
    (sectionChartSobolevCouple he ψ t ρ hρ b s₀ s₁).embed₁ x =
      sectionChartSobolevInclusion he ψ t ρ hρ b (min_le_right s₀ s₁) x :=
  besselPotentialRangeClosure_embed₁_apply _ _ x

end Couple

/-! ### Complex interpolation -/

section ComplexMethod

variable [T2Space M] {s₀ s₁ θ : ℝ}

/-- The reconstruction `⨁ᵢₖ H^s(ℝⁿ) → H^s(M; E)` at chosen cutoffs `χᵢ = 1` on the supports of the
`ψᵢ`: the retraction onto `H^s(M; E)` that the complex interpolation is transported along. -/
private abbrev sectionChartSobolevRetraction (s : ℝ) :=
  sectionChartSobolevReconstruction he ψ t ρ hρ b
    (TestFunction.exists_forall_eq_one_of_mem_tsupport ψ).choose s

private theorem sectionChartSobolevInclusion_sectionChartSobolevRetraction {r s : ℝ} (h : r ≤ s)
    (w : PiLp 2 fun _ : ι × κ ↦ H^{s}(CoordinateSpace n)) :
    sectionChartSobolevInclusion he ψ t ρ hρ b h (sectionChartSobolevRetraction he ψ t ρ hρ b s w) =
      sectionChartSobolevRetraction he ψ t ρ hρ b r
        (PiLp.piMap 2 (fun _ ↦ BesselPotentialSpace.inclusion h) w) :=
  sectionChartSobolevInclusion_sectionChartSobolevReconstruction he ψ t ρ hρ b _ h w

private theorem sectionChartSobolevRetraction_coe
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (s : ℝ)
    (x : sectionChartSobolevSpace he ψ t ρ hρ b s) :
    sectionChartSobolevRetraction he ψ t ρ hρ b s x = x :=
  sectionChartSobolevReconstruction_coe he ψ t ρ hρ b _ hψ hρψ
    (TestFunction.exists_forall_eq_one_of_mem_tsupport ψ).choose_spec x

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
  besselPotentialRangeClosureComplexMethodEquiv
    (sectionChartReading he ψ t ρ hρ b) (piMap_inclusion_sectionChartReading he ψ t ρ hρ b)
    (sectionChartSobolevRetraction he ψ t ρ hρ b)
    (sectionChartSobolevInclusion_sectionChartSobolevRetraction he ψ t ρ hρ b)
    (sectionChartSobolevRetraction_coe he ψ t ρ hρ b hψ hρψ) s₀ s₁ hθ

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
  sumSpaceEmbed_toSum_besselPotentialRangeClosureComplexMethodEquiv_symm_apply
    (sectionChartReading he ψ t ρ hρ b) (piMap_inclusion_sectionChartReading he ψ t ρ hρ b)
    (sectionChartSobolevRetraction he ψ t ρ hρ b)
    (sectionChartSobolevInclusion_sectionChartSobolevRetraction he ψ t ρ hρ b)
    (sectionChartSobolevRetraction_coe he ψ t ρ hρ b hψ hρψ) hθ x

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
        (ComplexMethodSpace.toSum u) :=
  rangeClosureMap_besselPotentialRangeClosureComplexMethodEquiv
    (sectionChartReading he ψ t ρ hρ b) (piMap_inclusion_sectionChartReading he ψ t ρ hρ b)
    (sectionChartSobolevRetraction he ψ t ρ hρ b)
    (sectionChartSobolevInclusion_sectionChartSobolevRetraction he ψ t ρ hρ b)
    (sectionChartSobolevRetraction_coe he ψ t ρ hρ b hψ hρψ) hθ h u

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
          (Convex.min_le_combo s₀ s₁ (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 θ))) :=
  exists_complexMethodSpace_toSum_eq_iff_mem_range_rangeClosureMap
    (sectionChartReading he ψ t ρ hρ b) (piMap_inclusion_sectionChartReading he ψ t ρ hρ b)
    (sectionChartSobolevRetraction he ψ t ρ hρ b)
    (sectionChartSobolevInclusion_sectionChartSobolevRetraction he ψ t ρ hρ b)
    (sectionChartSobolevRetraction_coe he ψ t ρ hρ b hψ hρψ) hθ

end ComplexMethod

end TauCeti
