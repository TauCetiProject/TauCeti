/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.ComplexMethod.Retract
public import TauCeti.Geometry.Manifold.Sobolev.Completion
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity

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
retract of the couple `(⨁ᵢ H^{s₀}(ℝⁿ), ⨁ᵢ H^{s₁}(ℝⁿ))`, and the interpolation of such retracts
(`TauCeti.CompatibleCouple.besselPotentialRangeClosureComplexMethodEquiv`) gives the isomorphism.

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
      (chartSobolevSpace he ψ (min s₀ s₁)) :=
  besselPotentialRangeClosure (chartReading he ψ) (piMap_inclusion_chartReading he ψ) s₀ s₁

variable {s₀ s₁}

@[simp]
theorem chartSobolevCouple_embed₀_apply (x : chartSobolevSpace he ψ s₀) :
    (chartSobolevCouple he ψ s₀ s₁).embed₀ x = chartSobolevInclusion he ψ (min_le_left s₀ s₁) x :=
  besselPotentialRangeClosure_embed₀_apply _ _ x

@[simp]
theorem chartSobolevCouple_embed₁_apply (x : chartSobolevSpace he ψ s₁) :
    (chartSobolevCouple he ψ s₀ s₁).embed₁ x = chartSobolevInclusion he ψ (min_le_right s₀ s₁) x :=
  besselPotentialRangeClosure_embed₁_apply _ _ x

end Couple

/-! ### Complex interpolation -/

section ComplexMethod

variable [T2Space M] {s₀ s₁ θ : ℝ}

/-- The reconstruction `⨁ᵢ H^s(ℝⁿ) → H^s(M)` at chosen cutoffs `χᵢ = 1` on the supports of the
`ψᵢ`: the retraction onto `H^s(M)` that the complex interpolation is transported along. -/
private abbrev chartSobolevRetraction (s : ℝ) :=
  chartSobolevReconstruction he ψ (TestFunction.exists_forall_eq_one_of_mem_tsupport ψ).choose s

private theorem chartSobolevInclusion_chartSobolevRetraction {r s : ℝ} (h : r ≤ s)
    (w : PiLp 2 fun _ : ι ↦ H^{s}(CoordinateSpace n)) :
    chartSobolevInclusion he ψ h (chartSobolevRetraction he ψ s w) =
      chartSobolevRetraction he ψ r (PiLp.piMap 2 (fun _ ↦ BesselPotentialSpace.inclusion h) w) :=
  chartSobolevInclusion_chartSobolevReconstruction he ψ _ h w

private theorem chartSobolevRetraction_coe
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1) (s : ℝ)
    (x : chartSobolevSpace he ψ s) : chartSobolevRetraction he ψ s x = x :=
  chartSobolevReconstruction_coe he ψ _ hψ
    (TestFunction.exists_forall_eq_one_of_mem_tsupport ψ).choose_spec x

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
  besselPotentialRangeClosureComplexMethodEquiv (chartReading he ψ)
    (piMap_inclusion_chartReading he ψ)
    (chartSobolevRetraction he ψ) (chartSobolevInclusion_chartSobolevRetraction he ψ)
    (chartSobolevRetraction_coe he ψ hψ) s₀ s₁ hθ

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
  sumSpaceEmbed_toSum_besselPotentialRangeClosureComplexMethodEquiv_symm_apply
    (chartReading he ψ) (piMap_inclusion_chartReading he ψ)
    (chartSobolevRetraction he ψ) (chartSobolevInclusion_chartSobolevRetraction he ψ)
    (chartSobolevRetraction_coe he ψ hψ) hθ x

/-- `TauCeti.chartSobolevComplexMethodEquiv` is compatible with the inclusions into
`H^{min s₀ s₁}(M)`: it does not change the element of `H^{min s₀ s₁}(M)` represented. -/
@[simp]
theorem chartSobolevInclusion_chartSobolevComplexMethodEquiv
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1) (hθ : θ ∈ Icc 0 1)
    (h : min s₀ s₁ ≤ (1 - θ) * s₀ + θ * s₁)
    (u : (chartSobolevCouple he ψ s₀ s₁).ComplexMethodSpace θ) :
    chartSobolevInclusion he ψ h (chartSobolevComplexMethodEquiv he ψ s₀ s₁ hψ hθ u) =
      (chartSobolevCouple he ψ s₀ s₁).sumSpaceEmbed (ComplexMethodSpace.toSum u) :=
  rangeClosureMap_besselPotentialRangeClosureComplexMethodEquiv
    (chartReading he ψ) (piMap_inclusion_chartReading he ψ)
    (chartSobolevRetraction he ψ) (chartSobolevInclusion_chartSobolevRetraction he ψ)
    (chartSobolevRetraction_coe he ψ hψ) hθ h u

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
          (Convex.min_le_combo s₀ s₁ (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 θ))) :=
  exists_complexMethodSpace_toSum_eq_iff_mem_range_rangeClosureMap
    (chartReading he ψ) (piMap_inclusion_chartReading he ψ)
    (chartSobolevRetraction he ψ) (chartSobolevInclusion_chartSobolevRetraction he ψ)
    (chartSobolevRetraction_coe he ψ hψ) hθ

end ComplexMethod

end TauCeti
