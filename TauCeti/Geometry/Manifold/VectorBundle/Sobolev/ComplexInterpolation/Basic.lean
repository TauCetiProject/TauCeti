/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.ComplexMethod.Retract
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Map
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
elliptic operator between bundles, to every intermediate real order: an operator
`T : H^{r_θ}(M; E) → H^{c_θ}(M; E)` agreeing on smooth sections with operators `T₀` and `T₁` at the
orders `r₀`, `r₁` and `c₀`, `c₁` satisfies `‖T‖ ≤ C ‖T₀‖ ^ (1 - θ) ‖T₁‖ ^ θ` with `C` depending only
on the orders (`TauCeti.exists_opNorm_le_mul_rpow_mul_rpow_of_toSectionChartSobolevSpace`). It is
the bundle form of `TauCeti.chartSobolevComplexMethodEquiv`, the case of functions.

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
* `TauCeti.exists_opNorm_le_mul_rpow_mul_rpow_of_toSectionChartSobolevSpace`: interpolation of the
  norms of operators on the Sobolev scale.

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

/-- Operators `T₀ : H^{r₀}(M; E) → H^{c₀}(M; E)` and `T₁ : H^{r₁}(M; E) → H^{c₁}(M; E)` that agree
on smooth sections after inclusion into `H^{min c₀ c₁}(M; E)` agree on the intersection of the
couple `(H^{r₀}(M; E), H^{r₁}(M; E))`. This is the compatibility hypothesis of the interpolated
operator `TauCeti.CompatibleCouple.ComplexMethodSpace.map`. -/
theorem sectionChartSobolevCouple_fstToSum_eq_sndToSum_of_toSectionChartSobolevSpace
    {r₀ r₁ c₀ c₁ : ℝ}
    {T₀ : sectionChartSobolevSpace he ψ t ρ hρ b r₀ →L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b c₀}
    {T₁ : sectionChartSobolevSpace he ψ t ρ hρ b r₁ →L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b c₁}
    (hT : ∀ u, sectionChartSobolevInclusion he ψ t ρ hρ b (min_le_left c₀ c₁)
        (T₀ (toSectionChartSobolevSpace he ψ t ρ hρ b r₀ u)) =
      sectionChartSobolevInclusion he ψ t ρ hρ b (min_le_right c₀ c₁)
        (T₁ (toSectionChartSobolevSpace he ψ t ρ hρ b r₁ u)))
    (x : (sectionChartSobolevCouple he ψ t ρ hρ b r₀ r₁).inter) :
    (sectionChartSobolevCouple he ψ t ρ hρ b c₀ c₁).fstToSum
        (T₀ ((sectionChartSobolevCouple he ψ t ρ hρ b r₀ r₁).interFst x)) =
      (sectionChartSobolevCouple he ψ t ρ hρ b c₀ c₁).sndToSum
        (T₁ ((sectionChartSobolevCouple he ψ t ρ hρ b r₀ r₁).interSnd x)) := by
  refine (sectionChartSobolevCouple he ψ t ρ hρ b c₀ c₁).sumSpace_ext ?_
  rw [sumSpaceEmbed_fstToSum, sumSpaceEmbed_sndToSum, sectionChartSobolevCouple_embed₀_apply,
    sectionChartSobolevCouple_embed₁_apply]
  have hx := (sectionChartSobolevCouple he ψ t ρ hρ b r₀ r₁).embed₀_interFst x
  simp only [sectionChartSobolevCouple_embed₀_apply, sectionChartSobolevCouple_embed₁_apply] at hx
  -- `x` comes from the space of larger order, in which the smooth sections are dense.
  rcases le_total r₀ r₁ with hr | hr
  · have hx₀ : (sectionChartSobolevCouple he ψ t ρ hρ b r₀ r₁).interFst x =
        sectionChartSobolevInclusion he ψ t ρ hρ b hr
          ((sectionChartSobolevCouple he ψ t ρ hρ b r₀ r₁).interSnd x) :=
      sectionChartSobolevInclusion_injective he ψ t ρ hρ b (min_le_left r₀ r₁) (by
        rw [hx, sectionChartSobolevInclusion_sectionChartSobolevInclusion_apply])
    rw [hx₀]
    exact DFunLike.congr_fun (LinearMap.rangeClosure_ext (f :=
      sectionChartSobolevInclusion he ψ t ρ hρ b (min_le_left c₀ c₁) ∘L T₀ ∘L
        sectionChartSobolevInclusion he ψ t ρ hρ b hr)
      (g := sectionChartSobolevInclusion he ψ t ρ hρ b (min_le_right c₀ c₁) ∘L T₁) _
      fun u ↦ by simp [hT u]) _
  · have hx₁ : (sectionChartSobolevCouple he ψ t ρ hρ b r₀ r₁).interSnd x =
        sectionChartSobolevInclusion he ψ t ρ hρ b hr
          ((sectionChartSobolevCouple he ψ t ρ hρ b r₀ r₁).interFst x) :=
      sectionChartSobolevInclusion_injective he ψ t ρ hρ b (min_le_right r₀ r₁) (by
        rw [← hx, sectionChartSobolevInclusion_sectionChartSobolevInclusion_apply])
    rw [hx₁]
    exact DFunLike.congr_fun (LinearMap.rangeClosure_ext
      (f := sectionChartSobolevInclusion he ψ t ρ hρ b (min_le_left c₀ c₁) ∘L T₀)
      (g := sectionChartSobolevInclusion he ψ t ρ hρ b (min_le_right c₀ c₁) ∘L T₁ ∘L
        sectionChartSobolevInclusion he ψ t ρ hρ b hr) _
      fun u ↦ by simp [hT u]) _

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

/-- **Interpolation of operators on the Sobolev scale of a vector bundle.** Let `r₀`, `r₁`, `c₀`,
`c₁` be real orders, `0 ≤ θ ≤ 1`, `r = (1 - θ) r₀ + θ r₁` and `c = (1 - θ) c₀ + θ c₁`. There is a
constant `C`, depending only on these orders and the chart data, such that
`‖T‖ ≤ C ‖T₀‖ ^ (1 - θ) ‖T₁‖ ^ θ` for all operators `T₀ : H^{r₀}(M; E) → H^{c₀}(M; E)`,
`T₁ : H^{r₁}(M; E) → H^{c₁}(M; E)` and `T : H^r(M; E) → H^c(M; E)` that agree on smooth sections:
`T₀` and `T₁` after inclusion into `H^{min c₀ c₁}(M; E)`, and `T₀` and `T` after inclusion into
`H^{min c₀ c}(M; E)`. -/
theorem exists_opNorm_le_mul_rpow_mul_rpow_of_toSectionChartSobolevSpace
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) {r₀ r₁ c₀ c₁ r c : ℝ}
    (hθ : θ ∈ Icc 0 1) (hr : r = (1 - θ) * r₀ + θ * r₁) (hc : c = (1 - θ) * c₀ + θ * c₁) :
    ∃ C, ∀ (T₀ : sectionChartSobolevSpace he ψ t ρ hρ b r₀ →L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b c₀)
      (T₁ : sectionChartSobolevSpace he ψ t ρ hρ b r₁ →L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b c₁)
      (T : sectionChartSobolevSpace he ψ t ρ hρ b r →L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b c),
      (∀ u, sectionChartSobolevInclusion he ψ t ρ hρ b (min_le_left c₀ c₁)
          (T₀ (toSectionChartSobolevSpace he ψ t ρ hρ b r₀ u)) =
        sectionChartSobolevInclusion he ψ t ρ hρ b (min_le_right c₀ c₁)
          (T₁ (toSectionChartSobolevSpace he ψ t ρ hρ b r₁ u))) →
      (∀ u, sectionChartSobolevInclusion he ψ t ρ hρ b (min_le_left c₀ c)
          (T₀ (toSectionChartSobolevSpace he ψ t ρ hρ b r₀ u)) =
        sectionChartSobolevInclusion he ψ t ρ hρ b (min_le_right c₀ c)
          (T (toSectionChartSobolevSpace he ψ t ρ hρ b r u))) →
      ‖T‖ ≤ C * (‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ) := by
  subst hr hc
  set es := sectionChartSobolevComplexMethodEquiv he ψ t ρ hρ b r₀ r₁ hψ hρψ hθ
  set et := sectionChartSobolevComplexMethodEquiv he ψ t ρ hρ b c₀ c₁ hψ hρψ hθ
  refine ⟨‖et.toContinuousLinearMap‖ * ‖es.symm.toContinuousLinearMap‖, fun T₀ T₁ T h₀₁ hT ↦ ?_⟩
  have hcompat := sectionChartSobolevCouple_fstToSum_eq_sndToSum_of_toSectionChartSobolevSpace he ψ
    t ρ hρ b h₀₁
  -- `T` is the interpolated map read through the two complex interpolation isomorphisms.
  have hTeq : T = et.toContinuousLinearMap ∘L
      ComplexMethodSpace.map θ T₀ T₁ hcompat ∘L es.symm.toContinuousLinearMap := by
    refine LinearMap.rangeClosure_ext _ fun u ↦ ?_
    have hs : ComplexMethodSpace.toSum (es.symm (toSectionChartSobolevSpace he ψ t ρ hρ b _ u)) =
        (sectionChartSobolevCouple he ψ t ρ hρ b r₀ r₁).fstToSum
          (toSectionChartSobolevSpace he ψ t ρ hρ b r₀ u) :=
      (sectionChartSobolevCouple he ψ t ρ hρ b r₀ r₁).sumSpace_ext <| by
      rw [sumSpaceEmbed_toSum_sectionChartSobolevComplexMethodEquiv_symm_apply,
        sumSpaceEmbed_fstToSum, sectionChartSobolevCouple_embed₀_apply]
      simp
    -- The interpolated map sends the class of `u` to that of `T₀ u`.
    have hm : ComplexMethodSpace.toSum (ComplexMethodSpace.map θ T₀ T₁ hcompat
        (es.symm (toSectionChartSobolevSpace he ψ t ρ hρ b _ u))) =
          (sectionChartSobolevCouple he ψ t ρ hρ b c₀ c₁).fstToSum
            (T₀ (toSectionChartSobolevSpace he ψ t ρ hρ b r₀ u)) := by
      rw [ComplexMethodSpace.toSum_map, hs]
      exact sumLift_fstToSum _ _ _ _ _
    -- Compare both sides in `H^{min c₀ c₁}(M; E)`, where `T u` and `T₀ u` agree.
    have hc : min c₀ c₁ ≤ min c₀ ((1 - θ) * c₀ + θ * c₁) := le_min (min_le_left c₀ c₁)
      (Convex.min_le_combo c₀ c₁ (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 θ))
    have hu := congrArg (sectionChartSobolevInclusion he ψ t ρ hρ b hc) (hT u)
    simp only [sectionChartSobolevInclusion_sectionChartSobolevInclusion_apply] at hu
    refine sectionChartSobolevInclusion_injective he ψ t ρ hρ b (hc.trans (min_le_right _ _)) ?_
    rw [← hu, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
      sectionChartSobolevInclusion_sectionChartSobolevComplexMethodEquiv, hm,
      sumSpaceEmbed_fstToSum, sectionChartSobolevCouple_embed₀_apply]
  rw [hTeq]
  calc _ ≤ ‖et.toContinuousLinearMap‖ *
        (‖ComplexMethodSpace.map θ T₀ T₁ hcompat‖ *
          ‖es.symm.toContinuousLinearMap‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ ‖et.toContinuousLinearMap‖ * ((‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ) *
          ‖es.symm.toContinuousLinearMap‖) := by
        gcongr
        exact ComplexMethodSpace.opNorm_map_le_opNorm T₀ T₁ hcompat hθ
    _ = _ := by ring

end ComplexMethod

end TauCeti
