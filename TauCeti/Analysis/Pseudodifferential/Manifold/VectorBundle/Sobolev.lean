/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ChartPatching
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ChartQuantization
public import TauCeti.Analysis.Pseudodifferential.UniformSobolev
public import TauCeti.Analysis.Sobolev.BesselPotential.Postcomp
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Analysis.Normed.Module.ContinuousInverse
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Pseudodifferential.Lp.BesselPotentialSpace
import TauCeti.Analysis.Sobolev.BesselPotential.FiniteDimensional
import TauCeti.Analysis.Sobolev.BesselPotential.LocalizedChangeOfVariables

/-!
# Sobolev estimates for pseudodifferential operators between vector bundles

Let `M` be a manifold modelled on `ℝⁿ`, let `E`, `F` be smooth complex vector bundles over `M`
with model fibres `V` (finite-dimensional) and `W`, and let `P : Γ(E) → Γ(F)` be a classical
pseudodifferential operator of order `m` (`TauCeti.sectionClassicalPseudodifferentialOperators`).
A smooth section `u` of `E` is read in a chart `e'` of the maximal atlas, a trivialization `t` of
`E` and a cutoff `ψ` in the chart target through its frame coefficients: for a basis `(b_k)` of
`V` with coordinate functionals `b_k*`, these are the Schwartz functions

`ψ · (b_k*(t u) ∘ e'⁻¹)`

on `ℝⁿ`. Here `b_k*(t u)` is the cut-off frame coefficient `ρ · b_k*(t u)`
(`Bundle.Trivialization.cutoffFrameCoeff`) for a smooth `ρ` supported in the base set of `t` and
equal to `1` on `e'⁻¹(supp ψ)`, so the reading does not depend on `ρ`. Following Taylor, a Sobolev
norm of `u` on a compact manifold is `∑ᵢ ∑ₖ ‖ψᵢ · (b_k*(tᵢ u) ∘ e'ᵢ⁻¹)‖_{H^s}` for finitely many
charts `e'ᵢ`, trivializations `tᵢ` and cutoffs `ψᵢ` whose readings `ψᵢ ∘ e'ᵢ` on `M` add up to
`1`. These are the coordinates of the readings `ψᵢ · (tᵢ u ∘ e'ᵢ⁻¹)` with values in `V`. Such
data, together with the functions `ρᵢ`, exist on every compact manifold
(`TauCeti.exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff`).

This file proves that `P` loses `m` orders in these norms: for every real `s` and `1 < p < ∞` there
is a constant `C` such that

`∑ⱼ ∑ₗ ‖φⱼ · (χⱼ ℓₗ(t'ⱼ (P u)) ∘ eⱼ⁻¹)‖_{H^{s - m,p}} ≤`
`  C ∑ᵢ ∑ₖ ‖ψᵢ · (b_k*(tᵢ u) ∘ e'ᵢ⁻¹)‖_{H^{s,p}}`

for every smooth section `u` of `E`, where `(eⱼ, t'ⱼ, χⱼ, φⱼ)` is any finite family of charts,
trivializations of `F`, smooth functions `χⱼ` supported in their base sets and cutoffs, and `ℓₗ`
any finite family of functionals on `W` (the theorem
`exists_sum_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum`).
The remaining estimates of this file are stated for `p = 2`.
This is the a priori estimate through which `P` extends to a bounded operator
`H^s(M; E) → H^{s - m}(M; F)`, the starting point of the Fredholm theory of elliptic operators
between bundles on a compact manifold. It is the bundle form of the scalar estimate
`TauCeti.exists_sum_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_apply_le_sum`.

When `W` is finite-dimensional as well, the same estimate holds for the readings with values in the
model fibres. In a chart `e`, a trivialization `t` of `E` and a cutoff `ψ` with `e⁻¹(supp ψ)` in
the base set of `t`, the section `u` is read as the Schwartz function `y ↦ ψ(y) t(u(e⁻¹ y))` with
values in `V` (`OpenPartialHomeomorph.sectionCutoffPushforwardSchwartz`), and

`∑ⱼ ‖φⱼ · t'ⱼ((P u) ∘ eⱼ⁻¹)‖_{H^{s - m}} ≤ C ∑ᵢ ‖ψᵢ · tᵢ(u ∘ e'ᵢ⁻¹)‖_{H^s}`

(`TauCeti.exists_sum_norm_toBesselPotentialSpaceCLM_sectionCutoffPushforwardSchwartz_apply_le_sum`).
Here no auxiliary functions `ρᵢ`, `χⱼ` or functionals enter the statement: the `H^{s,p}` norm of a
reading is comparable with those of its frame coefficients
(`TauCeti.norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le` and
`TauCeti.norm_toBesselPotentialSpaceCLM_sectionCutoffPushforwardSchwartz_le_sum`), and the matrix
entries of `P` act on these coefficients
(`TauCeti.cutoffFrameCoeff_map_smul_eq_sum_sectionEntry`).

**Extension to Sobolev spaces.** With `H^s(M; E)` the closure of the chart readings of smooth
sections in the Hilbert sum `⨁ᵢₖ H^s(ℝⁿ)` (`TauCeti.sectionChartSobolevSpace`), the estimate in
its Hilbert norm (`TauCeti.exists_norm_sectionChartReading_apply_le`) makes the continuous extension
`TauCeti.sectionChartSobolevExtension` of `P` to `H^s(M; E) → H^q(M; F)`, `q ≤ s - m`, agree with
`P` on smooth sections (`TauCeti.sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem`).
These extensions compose (`TauCeti.sectionChartSobolevExtension_comp_of_mem`), and by Rellich's
theorem they are compact when `q < s - m`
(`TauCeti.isCompactOperator_sectionChartSobolevExtension_of_mem`), in particular for operators of
negative order. Applied to the identity, an operator of order `0`, the estimate shows that
`H^s(M; E)` does not depend on the charts, trivializations, cutoffs and basis used to read
sections, up to an isomorphism that is the identity on smooth sections
(`TauCeti.sectionChartSobolevSpaceCongr`). It also bounds the reading `θ · (ρ₀ ℓ(t₀ u) ∘ c⁻¹)` of
one frame coefficient of `u` in any chart `c` by the norm of `u`, so this reading extends to
`H^s(M; E) → H^s(ℝⁿ)` (`TauCeti.sectionChartSobolevReading`).

## The argument

The estimates are instances of the patching theorems of
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ChartPatching`. For the general estimate
`exists_sum_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum` the
source norm is `H^{s,p}` and the target norm `H^{s - m,p}`, `1 < p < ∞`; the `p = 2` estimates use
`H^s` and `H^{s - m}`. The hypotheses hold because the inclusion of Schwartz functions in `H^{s,p}`
is injective (`SchwartzMap.toBesselPotentialSpaceCLM_injective`), localized changes of variables
are bounded on `H^{s,p}`
(`BesselPotentialSpace.exists_norm_toBesselPotentialSpaceCLM_le_of_eq_smul_comp`), and `Op(a)` is
bounded `H^{s,p} → H^{s - m,p}` for every uniform symbol `a` of order `m`
(`TauCeti.Symbol.IsUniform.exists_norm_toBesselPotentialSpaceCLM_quantizeUniformCLM_le`; for
`p = 2`, `TauCeti.Symbol.hasSobolevExtension_quantizeUniformCLM`).

## Main results

* `exists_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_smul_le`: the
  estimate between two charts.
* `exists_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum`: one
  frame coefficient of `P u`, read in one chart, is bounded in `H^{s - m}` by the `H^s` norm
  of `u` for a partition.
* `exists_sum_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum`:
  the Sobolev estimate `‖P u‖_{H^{s - m,p}} ≤ C ‖u‖_{H^{s,p}}` in these norms, for
  `1 < p < ∞`. Its left side is such a
  Sobolev norm of `P u` when the `φⱼ ∘ eⱼ` add up to `1`, each `χⱼ` equals `1` on
  `eⱼ⁻¹(supp φⱼ)` and the `ℓₗ` are the coordinate functionals of a basis of `W` (so `W` is
  finite-dimensional). For other data it bounds the readings `φⱼ · (χⱼ ℓₗ(t'ⱼ (P u)) ∘ eⱼ⁻¹)`
  of `P u`, without being a norm of `P u` (for an empty family of `ℓₗ` it is `0`).
* `norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le` and
  `norm_toBesselPotentialSpaceCLM_sectionCutoffPushforwardSchwartz_le_sum`: the
  `H^{s,p}` norm of the reading of a section compared with those of its cut-off frame coefficients.
* `exists_norm_toBesselPotentialSpaceCLM_sectionCutoffPushforwardSchwartz_apply_smul_le`,
  `exists_norm_toBesselPotentialSpaceCLM_sectionCutoffPushforwardSchwartz_apply_le_sum` and
  `exists_sum_norm_toBesselPotentialSpaceCLM_sectionCutoffPushforwardSchwartz_apply_le_sum`: the
  estimates between two charts, in one chart and on `M`, for the readings with values in `V`
  and `W`.
* `sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem`: `P` extends to a
  bounded operator `H^s(M; E) → H^q(M; F)` for `q ≤ s - m`.
* `exists_continuousLinearEquiv_toSectionChartSobolevSpace_eq`: an invertible operator of order `m`
  whose inverse has order `-m` extends to an isomorphism `H^s(M; E) ≃ H^{s - m}(M; F)`.
* `isCompactOperator_sectionChartSobolevExtension_of_mem`: the extension is compact for
  `q < s - m`.
* `sectionChartSobolevExtension_comp_of_mem`: extensions compose.
* `sectionChartSobolevExtension_add_of_mem`, `sectionChartSobolevExtension_sub_of_mem`,
  `sectionChartSobolevExtension_smul_of_mem`, `sectionChartSobolevExtension_neg_of_mem` and
  `sectionChartSobolevExtension_sum_of_mem`: the extension is linear in the operator.
* `sectionChartSobolevExtensionLinearMap`: the extension `P ↦ (H^s(M; E) → H^{s - m}(M; F))` as a
  linear map on the operators of order `m`.
* `sum_mem_and_continuous_sectionChartSobolevExtension`: finite sums of families of operators of
  order `m` whose extensions depend continuously on the parameter are again such families.
* `continuous_sectionChartSobolevExtension_sum_smul` and
  `continuous_inverse_sectionChartSobolevExtension_sum_smul`: along a continuous
  finite-dimensional family `∑ₖ fₖ(y) Aₖ` of operators, the extensions and, when they are
  bijective, their inverses depend continuously on the parameter in operator norm.
* `continuous_sectionChartSobolevExtension_symm`: along a family of invertible operators `G y`
  with `G y` and `(G y)⁻¹` of order `0`, the extensions of the `(G y)⁻¹` to
  `H^s(M; E) → H^s(M; E)` depend continuously on `y` when those of the `G y` do.
* `exists_norm_chartReading_cutoffFrameCoeff_le` and `exists_norm_sectionChartReading_smul_le`:
  frame coefficients `H^s(M; E) → H^s(M)` and multiplication by a smooth section
  `H^q(M) → H^q(M; F)` are bounded.
* `exists_norm_sectionChartReading_le_of_eLpNorm_fourier_le`: a bound on the Fourier side, in one
  chart, between the readings of a section `D` of `F` living where the cutoff is `1` and of a
  section `σ` of `E` gives `‖D‖_{H^q(M; F)} ≤ K A ‖σ‖_{H^r(M; E)}`.
* `exists_norm_chartReading_sectionEntry_apply_le`: the matrix entries of an operator bounded
  `H^r(M; E) → H^s(M; F)` are bounded `H^r(M) → H^s(M)`.
* `sectionChartSobolevExtension_toSpanSingleton_comp_comp_cutoffFrameCoeff`: the extension
  of a scalar operator tensored with cut-off frames factors through the scalar extension.
* `continuous_sectionChartSobolevExtension_toSpanSingleton_comp_comp_cutoffFrameCoeff`:
  a continuous family of scalar extensions gives a continuous family of bundle extensions.
* `sectionChartSobolevSpaceCongr`: the Sobolev spaces of two choices of chart and frame
  data are isomorphic.
* `sectionChartSobolevReading`: the reading `H^s(M; E) → H^s(ℝⁿ)` of a frame coefficient in a
  chart, with `sectionChartSobolevReading_toSectionChartSobolevSpace` on smooth sections.

## References

* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 4, §3
  (Sobolev spaces of sections of vector bundles on compact manifolds).
* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, (3.31)
  and §8.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  §18.1 (pseudodifferential operators between sections of vector bundles).
-/

public section

noncomputable section

open Bundle Set TauCeti
open scoped ContDiff Manifold Distributions SchwartzMap BesselPotentialSpace ENNReal

namespace TauCeti

open OpenPartialHomeomorph

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}
  {ι : Type*} [Fintype ι]

/-! ### Readings of sections and of their frame coefficients -/

section Reading

variable {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
  (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (hψ : e.symm '' tsupport ψ ⊆ t.baseSet)
  {ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hρ : tsupport ρ ⊆ t.baseSet)
  (hρψ : ∀ y ∈ tsupport ψ, ρ (e.symm y) = 1)

include hρψ in
/-- **A frame coefficient is bounded by the section.** The reading `ψ · (g ∘ e⁻¹)` of the cut-off
frame coefficient `g = ρ ℓ(t u)` of a section `u`, for a cutoff `ρ` equal to `1` on `e⁻¹(supp ψ)`,
is bounded in `H^{s,p}` by `‖ℓ‖` times the reading `ψ · t(u ∘ e⁻¹)` of `u`. -/
theorem norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le (s : ℝ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (ℓ : V →L[ℂ] ℂ) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM s p
        (e.cutoffPushforwardSchwartz he ψ (t.cutoffFrameCoeff ρ hρ ℓ u))‖ ≤
      ‖ℓ‖ * ‖SchwartzMap.toBesselPotentialSpaceCLM s p
        (e.sectionCutoffPushforwardSchwartz he t ψ hψ u)‖ := by
  rw [← postcompCLM_sectionCutoffPushforwardSchwartz he t ψ hψ hρ hρψ,
    SchwartzMap.toBesselPotentialSpaceCLM_postcompCLM]
  exact (BesselPotentialSpace.postcomp _ s p ℓ).le_of_opNorm_le
    (BesselPotentialSpace.norm_postcomp_le ℓ) _

include hρψ in
/-- **A section is bounded by its frame coefficients.** For a basis `(cⱼ)` of `V` with coordinate
functionals `cⱼ*`, the reading `ψ · t(u ∘ e⁻¹)` of a section `u` is bounded in `H^{s,p}` by the
readings of its cut-off frame coefficients `ρ cⱼ*(t u)`, for a cutoff `ρ` equal to `1` on
`e⁻¹(supp ψ)`. -/
theorem norm_toBesselPotentialSpaceCLM_sectionCutoffPushforwardSchwartz_le_sum (s : ℝ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {κ : Type*} [Fintype κ] (c : Module.Basis κ ℂ V)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM s p (e.sectionCutoffPushforwardSchwartz he t ψ hψ u)‖ ≤
      ∑ j, ‖ContinuousLinearMap.toSpanSingleton ℂ (c j)‖ *
        ‖SchwartzMap.toBesselPotentialSpaceCLM s p
          (e.cutoffPushforwardSchwartz he ψ
            (t.cutoffFrameCoeff ρ hρ (c.coord j).toContinuousLinearMap u))‖ := by
  rw [← BesselPotentialSpace.sum_postcomp_toSpanSingleton_coord c
    (SchwartzMap.toBesselPotentialSpaceCLM s p _)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [← SchwartzMap.toBesselPotentialSpaceCLM_postcompCLM,
    postcompCLM_sectionCutoffPushforwardSchwartz he t ψ hψ hρ hρψ]
  exact (BesselPotentialSpace.postcomp _ s p _).le_of_opNorm_le
    (BesselPotentialSpace.norm_postcomp_le _) _

end Reading

/-! ### The Sobolev estimates for frame coefficients -/

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]

/-- **The Sobolev estimate between two charts.** Let `P` be a classical pseudodifferential
operator of order `m` between bundles, `φ` a cutoff in a chart `e`, `t'` a trivialization of `F`
with a cutoff `χ` and `ℓ` a functional on `W`, and `ψ` a cutoff in a chart `e'`, with `Ψ` the
smooth function `ψ ∘ e'` on `M`, extended by `0`. Let `t` be a trivialization of `E`, `ρ` a
smooth function supported in its base set and equal to `1` on `e'⁻¹(supp ψ)`, and `(b_k)` a basis
of `V`. For every real `s` there is a constant `C` such that for every smooth section `u` of `E`,

`‖φ · (χ ℓ(t' (P (Ψ u))) ∘ e⁻¹)‖_{H^{s - m}} ≤ C ∑ₖ ‖ψ · (ρ b_k*(t u) ∘ e'⁻¹)‖_{H^s}`. -/
theorem exists_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_smul_le
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {e e' : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (t' : Trivialization W (π W F))
    [MemTrivializationAtlas t'] (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : W →L[ℂ] ℂ) (ψ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ))
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : tsupport ρ ⊆ t.baseSet)
    (hρψ : ∀ y ∈ tsupport ψ, ρ (e'.symm y) = 1) (b : Module.Basis ι ℂ V) (s : ℝ) :
    ∃ C, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ‖SchwartzMap.toBesselPotentialSpaceCLM (s - m) 2 (e.cutoffPushforwardSchwartz he φ
          (t'.cutoffFrameCoeff χ hχ ℓ (P (ContMDiffMap.ofReal (e'.cutoffPullback he' ψ 1) • u))))‖ ≤
        C * ∑ k, ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (e'.cutoffPushforwardSchwartz he' ψ
          (t.cutoffFrameCoeff ρ hρ (b.coord k).toContinuousLinearMap u))‖ :=
  exists_norm_cutoffPushforwardSchwartz_cutoffFrameCoeff_smul_le hP
    (SchwartzMap.toBesselPotentialSpaceCLM_injective s 2)
    (fun hκ hκ' _ hθ hθc hθs ↦
      BesselPotentialSpace.exists_norm_toBesselPotentialSpaceCLM_le_of_eq_smul_comp hκ hκ' hθ
        hθc hθs ENNReal.one_lt_two ENNReal.ofNat_ne_top s)
    _ (fun a ha ↦ (SchwartzMap.hasSobolevExtension_iff_exists_norm_le.1
      (Symbol.hasSobolevExtension_quantizeUniformCLM a ha.isUniform s)).imp fun _ h ↦ h.2)
    he he' φ t' χ hχ ℓ ψ t ρ hρ hρψ b

/-- **The Sobolev estimate in one chart.** Let `P` be a classical pseudodifferential operator of
order `m` between bundles, and let `ψᵢ` be finitely many cutoffs in charts `e'ᵢ` whose readings
`Ψᵢ = ψᵢ ∘ e'ᵢ` on `M`, extended by `0`, add up to `1`, with trivializations `tᵢ` of `E` and
smooth functions `ρᵢ` supported in their base sets and equal to `1` on `e'ᵢ⁻¹(supp ψᵢ)`. Let
`(b_k)` be a basis of `V`. For a cutoff `φ` in a chart `e`, a trivialization `t'` of `F` with a
cutoff `χ`, a functional `ℓ` on `W` and every real `s`, there is a constant `C` such that every
smooth section `u` of `E` satisfies

`‖φ · (χ ℓ(t' (P u)) ∘ e⁻¹)‖_{H^{s - m}} ≤ C ∑ᵢ ∑ₖ ‖ψᵢ · (ρᵢ b_k*(tᵢ u) ∘ e'ᵢ⁻¹)‖_{H^s}`. -/
theorem exists_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (t' : Trivialization W (π W F))
    [MemTrivializationAtlas t'] (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : W →L[ℂ] ℂ) {κ : Type*} [Fintype κ]
    {e' : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he' : ∀ i, e' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψ : ∀ i, 𝓓(⟨(e' i).target, (e' i).open_target⟩, ℝ))
    (hψ : ∀ x, ∑ i, (e' i).cutoffPullback (he' i) (ψ i) 1 x = 1)
    (t : κ → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
    (ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e' i).symm y) = 1) (b : Module.Basis ι ℂ V)
    (s : ℝ) :
    ∃ C, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ‖SchwartzMap.toBesselPotentialSpaceCLM (s - m) 2
          (e.cutoffPushforwardSchwartz he φ (t'.cutoffFrameCoeff χ hχ ℓ (P u)))‖ ≤
        C * ∑ i, ∑ k, ‖SchwartzMap.toBesselPotentialSpaceCLM s 2
          ((e' i).cutoffPushforwardSchwartz (he' i) (ψ i)
            ((t i).cutoffFrameCoeff (ρ i) (hρ i) (b.coord k).toContinuousLinearMap u))‖ :=
  exists_norm_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum hP
    (SchwartzMap.toBesselPotentialSpaceCLM_injective s 2)
    (fun hκ hκ' _ hθ hθc hθs ↦
      BesselPotentialSpace.exists_norm_toBesselPotentialSpaceCLM_le_of_eq_smul_comp hκ hκ' hθ
        hθc hθs ENNReal.one_lt_two ENNReal.ofNat_ne_top s)
    _ (fun a ha ↦ (SchwartzMap.hasSobolevExtension_iff_exists_norm_le.1
      (Symbol.hasSobolevExtension_quantizeUniformCLM a ha.isUniform s)).imp fun _ h ↦ h.2)
    he φ t' χ hχ ℓ he' ψ hψ t ρ hρ hρψ b

/-- **Sobolev estimate for classical pseudodifferential operators between bundles.** Let `P` be a
classical pseudodifferential operator of order `m` between bundles, and let `ψᵢ` be finitely many
cutoffs in charts `e'ᵢ` whose readings `Ψᵢ = ψᵢ ∘ e'ᵢ` on `M`, extended by `0`, add up to `1`,
which forces `M` to be compact, with trivializations `tᵢ` of `E` and smooth functions `ρᵢ`
supported in their base sets and equal to `1` on `e'ᵢ⁻¹(supp ψᵢ)`. Let `(b_k)` be a basis of `V`.
For `1 < p < ∞`, in the norm `∑ᵢ ∑ₖ ‖ψᵢ · (ρᵢ b_k*(tᵢ u) ∘ e'ᵢ⁻¹)‖_{H^{s,p}}`, `P` loses `m`
orders: for finitely many cutoffs `φⱼ` in charts `eⱼ`, trivializations `t'ⱼ` of `F` with cutoffs
`χⱼ`, finitely many functionals `ℓₗ` on `W` and every real `s`, there is a constant `C` such that
every smooth section `u` of `E` satisfies

`∑ⱼ ∑ₗ ‖φⱼ · (χⱼ ℓₗ(t'ⱼ (P u)) ∘ eⱼ⁻¹)‖_{H^{s - m,p}} ≤`
`  C ∑ᵢ ∑ₖ ‖ψᵢ · (ρᵢ b_k*(tᵢ u) ∘ e'ᵢ⁻¹)‖_{H^{s,p}}`.
-/
theorem exists_sum_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) {ν : Type*} [Fintype ν]
    {e : ν → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ j, e j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ : ∀ j, 𝓓(⟨(e j).target, (e j).open_target⟩, ℝ)) (t' : ν → Trivialization W (π W F))
    [∀ j, MemTrivializationAtlas (t' j)] (χ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet) {μ : Type*} [Fintype μ] (ℓ : μ → W →L[ℂ] ℂ)
    {κ : Type*} [Fintype κ] {e' : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he' : ∀ i, e' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψ : ∀ i, 𝓓(⟨(e' i).target, (e' i).open_target⟩, ℝ))
    (hψ : ∀ x, ∑ i, (e' i).cutoffPullback (he' i) (ψ i) 1 x = 1)
    (t : κ → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
    (ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e' i).symm y) = 1) (b : Module.Basis ι ℂ V)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) (s : ℝ) :
    ∃ C, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ∑ j, ∑ l, ‖SchwartzMap.toBesselPotentialSpaceCLM (s - m) p
          ((e j).cutoffPushforwardSchwartz (he j) (φ j)
            ((t' j).cutoffFrameCoeff (χ j) (hχ j) (ℓ l) (P u)))‖ ≤
        C * ∑ i, ∑ k, ‖SchwartzMap.toBesselPotentialSpaceCLM s p
          ((e' i).cutoffPushforwardSchwartz (he' i) (ψ i)
            ((t i).cutoffFrameCoeff (ρ i) (hρ i) (b.coord k).toContinuousLinearMap u))‖ :=
  exists_sum_norm_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum hP
    (SchwartzMap.toBesselPotentialSpaceCLM_injective s p)
    (fun hκ hκ' _ hθ hθc hθs ↦
      BesselPotentialSpace.exists_norm_toBesselPotentialSpaceCLM_le_of_eq_smul_comp hκ hκ' hθ
        hθc hθs hp hp_top s)
    _ (fun _ ha ↦ let ⟨C, hC⟩ :=
      ha.isUniform.exists_norm_toBesselPotentialSpaceCLM_quantizeUniformCLM_le s hp hp_top
      ⟨C, hC⟩)
    he φ t' χ hχ ℓ he' ψ hψ t ρ hρ hρψ b

/-! ### The Sobolev estimates for readings with values in the model fibres -/

section FiberReading

variable [FiniteDimensional ℂ W]

/-- **The Sobolev estimate between two charts.** Let `P : Γ(E) → Γ(F)` be a classical
pseudodifferential operator of order `m` between bundles, `φ` a cutoff in a chart `e` with
`e⁻¹(supp φ)` in the base set of a trivialization `t'` of `F`, and `ψ` a cutoff in a chart `e'`
with `e'⁻¹(supp ψ)` in the base set of a trivialization `t` of `E`; let `Ψ` be the smooth function
`ψ ∘ e'` on `M`, extended by `0`. For every real `s` there is a constant `C` such that for every
smooth section `u` of `E`, the reading `φ · t'(P (Ψ u) ∘ e⁻¹)` of `P (Ψ u)` satisfies

`‖φ · t'(P (Ψ u) ∘ e⁻¹)‖_{H^{s - m}} ≤ C ‖ψ · t(u ∘ e'⁻¹)‖_{H^s}`. -/
theorem exists_norm_toBesselPotentialSpaceCLM_sectionCutoffPushforwardSchwartz_apply_smul_le
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
    (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (hφ : e.symm '' tsupport φ ⊆ t'.baseSet)
    {e' : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (ψ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)) (hψ : e'.symm '' tsupport ψ ⊆ t.baseSet) (s : ℝ) :
    ∃ C, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ‖SchwartzMap.toBesselPotentialSpaceCLM (s - m) 2 (e.sectionCutoffPushforwardSchwartz he t' φ
          hφ (P (ContMDiffMap.ofReal (e'.cutoffPullback he' ψ 1) • u)))‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2
          (e'.sectionCutoffPushforwardSchwartz he' t ψ hψ u)‖ := by
  obtain ⟨ρ', hρ', hρ'φ⟩ := e.exists_tsupport_subset_eq_one he φ
    (t'.open_baseSet.mem_nhdsSet.2 hφ)
  obtain ⟨ρ, hρ, hρψ⟩ := e'.exists_tsupport_subset_eq_one he' ψ
    (t.open_baseSet.mem_nhdsSet.2 hψ)
  set b := Module.finBasis ℂ V
  set c := Module.finBasis ℂ W
  set Ψ := ContMDiffMap.ofReal (e'.cutoffPullback he' ψ 1)
  -- The scalar estimate for each matrix entry `Aⱼₖ : f ↦ ρ' cⱼ*(t' (P (f ρ t⁻¹ bₖ)))`; the
  -- constants are replaced by `max (C j k) 0` below.
  choose C hC using fun j k ↦
    exists_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_apply_mulLeft_le
      ((mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).2 t ρ hρ (b k) t' ρ' hρ'
        (c.coord j).toContinuousLinearMap) he he' φ ψ ENNReal.one_lt_two ENNReal.ofNat_ne_top s
  simp only [LinearMap.mulLeft_apply] at hC
  refine ⟨∑ j, ∑ k, ‖ContinuousLinearMap.toSpanSingleton ℂ (c j)‖ * max (C j k) 0 *
    ‖(b.coord k).toContinuousLinearMap‖, fun u ↦ ?_⟩
  -- `ρ = 1` on the support `e'⁻¹(supp ψ)` of `Ψ`.
  have hρΨ (x : M) (hx : x ∈ tsupport (e'.cutoffPullback he' ψ 1)) : ρ x = 1 := by
    rw [tsupport_cutoffPullback_one] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hρψ y hy
  set R := SchwartzMap.toBesselPotentialSpaceCLM s 2
    (e'.sectionCutoffPushforwardSchwartz he' t ψ hψ u)
  -- The coefficient `ρ' cⱼ*(t' (P (Ψ u)))` is `∑ₖ Aⱼₖ (Ψ gₖ)` with `gₖ = ρ bₖ*(t u)`, and the
  -- reading of `gₖ` is bounded by that of `u`.
  have hj (j) : ‖SchwartzMap.toBesselPotentialSpaceCLM (s - m) 2 (e.cutoffPushforwardSchwartz he φ
      (t'.cutoffFrameCoeff ρ' hρ' (c.coord j).toContinuousLinearMap (P (Ψ • u))))‖ ≤
      ∑ k, max (C j k) 0 * (‖(b.coord k).toContinuousLinearMap‖ * ‖R‖) := by
    rw [cutoffFrameCoeff_map_smul_eq_sum_sectionEntry t ρ hρ t' ρ' hρ' _ P hρΨ b, map_sum, map_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ (hC j k _).trans ?_)
    gcongr
    · exact le_max_left _ _
    · exact norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le he' t ψ
        hψ hρ hρψ s _ u
  -- Expand the reading of `P (Ψ u)` in the basis `(cⱼ)` of `W`.
  refine (norm_toBesselPotentialSpaceCLM_sectionCutoffPushforwardSchwartz_le_sum he t' φ hφ hρ'
    hρ'φ (s - m) c _).trans ?_
  calc ∑ j, ‖ContinuousLinearMap.toSpanSingleton ℂ (c j)‖ *
        ‖SchwartzMap.toBesselPotentialSpaceCLM (s - m) 2 (e.cutoffPushforwardSchwartz he φ
          (t'.cutoffFrameCoeff ρ' hρ' (c.coord j).toContinuousLinearMap (P (Ψ • u))))‖
      ≤ ∑ j, ‖ContinuousLinearMap.toSpanSingleton ℂ (c j)‖ *
          ∑ k, max (C j k) 0 * (‖(b.coord k).toContinuousLinearMap‖ * ‖R‖) := by
        gcongr with j
        exact hj j
    _ = _ := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]

/-- **The Sobolev estimate in one chart.** Let `P : Γ(E) → Γ(F)` be a classical pseudodifferential
operator of order `m` between bundles, and let `ψᵢ` be finitely many cutoffs in charts `e'ᵢ`, with
`e'ᵢ⁻¹(supp ψᵢ)` in the base set of a trivialization `tᵢ` of `E`, whose readings `Ψᵢ = ψᵢ ∘ e'ᵢ` on
`M`, extended by `0`, add up to `1`. For a cutoff `φ` in a chart `e` with `e⁻¹(supp φ)` in the base
set of a trivialization `t'` of `F`, and every real `s`, there is a constant `C` such that every
smooth section `u` of `E` satisfies

`‖φ · t'((P u) ∘ e⁻¹)‖_{H^{s - m}} ≤ C ∑ᵢ ‖ψᵢ · tᵢ(u ∘ e'ᵢ⁻¹)‖_{H^s}`. -/
theorem exists_norm_toBesselPotentialSpaceCLM_sectionCutoffPushforwardSchwartz_apply_le_sum
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
    (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (hφ : e.symm '' tsupport φ ⊆ t'.baseSet)
    {ι : Type*} [Fintype ι] {e' : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he' : ∀ i, e' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
    (ψ : ∀ i, 𝓓(⟨(e' i).target, (e' i).open_target⟩, ℝ))
    (hψ : ∀ i, (e' i).symm '' tsupport (ψ i) ⊆ (t i).baseSet)
    (hψ1 : ∀ x, ∑ i, (e' i).cutoffPullback (he' i) (ψ i) 1 x = 1) (s : ℝ) :
    ∃ C, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ‖SchwartzMap.toBesselPotentialSpaceCLM (s - m) 2
          (e.sectionCutoffPushforwardSchwartz he t' φ hφ (P u))‖ ≤
        C * ∑ i, ‖SchwartzMap.toBesselPotentialSpaceCLM s 2
          ((e' i).sectionCutoffPushforwardSchwartz (he' i) (t i) (ψ i) (hψ i) u)‖ := by
  choose C hC using fun i ↦
    exists_norm_toBesselPotentialSpaceCLM_sectionCutoffPushforwardSchwartz_apply_smul_le hP he
      t' φ hφ (he' i) (t i) (ψ i) (hψ i) s
  refine ⟨∑ i, max (C i) 0, fun u ↦ ?_⟩
  -- `u = ∑ᵢ Ψᵢ u`.
  conv_lhs => rw [ContMDiffSection.eq_sum_ofReal_smul (σ := u) Finset.univ _ (subset_univ _)
    fun x _ ↦ hψ1 x, map_sum, map_sum, map_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hC i u).trans ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  gcongr
  · exact le_max_left _ _
  · exact Finset.single_le_sum (f := fun i ↦ ‖SchwartzMap.toBesselPotentialSpaceCLM s 2
      ((e' i).sectionCutoffPushforwardSchwartz (he' i) (t i) (ψ i) (hψ i) u)‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)

/-- **Sobolev estimate for classical pseudodifferential operators between vector bundles.** Let
`P : Γ(E) → Γ(F)` be a classical pseudodifferential operator of order `m` between bundles, and let
`ψᵢ` be finitely many cutoffs in charts `e'ᵢ`, with `e'ᵢ⁻¹(supp ψᵢ)` in the base set of a
trivialization `tᵢ` of `E`, whose readings `Ψᵢ = ψᵢ ∘ e'ᵢ` on `M`, extended by `0`, add up to `1`,
which forces `M` to be compact. In the norm `∑ᵢ ‖ψᵢ · tᵢ(u ∘ e'ᵢ⁻¹)‖_{H^s}` of the sections of `E`,
`P` loses `m` orders: for finitely many cutoffs `φⱼ` in charts `eⱼ`, with `eⱼ⁻¹(supp φⱼ)` in the
base set of a trivialization `t'ⱼ` of `F`, and every real `s` there is a constant `C` such that
every smooth section `u` of `E` satisfies

`∑ⱼ ‖φⱼ · t'ⱼ((P u) ∘ eⱼ⁻¹)‖_{H^{s - m}} ≤ C ∑ᵢ ‖ψᵢ · tᵢ(u ∘ e'ᵢ⁻¹)‖_{H^s}`. -/
theorem exists_sum_norm_toBesselPotentialSpaceCLM_sectionCutoffPushforwardSchwartz_apply_le_sum
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {κ : Type*} [Fintype κ] {e : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ j, e j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (t' : κ → Trivialization W (π W F)) [∀ j, MemTrivializationAtlas (t' j)]
    (φ : ∀ j, 𝓓(⟨(e j).target, (e j).open_target⟩, ℝ))
    (hφ : ∀ j, (e j).symm '' tsupport (φ j) ⊆ (t' j).baseSet)
    {ι : Type*} [Fintype ι] {e' : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he' : ∀ i, e' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
    (ψ : ∀ i, 𝓓(⟨(e' i).target, (e' i).open_target⟩, ℝ))
    (hψ : ∀ i, (e' i).symm '' tsupport (ψ i) ⊆ (t i).baseSet)
    (hψ1 : ∀ x, ∑ i, (e' i).cutoffPullback (he' i) (ψ i) 1 x = 1) (s : ℝ) :
    ∃ C, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ∑ j, ‖SchwartzMap.toBesselPotentialSpaceCLM (s - m) 2
          ((e j).sectionCutoffPushforwardSchwartz (he j) (t' j) (φ j) (hφ j) (P u))‖ ≤
        C * ∑ i, ‖SchwartzMap.toBesselPotentialSpaceCLM s 2
          ((e' i).sectionCutoffPushforwardSchwartz (he' i) (t i) (ψ i) (hψ i) u)‖ := by
  choose C hC using fun j ↦
    exists_norm_toBesselPotentialSpaceCLM_sectionCutoffPushforwardSchwartz_apply_le_sum hP (he j)
      (t' j) (φ j) (hφ j) he' t ψ hψ hψ1 s
  exact ⟨∑ j, C j, fun u ↦
    (Finset.sum_le_sum fun j _ ↦ hC j u).trans_eq (Finset.sum_mul _ _ _).symm⟩

end FiberReading

/-! ### Extension to the Sobolev spaces of sections over a compact manifold -/

section Extension

variable [FiniteDimensional ℂ W] {κ ν μ : Type*} [Fintype κ] [Fintype ν] [Fintype μ]
  {e : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {t : κ → Trivialization V (π V E)}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet} {b : Module.Basis ι ℂ V}
  {e' : ν → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)} {t' : ν → Trivialization W (π W F)}
  [∀ j, MemTrivializationAtlas (t' j)] {χ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet} {b' : Module.Basis μ ℂ W} {s q : ℝ}

/-- **The Sobolev estimate in the Hilbert norms of chart readings.** Let `P` be a classical
pseudodifferential operator of order `m` between bundles, and let `ψᵢ` be cutoffs in charts `eᵢ`
whose readings on `M` add up to `1`, with trivializations `tᵢ` of `E` and functions `ρᵢ` supported
in their base sets and equal to `1` on `eᵢ⁻¹(supp ψᵢ)`. For any finitely many cutoffs `φⱼ` in
charts `e'ⱼ`, trivializations `t'ⱼ` of `F` with cutoffs `χⱼ`, a basis `(b'ₗ)` of `W` and real
orders `q ≤ s - m`, there is a constant `C` such that every smooth section `u` of `E` satisfies

`‖(φⱼ · (χⱼ b'ₗ*(t'ⱼ (P u)) ∘ e'ⱼ⁻¹))ⱼₗ‖_{⨁ H^q} ≤ C ‖(ψᵢ · (ρᵢ b_k*(tᵢ u) ∘ eᵢ⁻¹))ᵢₖ‖_{⨁ H^s}`. -/
theorem exists_norm_sectionChartReading_apply_le
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (hq : q ≤ s - m) :
    ∃ C, ∀ u, ‖sectionChartReading he' φ t' χ hχ b' q (P u)‖ ≤
      C * ‖sectionChartReading he ψ t ρ hρ b s u‖ := by
  obtain ⟨C, hC⟩ :=
    exists_sum_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum hP
      he' φ t' χ hχ (fun l ↦ (b'.coord l).toContinuousLinearMap) he ψ hψ t ρ hρ hρψ b
      ENNReal.one_lt_two ENNReal.ofNat_ne_top s
  refine PiLp.exists_norm_le_mul_norm_of_sum_norm_le
    (f := fun u ↦ sectionChartReading he' φ t' χ hχ b' q (P u)) (C := C) fun u ↦ ?_
  simp only [sectionChartReading_apply, Fintype.sum_prod_type]
  refine (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun l _ ↦ ?_).trans (hC u)
  rw [← BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM hq]
  exact BesselPotentialSpace.norm_inclusion_apply_le hq _

/-- **Pseudodifferential operators between bundles act on Sobolev spaces.** On a compact manifold,
with the Sobolev spaces `H^s(M; E)` of chart and frame data whose cutoffs add up to `1`
(`TauCeti.sectionChartSobolevSpace`), a classical pseudodifferential operator `P : Γ(E) → Γ(F)` of
order `m` extends to a continuous linear map `H^s(M; E) → H^q(M; F)` for every `q ≤ s - m`,
`TauCeti.sectionChartSobolevExtension`: the extension agrees with `P` on smooth sections. -/
theorem sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (hq : q ≤ s - m)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q
        (toSectionChartSobolevSpace he ψ t ρ hρ b s u) =
      toSectionChartSobolevSpace he' φ t' χ hχ b' q (P u) :=
  LinearMap.rangeClosureExtension_toRangeClosure
    (exists_norm_sectionChartReading_apply_le hP hψ hρψ hq) u

/-- **Invertible operators shift the Sobolev scale.** Let `P : Γ(E) → Γ(F)` be a classical
pseudodifferential operator of order `m` whose inverse `Q : Γ(F) → Γ(E)` is a classical
pseudodifferential operator of order `-m`. For chart and frame data on `E` and on `F` whose cutoffs
add up to `1`, and every real `s`, `P` extends to an isomorphism `H^s(M; E) ≃ H^{s - m}(M; F)`. -/
theorem exists_continuousLinearEquiv_toSectionChartSobolevSpace_eq
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators (-m)) (hQP : Q ∘ₗ P = LinearMap.id)
    (hPQ : P ∘ₗ Q = LinearMap.id) (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (hq : q = s - m) :
    ∃ L : sectionChartSobolevSpace he ψ t ρ hρ b s ≃L[ℂ]
        sectionChartSobolevSpace he' φ t' χ hχ b' q,
      ∀ u, L (toSectionChartSobolevSpace he ψ t ρ hρ b s u) =
        toSectionChartSobolevSpace he' φ t' χ hχ b' q (P u) := by
  -- The bounds of `P` and `Q` between the Sobolev norms of smooth sections.
  have h₁ := exists_norm_sectionChartReading_apply_le (t := t) (hρ := hρ) (b := b) (he' := he')
    (φ := φ) (t' := t') (hχ := hχ) (b' := b') hP hψ hρψ hq.le
  have h₂ := exists_norm_sectionChartReading_apply_le (t := t') (hρ := hχ) (b := b') (he' := he)
    (φ := ψ) (t' := t) (hχ := hρ) (b' := b) (s := q) (q := s) hQ hφ hχφ (by linarith)
  exact ⟨(LinearEquiv.ofLinearMap P Q hPQ hQP).extend
    (toSectionChartSobolevSpace he ψ t ρ hρ b s) (toSectionChartSobolevSpace he' φ t' χ hχ b' q)
    (denseRange_toSectionChartSobolevSpace he ψ t ρ hρ b s) (by simpa using h₁)
    (denseRange_toSectionChartSobolevSpace he' φ t' χ hχ b' q)
    (by simpa only [LinearEquiv.symm_ofLinearMap, LinearEquiv.coe_ofLinearMap,
      LinearMap.norm_toRangeClosure] using h₂),
    fun u ↦ LinearEquiv.extend_eq ..⟩

/-- **Operators gaining more than their order are compact.** On a compact manifold, the extension
of a classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m` to
`H^s(M; E) → H^q(M; F)` is a compact operator when `q < s - m`: it factors through the compact
inclusion `H^{s - m}(M; F) ⊆ H^q(M; F)`. In particular operators of negative order are compact
from `H^s(M; E)` to `H^s(M; F)`. -/
theorem isCompactOperator_sectionChartSobolevExtension_of_mem
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (hq : q < s - m) :
    IsCompactOperator (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q) := by
  rw [sectionChartSobolevExtension, ← LinearMap.rangeClosureMap_comp_rangeClosureExtension
    (piMap_inclusion_sectionChartReading he' φ t' χ hχ b' hq.le)
    (exists_norm_sectionChartReading_apply_le hP hψ hρψ le_rfl)]
  exact (isCompactOperator_sectionChartSobolevInclusion he' φ t' χ hχ b' hq).comp_clm _

/-- **Extensions of pseudodifferential operators between bundles compose.** If `P : Γ(E) → Γ(F)`
and `Q : Γ(F) → Γ(G)` are classical pseudodifferential operators of orders `m` and `m'`, with
`q ≤ s - m` and `r ≤ q - m'`, then the extension of `Q ∘ P` to `H^s(M; E) → H^r(M; G)` is the
extension of `P` to `H^s(M; E) → H^q(M; F)` followed by that of `Q` to `H^q(M; F) → H^r(M; G)`. -/
theorem sectionChartSobolevExtension_comp_of_mem {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [FiniteDimensional ℂ X] {G : M → Type*} [TopologicalSpace (TotalSpace X G)]
    [∀ x, AddCommGroup (G x)] [∀ x, Module ℝ (G x)] [∀ x, Module ℂ (G x)]
    [∀ x, TopologicalSpace (G x)] [FiberBundle X G] [VectorBundle ℝ X G] [VectorBundle ℂ X G]
    [ContMDiffVectorBundle ∞ X G 𝓘(ℝ, CoordinateSpace n)] {ν'' μ'' : Type*} [Fintype ν'']
    [Fintype μ''] {e'' : ν'' → OpenPartialHomeomorph M (CoordinateSpace n)}
    {he'' : ∀ l, e'' l ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
    {ϑ : ∀ l, 𝓓(⟨(e'' l).target, (e'' l).open_target⟩, ℝ)} {t'' : ν'' → Trivialization X (π X G)}
    [∀ l, MemTrivializationAtlas (t'' l)] {σ : ν'' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
    {hσ : ∀ l, tsupport (σ l) ⊆ (t'' l).baseSet} {b'' : Module.Basis μ'' ℂ X}
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); X, G⟯}
    {m' r : ℝ} (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m')
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (hq : q ≤ s - m)
    (hr : r ≤ q - m') :
    sectionChartSobolevExtension he' φ t' χ hχ b' he'' ϑ t'' σ hσ b'' Q q r ∘L
        sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q =
      sectionChartSobolevExtension he ψ t ρ hρ b he'' ϑ t'' σ hσ b'' (Q ∘ₗ P) s r :=
  LinearMap.rangeClosureExtension_comp (exists_norm_sectionChartReading_apply_le hQ hφ hχφ hr)
    (exists_norm_sectionChartReading_apply_le hP hψ hρψ hq)

/-- **Extensions of `Q ∘ P - 1`.** If `P : Γ(E) → Γ(F)` and `Q : Γ(F) → Γ(E)` are classical
pseudodifferential operators of orders `m` and `m'`, with `q ≤ s - m` and `s ≤ q - m'`, then the
extension of `Q ∘ P - 1` to `H^s(M; E) → H^s(M; E)` is the extension of `P` to
`H^s(M; E) → H^q(M; F)` followed by that of `Q` to `H^q(M; F) → H^s(M; E)`, minus the identity. -/
theorem sectionChartSobolevExtension_comp_sub_id_of_mem
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    {m' : ℝ} (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m')
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (hq : q ≤ s - m)
    (hs : s ≤ q - m') :
    sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (Q ∘ₗ P - LinearMap.id) s s =
      sectionChartSobolevExtension he' φ t' χ hχ b' he ψ t ρ hρ b Q q s ∘L
        sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q - 1 :=
  LinearMap.rangeClosureExtension_eq _ fun u ↦ by
    simp [sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem (he' := he') (φ := φ)
        (t' := t') (hχ := hχ) (b' := b') (t := t) (hρ := hρ) (b := b) hP hψ hρψ hq,
      sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem (he' := he) (φ := ψ)
        (t' := t) (hχ := hρ) (b' := b) (t := t') (hρ := hχ) (b := b') hQ hφ hχφ hs]

/-- **Extensions commute with the inclusions.** For a classical pseudodifferential operator
`P : Γ(E) → Γ(F)` of order `m`, orders `s ≤ s'`, `q ≤ q'` with `q ≤ s - m` and `q' ≤ s' - m`, the
inclusions `H^{s'}(M; E) ⊆ H^s(M; E)` and `H^{q'}(M; F) ⊆ H^q(M; F)` intertwine the extensions of
`P` to `H^{s'}(M; E) → H^{q'}(M; F)` and to `H^s(M; E) → H^q(M; F)`. -/
theorem sectionChartSobolevExtension_comp_sectionChartSobolevInclusion_of_mem {s' q' : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (hs : s ≤ s') (hq : q ≤ q')
    (hqs : q ≤ s - m) (hqs' : q' ≤ s' - m) :
    sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q ∘L
        sectionChartSobolevInclusion he ψ t ρ hρ b hs =
      sectionChartSobolevInclusion he' φ t' χ hχ b' hq ∘L
        sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s' q' := by
  rw [LinearMap.rangeClosureExtension_comp_rangeClosureMap
      (piMap_inclusion_sectionChartReading he ψ t ρ hρ b hs)
      (exists_norm_sectionChartReading_apply_le hP hψ hρψ hqs),
    LinearMap.rangeClosureMap_comp_rangeClosureExtension
      (piMap_inclusion_sectionChartReading he' φ t' χ hχ b' hq)
      (exists_norm_sectionChartReading_apply_le hP hψ hρψ hqs')]

/-- **Identities `P x = z y` hold in the target order `s - m`.** For a classical pseudodifferential
operator `P : Γ(E) → Γ(F)` of order `m ≥ 0`, `x ∈ H^s(M; E)`, `y ∈ H^s(M; F)` and `q + m ≤ s`, an
identity `P x = z y` of the extension of `P` to `H^s(M; E) → H^q(M; F)` already holds for the
extension to `H^s(M; E) → H^{s - m}(M; F)`. -/
theorem sectionChartSobolevExtension_sub_eq_smul_of_eq_smul
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (hm : 0 ≤ m) (hqs : q + m ≤ s)
    {z : ℂ} {x : sectionChartSobolevSpace he ψ t ρ hρ b s}
    {y : sectionChartSobolevSpace he' φ t' χ hχ b' s}
    (hx : sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q x =
      z • sectionChartSobolevInclusion he' φ t' χ hχ b' (by linarith) y) :
    sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m) x =
      z • sectionChartSobolevInclusion he' φ t' χ hχ b' (sub_le_self s hm) y := by
  have hq : q ≤ s - m := by linarith
  refine sectionChartSobolevInclusion_injective he' φ t' χ hχ b' hq ?_
  have h := DFunLike.congr_fun
    (sectionChartSobolevExtension_comp_sectionChartSobolevInclusion_of_mem (he' := he') (φ := φ)
      (t' := t') (hχ := hχ) (b' := b') hP hψ hρψ le_rfl hq hq le_rfl) x
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    sectionChartSobolevInclusion_self, one_apply_eq_self, hx] at h
  rw [← h, map_smul, sectionChartSobolevInclusion_sectionChartSobolevInclusion_apply]

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- **The extension of the identity.** The extension of the identity of `Γ(E)` to
`H^s(M; E) → H^s(M; E)` is the identity. -/
theorem sectionChartSobolevExtension_id_self :
    sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b LinearMap.id s s = 1 :=
  LinearMap.rangeClosureExtension_id_self

/-- **The extension of the identity is the inclusion.** For `q ≤ s`, the extension of the identity
of `Γ(E)` to `H^s(M; E) → H^q(M; E)` is the inclusion `H^s(M; E) ⊆ H^q(M; E)`. -/
theorem sectionChartSobolevExtension_id_eq_sectionChartSobolevInclusion
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (hqs : q ≤ s) :
    sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b LinearMap.id s q =
      sectionChartSobolevInclusion he ψ t ρ hρ b hqs := by
  have h := sectionChartSobolevExtension_comp_sectionChartSobolevInclusion_of_mem
    (t := t) (hρ := hρ) (b := b) (he' := he) (φ := ψ) (t' := t) (hχ := hρ) (b' := b) (s := q)
    (s' := s) (q := q) (q' := q)
    id_mem_sectionClassicalPseudodifferentialOperators hψ hρψ hqs le_rfl (by simp) (by simpa)
  rw [sectionChartSobolevExtension_id_self, sectionChartSobolevInclusion_self,
    ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, ContinuousLinearMap.id_comp] at h
  exact h.symm

/-- **Extensions of sums.** The extension to `H^s(M; E) → H^q(M; F)` of the sum of classical
pseudodifferential operators `P, R : Γ(E) → Γ(F)` of orders `m` and `m'`, with `q ≤ s - m` and
`q ≤ s - m'`, is the sum of their extensions. -/
theorem sectionChartSobolevExtension_add_of_mem
    {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m' : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m')
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (hq : q ≤ s - m)
    (hq' : q ≤ s - m') :
    sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (P + R) s q =
      sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q +
        sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' R s q :=
  LinearMap.rangeClosureExtension_add (exists_norm_sectionChartReading_apply_le hP hψ hρψ hq)
    (exists_norm_sectionChartReading_apply_le hR hψ hρψ hq')

/-- **Extensions of differences.** The extension to `H^s(M; E) → H^q(M; F)` of the difference of
classical pseudodifferential operators `P, R : Γ(E) → Γ(F)` of orders `m` and `m'`, with
`q ≤ s - m` and `q ≤ s - m'`, is the difference of their extensions. -/
theorem sectionChartSobolevExtension_sub_of_mem
    {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m' : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m')
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (hq : q ≤ s - m)
    (hq' : q ≤ s - m') :
    sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (P - R) s q =
      sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q -
        sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' R s q :=
  LinearMap.rangeClosureExtension_sub (exists_norm_sectionChartReading_apply_le hP hψ hρψ hq)
    (exists_norm_sectionChartReading_apply_le hR hψ hρψ hq')

/-- **Extensions of negatives.** The extension to `H^s(M; E) → H^q(M; F)` of the negative of a
classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m`, with `q ≤ s - m`, is the
negative of its extension. -/
theorem sectionChartSobolevExtension_neg_of_mem
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (hq : q ≤ s - m) :
    sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (-P) s q =
      -sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q := by
  rw [← zero_sub P, ← sub_self P,
    sectionChartSobolevExtension_sub_of_mem (sub_mem hP hP) hP hψ hρψ hq hq,
    sectionChartSobolevExtension_sub_of_mem hP hP hψ hρψ hq hq, sub_self, zero_sub]

/-- **The extension of a sum agrees with it on smooth sections.** For classical pseudodifferential
operators `P, R : Γ(E) → Γ(F)` of orders `m` and `m'`, with `q ≤ s - m` and `q ≤ s - m'`, the
extension of `P + R` to `H^s(M; E) → H^q(M; F)` agrees with `P + R` on smooth sections, although
`P + R` need not have order `m` or `m'`. -/
theorem sectionChartSobolevExtension_toSectionChartSobolevSpace_add_of_mem
    {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m' : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m')
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (hq : q ≤ s - m)
    (hq' : q ≤ s - m') (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (P + R) s q
        (toSectionChartSobolevSpace he ψ t ρ hρ b s u) =
      toSectionChartSobolevSpace he' φ t' χ hχ b' q ((P + R) u) := by
  rw [sectionChartSobolevExtension_add_of_mem hP hR hψ hρψ hq hq',
    _root_.add_apply, sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem
      hP hψ hρψ hq, sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hR hψ hρψ hq',
    LinearMap.add_apply, map_add]

/-- **The extension of a difference agrees with it on smooth sections.** For classical
pseudodifferential operators `P, R : Γ(E) → Γ(F)` of orders `m` and `m'`, with `q ≤ s - m` and
`q ≤ s - m'`, the extension of `P - R` to `H^s(M; E) → H^q(M; F)` agrees with `P - R` on smooth
sections, although `P - R` need not have order `m` or `m'`. -/
theorem sectionChartSobolevExtension_toSectionChartSobolevSpace_sub_of_mem
    {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m' : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m')
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (hq : q ≤ s - m)
    (hq' : q ≤ s - m') (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (P - R) s q
        (toSectionChartSobolevSpace he ψ t ρ hρ b s u) =
      toSectionChartSobolevSpace he' φ t' χ hχ b' q ((P - R) u) := by
  rw [sectionChartSobolevExtension_sub_of_mem hP hR hψ hρψ hq hq',
    _root_.sub_apply, sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem
      hP hψ hρψ hq, sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hR hψ hρψ hq',
    LinearMap.sub_apply, map_sub]

/-- **Extensions with the same principal part differ by a compact operator.** If classical
pseudodifferential operators `P, R : Γ(E) → Γ(F)` of order `m` differ by an operator of order
`m' < m`, then their extensions `H^s(M; E) → H^q(M; F)`, `q ≤ s - m`, differ by a compact operator:
the difference is the extension of `P - R`, which factors through the compact inclusion
`H^(s - m') ⊆ H^q`. -/
theorem isCompactOperator_sectionChartSobolevExtension_sub_of_mem
    {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m' : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m)
    (hPR : P - R ∈ sectionClassicalPseudodifferentialOperators m') (hm : m' < m)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (hq : q ≤ s - m) :
    IsCompactOperator ⇑(sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q -
      sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' R s q) := by
  rw [← sectionChartSobolevExtension_sub_of_mem hP hR hψ hρψ hq hq]
  exact isCompactOperator_sectionChartSobolevExtension_of_mem hPR hψ hρψ (by linarith)

/-- **Extensions of scalar multiples.** The extension to `H^s(M; E) → H^q(M; F)`, `q ≤ s - m`, of
a complex multiple `a P` of a classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m`
is `a` times the extension of `P`. -/
theorem sectionChartSobolevExtension_smul_of_mem (a : ℂ)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (hq : q ≤ s - m) :
    sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (a • P) s q =
      a • sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q :=
  LinearMap.rangeClosureExtension_smul a (exists_norm_sectionChartReading_apply_le hP hψ hρψ hq)

variable (he ψ t ρ hρ b he' φ t' χ hχ b') in
/-- **The extensions to Sobolev spaces as a linear map.** For chart and frame data on `E` forming a
partition, the linear map which sends a classical pseudodifferential operator `P : Γ(E) → Γ(F)` of
order `m` to its extension `H^s(M; E) → H^q(M; F)`, `q ≤ s - m`. The closure of its range
(`LinearMap.rangeClosure`) is the space of operator-norm limits of these extensions. -/
def sectionChartSobolevExtensionLinearMap
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (m s : ℝ) {q : ℝ}
    (hq : q ≤ s - m) :
    sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F) m
      →ₗ[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ]
        sectionChartSobolevSpace he' φ t' χ hχ b' q where
  toFun P := sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q
  map_add' P Q := sectionChartSobolevExtension_add_of_mem P.property Q.property hψ hρψ hq hq
  map_smul' a P := sectionChartSobolevExtension_smul_of_mem a P.property hψ hρψ hq

variable (he ψ t ρ hρ b he' φ t' χ hχ b') in
@[simp]
theorem sectionChartSobolevExtensionLinearMap_apply
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (m s : ℝ) {q : ℝ}
    (hq : q ≤ s - m)
    (P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
      m) :
    sectionChartSobolevExtensionLinearMap he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ m s hq P =
      sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q :=
  (rfl)

/-- **Extensions of finite sums.** The extension to `H^s(M; E) → H^q(M; F)`, `q ≤ s - m`, of a
finite sum of classical pseudodifferential operators `Γ(E) → Γ(F)` of order `m` is the sum of their
extensions. -/
theorem sectionChartSobolevExtension_sum_of_mem {α : Type*} (S : Finset α)
    {A : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hA : ∀ k ∈ S, A k ∈ sectionClassicalPseudodifferentialOperators m)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (hq : q ≤ s - m) :
    sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (∑ k ∈ S, A k) s q =
      ∑ k ∈ S, sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (A k) s q :=
  LinearMap.rangeClosureExtension_eq _ fun u ↦ by
    rw [sum_apply, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun k hk ↦
      sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem (hA k hk) hψ hρψ hq u

/-- **Extensions of finite sums of continuous families.** Let `A_a(y) : Γ(E) → Γ(F)`, for `a`
in a finite set `S`, be families of classical pseudodifferential operators of order `m` depending
on a point `y` of a topological space, whose extensions to `H^s(M; E) → H^q(M; F)`, `q ≤ s - m`,
depend continuously on `y` in operator norm. Then `∑_{a ∈ S} A_a(y)` is again such a family. The
conclusion has the form of the hypothesis on each term, so the lemma applies to iterated sums. -/
theorem sum_mem_and_continuous_sectionChartSobolevExtension {Y α : Type*} [TopologicalSpace Y]
    (S : Finset α)
    {A : α → Y → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (hq : q ≤ s - m)
    (hA : ∀ a ∈ S, (∀ y, A a y ∈ sectionClassicalPseudodifferentialOperators m) ∧
      Continuous fun y ↦ sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (A a y) s q) :
    (∀ y, ∑ a ∈ S, A a y ∈ sectionClassicalPseudodifferentialOperators m) ∧
      Continuous fun y ↦
        sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (∑ a ∈ S, A a y) s q := by
  refine ⟨fun y ↦ Submodule.sum_mem _ fun a ha ↦ (hA a ha).1 y, ?_⟩
  simp_rw [sectionChartSobolevExtension_sum_of_mem S (fun a ha ↦ (hA a ha).1 _) hψ hρψ hq]
  exact continuous_finsetSum S fun a ha ↦ (hA a ha).2

/-- **Extensions of continuous families.** For classical pseudodifferential operators
`A₁, …, A_N : Γ(E) → Γ(F)` of order `m` and continuous complex functions `f₁, …, f_N` on a
topological space `Y`, the extension of `∑ₖ fₖ(y) Aₖ` to `H^s(M; E) → H^q(M; F)`, `q ≤ s - m`,
depends continuously on `y` in operator norm. -/
theorem continuous_sectionChartSobolevExtension_sum_smul {Y N : Type*} [TopologicalSpace Y]
    [Fintype N]
    {A : N → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hA : ∀ k, A k ∈ sectionClassicalPseudodifferentialOperators m) {f : N → Y → ℂ}
    (hf : ∀ k, Continuous (f k)) (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (hq : q ≤ s - m) :
    Continuous fun y ↦
      sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (∑ k, f k y • A k) s q := by
  -- The extension of `∑ₖ fₖ(y) Aₖ` is `∑ₖ fₖ(y) • (extension of Aₖ)`.
  have hext (y : Y) : sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b'
      (∑ k, f k y • A k) s q =
        ∑ k, f k y • sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (A k) s q := by
    rw [sectionChartSobolevExtension_sum_of_mem _
      (fun k _ ↦ Submodule.smul_mem _ _ (hA k)) hψ hρψ hq]
    exact Finset.sum_congr rfl fun k _ ↦ sectionChartSobolevExtension_smul_of_mem _ (hA k) hψ hρψ hq
  simp_rw [hext]
  fun_prop

/-- **Inverses along continuous families.** For classical pseudodifferential operators
`A₁, …, A_N : Γ(E) → Γ(F)` of order `m` and continuous complex functions `f₁, …, f_N` on a
topological space `Y`, suppose that the extension of `∑ₖ fₖ(y) Aₖ` to `H^s(M; E) → H^q(M; F)`,
`q ≤ s - m`, is bijective for every `y`. Then its inverse `H^q(M; F) → H^s(M; E)` depends
continuously on `y` in operator norm. -/
theorem continuous_inverse_sectionChartSobolevExtension_sum_smul {Y N : Type*}
    [TopologicalSpace Y] [Fintype N]
    {A : N → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hA : ∀ k, A k ∈ sectionClassicalPseudodifferentialOperators m) {f : N → Y → ℂ}
    (hf : ∀ k, Continuous (f k)) (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (hq : q ≤ s - m)
    (hbij : ∀ y, Function.Bijective
      (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (∑ k, f k y • A k) s q)) :
    Continuous fun y ↦
      (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (∑ k, f k y • A k) s
        q).inverse :=
  (continuous_sectionChartSobolevExtension_sum_smul hA hf hψ hρψ hq).clm_inverse
    fun y ↦ ContinuousLinearMap.isInvertible_iff_bijective.2 (hbij y)

/-- **Inverses along continuous families of invertible operators of order `0`.** Let `y ↦ G y` be
a family of invertible operators on `Γ(E)` with `G y` and `(G y)⁻¹` classical of order `0`. If the
extensions `H^s(M; E) → H^s(M; E)` of the `G y` depend continuously on `y` in the operator norm,
then so do those of the `(G y)⁻¹`: they are the inverses of the former in the Banach algebra of
bounded operators on `H^s(M; E)`, in which inversion is continuous. -/
theorem continuous_sectionChartSobolevExtension_symm {Y : Type*} [TopologicalSpace Y]
    {G : Y → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ ≃ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hG : ∀ y, (G y : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) ∈ sectionClassicalPseudodifferentialOperators 0)
    (hG' : ∀ y, ((G y).symm : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) ∈ sectionClassicalPseudodifferentialOperators 0)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hcG : Continuous fun y ↦ sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b
      (G y : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) s s) :
    Continuous fun y ↦ sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b
      ((G y).symm : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) s s := by
  -- The extensions of `G y` and `(G y)⁻¹` are inverse to each other.
  have hu (y : Y) : sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b
      (G y : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) s s *
        sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b ((G y).symm :
          Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) s s =
      1 := by
    rw [ContinuousLinearMap.mul_def, sectionChartSobolevExtension_comp_of_mem (hG' y) (hG y) hψ
      hρψ hψ hρψ (by rw [sub_zero]) (by rw [sub_zero]), LinearEquiv.comp_coe,
      LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap,
      sectionChartSobolevExtension_id_self]
  have hu' (y : Y) : sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b ((G y).symm :
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) s s *
      sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b
        (G y : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
          Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) s s =
      1 := by
    rw [ContinuousLinearMap.mul_def, sectionChartSobolevExtension_comp_of_mem (hG y) (hG' y) hψ
      hρψ hψ hρψ (by rw [sub_zero]) (by rw [sub_zero]), LinearEquiv.comp_coe,
      LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap,
      sectionChartSobolevExtension_id_self]
  -- They form a continuous family of units, whose topology is that of their values.
  have hc : Continuous fun y ↦ (⟨_, _, hu y, hu' y⟩ :
      (sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b s)ˣ) := by
    refine (Units.isOpenEmbedding_val (R := sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ]
      sectionChartSobolevSpace he ψ t ρ hρ b s)).continuous_iff.2 ?_
    simpa only [Function.comp_def, Units.val_mk] using hcG
  simpa only [Function.comp_def, Units.inv_mk, Units.val_mk] using
    Units.continuous_coe_inv.comp hc

section FrameCoefficients

variable {α β : Type*} [Fintype α] [Fintype β]
  {c : α → OpenPartialHomeomorph M (CoordinateSpace n)}
  {hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ₀ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ)}
  {c' : β → OpenPartialHomeomorph M (CoordinateSpace n)}
  {hc' : ∀ j, c' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ₁ : ∀ j, 𝓓(⟨(c' j).target, (c' j).open_target⟩, ℝ)}

/-! ### Frame coefficients and frame sections on Sobolev spaces -/

/-- **Frame coefficients are bounded on Sobolev spaces.** With the Sobolev norms of chart and frame
data `eᵢ`, `ψᵢ`, `tᵢ`, `ρᵢ`, `(bₖ)` for `E` whose chart cutoffs add up to `1` and whose frame
cutoffs equal `1` over the chart cutoffs, a cut-off frame coefficient `u ↦ ρ₀ ℓ(t₀ u)` of the
sections of `E` is bounded from `H^s(M; E)` to the scalar `H^s(M)` of any cutoffs `φ₀ⱼ` in charts
`cⱼ`: there is a constant `C` such that every smooth section `u` of `E` satisfies

`‖(φ₀ⱼ · (ρ₀ ℓ(t₀ u) ∘ cⱼ⁻¹))ⱼ‖_{⨁ H^s} ≤ C ‖(ψᵢ · (ρᵢ b_k*(tᵢ u) ∘ eᵢ⁻¹))ᵢₖ‖_{⨁ H^s}`. -/
theorem exists_norm_chartReading_cutoffFrameCoeff_le
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (t₀ : Trivialization V (π V E))
    [MemTrivializationAtlas t₀] (ρ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hρ₀ : tsupport ρ₀ ⊆ t₀.baseSet) (ℓ : V →L[ℂ] ℂ) (s : ℝ) :
    ∃ C, ∀ u, ‖chartReading hc φ₀ s (t₀.cutoffFrameCoeff ρ₀ hρ₀ ℓ u)‖ ≤
      C * ‖sectionChartReading he ψ t ρ hρ b s u‖ := by
  obtain ⟨C, hC⟩ :=
    exists_sum_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum
      id_mem_sectionClassicalPseudodifferentialOperators hc φ₀ (fun _ ↦ t₀) (fun _ ↦ ρ₀)
      (fun _ ↦ hρ₀) (fun _ : Unit ↦ ℓ) he ψ hψ t ρ hρ hρψ b ENNReal.one_lt_two
      ENNReal.ofNat_ne_top s
  refine PiLp.exists_norm_le_mul_norm_of_sum_norm_le
    (f := fun u ↦ chartReading hc φ₀ s (t₀.cutoffFrameCoeff ρ₀ hρ₀ ℓ u)) (C := C) fun u ↦ ?_
  have h := hC u
  simp only [LinearMap.id_apply, Finset.univ_unique, Finset.sum_singleton] at h
  simp only [chartReading_apply, sectionChartReading_apply, Fintype.sum_prod_type]
  refine (Finset.sum_le_sum fun j _ ↦ ?_).trans h
  rw [← BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM (sub_zero s).ge]
  exact BesselPotentialSpace.norm_inclusion_apply_le _ _

/-- **A reading in one chart and one frame is bounded on Sobolev spaces.** With the Sobolev norms of
chart and frame data `eᵢ`, `ψᵢ`, `tᵢ`, `ρᵢ`, `(bₖ)` for `E` whose chart cutoffs add up to `1` and
whose frame cutoffs equal `1` over the chart cutoffs, the reading `φ · t₀(u ∘ e₀⁻¹)` of the sections
`u` of `E` in a chart `e₀` and a trivialization `t₀` is bounded from `H^s(M; E)` to `H^s`: there is
a constant `C` such that every smooth section `u` of `E` satisfies

`‖φ · t₀(u ∘ e₀⁻¹)‖_{H^s} ≤ C ‖(ψᵢ · (ρᵢ b_k*(tᵢ u) ∘ eᵢ⁻¹))ᵢₖ‖_{⨁ H^s}`. -/
theorem exists_norm_toBesselPotentialSpaceCLM_sectionCutoffPushforwardSchwartz_le
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    {e₀ : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he₀ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
    (φ' : 𝓓(⟨e₀.target, e₀.open_target⟩, ℝ)) (hφ' : e₀.symm '' tsupport φ' ⊆ t₀.baseSet) (s : ℝ) :
    ∃ C, ∀ u, ‖SchwartzMap.toBesselPotentialSpaceCLM s 2
        (e₀.sectionCutoffPushforwardSchwartz he₀ t₀ φ' hφ' u)‖ ≤
      C * ‖sectionChartReading he ψ t ρ hρ b s u‖ := by
  obtain ⟨ρ', hρ', hρ'φ⟩ := e₀.exists_tsupport_subset_eq_one he₀ φ'
    (t₀.open_baseSet.mem_nhdsSet.2 hφ')
  set b₀ := Module.finBasis ℂ V
  choose C hC using fun j ↦ exists_norm_chartReading_cutoffFrameCoeff_le (t := t) (hρ := hρ)
    (b := b) (hc := fun _ : Unit ↦ he₀) (φ₀ := fun _ ↦ φ') hψ hρψ t₀ ρ' hρ'
    (b₀.coord j).toContinuousLinearMap s
  refine ⟨∑ j, ‖ContinuousLinearMap.toSpanSingleton ℂ (b₀ j)‖ * |C j|, fun u ↦
    (norm_toBesselPotentialSpaceCLM_sectionCutoffPushforwardSchwartz_le_sum he₀ t₀ φ' hφ' hρ' hρ'φ
      s b₀ u).trans ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have h := (PiLp.norm_apply_le (chartReading (fun _ : Unit ↦ he₀) (fun _ ↦ φ') s
    (t₀.cutoffFrameCoeff ρ' hρ' (b₀.coord j).toContinuousLinearMap u)) ()).trans
      ((hC j u).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)))
  rwa [chartReading_apply] at h

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- **A section read from one chart and one frame is bounded on Sobolev spaces.** With the Sobolev
norms of chart and frame data `eᵢ`, `ψᵢ`, `tᵢ`, `ρᵢ`, `(bₖ)` for `E`, let `θ'` be a cutoff in a
chart `e₀` whose source lies in the base set of a trivialization `t₀`. There is a constant `C` such
that for every Schwartz function `w`, the section `t₀⁻¹ ((θ' w) ∘ e₀)` of `E`, extended by `0`,
satisfies

`‖(ψᵢ · (ρᵢ b_k*(tᵢ (t₀⁻¹ ((θ' w) ∘ e₀))) ∘ eᵢ⁻¹))ᵢₖ‖_{⨁ H^s} ≤ C ‖w‖_{H^s}`. -/
theorem exists_norm_sectionChartReading_chartCutoffSection_le
    {e₀ : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he₀ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t₀ : Trivialization V (π V E)} [MemTrivializationAtlas t₀] (hE : e₀.source ⊆ t₀.baseSet)
    (θ' : 𝓓(⟨e₀.target, e₀.open_target⟩, ℝ)) (s : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ w : 𝓢(CoordinateSpace n, V),
      ‖sectionChartReading he ψ t ρ hρ b s (t₀.chartCutoffSection he₀ hE θ' w)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 w‖ := by
  obtain ⟨ρ', hρ', hρ'θ⟩ := e₀.exists_tsupport_subset_eq_one he₀ θ'
    (t₀.open_baseSet.mem_nhdsSet.2 ((e₀.symm_image_tsupport_subset_source θ').trans hE))
  set b₀ := Module.finBasis ℂ V
  -- `t₀⁻¹ ((θ' w) ∘ e₀)` is the sum of the frame sections `ρ' t₀⁻¹ b₀ₗ` times `(θ' b₀ₗ*(w)) ∘ e₀`.
  choose C hC using fun l ↦ exists_norm_sectionChartReading_complexCutoffPullback_smul_le he ψ
    t ρ hρ b he₀ θ' (t₀.cutoffFrameSection ρ' hρ' (b₀ l)) s
  refine ⟨∑ l, |C l| * ‖(b₀.coord l).toContinuousLinearMap‖, by positivity, fun w ↦ ?_⟩
  rw [t₀.chartCutoffSection_eq_sum he₀ hE θ' w ρ' hρ' hρ'θ b₀, map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ (hC l _).trans ?_)
  -- Each frame coefficient `b₀ₗ*(w)` is bounded by `‖b₀ₗ*‖ ‖w‖`.
  rw [SchwartzMap.toBesselPotentialSpaceCLM_postcompCLM, mul_assoc]
  exact mul_le_mul (le_abs_self _) ((BesselPotentialSpace.postcomp _ _ _ _).le_of_opNorm_le
    (BesselPotentialSpace.norm_postcomp_le _) _) (norm_nonneg _) (abs_nonneg _)

open _root_.MeasureTheory FourierTransform in
/-- **A chart estimate on the Fourier side gives the estimate on the manifold.** Let `e₀` be a
chart whose source lies in the base set of a trivialization `t₀'` of `F`, and `Ξ`, `Ξ'` cutoffs in
it, with `e₀⁻¹(supp Ξ')` in the base set of a trivialization `t₀` of `E`. Read sections of `E` and
of `F` with chart and frame data `eᵢ`, `ψᵢ`, `tᵢ`, `ρᵢ`, `(bₖ)` and `e'ⱼ`, `φⱼ`, `t'ⱼ`, `χⱼ`,
`(b'ₗ)`, those of `E` with chart cutoffs adding up to `1` and frame cutoffs equal to `1` over them.
There is `K ≥ 0` such that, whenever a smooth section `D` of `F` vanishes wherever `Ξ`, read on
`M`, is not `1`, and its reading through `Ξ` is bounded on the Fourier side by that of a smooth
section `σ` of `E` through `Ξ'`,

`‖⟨ξ⟩ ^ q 𝓕 (Ξ · t₀'(D ∘ e₀⁻¹))‖_{L²} ≤ A ‖⟨ξ⟩ ^ r 𝓕 (Ξ' · t₀(σ ∘ e₀⁻¹))‖_{L²}`,

then `‖D‖_{H^q(M; F)} ≤ K A ‖σ‖_{H^r(M; E)}`. -/
theorem exists_norm_sectionChartReading_le_of_eLpNorm_fourier_le
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    {e₀ : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he₀ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t₀ : Trivialization V (π V E)} [MemTrivializationAtlas t₀]
    {t₀' : Trivialization W (π W F)} [MemTrivializationAtlas t₀'] (hF : e₀.source ⊆ t₀'.baseSet)
    (Ξ Ξ' : 𝓓(⟨e₀.target, e₀.open_target⟩, ℝ)) (hΞ' : e₀.symm '' tsupport Ξ' ⊆ t₀.baseSet)
    (r q : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ (A : ℝ) (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
      (D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯), 0 ≤ A →
      (∀ x, D x ≠ 0 → e₀.cutoffPullback he₀ Ξ 1 x = 1) →
      eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (q / 2) : ℝ) : ℂ) •
          𝓕 (⇑(e₀.sectionCutoffPushforwardSchwartz he₀ t₀' Ξ
            ((e₀.symm_image_tsupport_subset_source Ξ).trans hF) D)) ξ) 2 volume ≤
        ENNReal.ofReal A * eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ) •
          𝓕 (⇑(e₀.sectionCutoffPushforwardSchwartz he₀ t₀ Ξ' hΞ' σ)) ξ) 2 volume →
      ‖sectionChartReading he' φ t' χ hχ b' q D‖ ≤
        K * A * ‖sectionChartReading he ψ t ρ hρ b r σ‖ := by
  -- The section `D` is read back from the chart, the `H^s` norms are compared with their Fourier
  -- side, and the reading of `σ` in the chart is bounded by its norm on `M`.
  obtain ⟨C₁, hC₁, hout⟩ := exists_norm_sectionChartReading_chartCutoffSection_le
    (he := he') (ψ := φ) (t := t') (ρ := χ) (hρ := hχ) (b := b') he₀ hF Ξ q
  obtain ⟨C₂, hC₂, hB⟩ :=
    SchwartzMap.exists_norm_toBesselPotentialSpaceCLM_le_toReal_eLpNorm_smul_fourier
      (CoordinateSpace n) W q
  obtain ⟨C₄, hC₄, hFou⟩ :=
    SchwartzMap.exists_toReal_eLpNorm_smul_fourier_le_norm_toBesselPotentialSpaceCLM
      (CoordinateSpace n) V r
  obtain ⟨C₅, hin⟩ := exists_norm_toBesselPotentialSpaceCLM_sectionCutoffPushforwardSchwartz_le
    (t := t) (hρ := hρ) (b := b) hψ hρψ he₀ t₀ Ξ' hΞ' r
  refine ⟨C₁ * C₂ * C₄ * max C₅ 0, by positivity, fun A σ D hA hD hest ↦ ?_⟩
  let w := e₀.sectionCutoffPushforwardSchwartz he₀ t₀' Ξ
    ((e₀.symm_image_tsupport_subset_source Ξ).trans hF) D
  let w' := e₀.sectionCutoffPushforwardSchwartz he₀ t₀ Ξ' hΞ' σ
  have hW : (eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (q / 2) : ℝ) : ℂ) • 𝓕 w ξ) 2 volume).toReal ≤
      A * (eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ) • 𝓕 w' ξ) 2 volume).toReal := by
    simp only [SchwartzMap.fourier_coe] at hest ⊢
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_) hest).trans_eq ?_
    · simpa only [SchwartzMap.fourier_coe] using
        (SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier r w' 2 two_ne_zero).eLpNorm_ne_top
    · rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA]
  have h₅ : ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 w'‖ ≤
      max C₅ 0 * ‖sectionChartReading he ψ t ρ hρ b r σ‖ :=
    (hin σ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have h₁ : ‖sectionChartReading he' φ t' χ hχ b' q D‖ ≤
      C₁ * ‖SchwartzMap.toBesselPotentialSpaceCLM q 2 w‖ := by
    rw [eq_chartCutoffSection_sectionCutoffPushforwardSchwartz he₀ t₀' hF Ξ D hD]
    exact hout w
  calc ‖sectionChartReading he' φ t' χ hχ b' q D‖
      ≤ C₁ * (C₂ * (A * (C₄ * (max C₅ 0 * ‖sectionChartReading he ψ t ρ hρ b r σ‖)))) :=
        h₁.trans (mul_le_mul_of_nonneg_left ((hB w).trans (mul_le_mul_of_nonneg_left
          (hW.trans (mul_le_mul_of_nonneg_left ((hFou w').trans
            (mul_le_mul_of_nonneg_left h₅ hC₄)) hA)) hC₂)) hC₁)
    _ = _ := by ring

/-- **Multiplying functions by a smooth section is bounded on Sobolev spaces.** With the scalar
Sobolev norms of cutoffs `φ₁ⱼ` in charts `c'ⱼ` adding up to `1`, multiplication `g ↦ g σ` by a
smooth section `σ` of `F` is bounded from `H^q(M)` to the `H^q(M; F)` of any chart and frame data
`e'ᵢ`, `φᵢ`, `t'ᵢ`, `χᵢ`, `(b'ₗ)` for `F`: the readings `φᵢ · (χᵢ b'ₗ*(t'ᵢ (g σ)) ∘ e'ᵢ⁻¹)` are
those of `g` multiplied by the smooth frame coefficients `χᵢ b'ₗ*(t'ᵢ σ)`, an operator of order
`0`. -/
theorem exists_norm_sectionChartReading_smul_le
    (hφ₁ : ∀ x, ∑ j, (c' j).cutoffPullback (hc' j) (φ₁ j) 1 x = 1)
    (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) (q : ℝ) :
    ∃ C, ∀ g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ‖sectionChartReading he' φ t' χ hχ b' q (g • σ)‖ ≤ C * ‖chartReading hc' φ₁ q g‖ := by
  choose C hC using fun il : ν × μ ↦ exists_norm_chartReading_apply_le
    (mulLeft_comp_mem_classicalPseudodifferentialOperators
      id_mem_classicalPseudodifferentialOperators
      ((t' il.1).cutoffFrameCoeff (χ il.1) (hχ il.1) (b'.coord il.2).toContinuousLinearMap σ))
    (hc' := fun _ : Unit ↦ he' il.1) (φ := fun _ ↦ φ il.1) hφ₁ (sub_zero q).ge
  refine ⟨∑ il, C il, fun g ↦ (PiLp.norm_le_sum_norm _).trans ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun il _ ↦ le_trans (le_of_eq ?_) ((PiLp.norm_apply_le _ ()).trans
    (hC il g))
  simp [mul_comm]

/-- **Matrix entries inherit Sobolev estimates.** Let the chart and frame data
`(e'ⱼ, φⱼ, t'ⱼ, χⱼ, b')` defining the Sobolev norms of `F` form a partition: the chart cutoffs `φⱼ`
read on `M` add up to `1`, and the frame cutoffs `χⱼ` equal `1` over them. If an operator
`P : Γ(E) → Γ(F)` satisfies `‖P u‖_{H^s(M; F)} ≤ C ‖u‖_{H^r(M; E)}` in the chart readings for
every smooth section `u`, where the Sobolev norms of `E` are those of any finite chart and frame
data, then every matrix entry `A f = χ₀ ℓ(t'₀ (P (f ψ₀ t₀⁻¹ v)))` (`sectionEntry`) of `P` in
cut-off frames satisfies `‖A f‖_{H^s(M)} ≤ C' ‖f‖_{H^r(M)}` on the scalar Sobolev spaces of the
charts `e'ⱼ`. -/
theorem exists_norm_chartReading_sectionEntry_apply_le
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) {r s : ℝ}
    (hP : ∃ C, ∀ u, ‖sectionChartReading he' φ t' χ hχ b' s (P u)‖ ≤
      C * ‖sectionChartReading he ψ t ρ hρ b r u‖)
    (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
    (ψ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hψ₀ : tsupport ψ₀ ⊆ t₀.baseSet) (v : V)
    (t'₀ : Trivialization W (π W F)) [MemTrivializationAtlas t'₀]
    (χ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ₀ : tsupport χ₀ ⊆ t'₀.baseSet)
    (ℓ : W →L[ℂ] ℂ) :
    ∃ C, ∀ f, ‖chartReading he' φ s (sectionEntry t₀ ψ₀ hψ₀ v t'₀ χ₀ hχ₀ ℓ P f)‖ ≤
      C * ‖chartReading he' φ r f‖ := by
  set σ := t₀.cutoffFrameSection ψ₀ hψ₀ v
  obtain ⟨C₁, hC₁⟩ :=
    exists_norm_chartReading_cutoffFrameCoeff_le (t := t') (b := b') (hc := he') (φ₀ := φ) hφ hχφ
      t'₀ χ₀ hχ₀ ℓ s
  obtain ⟨C₂, hC₂⟩ := hP
  obtain ⟨C₃, hC₃⟩ : ∃ C, ∀ g, ‖sectionChartReading he ψ t ρ hρ b r (g • σ)‖ ≤
      C * ‖chartReading he' φ r g‖ :=
    exists_norm_sectionChartReading_smul_le hφ σ r
  refine ⟨|C₁| * |C₂| * |C₃|, fun f ↦ ?_⟩
  rw [sectionEntry_apply_eq_cutoffFrameCoeff]
  calc ‖chartReading he' φ s (t'₀.cutoffFrameCoeff χ₀ hχ₀ ℓ (P (f • σ)))‖
      ≤ |C₁| * ‖sectionChartReading he' φ t' χ hχ b' s (P (f • σ))‖ :=
        (hC₁ _).trans (by gcongr; exact le_abs_self _)
    _ ≤ |C₁| * (|C₂| * ‖sectionChartReading he ψ t ρ hρ b r (f • σ)‖) := by
        gcongr
        exact (hC₂ _).trans (by gcongr; exact le_abs_self _)
    _ ≤ |C₁| * (|C₂| * (|C₃| * ‖chartReading he' φ r f‖)) := by
        gcongr
        exact (hC₃ f).trans (by gcongr; exact le_abs_self _)
    _ = |C₁| * |C₂| * |C₃| * ‖chartReading he' φ r f‖ := by ring

variable (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  (hφ₀ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (φ₀ i) 1 x = 1)
  (hφ₁ : ∀ x, ∑ j, (c' j).cutoffPullback (hc' j) (φ₁ j) 1 x = 1)

include hψ hρψ hφ₀ hφ₁ in
/-- **Extensions of scalar operators tensored with cut-off frames.** Let `A` be a classical
pseudodifferential operator of order `m` on the complex-valued smooth functions on `M`, let
`ρ₀ ℓ(t₀ u)` be a cut-off frame coefficient of the sections `u` of `E` and `σ` a smooth section of
`F`. For `q ≤ s - m`, the extension `H^s(M; E) → H^q(M; F)` of `u ↦ A (ρ₀ ℓ(t₀ u)) σ` is the
extension of the frame coefficient to `H^s(M; E) → H^s(M)`, followed by the extension of `A` to
`H^s(M) → H^q(M)` and the extension of `g ↦ g σ` to `H^q(M) → H^q(M; F)`, for the scalar Sobolev
spaces of any chart partitions. -/
theorem sectionChartSobolevExtension_toSpanSingleton_comp_comp_cutoffFrameCoeff
    {A : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hA : A ∈ classicalPseudodifferentialOperators m) (hq : q ≤ s - m)
    (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
    (ρ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ₀ : tsupport ρ₀ ⊆ t₀.baseSet) (ℓ : V →L[ℂ] ℂ)
    (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b'
        ((LinearMap.toSpanSingleton _ _ σ).restrictScalars ℂ ∘ₗ A ∘ₗ
          t₀.cutoffFrameCoeff ρ₀ hρ₀ ℓ) s q =
      (chartReading hc' φ₁ q).rangeClosureExtension (sectionChartReading he' φ t' χ hχ b' q)
          ((LinearMap.toSpanSingleton _ _ σ).restrictScalars ℂ) ∘L
        chartSobolevExtension hc φ₀ hc' φ₁ A s q ∘L
          (sectionChartReading he ψ t ρ hρ b s).rangeClosureExtension (chartReading hc φ₀ s)
            (t₀.cutoffFrameCoeff ρ₀ hρ₀ ℓ) := by
  refine LinearMap.rangeClosureExtension_eq (R := sectionChartReading he ψ t ρ hρ b s)
    (R' := sectionChartReading he' φ t' χ hχ b' q) _ fun u ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    LinearMap.rangeClosureExtension_toRangeClosure
      (exists_norm_chartReading_cutoffFrameCoeff_le hψ hρψ t₀ ρ₀ hρ₀ ℓ s),
    chartSobolevExtension_toChartSobolevSpace_of_mem hA hφ₀ hq,
    LinearMap.rangeClosureExtension_toRangeClosure
      (exists_norm_sectionChartReading_smul_le hφ₁ σ q)]
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    LinearMap.toSpanSingleton_apply]

include hψ hρψ hφ₀ hφ₁ in
/-- **Continuity of scalar operators tensored with cut-off frames.** If `y ↦ A y` is a family of
classical pseudodifferential operators of order `m` on the complex-valued smooth functions whose
extensions `H^s(M) → H^q(M)`, `q ≤ s - m`, for some chart partitions depend continuously on `y` in
the operator norm, then so do the extensions `H^s(M; E) → H^q(M; F)` of the operators
`u ↦ A y (ρ₀ ℓ(t₀ u)) σ` between the sections of `E` and `F`. -/
theorem continuous_sectionChartSobolevExtension_toSpanSingleton_comp_comp_cutoffFrameCoeff
    {X : Type*} [TopologicalSpace X]
    {A : X → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hA : ∀ y, A y ∈ classicalPseudodifferentialOperators m) (hq : q ≤ s - m)
    (hcont : Continuous fun y ↦ chartSobolevExtension hc φ₀ hc' φ₁ (A y) s q)
    (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
    (ρ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ₀ : tsupport ρ₀ ⊆ t₀.baseSet) (ℓ : V →L[ℂ] ℂ)
    (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    Continuous fun y ↦ sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b'
      ((LinearMap.toSpanSingleton _ _ σ).restrictScalars ℂ ∘ₗ A y ∘ₗ
        t₀.cutoffFrameCoeff ρ₀ hρ₀ ℓ) s q :=
  ((continuous_const.clm_comp hcont).clm_comp continuous_const).congr fun y ↦
    (sectionChartSobolevExtension_toSpanSingleton_comp_comp_cutoffFrameCoeff hψ hρψ hφ₀ hφ₁
      (hA y) hq t₀ ρ₀ hρ₀ ℓ σ).symm

end FrameCoefficients

variable (he ψ t ρ hρ b)

/-- **Independence of the charts, frames and cutoffs.** The Sobolev spaces `H^s(M; E)` of two
families of chart and frame data for `E`, whose chart cutoffs add up to `1` and whose frame
cutoffs equal `1` over the chart cutoffs, are isomorphic Banach spaces, through the isomorphism
that is the identity on smooth sections (`LinearMap.rangeClosureCongr_toRangeClosure`). The
estimates both ways are the Sobolev estimate for the identity, a pseudodifferential operator of
order `0`. -/
abbrev sectionChartSobolevSpaceCongr {ν' μ' : Type*} [Fintype ν'] [Fintype μ']
    {e' : ν' → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)) (t' : ν' → Trivialization V (π V E))
    [∀ j, MemTrivializationAtlas (t' j)] (χ : ν' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet) (b' : Module.Basis μ' ℂ V)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) :
    sectionChartSobolevSpace he ψ t ρ hρ b s ≃L[ℂ] sectionChartSobolevSpace he' φ t' χ hχ b' s :=
  (sectionChartReading he ψ t ρ hρ b s).rangeClosureCongr (sectionChartReading he' φ t' χ hχ b' s)
    (by
      simpa using exists_norm_sectionChartReading_apply_le (he' := he') (φ := φ) (b' := b')
        id_mem_sectionClassicalPseudodifferentialOperators hψ hρψ (sub_zero s).ge)
    (by
      simpa using exists_norm_sectionChartReading_apply_le (he' := he) (φ := ψ) (b' := b)
        id_mem_sectionClassicalPseudodifferentialOperators hφ hχφ (sub_zero s).ge)

variable {he ψ t ρ hρ b} in
/-- **The extension of an operator does not depend on the chart and frame data.** Let
`P : Γ(E) → Γ(F)` satisfy an a priori estimate `‖P u‖_{H^q} ≤ C ‖u‖_{H^s}` in the chart readings
of the data `(eᵢ, ψᵢ, tᵢ, ρᵢ, b)` for `E` and `(e'ⱼ, φⱼ, t'ⱼ, χⱼ, b')` for `F`. Its extension
between the Sobolev spaces of two other such data is its extension between those of the first
ones, transported along the isomorphisms `TauCeti.sectionChartSobolevSpaceCongr`. -/
theorem sectionChartSobolevExtension_eq_sectionChartSobolevSpaceCongr_comp
    {κ₂ ι₂ ν₂ μ₂ : Type*} [Fintype κ₂] [Fintype ι₂] [Fintype ν₂] [Fintype μ₂]
    {e₂ : κ₂ → OpenPartialHomeomorph M (CoordinateSpace n)}
    {he₂ : ∀ i, e₂ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
    {ψ₂ : ∀ i, 𝓓(⟨(e₂ i).target, (e₂ i).open_target⟩, ℝ)} {t₂ : κ₂ → Trivialization V (π V E)}
    [∀ i, MemTrivializationAtlas (t₂ i)] {ρ₂ : κ₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
    {hρ₂ : ∀ i, tsupport (ρ₂ i) ⊆ (t₂ i).baseSet} {b₂ : Module.Basis ι₂ ℂ V}
    {e₂' : ν₂ → OpenPartialHomeomorph M (CoordinateSpace n)}
    {he₂' : ∀ j, e₂' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
    {φ₂ : ∀ j, 𝓓(⟨(e₂' j).target, (e₂' j).open_target⟩, ℝ)}
    {t₂' : ν₂ → Trivialization W (π W F)} [∀ j, MemTrivializationAtlas (t₂' j)]
    {χ₂ : ν₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
    {hχ₂ : ∀ j, tsupport (χ₂ j) ⊆ (t₂' j).baseSet} {b₂' : Module.Basis μ₂ ℂ W}
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hψ₂ : ∀ x, ∑ i, (e₂ i).cutoffPullback (he₂ i) (ψ₂ i) 1 x = 1)
    (hρψ₂ : ∀ i, ∀ y ∈ tsupport (ψ₂ i), ρ₂ i ((e₂ i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
    (hφ₂ : ∀ x, ∑ j, (e₂' j).cutoffPullback (he₂' j) (φ₂ j) 1 x = 1)
    (hχφ₂ : ∀ j, ∀ y ∈ tsupport (φ₂ j), χ₂ j ((e₂' j).symm y) = 1)
    (hP : ∃ C, ∀ u, ‖sectionChartReading he' φ t' χ hχ b' q (P u)‖ ≤
      C * ‖sectionChartReading he ψ t ρ hρ b s u‖) :
    sectionChartSobolevExtension he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂' P s q =
      (sectionChartSobolevSpaceCongr he' φ t' χ hχ b' he₂' φ₂ t₂' χ₂ hχ₂ b₂' hφ hχφ hφ₂ hχφ₂ q :
          _ →L[ℂ] _) ∘L
        sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q ∘L
          ((sectionChartSobolevSpaceCongr he ψ t ρ hρ b he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ hρψ hψ₂ hρψ₂
            s).symm : _ →L[ℂ] _) :=
  LinearMap.rangeClosureExtension_eq _ fun u ↦ by
    simp [LinearMap.rangeClosureExtension_toRangeClosure hP]

/-! ### Reading in a chart and a frame -/

section ChartReading

variable {c : OpenPartialHomeomorph M (CoordinateSpace n)}
  (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (θ : 𝓓(⟨c.target, c.open_target⟩, ℝ)) (t₀ : Trivialization V (π V E))
  [MemTrivializationAtlas t₀] (ρ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
  (hρ₀ : tsupport ρ₀ ⊆ t₀.baseSet) (ℓ : V →L[ℂ] ℂ)

/-- **Reading an element of `H^s(M; E)` in a chart and a frame.** The continuous linear map
`H^s(M; E) → H^s(ℝⁿ)` extending the reading `u ↦ θ · (ρ₀ ℓ(t₀ u) ∘ c⁻¹)` of smooth sections, the
cut-off frame coefficient `ρ₀ ℓ(t₀ u)` (`Bundle.Trivialization.cutoffFrameCoeff`) read in a chart
`c` through a cutoff `θ`. It extends the reading when the data defining `H^s(M; E)` form a chart
partition (`TauCeti.sectionChartSobolevReading_toSectionChartSobolevSpace`). -/
def sectionChartSobolevReading (s : ℝ) :
    sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ] H^{s}(CoordinateSpace n) :=
  ((SchwartzMap.toBesselPotentialSpaceCLM s 2).toLinearMap ∘ₗ c.cutoffPushforwardSchwartz hc θ ∘ₗ
    t₀.cutoffFrameCoeff ρ₀ hρ₀ ℓ).extendOfNorm (toSectionChartSobolevSpace he ψ t ρ hρ b s)

/-- When the cutoffs `ψᵢ` read on `M` add up to `1` and each `ρᵢ` equals `1` on
`eᵢ⁻¹(supp ψᵢ)`, the reading of `H^s(M; E)` in the chart `c` and the frame `t₀` sends a smooth
section `u` to its reading `θ · (ρ₀ ℓ(t₀ u) ∘ c⁻¹)`. -/
@[simp]
theorem sectionChartSobolevReading_toSectionChartSobolevSpace
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (s : ℝ)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    sectionChartSobolevReading he ψ t ρ hρ b hc θ t₀ ρ₀ hρ₀ ℓ s
        (toSectionChartSobolevSpace he ψ t ρ hρ b s u) =
      SchwartzMap.toBesselPotentialSpaceCLM s 2
        (c.cutoffPushforwardSchwartz hc θ (t₀.cutoffFrameCoeff ρ₀ hρ₀ ℓ u)) := by
  -- The Sobolev estimate for the identity, an operator of order `0`, bounds the reading.
  obtain ⟨C, hC⟩ :=
    exists_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum
      id_mem_sectionClassicalPseudodifferentialOperators hc θ t₀ ρ₀ hρ₀ ℓ he ψ hψ t ρ hρ hρψ b s
  -- `H^{s - 0}` is `H^s` up to the inclusion, which does not increase norms.
  obtain ⟨C', hC'⟩ := PiLp.exists_norm_le_mul_norm_of_sum_norm_le
    (f := fun v ↦ WithLp.toLp 2 fun _ : Unit ↦ SchwartzMap.toBesselPotentialSpaceCLM s 2
      (c.cutoffPushforwardSchwartz hc θ (t₀.cutoffFrameCoeff ρ₀ hρ₀ ℓ v)))
    (g := sectionChartReading he ψ t ρ hρ b s) fun v ↦ by
      rw [← BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM (sub_zero s).ge]
      simpa [sectionChartReading_apply, Fintype.sum_prod_type] using
        (BesselPotentialSpace.norm_inclusion_apply_le (sub_zero s).ge _).trans (hC v)
  have hle (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
      ‖SchwartzMap.toBesselPotentialSpaceCLM s 2
          (c.cutoffPushforwardSchwartz hc θ (t₀.cutoffFrameCoeff ρ₀ hρ₀ ℓ v))‖ ≤
        C' * ‖toSectionChartSobolevSpace he ψ t ρ hρ b s v‖ := by
    rw [LinearMap.norm_toRangeClosure]
    exact (PiLp.norm_apply_le _ ()).trans (hC' v)
  exact LinearMap.extendOfNorm_eq (e := toSectionChartSobolevSpace he ψ t ρ hρ b s)
    (f := (SchwartzMap.toBesselPotentialSpaceCLM s 2).toLinearMap ∘ₗ
      c.cutoffPushforwardSchwartz hc θ ∘ₗ t₀.cutoffFrameCoeff ρ₀ hρ₀ ℓ)
    (LinearMap.denseRange_toRangeClosure _) ⟨_, hle⟩ u

end ChartReading

end Extension

end TauCeti
