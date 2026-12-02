/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sobolev.BesselPotential
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion

/-!
# Chart readings of sections in `H^{σ,p}` and the `L²` Sobolev space of a vector bundle

Let `M` be a manifold modelled on `ℝⁿ` and `E → M` a smooth complex vector bundle with model fibre
`V`. A smooth section `u` of `E` is read through finitely many cutoffs `ψᵢ` in charts `eᵢ`,
trivializations `tᵢ` of `E` with cutoffs `ρᵢ` supported in their base sets, and a basis `(b_k)` of
`V`, as the Schwartz functions `ψᵢ · (ρᵢ b_k*(tᵢ u) ∘ eᵢ⁻¹)` on `ℝⁿ`. Its `H^{σ,p}` norms
`∑ᵢ ∑ₖ ‖ψᵢ · (ρᵢ b_k*(tᵢ u) ∘ eᵢ⁻¹)‖_{H^{σ,p}}`, for `1 < p < ∞`, and its norm in the `L²`
Sobolev space `H^σ(M; E)` of the same chart readings (`TauCeti.toSectionChartSobolevSpace`)
control each other at a loss of orders.

Each reading is the reading of the scalar function `ρᵢ b_k*(tᵢ u)` in the chart `eᵢ`, so this is
the comparison of `TauCeti.exists_sum_norm_toBesselPotentialSpaceCLM_le_norm_toChartSobolevSpace`
for functions, applied to every frame coefficient: the readings are supported in the fixed compact
supports of the cutoffs, and for such Schwartz functions the `H^{σ,p}` norm controls the `H^{τ,q}`
norm whenever `τ ≤ σ` and `τ + n (1 / p - 1 / q) ≤ σ`
(`TauCeti.exists_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_le`). Taking `q = 2` or
`p = 2` compares the two scales. By `TauCeti.natCast_mul_inv_sub_inv_le_natCast`, a loss of `n`
orders always suffices.

## Main results

* `TauCeti.exists_sum_norm_toBesselPotentialSpaceCLM_le_norm_toSectionChartSobolevSpace`: the `L²`
  Sobolev norm of order `s` controls the `H^{τ,p}` norms of the readings when
  `τ + n (1 / 2 - 1 / p) ≤ s`.
* `TauCeti.exists_norm_toSectionChartSobolevSpace_le_sum_norm_toBesselPotentialSpaceCLM`: the
  `H^{σ,p}` norms of the readings control the `L²` Sobolev norm of order `τ` when
  `τ + n (1 / p - 1 / 2) ≤ σ`.

## References

* H. Triebel, *Theory of Function Spaces*, Birkhäuser, 1983, §2.7.1 (embeddings of the spaces
  `H^{s,p}`) and §3.3.2 (spaces of distributions with compact support on `ℝⁿ`).
-/

public section

noncomputable section

open Bundle OpenPartialHomeomorph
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

/-- **From the `L²` Sobolev scale of sections to `H^{τ,p}`.** For `1 < p < ∞`, `τ ≤ s` and
`τ + n (1 / 2 - 1 / p) ≤ s`, the norm of a smooth section `u` in the `L²` Sobolev space
`H^s(M; E)` of the chart readings controls `∑ᵢ ∑ₖ ‖ψᵢ · (ρᵢ b_k*(tᵢ u) ∘ eᵢ⁻¹)‖_{H^{τ,p}}`. -/
theorem exists_sum_norm_toBesselPotentialSpaceCLM_le_norm_toSectionChartSobolevSpace
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) {s τ : ℝ} (hτs : τ ≤ s)
    (hδ : τ + n * ((2 : ℝ≥0∞).toReal⁻¹ - p.toReal⁻¹) ≤ s) :
    ∃ C, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ∑ i, ∑ k, ‖SchwartzMap.toBesselPotentialSpaceCLM τ p
          ((e i).cutoffPushforwardSchwartz (he i) (ψ i)
            ((t i).cutoffFrameCoeff (ρ i) (hρ i) (b.coord k).toContinuousLinearMap u))‖ ≤
        C * ‖toSectionChartSobolevSpace he ψ t ρ hρ b s u‖ := by
  choose C hC using fun i ↦ exists_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_le
    (he i) (ψ i) ENNReal.one_lt_two ENNReal.ofNat_ne_top hp hp_top hτs hδ
  refine ⟨∑ i, ∑ _k : κ, |C i|, fun u ↦ ?_⟩
  rw [LinearMap.norm_toRangeClosure, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ ↦ (hC i _).trans ?_
  have h := PiLp.norm_apply_le (sectionChartReading he ψ t ρ hρ b s u) (i, k)
  rw [sectionChartReading_apply] at h
  exact mul_le_mul (le_abs_self _) h (norm_nonneg _) (abs_nonneg _)

/-- **From `H^{σ,p}` to the `L²` Sobolev scale of sections.** For `1 < p < ∞`, `τ ≤ σ` and
`τ + n (1 / p - 1 / 2) ≤ σ`, the norm of a smooth section `u` in the `L²` Sobolev space
`H^τ(M; E)` of the chart readings is controlled by
`∑ᵢ ∑ₖ ‖ψᵢ · (ρᵢ b_k*(tᵢ u) ∘ eᵢ⁻¹)‖_{H^{σ,p}}`. -/
theorem exists_norm_toSectionChartSobolevSpace_le_sum_norm_toBesselPotentialSpaceCLM
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) {σ τ : ℝ} (hτσ : τ ≤ σ)
    (hδ : τ + n * (p.toReal⁻¹ - (2 : ℝ≥0∞).toReal⁻¹) ≤ σ) :
    ∃ C, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ‖toSectionChartSobolevSpace he ψ t ρ hρ b τ u‖ ≤
        C * ∑ i, ∑ k, ‖SchwartzMap.toBesselPotentialSpaceCLM σ p
          ((e i).cutoffPushforwardSchwartz (he i) (ψ i)
            ((t i).cutoffFrameCoeff (ρ i) (hρ i) (b.coord k).toContinuousLinearMap u))‖ := by
  choose C hC using fun i ↦ exists_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_le
    (he i) (ψ i) hp hp_top ENNReal.one_lt_two ENNReal.ofNat_ne_top hτσ hδ
  refine ⟨∑ i, |C i|, fun u ↦ ?_⟩
  rw [LinearMap.norm_toRangeClosure]
  refine (PiLp.norm_le_sum_norm _).trans ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [sectionChartReading_apply]
  exact (hC i _).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
    (Finset.single_le_sum (fun j _ ↦ abs_nonneg (C j)) (Finset.mem_univ i))) (norm_nonneg _))

end TauCeti
