/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sobolev.Completion
import TauCeti.Analysis.Sobolev.BesselPotential.CompactlySupported

/-!
# Chart readings in `H^{σ,p}` and the `L²` Sobolev space of a manifold

Let `M` be a manifold modelled on `ℝⁿ`, and let `ψᵢ` be finitely many cutoffs in charts `e'ᵢ` of
the maximal atlas. A smooth function `u` on `M` is read in the `i`-th chart as the Schwartz
function `ψᵢ · (u ∘ e'ᵢ⁻¹)` (`OpenPartialHomeomorph.cutoffPushforwardSchwartz`). Its `H^{σ,p}`
norms `∑ᵢ ‖ψᵢ · (u ∘ e'ᵢ⁻¹)‖_{H^{σ,p}}`, for `1 < p < ∞`, and its norm in the `L²` Sobolev space
`H^σ` of the chart readings (`TauCeti.toChartSobolevSpace`) control each other at a loss of orders.

The readings are supported in the fixed compact supports of the cutoffs, and for such Schwartz
functions the `H^{σ,p}` norm controls the `H^{τ,q}` norm whenever `τ ≤ σ` and
`τ + n (1 / p - 1 / q) ≤ σ`
(`SchwartzMap.exists_norm_toBesselPotentialSpaceCLM_le_of_support_subset`).
Taking `q = 2` or `p = 2` compares the two scales.

## Main results

* `TauCeti.natCast_mul_inv_sub_inv_le_natCast`: for `1 ≤ p ≤ ∞`, the exponent terms
  `n (1 / 2 - 1 / p)` and `n (1 / p - 1 / 2)` are at most `n`.
* `TauCeti.exists_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_le`: in one chart, the
  `H^{σ,p}` norm of the reading controls its `H^{τ,q}` norm.
* `TauCeti.exists_sum_norm_toBesselPotentialSpaceCLM_le_norm_toChartSobolevSpace`: the `L²` Sobolev
  norm of order `t` controls the `H^{τ,p}` norms of the readings when `τ + n (1 / 2 - 1 / p) ≤ t`.
* `TauCeti.exists_norm_toChartSobolevSpace_le_sum_norm_toBesselPotentialSpaceCLM`: the `H^{σ,p}`
  norms of the readings control the `L²` Sobolev norm of order `τ` when `τ + n (1 / p - 1 / 2) ≤ σ`.

## References

* H. Triebel, *Theory of Function Spaces*, Birkhäuser, 1983, §2.7.1 (embeddings of the spaces
  `H^{s,p}`) and §3.3.2 (spaces of distributions with compact support on `ℝⁿ`).
-/

public section

noncomputable section

open OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions SchwartzMap BesselPotentialSpace ENNReal

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]

/-- In a chart, the `H^{σ,p}` norm of the reading `ψ · (u ∘ e⁻¹)` controls its `H^{τ,q}` norm, for
`τ ≤ σ` and `τ + n (1 / p - 1 / q) ≤ σ`: the readings are supported in the compact support of
`ψ`. -/
theorem exists_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_le
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : 1 < p) (hp_top : p ≠ ⊤) (hq : 1 < q)
    (hq_top : q ≠ ⊤) {σ τ : ℝ} (hτσ : τ ≤ σ) (hδ : τ + n * (p.toReal⁻¹ - q.toReal⁻¹) ≤ σ) :
    ∃ C, ∀ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ‖SchwartzMap.toBesselPotentialSpaceCLM τ q (e.cutoffPushforwardSchwartz he ψ u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM σ p (e.cutoffPushforwardSchwartz he ψ u)‖ :=
  (SchwartzMap.exists_norm_toBesselPotentialSpaceCLM_le_of_support_subset (F := ℂ)
    ψ.hasCompactSupport.isCompact hp hp_top hq hq_top hτσ
    (by rwa [finrank_euclideanSpace_fin])).imp fun _ hC u ↦
      hC _ (support_cutoffPushforwardSchwartz_subset he ψ u)

/-- **The exponent terms are at most `n`.** For `1 ≤ p ≤ ∞`, the exponent terms
`n (1 / 2 - 1 / p)` and `n (1 / p - 1 / 2)` are at most `n`. So a loss of `n` orders always meets
the exponent conditions of the comparisons below between the `L²` Sobolev norm and the `H^{σ,p}`
norms of the chart readings (which need `1 < p < ∞`). -/
theorem natCast_mul_inv_sub_inv_le_natCast (n : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    (n : ℝ) * ((2 : ℝ≥0∞).toReal⁻¹ - p.toReal⁻¹) ≤ n ∧
      (n : ℝ) * (p.toReal⁻¹ - (2 : ℝ≥0∞).toReal⁻¹) ≤ n := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hp0 : 0 ≤ p.toReal⁻¹ := inv_nonneg.2 ENNReal.toReal_nonneg
  have hp1 : p.toReal⁻¹ ≤ 1 := by
    rcases eq_or_ne p ⊤ with rfl | hp_top
    · simp
    exact inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hp_top hp)
  rw [ENNReal.toReal_ofNat]
  constructor
  · nlinarith [mul_nonneg hn hp0]
  · nlinarith [mul_le_mul_of_nonneg_left hp1 hn]

variable {ι : Type*} [Fintype ι] {e' : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he' : ∀ i, e' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e' i).target, (e' i).open_target⟩, ℝ))

/-- **From the `L²` Sobolev scale to `H^{τ,p}`.** For `1 < p < ∞`, `τ ≤ t` and
`τ + n (1 / 2 - 1 / p) ≤ t`, the norm of `u` in the `L²` Sobolev space `H^t` of the chart readings
controls `∑ᵢ ‖ψᵢ · (u ∘ e'ᵢ⁻¹)‖_{H^{τ,p}}`. -/
theorem exists_sum_norm_toBesselPotentialSpaceCLM_le_norm_toChartSobolevSpace
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) {t τ : ℝ} (hτt : τ ≤ t)
    (hδ : τ + n * ((2 : ℝ≥0∞).toReal⁻¹ - p.toReal⁻¹) ≤ t) :
    ∃ C, ∀ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ∑ i, ‖SchwartzMap.toBesselPotentialSpaceCLM τ p
          ((e' i).cutoffPushforwardSchwartz (he' i) (ψ i) u)‖ ≤
        C * ‖toChartSobolevSpace he' ψ t u‖ := by
  choose C hC using fun i ↦ exists_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_le
    (he' i) (ψ i) ENNReal.one_lt_two ENNReal.ofNat_ne_top hp hp_top hτt hδ
  refine ⟨∑ i, |C i|, fun u ↦ ?_⟩
  rw [LinearMap.norm_toRangeClosure, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ (hC i u).trans ?_
  rw [← chartReading_apply]
  exact mul_le_mul (le_abs_self _) (PiLp.norm_apply_le _ i) (norm_nonneg _) (abs_nonneg _)

/-- **From `H^{σ,p}` to the `L²` Sobolev scale.** For `1 < p < ∞`, `τ ≤ σ` and
`τ + n (1 / p - 1 / 2) ≤ σ`, the norm of `u` in the `L²` Sobolev space `H^τ` of the chart readings
is controlled by `∑ᵢ ‖ψᵢ · (u ∘ e'ᵢ⁻¹)‖_{H^{σ,p}}`. -/
theorem exists_norm_toChartSobolevSpace_le_sum_norm_toBesselPotentialSpaceCLM
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) {σ τ : ℝ} (hτσ : τ ≤ σ)
    (hδ : τ + n * (p.toReal⁻¹ - (2 : ℝ≥0∞).toReal⁻¹) ≤ σ) :
    ∃ C, ∀ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ‖toChartSobolevSpace he' ψ τ u‖ ≤
        C * ∑ i, ‖SchwartzMap.toBesselPotentialSpaceCLM σ p
          ((e' i).cutoffPushforwardSchwartz (he' i) (ψ i) u)‖ := by
  choose C hC using fun i ↦ exists_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_le
    (he' i) (ψ i) hp hp_top ENNReal.one_lt_two ENNReal.ofNat_ne_top hτσ hδ
  refine ⟨∑ i, |C i|, fun u ↦ ?_⟩
  rw [LinearMap.norm_toRangeClosure]
  refine (PiLp.norm_le_sum_norm _).trans ?_
  simp only [chartReading_apply]
  calc _ ≤ ∑ i, (∑ j, |C j|) * ‖SchwartzMap.toBesselPotentialSpaceCLM σ p
          ((e' i).cutoffPushforwardSchwartz (he' i) (ψ i) u)‖ :=
        Finset.sum_le_sum fun i _ ↦ (hC i u).trans (mul_le_mul_of_nonneg_right
          ((le_abs_self _).trans (Finset.single_le_sum (fun j _ ↦ abs_nonneg (C j))
            (Finset.mem_univ i))) (norm_nonneg _))
    _ = _ := Finset.mul_sum ..|>.symm

end TauCeti
