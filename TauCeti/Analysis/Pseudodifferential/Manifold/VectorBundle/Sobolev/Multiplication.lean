/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev
import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.Multiplication

/-!
# Multiplication by smooth families of functions on the Sobolev scale of a vector bundle

Let `M` be a manifold modelled on `ℝⁿ` and `E` a smooth complex vector bundle over `M` with
finite-dimensional model fibre `V`, with the Sobolev spaces `H^s(M; E)` of chart and frame data
(`TauCeti.sectionChartSobolevSpace`): chart cutoffs `ψᵢ` in charts `eᵢ` whose readings `ψᵢ ∘ eᵢ` on
`M` add up to `1`, and frame cutoffs `ρᵢ` equal to `1` on `eᵢ⁻¹(supp ψᵢ)`. Multiplication of
sections by a complex-valued smooth function `g` is a classical pseudodifferential operator of
order `0` (`TauCeti.smul_mem_sectionClassicalPseudodifferentialOperators`), so it extends to a
bounded operator `H^s(M; E) → H^q(M; E)` for `q ≤ s` (`TauCeti.sectionChartSobolevExtension`),
from the Sobolev spaces of such source data to those of any target data. This file shows that the
extension depends continuously on `g` in the operator norm, along families `g p` jointly smooth in
a parameter `p` of a real normed space and the point of `M`
(`TauCeti.continuous_sectionChartSobolevExtension_smul_id`). This is the bundle form of
`TauCeti.continuous_chartSobolevExtension_mulLeft`.

Such multiplications arise when the reference density of the `L²` pairing changes: for a nowhere
vanishing `g`, multiplication by `g` is a unitary from `L²(E, |g|² μ)` to `L²(E, μ)`, and its
continuity on the Sobolev scale along a family `g p` is what transports statements for a fixed
density to a family of densities.

## The argument

Write `Ψᵢ = ψᵢ ∘ eᵢ` for the chart cutoffs read on `M`, which add up to `1`, and let `ρᵢ` be the
frame cutoffs, equal to `1` where `Ψᵢ ≠ 0`. In the cut-off frames `ρᵢ tᵢ⁻¹ b_k`, with coefficients
`ρᵢ b_k*(tᵢ u)`, a section `u` satisfies `Ψᵢ u = ∑ₖ Ψᵢ ρᵢ b_k*(tᵢ u) · ρᵢ tᵢ⁻¹ b_k`
(`Bundle.Trivialization.smul_eq_sum_cutoffFrameCoeff_smul_cutoffFrameSection`), so

`g u = ∑ᵢ ∑ₖ (g Ψᵢ) ρᵢ b_k*(tᵢ u) · ρᵢ tᵢ⁻¹ b_k`.

Each term is the scalar multiplication by `g Ψᵢ` tensored with a cut-off frame. The functions
`g_p Ψᵢ` are again jointly smooth in `p` and the point of `M`, so the scalar multiplications are
continuous in `p` on the Sobolev scale of `M`, and tensoring with cut-off frames keeps them
continuous
(`TauCeti.continuous_sectionChartSobolevExtension_toSpanSingleton_comp_comp_cutoffFrameCoeff`).

## Main results

* `TauCeti.continuous_sectionChartSobolevExtension_smul_id`: for a family `g p` of complex-valued
  smooth functions jointly smooth in `p` and the point of `M`, the extensions
  `H^s(M; E) → H^q(M; E)`, `q ≤ s`, of the multiplications by `g p` depend continuously on `p` in
  the operator norm.
-/

public section

noncomputable section

open Bundle Set OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {κ ι ν μ : Type*} [Fintype κ] [Fintype ι] [Fintype ν] [Fintype μ]
  {e : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {t : κ → Trivialization V (π V E)}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet} {b : Module.Basis ι ℂ V}
  {e' : ν → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)} {t' : ν → Trivialization V (π V E)}
  [∀ j, MemTrivializationAtlas (t' j)] {χ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet} {b' : Module.Basis μ ℂ V}

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- Multiplication of sections by `g` is the sum over the charts `eᵢ` and the basis vectors `b_k` of
the multiplications of the frame coefficients `ρᵢ b_k*(tᵢ u)` by `g Ψᵢ`, tensored with the cut-off
frame sections `ρᵢ tᵢ⁻¹ b_k`, where `Ψᵢ = ψᵢ ∘ eᵢ` add up to `1` and `ρᵢ = 1` on `eᵢ⁻¹(supp ψᵢ)`. -/
private theorem smul_id_eq_sum (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    g • (LinearMap.id : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] _) =
      ∑ i, ∑ k, (LinearMap.toSpanSingleton _ _
          ((t i).cutoffFrameSection (ρ i) (hρ i) (b k))).restrictScalars ℂ ∘ₗ
        LinearMap.mulLeft ℂ (g * ContMDiffMap.ofReal ((e i).cutoffPullback (he i) (ψ i) 1)) ∘ₗ
          (t i).cutoffFrameCoeff (ρ i) (hρ i) (b.coord k).toContinuousLinearMap := by
  -- `ρᵢ = 1` wherever `Ψᵢ = ψᵢ ∘ eᵢ` does not vanish.
  have hΨρ (i : κ) (x : M) (hx : (e i).cutoffPullback (he i) (ψ i) 1 x ≠ 0) : ρ i x = 1 := by
    by_cases hxe : x ∈ (e i).source
    · rw [cutoffPullback_one_apply_of_mem (he i) _ hxe] at hx
      simpa [(e i).left_inv hxe] using hρψ i _ (subset_tsupport _ hx)
    · exact absurd (cutoffPullback_apply_of_notMem (he i) _ _ hxe) hx
  ext u x
  have hdec (i : κ) := congrArg (fun w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ ↦ g • w)
    ((t i).smul_eq_sum_cutoffFrameCoeff_smul_cutoffFrameSection (ρ i) (hρ i) _ (hΨρ i) b u)
  have hsum : (∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x : ℂ) = 1 := by
    rw [← Complex.ofReal_sum, hψ x, Complex.ofReal_one]
  -- `g u = ∑ᵢ g (Ψᵢ u)`, and each `g (Ψᵢ u)` is expanded in the cut-off frames of `tᵢ`.
  have hgu : (g • u) x = ∑ i, (g • (ContMDiffMap.ofReal
      ((e i).cutoffPullback (he i) (ψ i) 1) • u)) x := by
    simp only [ContMDiffSection.smul_apply_of_normedAlgebra, ContMDiffMap.ofReal_apply,
      ← Finset.smul_sum, ← Finset.sum_smul, hsum, one_smul]
  simp only [LinearMap.smul_apply, LinearMap.id_apply, hgu, hdec, LinearMap.sum_apply,
    ContMDiffSection.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, LinearMap.toSpanSingleton_apply, LinearMap.mulLeft_apply,
    Finset.smul_sum, ContMDiffSection.smul_apply_of_normedAlgebra, mul_smul]

/-- **Multiplication by a smooth family of functions is continuous on the Sobolev scale of a
bundle.** Let `g p` be complex-valued smooth functions on `M`, depending on a parameter `p` of a
real normed space, jointly smooth in `p` and the point of `M`. For source chart and frame data for
`E` whose chart cutoffs `ψᵢ ∘ eᵢ` add up to `1` and whose frame cutoffs `ρᵢ` equal `1` on
`eᵢ⁻¹(supp ψᵢ)`, and for any target chart and frame data, the extensions
`H^s(M; E) → H^q(M; E)`, `q ≤ s`, of the multiplications of sections by `g p` depend continuously
on `p` in the operator norm. -/
theorem continuous_sectionChartSobolevExtension_smul_id {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {g : P → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hg : ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞
      fun q : P × M ↦ g q.1 q.2)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) {s q : ℝ} (hq : q ≤ s) :
    Continuous fun p ↦ sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b'
      (g p • LinearMap.id) s q := by
  have hq' : q ≤ s - 0 := by rwa [sub_zero]
  have hmem (p : P) (i : κ) (k : ι) :=
    toSpanSingleton_comp_comp_cutoffFrameCoeff_mem_sectionClassicalPseudodifferentialOperators
    (mulLeft_mem_classicalPseudodifferentialOperators
      (g p * ContMDiffMap.ofReal ((e i).cutoffPullback (he i) (ψ i) 1))) (t i) (ρ i) (hρ i)
    (b.coord k).toContinuousLinearMap ((t i).cutoffFrameSection (ρ i) (hρ i) (b k))
  simp_rw [smul_id_eq_sum (t := t) (hρ := hρ) (b := b) hψ hρψ]
  simp_rw [sectionChartSobolevExtension_sum_of_mem _
    (fun i _ ↦ Submodule.sum_mem _ fun k _ ↦ hmem _ i k) hψ hρψ hq',
    sectionChartSobolevExtension_sum_of_mem _ (fun k _ ↦ hmem _ _ k) hψ hρψ hq']
  refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun k _ ↦ ?_
  -- The family `g_p Ψᵢ` is jointly smooth, so its scalar multiplications are continuous.
  have hgΨ : ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞
      fun q : P × M ↦ (g q.1 * ContMDiffMap.ofReal ((e i).cutoffPullback (he i) (ψ i) 1)) q.2 :=
    hg.mul ((ContMDiffMap.ofReal ((e i).cutoffPullback (he i) (ψ i) 1)).contMDiff.comp
      contMDiff_snd)
  exact continuous_sectionChartSobolevExtension_toSpanSingleton_comp_comp_cutoffFrameCoeff
    (hc := he) (φ₀ := ψ) (hc' := he) (φ₁ := ψ) hψ hρψ hψ hψ
    (fun p ↦ mulLeft_mem_classicalPseudodifferentialOperators _) hq'
    (continuous_chartSobolevExtension_mulLeft hgΨ hψ hq) (t i) (ρ i) (hρ i)
    (b.coord k).toContinuousLinearMap ((t i).cutoffFrameSection (ρ i) (hρ i) (b k))

end TauCeti
