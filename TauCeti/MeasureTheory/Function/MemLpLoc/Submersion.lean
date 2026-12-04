/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.MeasureTheory.Function.MemLpLoc
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
import TauCeti.MeasureTheory.Function.MemLpLoc.ChangeOfVariables

/-!
# Local `Lᵖ` classes under submersions

Let `E₀` and `E` be finite-dimensional real normed spaces with additive Haar measures, `Ω ⊆ E`, and
`θ : E₀ → E` a `C¹` map on an open set `Ω₀ ⊆ E₀` with surjective derivative at every point of
`Ω₀` and `θ(Ω₀) ⊆ Ω`. Precomposition with `θ` maps the local `Lᵖ` class of `Ω` into that of `Ω₀`
(`TauCeti.MemLpLoc.comp_contDiffOn_of_surjective_fderiv`). A submersion need not be injective or
proper, and `E₀` and `E` may have different dimensions.

The proof first treats a surjective linear map `A` (`TauCeti.MemLpLoc.comp_surjective`): it is
the first coordinate of the linear equivalence `ContinuousLinearMap.linearCoord`, so the claim
follows from the first projection (`TauCeti.MemLpLoc.comp_fst`) and a linear change of variables
(`ContinuousLinearEquiv.memLpLoc_comp_right_iff`). Near each point a submersion is `A ∘ Ψ` for a
`C¹` map `Ψ` with invertible derivative (`ContDiffOn.exists_straightening_of_surjective_fderiv`),
which is a change of variables (`TauCeti.MemLpLoc.comp_contDiffOn_diffeo`), and membership is local
(`TauCeti.memLpLoc_iff_locally`).
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace TauCeti

variable {E₀ E F : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀] {μ₀ : Measure E₀} [μ₀.IsAddHaarMeasure]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] {p : ℝ≥0∞} {u : E → F}

/-- **Local `Lᵖ` pullback along a surjective linear map.** If `u` is locally `Lᵖ` on `Ω` and
`A : E₀ → E` is a surjective linear map, then `u ∘ A` is locally `Lᵖ` on `A⁻¹ Ω`. -/
theorem MemLpLoc.comp_surjective {Ω : Set E} (hu : MemLpLoc p Ω u μ) {A : E₀ →L[ℝ] E}
    (hA : Function.Surjective A) : MemLpLoc p (A ⁻¹' Ω) (u ∘ A) μ₀ := by
  have hp := hu.comp_fst (ν := (Measure.addHaar : Measure (A : E₀ →ₗ[ℝ] E).ker))
  have h := ((A.linearCoord hA).memLpLoc_comp_right_iff μ₀
    (μ.prod (Measure.addHaar : Measure (A : E₀ →ₗ[ℝ] E).ker))).2 hp
  convert h using 1
  · ext x
    simp
  · ext x
    simp

/-- **Local `Lᵖ` pullback by a `C¹` submersion.** If `u` is locally `Lᵖ` on `Ω` and `θ` is `C¹` on
an open set `Ω₀`, with surjective derivative at every point of `Ω₀`, and maps `Ω₀` into `Ω`, then
`u ∘ θ` is locally `Lᵖ` on `Ω₀`. -/
theorem MemLpLoc.comp_contDiffOn_of_surjective_fderiv {Ω : Set E} {Ω₀ : Opens E₀} {θ : E₀ → E}
    (hu : MemLpLoc p Ω u μ) (hθ : ContDiffOn ℝ 1 θ Ω₀)
    (hsurj : ∀ x ∈ (Ω₀ : Set E₀), Function.Surjective (fderiv ℝ θ x)) (hmaps : MapsTo θ Ω₀ Ω) :
    MemLpLoc p (Ω₀ : Set E₀) (fun x ↦ u (θ x)) μ₀ := by
  refine memLpLoc_iff_locally.2 fun x₀ hx₀ ↦ ?_
  obtain ⟨Ω₁, hΩ₁o, hx₀₁, hΩ₁, Ψ, hΨ, hdet, hAΨ⟩ :=
    hθ.exists_straightening_of_surjective_fderiv Ω₀.isOpen hx₀ (hsurj x₀ hx₀)
  refine ⟨Ω₁, mem_nhdsWithin_of_mem_nhds (hΩ₁o.mem_nhds hx₀₁), ?_⟩
  have hv := (hu.comp_surjective (μ₀ := μ₀) (hsurj x₀ hx₀)).comp_contDiffOn_diffeo hΩ₁o hΨ
    hdet subset_rfl fun x hx ↦ by simpa [hAΨ] using hmaps (hΩ₁ hx)
  simpa only [Function.comp_apply, hAΨ] using hv

end TauCeti
