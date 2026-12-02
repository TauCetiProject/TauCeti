/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.Submersion
public import TauCeti.Analysis.InnerProductSpace.ProdL2

/-!
# Pullback along the projection of a Euclidean product

Let `π : WithLp 2 (E × D) → E`, `π (x, y) = x`, be the projection of the Euclidean product of two
finite-dimensional real inner product spaces. Its derivative is `π` itself, with transpose
`η ↦ (η, 0)` (`WithLp.adjoint_fstL`), which is injective: the normal set of `π` is empty, so every
distribution `T` on an open set `Ω ⊆ E` pulls back along `π`, by integration over the fibres
(`Distribution.compCLMOfSubmersion`); with Lebesgue measures this is Hörmander's pullback
(`Distribution.pullback_eq_compCLMOfSubmersion`). This file computes the pullback in this case.

* The wave front set of `π^* T` consists of the covectors `((x, y), (ξ, 0))` over the domain with
  `(x, ξ) ∈ WF(T)`: the frequencies of `T` are kept and the frequencies along `D` vanish.
* For the point mass `δ_{x₀}`, the pullback `π^* δ_{x₀}` is the surface measure `δ(x - x₀)` of the
  affine subspace `{x₀} × D`, `φ ↦ ∫ φ (x₀, y) dy`, and its wave front set is the conormal set
  `{((x₀, y), (ξ, 0)) | ξ ≠ 0}` of that subspace.

On the plain product `E × D`, the pullback along the first projection is the tensor product with
the constant function `1` (`Distribution.compCLMOfSubmersion_fst`).

## Main results

* `Distribution.waveFrontSet_compCLMOfSubmersion_fstL`: `WF(π^* T)` consists of the covectors
  `((x, y), (ξ, 0))` with `(x, ξ) ∈ WF(T)`.
* `Distribution.compCLMOfSubmersion_fstL_delta_apply`: `π^* δ_{x₀}` pairs a test function `φ` with
  `∫ φ (x₀, y) dy`.
* `Distribution.waveFrontSet_compCLMOfSubmersion_fstL_delta`: `WF(π^* δ_{x₀})` consists of the
  covectors `((x₀, y), (ξ, 0))` with `ξ ≠ 0`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 8.2.4.
-/

public section

noncomputable section

open Function MeasureTheory Set TopologicalSpace TestFunction WithLp
open scoped Distributions ContDiff

namespace Distribution

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D]
  {Ω : Opens E} {W : Opens (WithLp 2 (E × D))}

/-- **The wave front set of a pullback along a projection.** The pullback of `T` along the
projection `π (x, y) = x` of the Euclidean product is singular exactly at the covectors
`((x, y), (ξ, 0))` over the domain with `(x, ξ) ∈ WF(T)`, since the transpose of `π` is
`η ↦ (η, 0)`. -/
theorem waveFrontSet_compCLMOfSubmersion_fstL (μ : Measure (WithLp 2 (E × D)))
    [μ.IsAddHaarMeasure] (ν : Measure E) [ν.IsAddHaarMeasure]
    {hf : ContDiffOn ℝ ∞ (fstL 2 ℝ E D) W} {hW : MapsTo (fstL 2 ℝ E D) W Ω}
    {hsurj : ∀ p ∈ W, Surjective (fderiv ℝ (fstL 2 ℝ E D) p)} (T : 𝓓'(Ω, ℂ)) :
    (compCLMOfSubmersion μ ν (fstL 2 ℝ E D) hf hW hsurj T).waveFrontSet =
      {q | q.1 ∈ W ∧ (q.1.fst, q.2.fst) ∈ T.waveFrontSet ∧ q.2.snd = 0} := by
  rw [waveFrontSet_compCLMOfSubmersion]
  ext ⟨p, ζ⟩
  simp only [TauCeti.mem_covectorPullback, ContinuousLinearMap.fderiv, adjoint_fstL,
    inlL2_apply, fstL_apply]
  refine and_congr_right fun _ ↦ ⟨?_, fun ⟨hT, hζ⟩ ↦ ⟨ζ.fst, hT, ?_⟩⟩
  · rintro ⟨η, hη, rfl⟩
    exact ⟨hη, rfl⟩
  · exact (WithLp.ext_iff 2).2 (Prod.ext rfl hζ.symm)

/-- **The pullback of a point mass along a projection** is the surface measure of a fibre: the
pullback of `δ_{x₀}` along the projection `π (x, y) = x` of the Euclidean product, with Lebesgue
measures, pairs a test function `φ` with `∫ φ (x₀, y) dy`. -/
theorem compCLMOfSubmersion_fstL_delta_apply (x₀ : E)
    {hf : ContDiffOn ℝ ∞ (fstL 2 ℝ E D) W} {hW : MapsTo (fstL 2 ℝ E D) W Ω}
    {hsurj : ∀ p ∈ W, Surjective (fderiv ℝ (fstL 2 ℝ E D) p)} (φ : 𝓓(W, ℝ)) :
    compCLMOfSubmersion volume volume (fstL 2 ℝ E D) hf hW hsurj (delta x₀ : 𝓓'(Ω, ℝ)) φ =
      ∫ y, φ (toLp 2 (x₀, y)) := by
  rw [compCLMOfSubmersion_apply, delta_apply,
    fiberIntegralCLM_apply_eq_integral_of_measurePreserving volume volume volume hf hW hsurj
      (prodContinuousLinearEquiv 2 ℝ E D).toHomeomorph
      (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod E D) (fun _ _ ↦ by simp)]
  simp

/-- **The wave front set of the pullback of a point mass along a projection.** The pullback of
`δ_{x₀}` along the projection `π (x, y) = x` of the Euclidean product is singular exactly at the
covectors `((x₀, y), (ξ, 0))` over the domain with `ξ ≠ 0`: the conormal set of the fibre
`{x₀} × D`. When `x₀ ∉ Ω` both sides are empty. -/
theorem waveFrontSet_compCLMOfSubmersion_fstL_delta (μ : Measure (WithLp 2 (E × D)))
    [μ.IsAddHaarMeasure] (ν : Measure E) [ν.IsAddHaarMeasure] (x₀ : E)
    {hf : ContDiffOn ℝ ∞ (fstL 2 ℝ E D) W} {hW : MapsTo (fstL 2 ℝ E D) W Ω}
    {hsurj : ∀ p ∈ W, Surjective (fderiv ℝ (fstL 2 ℝ E D) p)} :
    (compCLMOfSubmersion μ ν (fstL 2 ℝ E D) hf hW hsurj
        (mapCLM Complex.ofRealCLM (delta x₀ : 𝓓'(Ω, ℝ)))).waveFrontSet =
      {q | q.1 ∈ W ∧ q.1.fst = x₀ ∧ q.2.fst ≠ 0 ∧ q.2.snd = 0} := by
  by_cases hx₀ : x₀ ∈ Ω
  · rw [waveFrontSet_compCLMOfSubmersion_fstL, waveFrontSet_delta hx₀]
    ext
    simp [and_assoc]
  -- Otherwise `δ_{x₀}` vanishes on `Ω`, and no point of the domain lies over `x₀`.
  have h0 : (delta x₀ : 𝓓'(Ω, ℝ)) = 0 := by
    ext φ
    simpa using image_eq_zero_of_notMem_tsupport fun h ↦ hx₀ (φ.tsupport_subset h)
  rw [h0, map_zero, map_zero, waveFrontSet_zero]
  refine (eq_empty_of_forall_notMem fun q (hq : q.1 ∈ W ∧ q.1.fst = x₀ ∧ _) ↦ hx₀ ?_).symm
  simpa [hq.2.1] using hW hq.1

end Distribution
