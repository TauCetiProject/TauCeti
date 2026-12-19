/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.LinearEquiv
public import TauCeti.Analysis.Distribution.WaveFrontSet.Submersion
public import TauCeti.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Pullback of distributions along the projection of a Euclidean product

Let `E` and `D` be finite-dimensional real inner product spaces, and let
`π = WithLp.fstL 2 ℝ E D` be the projection `(x, y) ↦ x` of the Euclidean product
`WithLp 2 (E × D)`. It is a surjective linear map, hence a submersion, so every complex
distribution `T` on an open set `Ω ⊆ E` pulls back along `π` to a distribution `π^* T` on any open
`W ⊆ WithLp 2 (E × D)` with `π W ⊆ Ω` (`Distribution.compCLMOfSubmersion`).

The transpose of the derivative of `π` is the embedding `η ↦ (η, 0)` (`WithLp.adjoint_fstL`), which
is injective: the normal set `{(π p, η) | η ≠ 0, πᵀ η = 0}` of `π` is empty, and no condition on
`WF(T)` is needed. The wave front set of the pullback consists of the covectors `((x, y), (ξ, 0))`
over `W` with `(x, ξ) ∈ WF(T)` (`Distribution.waveFrontSet_compCLMOfSubmersion_fstL`).

With the volume measures, `π^* T` is the transport to `WithLp 2 (E × D)` of the pullback along the
projection `Prod.fst` of `E × D` (`Distribution.compCLMOfSubmersion_fstL_eq_transportCLM`). On a
product domain `Ω ×ˢ O`, the latter is the tensor product `T ⊗ 1`
(`Distribution.compCLMOfSubmersion_fst_eq_tensorProduct`).

## Example: the pullback of a point mass

For the projection `ℝ² → ℝ`, `(x, y) ↦ x`, the pullback of the point mass `δ₀` is the distribution
`δ(x) : φ ↦ ∫ φ (0, y) dy` carried by the line `x = 0`
(`Distribution.compCLMOfSubmersion_fstL_delta_apply`), and its wave front set consists of the
conormal covectors `((0, y), (ξ, 0))` with `ξ ≠ 0`
(`Distribution.waveFrontSet_compCLMOfSubmersion_fstL_delta`). The tangential covectors
`((0, y), (0, η))` do not occur.

## Main results

* `Distribution.waveFrontSet_compCLMOfSubmersion_fstL`: `WF(π^* T)` consists of the covectors
  `((x, y), (ξ, 0))` over `W` with `(x, ξ) ∈ WF(T)`.
* `Distribution.compCLMOfSubmersion_fstL_eq_transportCLM`: with the volume measures, `π^* T` is the
  transport of the pullback of `T` along `Prod.fst`.
* `Distribution.compCLMOfSubmersion_fstL_delta_apply`: `π^* δ_{x₀}` is `φ ↦ ∫ φ (x₀, y) dy`.
* `Distribution.waveFrontSet_compCLMOfSubmersion_fstL_delta`: the wave front set of `π^* δ_{x₀}` is
  the conormal set of the slice `{x₀} × D` (empty when `x₀ ∉ Ω`).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 8.2.4.
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set*, arXiv:1409.7662v2, Proposition 5.1.
-/

public section

noncomputable section

open Set TopologicalSpace TestFunction MeasureTheory WithLp
open scoped Distributions ContDiff InnerProduct

namespace Distribution

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D]
  {Ω : Opens E} {W : Opens (WithLp 2 (E × D))}

/-- **The wave front set of a pullback along the projection** `π (x, y) = x` of a Euclidean
product: the covectors of `WF(π^* T)` are the `((x, y), (ξ, 0))` over `W` with `(x, ξ) ∈ WF(T)`.
The transpose of the derivative of `π` is `η ↦ (η, 0)`, so the covectors of `T` pull back with zero
component along the fibres of `π`. -/
theorem waveFrontSet_compCLMOfSubmersion_fstL (μ : Measure (WithLp 2 (E × D)))
    [μ.IsAddHaarMeasure] (ν : Measure E) [ν.IsAddHaarMeasure]
    {hπ : ContDiffOn ℝ ∞ (fstL 2 ℝ E D) W} {hπΩ : MapsTo (fstL 2 ℝ E D) W Ω}
    {hπs : ∀ p ∈ W, Function.Surjective (fderiv ℝ (fstL 2 ℝ E D) p)} (T : 𝓓'(Ω, ℂ)) :
    (compCLMOfSubmersion μ ν (fstL 2 ℝ E D) hπ hπΩ hπs T).waveFrontSet =
      {q | q.1 ∈ W ∧ (q.1.fst, q.2.fst) ∈ T.waveFrontSet ∧ q.2.snd = 0} := by
  rw [waveFrontSet_compCLMOfSubmersion]
  ext ⟨p, ζ⟩
  simp only [TauCeti.mem_covectorPullback, ContinuousLinearMap.fderiv, adjoint_fstL, inlL2_apply,
    fstL_apply, mem_ofPred_eq]
  refine and_congr_right fun _ ↦ ⟨?_, fun h ↦ ⟨ζ.fst, h.1, ?_⟩⟩
  · rintro ⟨η, hη, rfl⟩
    simpa using hη
  · rw [WithLp.ext_iff]
    ext <;> simp [← h.2]

/-- **The pullback along the projection of a Euclidean product is a transported pullback.** With
the volume measures, pulling `T` back along `π (x, y) = x` on `WithLp 2 (E × D)` is transporting
to `WithLp 2 (E × D)` its pullback along the projection `Prod.fst` of `E × D`, taken with the
product measure. When `F = ℂ` and `V = Ω ×ˢ O`, the latter is the tensor product `T ⊗ 1`
(`Distribution.compCLMOfSubmersion_fst_eq_tensorProduct`). -/
theorem compCLMOfSubmersion_fstL_eq_transportCLM {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] {V : Opens (E × D)}
    (hWV : MapsTo (prodContinuousLinearEquiv 2 ℝ E D) W V)
    {hπ : ContDiffOn ℝ ∞ (fstL 2 ℝ E D) W} {hπΩ : MapsTo (fstL 2 ℝ E D) W Ω}
    {hπs : ∀ p ∈ W, Function.Surjective (fderiv ℝ (fstL 2 ℝ E D) p)}
    {hp : ContDiffOn ℝ ∞ (Prod.fst : E × D → E) V}
    {hpΩ : MapsTo Prod.fst (V : Set (E × D)) (Ω : Set E)}
    {hps : ∀ p ∈ V, Function.Surjective (fderiv ℝ (Prod.fst : E × D → E) p)} (T : 𝓓'(Ω, F)) :
    compCLMOfSubmersion volume volume (fstL 2 ℝ E D) hπ hπΩ hπs T =
      transportCLM (prodContinuousLinearEquiv 2 ℝ E D) hWV
        (compCLMOfSubmersion (volume.prod volume) volume Prod.fst hp hpΩ hps T) := by
  ext φ
  rw [compCLMOfSubmersion_apply, transportCLM_apply, compCLMOfSubmersion_apply]
  congr 1
  -- Both fibre integrals satisfy the defining identity of `π_♯ φ`, since `toLp` preserves volume.
  refine ((eq_fiberIntegralCLM_iff _ _ _ _ _).2 fun g hg _ _ ↦ ?_).symm
  rw [integral_fiberIntegralCLM_smul _ _ _ _ _ _ hg.continuous.continuousOn,
    ← (volume_preserving_toLp E D).integral_comp
      (MeasurableEquiv.toLp 2 (E × D)).measurableEmbedding, Measure.volume_eq_prod]
  simp [ContinuousLinearEquiv.transportTestFunction_apply]

/-- **Example: the pullback of a point mass along the projection of a Euclidean product.**
Pulling `δ_{x₀}` back along `π (x, y) = x` gives the distribution `φ ↦ ∫ φ (x₀, y) dy`, the
integral over the slice `{x₀} × D`. For `E = D = ℝ` and `x₀ = 0` this is the distribution `δ(x)` of
the line `x = 0` in `ℝ²`. -/
theorem compCLMOfSubmersion_fstL_delta_apply {hπ : ContDiffOn ℝ ∞ (fstL 2 ℝ E D) W}
    {hπΩ : MapsTo (fstL 2 ℝ E D) W Ω}
    {hπs : ∀ p ∈ W, Function.Surjective (fderiv ℝ (fstL 2 ℝ E D) p)} (x₀ : E)
    (φ : 𝓓(W, ℝ)) :
    compCLMOfSubmersion volume volume (fstL 2 ℝ E D) hπ hπΩ hπs (delta x₀ : 𝓓'(Ω, ℝ)) φ =
      ∫ y, φ (toLp 2 (x₀, y)) := by
  -- Transport to the projection of `E × D` on the open set `V = ofLp '' W`.
  set V : Opens (E × D) := ⟨prodContinuousLinearEquiv 2 ℝ E D '' W,
    (prodContinuousLinearEquiv 2 ℝ E D).toHomeomorph.isOpenMap _ W.isOpen⟩
  have hWV : MapsTo (prodContinuousLinearEquiv 2 ℝ E D) W V := mapsTo_image _ _
  have hpΩ : MapsTo Prod.fst (V : Set (E × D)) (Ω : Set E) := by
    rintro _ ⟨p, hp, rfl⟩
    exact hπΩ hp
  have hps (p : E × D) (_ : p ∈ V) : Function.Surjective (fderiv ℝ (Prod.fst : E × D → E) p) :=
    fun x ↦ ⟨(x, 0), by rw [fderiv_fst]; simp⟩
  rw [compCLMOfSubmersion_fstL_eq_transportCLM hWV (hp := contDiffOn_fst) (hpΩ := hpΩ)
    (hps := hps), transportCLM_apply, compCLMOfSubmersion_fst_delta_apply]
  simp [ContinuousLinearEquiv.transportTestFunction_apply]

/-- **Example: the wave front set of the pullback of a point mass along a projection.** The wave
front set of `π^* δ_{x₀}` for `π (x, y) = x` is the conormal set
`{((x₀, y), (ξ, 0)) | ξ ≠ 0}` of the slice `{x₀} × D`, over `W`. When `x₀ ∉ Ω` both sides are
empty. -/
theorem waveFrontSet_compCLMOfSubmersion_fstL_delta (μ : Measure (WithLp 2 (E × D)))
    [μ.IsAddHaarMeasure] (ν : Measure E) [ν.IsAddHaarMeasure] (x₀ : E)
    {hπ : ContDiffOn ℝ ∞ (fstL 2 ℝ E D) W} {hπΩ : MapsTo (fstL 2 ℝ E D) W Ω}
    {hπs : ∀ p ∈ W, Function.Surjective (fderiv ℝ (fstL 2 ℝ E D) p)} :
    (compCLMOfSubmersion μ ν (fstL 2 ℝ E D) hπ hπΩ hπs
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
  simpa [hq.2.1] using hπΩ hq.1

end Distribution
