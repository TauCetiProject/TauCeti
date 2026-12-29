/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.LinearAlgebra.Multilinear.Basis
import TauCeti.Analysis.Normed.Module.ContinuousInverse

/-!
# Splitting off the jet of a Schwartz function

Fix a point `x` of a finite-dimensional real normed space `E` and an order `N`. The derivatives of
order at most `N` at `x` of a Schwartz function `f : E → F` with values in a finite-dimensional
space `F` form its `N`-jet at `x`, a point of a finite-dimensional space depending continuously and
linearly on `f`. This file shows that the jet can be split off continuously: there is a continuous
linear map `P` on `𝓢(E, F)` such that `f - P f` is flat to order `N` at `x` (its derivatives of
order at most `N` vanish there) and `P f` depends only on the `N`-jet of `f`, vanishing when that
jet does (`SchwartzMap.exists_continuousLinearMap_iteratedFDeriv_sub_eq_zero`).

The map `P` is `σ ∘ J`, where `J` records the derivatives at `x` along tuples of basis vectors and
`σ` is a continuous pseudo-inverse of `J`, `J ∘ σ ∘ J = J`, which exists because `J` has finite
rank (`ContinuousLinearMap.hasGeneralizedInverse_of_finiteDimensional_range`).

Such a splitting reduces estimates for a functional bounded by Schwartz seminorms of order at most
`N` to functions flat to order `N` at `x`, up to a functional of finite rank that only sees the
jet. This is how the homogeneous Littlewood–Paley decomposition reconstructs every tempered
distribution modulo distributions with spectrum at the origin
(`TemperedDistribution.exists_tendsto_sum_homogeneousLittlewoodPaleyBlock_add`).
-/

public section

open scoped SchwartzMap LineDeriv

namespace SchwartzMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
  [SMulCommClass ℝ 𝕜 F] [FiniteDimensional 𝕜 F]

variable (𝕜) in
/-- **Splitting off the jet of a Schwartz function.** For a point `x` and an order `N` there is a
continuous linear map `P` on `𝓢(E, F)` such that `f - P f` is flat to order `N` at `x` for every
`f`, and `P f = 0` whenever `f` is. -/
theorem exists_continuousLinearMap_iteratedFDeriv_sub_eq_zero (x : E) (N : ℕ) :
    ∃ P : 𝓢(E, F) →L[𝕜] 𝓢(E, F),
      (∀ f : 𝓢(E, F), ∀ i ≤ N, iteratedFDeriv ℝ i (f - P f) x = 0) ∧
        ∀ f : 𝓢(E, F), (∀ i ≤ N, iteratedFDeriv ℝ i f x = 0) → P f = 0 := by
  let b := Module.finBasis ℝ E
  -- The derivatives at `x` along tuples of basis vectors, of order at most `N`.
  let J : 𝓢(E, F) →L[𝕜] (Σ n : Fin (N + 1), Fin n → Fin (Module.finrank ℝ E)) → F :=
    ContinuousLinearMap.pi fun i ↦ (BoundedContinuousFunction.evalCLM 𝕜 x).comp
      ((toBoundedContinuousFunctionCLM 𝕜 E F).comp
        (LineDeriv.iteratedLineDerivOpCLM 𝕜 𝓢(E, F) (b ∘ i.2)))
  have hJ (f : 𝓢(E, F)) (i) : J f i = iteratedFDeriv ℝ i.1 f x (b ∘ i.2) := by
    simp [J, toBoundedContinuousFunctionCLM_apply, iteratedLineDerivOp_eq_iteratedFDeriv]
  -- `J f` vanishes exactly when `f` is flat to order `N` at `x`.
  have hker (f : 𝓢(E, F)) : J f = 0 ↔ ∀ i ≤ N, iteratedFDeriv ℝ i f x = 0 := by
    refine ⟨fun h n hn ↦ ContinuousMultilinearMap.toMultilinearMap_injective
      (Module.Basis.ext_multilinear (fun _ ↦ b) fun v ↦ ?_), fun h ↦ funext fun i ↦ ?_⟩
    · simpa [hJ, Function.comp_def] using congr_fun h ⟨⟨n, Nat.lt_succ_of_le hn⟩, v⟩
    · simp [hJ, h i.1 (Nat.le_of_lt_succ i.1.isLt)]
  -- A continuous pseudo-inverse `σ` of the finite-rank map `J`, with `J ∘ σ ∘ J = J`.
  obtain ⟨σ, hσ⟩ := J.hasGeneralizedInverse_of_finiteDimensional_range
  refine ⟨σ ∘L J, fun f ↦ (hker _).1 ?_, fun f hf ↦ ?_⟩
  · rw [map_sub, sub_eq_zero]
    exact congr($hσ f).symm
  · rw [ContinuousLinearMap.comp_apply, (hker f).2 hf, map_zero]

end SchwartzMap
