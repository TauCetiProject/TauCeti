/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.NumberTheory.Padics.PadicNumbers
import TauCeti.Analysis.Normed.Operator.GeneralizedInverse.Operators
import TauCeti.Examples.Analysis.Normed.Lp.Diagonal.HarmonicDiagonal

/-!
# Checks for operators with a generalized inverse

* Every linear map `ℝᵐ → ℝⁿ` has a generalized inverse.
* So does every continuous linear map from `ℝᵐ` into the infinite-dimensional space `ℓ²(ℕ, ℝ)`,
  by `ContinuousLinearMap.hasGeneralizedInverse_of_finiteDimensional_range`.
* Over the `p`-adic numbers, which are neither `ℝ` nor `ℂ`, every continuous linear map from a
  normed space into `ℚ_[p]ⁿ` has one, by
  `ContinuousLinearMap.hasGeneralizedInverse_of_finiteDimensional_codomain`.
* The diagonal operator `j = diag(1/(n + 1))` of `ℓ²(ℕ, 𝕜)`
  (`TauCeti.Examples.HarmonicDiagonal.j`) has non-closed range, so by the Hilbert-space criterion
  `ContinuousLinearMap.hasGeneralizedInverse_iff_isClosed_range` it has no generalized inverse,
  consistently with `TauCeti.Examples.HarmonicDiagonal.not_hasGeneralizedInverse_j`.
-/

open ContinuousLinearMap

/-- Every linear map `ℝᵐ → ℝⁿ` has a generalized inverse. -/
example (m n : ℕ) (f : (Fin m → ℝ) →ₗ[ℝ] Fin n → ℝ) :
    (LinearMap.toContinuousLinearMap f).HasGeneralizedInverse :=
  hasGeneralizedInverse_of_finiteDimensional_range _

/-- Every continuous linear map from `ℝᵐ` into `ℓ²(ℕ, ℝ)` has a generalized inverse. -/
example (m : ℕ) (T : (Fin m → ℝ) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) : T.HasGeneralizedInverse :=
  hasGeneralizedInverse_of_finiteDimensional_range T

/-- Over `ℚ_[p]`, every continuous linear map from a normed space into `ℚ_[p]ⁿ` has a generalized
inverse. -/
example (p n : ℕ) [Fact p.Prime] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℚ_[p] E]
    (T : E →L[ℚ_[p]] Fin n → ℚ_[p]) : T.HasGeneralizedInverse :=
  hasGeneralizedInverse_of_finiteDimensional_codomain T

open TauCeti.Examples.HarmonicDiagonal in
/-- The diagonal operator `j = diag(1/(n + 1))` of `ℓ²(ℕ, 𝕜)` has non-closed range, so by the
Hilbert-space criterion it has no generalized inverse. -/
example {𝕜 : Type*} [RCLike 𝕜] : ¬ (j 𝕜).HasGeneralizedInverse :=
  hasGeneralizedInverse_iff_isClosed_range.not.mpr not_isClosed_range_j
