/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.NumberTheory.Padics.PadicNumbers
import TauCeti.Analysis.Normed.Operator.GeneralizedInverse.Operators

/-!
# Checks for operators with a generalized inverse

* Every linear map `ℝᵐ → ℝⁿ` has a generalized inverse.
* So does every continuous linear map from `ℝᵐ` into the infinite-dimensional space `ℓ²(ℕ, ℝ)`,
  by `ContinuousLinearMap.hasGeneralizedInverse_of_finiteDimensional_domain`.
* Over the `p`-adic numbers, which are neither `ℝ` nor `ℂ`, every continuous linear map from a
  normed space into `ℚ_[p]ⁿ` has one, by
  `ContinuousLinearMap.hasGeneralizedInverse_of_finiteDimensional_codomain`.
-/

open ContinuousLinearMap

/-- Every linear map `ℝᵐ → ℝⁿ` has a generalized inverse. -/
example (m n : ℕ) (f : (Fin m → ℝ) →ₗ[ℝ] Fin n → ℝ) :
    (LinearMap.toContinuousLinearMap f).HasGeneralizedInverse :=
  hasGeneralizedInverse_of_finiteDimensional_domain _

/-- Every continuous linear map from `ℝᵐ` into `ℓ²(ℕ, ℝ)` has a generalized inverse. -/
example (m : ℕ) (T : (Fin m → ℝ) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) : T.HasGeneralizedInverse :=
  hasGeneralizedInverse_of_finiteDimensional_domain T

/-- Over `ℚ_[p]`, every continuous linear map from a normed space into `ℚ_[p]ⁿ` has a generalized
inverse. -/
example (p n : ℕ) [Fact p.Prime] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℚ_[p] E]
    (T : E →L[ℚ_[p]] Fin n → ℚ_[p]) : T.HasGeneralizedInverse :=
  hasGeneralizedInverse_of_finiteDimensional_codomain T
