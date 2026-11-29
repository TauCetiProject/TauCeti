/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The Euclidean tangent space of the probability simplex

The tangent space is the kernel of the coordinate sum, with the Euclidean structure induced
from the coordinate space.
-/

public noncomputable section

open Module

namespace TauCeti

/-- The sum-zero hyperplane with the Euclidean structure of the coordinate space. -/
def simplexTangent (q : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin q)) :=
  LinearMap.ker (∑ i : Fin q, (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap)

@[simp]
theorem mem_simplexTangent {q : ℕ} {z : EuclideanSpace ℝ (Fin q)} :
    z ∈ simplexTangent q ↔ ∑ i, z i = 0 := by
  simp [simplexTangent, LinearMap.sum_apply]

/-- The simplex tangent hyperplane has dimension `q - 1`. -/
theorem finrank_simplexTangent (q : ℕ) :
    finrank ℝ (simplexTangent q) = q - 1 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact Module.finrank_zero_of_subsingleton
  have hsum : (∑ i : Fin q, (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap) ≠ 0 := by
    intro h
    have := LinearMap.congr_fun h (EuclideanSpace.single ⟨0, hq⟩ (1 : ℝ))
    simp [LinearMap.sum_apply] at this
  have hr := Module.Dual.finrank_ker_add_one_of_ne_zero hsum
  rw [finrank_euclideanSpace, Fintype.card_fin] at hr
  exact Nat.eq_sub_of_add_eq hr

end TauCeti
