/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.InformationTheory.Coding.Elementary.Basic

/-!
# The Euclidean tangent space of the probability simplex

The tangent space is the kernel of the coordinate sum, with the Euclidean structure induced
from the coordinate space. Its vectors are those of `TauCeti.singleParityCheckCode ℝ (Fin q)`.
-/

public noncomputable section

open Module

namespace TauCeti

/-- The sum-zero hyperplane with the Euclidean structure of the coordinate space. -/
def simplexTangent (q : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin q)) :=
  (singleParityCheckCode ℝ (Fin q)).comap (EuclideanSpace.equiv (Fin q) ℝ).toLinearMap

@[simp]
theorem mem_simplexTangent {q : ℕ} {z : EuclideanSpace ℝ (Fin q)} :
    z ∈ simplexTangent q ↔ ∑ i, z i = 0 :=
  mem_singleParityCheckCode ℝ (Fin q)

/-- The simplex tangent hyperplane has dimension `q - 1`. -/
theorem finrank_simplexTangent (q : ℕ) :
    finrank ℝ (simplexTangent q) = q - 1 := by
  rw [simplexTangent, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq,
    finrank_singleParityCheckCode, Fintype.card_fin]

end TauCeti
