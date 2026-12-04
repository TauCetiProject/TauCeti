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

For a finite index type `ι`, the tangent space of the probability simplex on `ι` is the kernel
of the coordinate sum, with the Euclidean structure induced from the coordinate space. Its
vectors are those of `TauCeti.singleParityCheckCode ℝ ι`.
-/

public noncomputable section

open Module

namespace TauCeti

variable (ι : Type*) [Fintype ι]

/-- The sum-zero hyperplane with the Euclidean structure of the coordinate space. -/
def simplexTangent : Submodule ℝ (EuclideanSpace ℝ ι) :=
  (singleParityCheckCode ℝ ι).comap (EuclideanSpace.equiv ι ℝ).toLinearMap

variable {ι} in
@[simp]
theorem mem_simplexTangent {z : EuclideanSpace ℝ ι} :
    z ∈ simplexTangent ι ↔ ∑ i, z i = 0 :=
  mem_singleParityCheckCode ℝ ι

/-- The simplex tangent hyperplane has dimension one less than the number of coordinates. -/
theorem finrank_simplexTangent :
    finrank ℝ (simplexTangent ι) = Fintype.card ι - 1 := by
  rw [simplexTangent, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq,
    finrank_singleParityCheckCode]

variable {ι} in
/-- With at least three coordinates, the simplex tangent hyperplane has dimension at least two. -/
theorem two_le_finrank_simplexTangent (h : 3 ≤ Fintype.card ι) :
    2 ≤ finrank ℝ (simplexTangent ι) := by
  rw [finrank_simplexTangent]
  omega

end TauCeti
