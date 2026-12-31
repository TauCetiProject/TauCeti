/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Primitive.Basic
public import TauCeti.Analysis.Convex.Exposed.LowerFace
import TauCeti.Geometry.Toric.Algebraic.Lattice.Basic
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Uniqueness of primitive integer normals

A set of codimension one in `K → ℝ` lies in at most one hyperplane, so an integer vector `ν` whose
weight `y ↦ ∑ᵢ νᵢ yᵢ` is constant on the set is determined up to a scalar. If `ν` is moreover
primitive, it is determined up to sign.

## Main results

* `TauCeti.IsPrimitive.eq_or_eq_neg_of_forall_sum_mul_eq`: a primitive normal of a set of
  codimension one is unique up to sign.
-/

public section

open Module

namespace TauCeti

variable {K : Type*} [Fintype K]

/-- **Primitive normals are unique up to sign.** If the weights for two primitive vectors `ν` and
`ν'` are constant on a set of codimension one, then `ν' = ν` or `ν' = -ν`. -/
theorem IsPrimitive.eq_or_eq_neg_of_forall_sum_mul_eq {ν ν' : K → ℤ} (hν : IsPrimitive ν)
    (hν' : IsPrimitive ν') {F : Set (K → ℝ)}
    (hF : finrank ℝ (vectorSpan ℝ F) + 1 = Fintype.card K) {c c' : ℝ}
    (hc : ∀ y ∈ F, ∑ i, (ν i : ℝ) * y i = c) (hc' : ∀ y ∈ F, ∑ i, (ν' i : ℝ) * y i = c') :
    ν' = ν ∨ ν' = -ν := by
  classical
  have hker := (ker_negWeight_eq_vectorSpan hν.ne_zero hF hc).trans
    (ker_negWeight_eq_vectorSpan hν'.ne_zero hF hc').symm
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 <|
    Module.Dual.mem_span_singleton_of_ker_le_ker hker.le
  have hcoord (i : K) : (ν' i : ℝ) = t * ν i := by
    have := LinearMap.congr_fun ht (Pi.single i 1)
    simpa [Pi.single_apply, eq_comm] using this
  have hlat := Toric.isIntegralLattice_intCast_compLeft K
  rcases le_total 0 t with h | h
  · exact .inl <| hlat.eq_of_isPrimitive_of_eq_smul hν hν' h <| by ext i; simp [hcoord]
  · exact .inr <| hlat.eq_of_isPrimitive_of_eq_smul hν.neg hν' (neg_nonneg.2 h) <| by
      ext i; simp [hcoord]

end TauCeti
