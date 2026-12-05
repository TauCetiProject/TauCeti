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

variable {ι} in
/-- Two sum-zero vectors with the same coordinate differences are equal. -/
theorem simplexTangent.ext_of_sub {z w : simplexTangent ι}
    (h : ∀ i j, z.val j - z.val i = w.val j - w.val i) : z = w := by
  have hz := mem_simplexTangent.1 z.property
  have hw := mem_simplexTangent.1 w.property
  ext k
  have : Nonempty ι := ⟨k⟩
  have hsum : ∑ l, (z.val l - w.val l) = 0 := by
    rw [Finset.sum_sub_distrib, hz, hw, sub_zero]
  have hconst (l : ι) : z.val l - w.val l = z.val k - w.val k := by
    linarith [h k l]
  rw [Finset.sum_congr rfl fun l _ => hconst l, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hsum
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  linarith [(mul_eq_zero.1 hsum).resolve_left hcard]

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

variable {ι} in
/-- A nonzero tangent vector of the simplex has a coordinate strictly below its maximal
coordinate: its coordinates sum to zero, so they are not all equal. -/
theorem simplexTangent.exists_val_lt_of_ne_zero {d : simplexTangent ι} (hd : d ≠ 0) {i : ι}
    (hi : ∀ j, d.val j ≤ d.val i) : ∃ j, d.val j < d.val i := by
  by_contra! h
  have hc : ∀ k, d.val k = d.val i := fun k => le_antisymm (hi k) (h k)
  have hsum := mem_simplexTangent.1 d.property
  simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨i⟩).ne'
  have hdi : d.val i = 0 := (mul_eq_zero.1 hsum).resolve_left hcard
  exact hd (Subtype.ext (PiLp.ext fun k => by simp [hc k, hdi]))

end TauCeti
