/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Geometric.Gram
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.DynkinType
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# The geometric Gram matrix of a generalized Cartan matrix

For a pair of nodes with equal weighted Cartan entries and nonnegative first
weight, the rescaling identity holds if the nodes coincide or their Cartan
product is less than four.

Every finite-type Cartan matrix gives a positive definite geometric Gram matrix.
For a positive rational symmetrizer with weights `d i`, scaling each unit root by
`√(d i)` takes twice the geometric Gram matrix to the symmetrized Cartan matrix
over the reals. This gives the Dynkin cases of Davis, *The Geometry and Topology
of Coxeter Groups*, Lemma C.2.1.
-/

public section

open Real Matrix

namespace TauCeti

/-- For Cartan products zero through three, twice the cosine of the Coxeter angle
is the square root of the product. -/
theorem two_mul_cos_pi_div_coxeterOrder {c : ℤ} (hc : c ∈ ({0, 1, 2, 3} : Set ℤ)) :
    2 * cos (π / coxeterOrder c) = √(c : ℝ) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl <;>
    norm_num [cos_pi_div_three, cos_pi_div_four, cos_pi_div_six] <;> ring

end TauCeti

variable {B : Type*} [DecidableEq B] {A : Matrix B B ℤ}

open TauCeti in
/-- For a generalized Cartan matrix, rescaling twice the Gram entry gives the
common weighted Cartan entry when the nodes coincide or their product is below
four. Only the first weight needs to be nonnegative. -/
theorem Matrix.IsGeneralizedCartan.mul_geometricGram_eq (hA : A.IsGeneralizedCartan) (i j : B)
    (hm : i ≠ j → A i j * A j i < 4) {a b : ℝ} (ha : 0 ≤ a) (hs : b * A j i = a * A i j) :
    √a * √b * (2 * (coxeterMatrixOfGeneralizedCartanMatrix A).geometricGram i j) =
      a * A i j := by
  obtain rfl | hij := eq_or_ne i j
  · have hb : b = a := by simpa [hA.diag] using hs
    simp [hA.diag, hb, Real.mul_self_sqrt ha]
  have hle : (A i j : ℝ) ≤ 0 := by
    exact_mod_cast hA.offDiag_nonpos _ _ hij
  have hprod := hA.mul_nonneg_of_ne i j
  have hmem := mem_zero_one_two_three_iff.mpr ⟨hprod, hm hij⟩
  rw [CoxeterMatrix.geometricGram_apply,
    coxeterMatrixOfGeneralizedCartanMatrix_apply_of_lt_four A hij (hm hij),
    mul_neg, two_mul_cos_pi_div_coxeterOrder hmem,
    Int.cast_mul, mul_neg, ← Real.sqrt_mul ha,
    ← Real.sqrt_mul' _ (by exact_mod_cast hprod)]
  have he : a * b * (A i j * (A j i : ℝ)) =
      (a * A i j) ^ 2 := by
    linear_combination a * A i j * hs
  rw [he, Real.sqrt_sq_eq_abs, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hle), neg_neg]

namespace TauCeti

namespace IsFiniteType

/-- In finite type every pair of nodes satisfies the product condition for rescaling. -/
theorem mul_geometricGram_eq (h : IsFiniteType A) (i j : B) {a b : ℝ} (ha : 0 ≤ a)
    (hs : b * A j i = a * A i j) :
    √a * √b * (2 * (coxeterMatrixOfGeneralizedCartanMatrix A).geometricGram i j) =
      a * A i j :=
  h.isGeneralizedCartan.mul_geometricGram_eq i j
    (fun hij ↦ (mem_zero_one_two_three_iff.mp (h.apply_mul_apply_mem_of_ne hij)).2) ha hs

/-- The geometric Gram matrix associated to a finite-type Cartan matrix is positive definite. -/
theorem posDef_geometricGram (h : IsFiniteType A) :
    (coxeterMatrixOfGeneralizedCartanMatrix A).geometricGram.PosDef := by
  have := h.finite
  obtain ⟨d, hd, hp⟩ := h.exists_symmetrizer
  have hpd := (TauCeti.Matrix.posDef_map_ratCast_iff (K := ℝ)).mpr hp
  have hpos (i) : 0 < (d i : ℝ) := by exact_mod_cast hd i
  refine (Matrix.posDef_iff_of_apply_eq_mul_mul_conj
    (d := fun i ↦ √(d i : ℝ)) (by norm_num : (0 : ℝ) < 2)
    (fun i ↦ (Real.sqrt_pos.mpr (hpos i)).ne') ?_).mp hpd
  intro i j
  have hs : (d j : ℝ) * A j i = (d i : ℝ) * A i j := by
    exact_mod_cast IsFiniteType.symmetrization_apply_comm hp i j
  simp only [Matrix.map_apply, Matrix.of_apply, Rat.cast_mul, Rat.cast_intCast,
    RCLike.ofReal_real_eq_id, id_eq, conj_trivial]
  linear_combination (h.mul_geometricGram_eq i j (hpos i).le hs).symm

end IsFiniteType

namespace DynkinType

/-- The geometric Gram matrix of a Dynkin type is positive definite, even
outside the irreducible parameter ranges. -/
theorem posDef_geometricGram (t : DynkinType) : t.coxeterMatrix.geometricGram.PosDef := by
  rw [coxeterMatrix_eq_coxeterMatrixOfGeneralizedCartanMatrix]
  exact t.isFiniteType_cartanMatrix.posDef_geometricGram

end DynkinType

end TauCeti
