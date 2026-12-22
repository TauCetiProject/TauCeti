/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.TorsionBound
import TauCeti.Algebra.Homology.ModuleCat.HomologyOfDEqZero
import TauCeti.LinearAlgebra.FreeModule.Int

/-!
# Checks for Gabber's bound on the torsion of homology

For a square integer matrix `A` of size `m`, let `matrixComplex A` be the chain complex
`ℤ^m → ℤ^m` in degrees `1` and `0` with differential `A`. If `det A ≠ 0`, then `H₀` is finite of
order `|det A|`. Two such complexes attain the bound of
`HomologicalComplex.natCard_torsion_homology_le_pow`:

* multiplication by `b ≥ 1` on `ℤ`: the one boundary has norm `b`, and `H₀` has order `b`;
* the matrix with columns `(2, 1)` and `(-1, 2)`: both boundaries have Euclidean norm `√5`, and
  `H₀` has order `5 = (√5) ^ 2`. The coordinates of the boundaries have absolute value at most `2`,
  and `2 ^ 2 < 5`, so the Euclidean norm in the bound cannot be replaced by the largest coordinate.
-/

public section

open CategoryTheory Module

namespace TauCeti.Examples.TorsionBound

/-- The ranks of the terms of `matrixComplex`: `m` in degrees `0` and `1`, and `0` above. -/
private def rank (m : ℕ) : ℕ → ℕ
  | 0 | 1 => m
  | _ + 2 => 0

/-- The differentials of `matrixComplex`: the matrix `A` from degree `1` to degree `0`, and `0`
otherwise. -/
private noncomputable def differential {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) :
    ∀ i j, (Fin (rank m i) → ℤ) →ₗ[ℤ] (Fin (rank m j) → ℤ)
  | 1, 0 => A.mulVecLin
  | _, _ => 0

/-- The chain complex `ℤ^m → ℤ^m` in degrees `1` and `0` with differential the matrix `A`. -/
noncomputable def matrixComplex {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) :
    ChainComplex (ModuleCat ℤ) ℕ where
  X i := .of ℤ (Fin (rank m i) → ℤ)
  d i j := ModuleCat.ofHom (differential A i j)
  shape i j h := by
    match i, j with
    | 1, 0 => exact absurd rfl h
    | 0, _ | 1, _ + 1 | _ + 2, _ => rfl
  d_comp_d' i j k hij hjk := by
    match i, j, k with
    | _, 1, 0 =>
      obtain rfl : _ = 2 := hij.symm
      exact Limits.zero_comp
    | _, 0, _ | _, 1, _ + 1 | _, _ + 2, _ => exact Limits.comp_zero

variable {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ)

/-- If `det A ≠ 0`, the torsion subgroup of `H₀` of `matrixComplex A` has order `|det A|`. -/
theorem natCard_torsion_homology_matrixComplex (hA : A.det ≠ 0) :
    Nat.card (AddCommGroup.torsion ((matrixComplex A).homology 0)) = A.det.natAbs := by
  have e : (matrixComplex A).homology 0 ≃ₗ[ℤ] (Fin m → ℤ) ⧸ LinearMap.range A.mulVecLin :=
    (matrixComplex A).homologyLinearEquivQuotOfOutgoingDEqZero (i := 1) (k := 0) (by simp) (by simp)
      rfl
  have := A.finite_quotient_range_mulVecLin_of_det_ne_zero hA
  have : Finite ((matrixComplex A).homology 0) := .of_equiv _ e.symm.toEquiv
  rw [AddCommGroup.torsion_eq_top_iff.mpr isAddTorsion_of_finite, AddSubgroup.card_top,
    Nat.card_congr e.toEquiv, A.natCard_quotient_range_mulVecLin_eq_natAbs_det]

/-- Gabber's bound for `matrixComplex A`, in terms of the Euclidean norms of the columns of `A`. -/
theorem natCard_torsion_homology_matrixComplex_le {b : ℝ} (hb : 1 ≤ b)
    (hA : ∀ k, ‖WithLp.toLp 2 fun l ↦ (A l k : ℝ)‖ ≤ b) :
    (Nat.card (AddCommGroup.torsion ((matrixComplex A).homology 0)) : ℝ) ≤ b ^ m := by
  have h := (matrixComplex A).natCard_torsion_homology_le_pow (i := 1) (j := 0) (by simp)
    (Pi.basisFun ℤ (Fin m)) (Pi.basisFun ℤ (Fin m)) hb fun k ↦ ?_
  · simpa using h
  · have hcol (l : Fin m) : (Pi.basisFun ℤ (Fin m)).repr
        (((matrixComplex A).d 1 0).hom (Pi.basisFun ℤ (Fin m) k)) l = A l k := by
      refine (Pi.basisFun_repr _ _ _ _).trans ?_
      rw [Pi.basisFun_apply]
      exact congrFun (A.mulVec_single_one k) l
    exact (congrArg (fun v : Fin m → ℝ ↦ ‖WithLp.toLp 2 v‖)
      (funext fun l ↦ congrArg Int.cast (hcol l))).trans_le (hA k)

/-- Multiplication by `b ≥ 1` on `ℤ` attains the bound: `H₀` has order `b`, which is the norm of
the one boundary. -/
theorem natCard_torsion_homology_mul (b : ℕ) (hb : 1 ≤ b) :
    Nat.card (AddCommGroup.torsion ((matrixComplex !![(b : ℤ)]).homology 0)) = b ∧
      ∀ k, ‖WithLp.toLp 2 fun l ↦ ((!![(b : ℤ)] l k : ℤ) : ℝ)‖ = b := by
  refine ⟨?_, fun k ↦ ?_⟩
  · rw [natCard_torsion_homology_matrixComplex _ (by simp; omega)]
    simp
  · fin_cases k
    simp [EuclideanSpace.norm_eq]

/-- The matrix with columns `(2, 1)` and `(-1, 2)` attains the bound: both columns have Euclidean
norm `√5`, and `H₀` has order `5 = (√5) ^ 2`. Its entries have absolute value at most `2`, and
`2 ^ 2 < 5`. -/
theorem natCard_torsion_homology_two_by_two :
    Nat.card (AddCommGroup.torsion ((matrixComplex !![2, -1; 1, 2]).homology 0)) = 5 ∧
      (∀ k, ‖WithLp.toLp 2 fun l ↦ ((!![2, -1; 1, 2] l k : ℤ) : ℝ)‖ = √5) ∧ (√5) ^ 2 = (5 : ℝ) ∧
      ∀ l k, |(!![2, -1; 1, 2] l k : ℤ)| ≤ 2 := by
  refine ⟨?_, fun k ↦ ?_, Real.sq_sqrt (by norm_num), by decide⟩
  · rw [natCard_torsion_homology_matrixComplex _ (by simp [Matrix.det_fin_two])]
    simp [Matrix.det_fin_two]
  · fin_cases k <;> simp [EuclideanSpace.norm_eq] <;> norm_num

end TauCeti.Examples.TorsionBound
