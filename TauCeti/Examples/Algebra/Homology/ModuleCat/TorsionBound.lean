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

/-- The chain complex `ℤ^m → ℤ^m` in degrees `1` and `0` with differential the matrix `A`, and
zero terms above. -/
noncomputable def matrixComplex {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) :
    ChainComplex (ModuleCat ℤ) ℕ :=
  .mk' (.of ℤ (Fin m → ℤ)) (.of ℤ (Fin m → ℤ)) (ModuleCat.ofHom A.mulVecLin)
    fun _ ↦ ⟨.of ℤ PUnit, 0, Limits.zero_comp⟩

variable {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ)

/-- The term of `matrixComplex A` in degree `0` is `ℤ^m`. -/
noncomputable def matrixComplexXZero : (matrixComplex A).X 0 ≃ₗ[ℤ] (Fin m → ℤ) :=
  (eqToIso (ChainComplex.mk'_X_0 ..)).toLinearEquiv

/-- The term of `matrixComplex A` in degree `1` is `ℤ^m`. -/
noncomputable def matrixComplexXOne : (matrixComplex A).X 1 ≃ₗ[ℤ] (Fin m → ℤ) :=
  (eqToIso (ChainComplex.mk'_X_1 ..)).toLinearEquiv

/-- The differential of `matrixComplex A` from degree `1` to degree `0` is multiplication by `A`. -/
@[simp]
theorem matrixComplexXZero_d (v : Fin m → ℤ) :
    matrixComplexXZero A (((matrixComplex A).d 1 0).hom ((matrixComplexXOne A).symm v)) =
      A.mulVec v :=
  -- both equivalences are identities, since the terms of `ChainComplex.mk'` are the given modules
  congrArg (fun f ↦ f.hom v) (ChainComplex.mk'_d_1_0 _ _ (ModuleCat.ofHom A.mulVecLin)
    fun _ ↦ ⟨.of ℤ PUnit, 0, Limits.zero_comp⟩)

/-- The boundaries of `matrixComplex A` in degree `0` are the image of `A`. -/
theorem map_range_d_matrixComplex :
    (LinearMap.range ((matrixComplex A).d 1 0).hom).map
      (matrixComplexXZero A : (matrixComplex A).X 0 →ₗ[ℤ] Fin m → ℤ) =
        LinearMap.range A.mulVecLin := by
  rw [← LinearMap.range_comp, ← LinearEquiv.range_comp (matrixComplexXOne A).symm]
  exact congrArg LinearMap.range (LinearMap.ext (matrixComplexXZero_d A))

/-- If `det A ≠ 0`, the torsion subgroup of `H₀` of `matrixComplex A` has order `|det A|`. -/
theorem natCard_torsion_homology_matrixComplex (hA : A.det ≠ 0) :
    Nat.card (AddCommGroup.torsion ((matrixComplex A).homology 0)) = A.det.natAbs := by
  have e : (matrixComplex A).homology 0 ≃ₗ[ℤ] (Fin m → ℤ) ⧸ LinearMap.range A.mulVecLin :=
    (matrixComplex A).homologyEquivQuotOfOutgoingDEqZero (i := 1) (k := 0) (by simp) (by simp)
      (matrixComplexXZero A) ((matrixComplex A).shape 0 0 (by simp)) (map_range_d_matrixComplex A)
  have := A.finite_quotient_range_mulVecLin_of_det_ne_zero hA
  have : Finite ((matrixComplex A).homology 0) := .of_equiv _ e.symm.toEquiv
  rw [AddCommGroup.torsion_eq_top_iff.mpr isAddTorsion_of_finite, AddSubgroup.card_top,
    Nat.card_congr e.toEquiv, A.natCard_quotient_range_mulVecLin_eq_natAbs_det]

/-- Gabber's bound for `matrixComplex A`, in terms of the Euclidean norms of the columns of `A`. -/
theorem natCard_torsion_homology_matrixComplex_le {b : ℝ} (hb : 1 ≤ b)
    (hA : ∀ k, ‖WithLp.toLp 2 fun l ↦ (A l k : ℝ)‖ ≤ b) :
    (Nat.card (AddCommGroup.torsion ((matrixComplex A).homology 0)) : ℝ) ≤ b ^ m := by
  have h := (matrixComplex A).natCard_torsion_homology_le_pow (i := 1) (j := 0) (by simp)
    ((Pi.basisFun ℤ (Fin m)).map (matrixComplexXZero A).symm)
    ((Pi.basisFun ℤ (Fin m)).map (matrixComplexXOne A).symm) hb fun k ↦ by simpa using hA k
  simpa using h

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
