/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Determinant
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.GroupLikeLine
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.MatrixCoefficient
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.LinearlyReductive.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Finite.LinearlyReductive

/-!
# Tensor powers and determinants generate the representations of `GLₙ`

Let `V` be the standard representation of `GLₙ` over a field, and `D_a` the line on which `GLₙ` acts
by `det ^ a`, `a ∈ ℤ`. Every finite-dimensional representation of `GLₙ` is a quotient of a
subrepresentation of a finite direct sum of representations `V^⊗m ⊗ D_a`. For the proof, the matrix
coefficients of these representations are the products of `m` entries of the generic matrix with
`det ^ a`, and they span the coordinate algebra.

In characteristic zero every representation is completely reducible, so every finite-dimensional
representation is a direct summand of such a sum.

## References

* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §3.5.
-/

public section

open CategoryTheory MonoidalCategory Limits

namespace TauCeti.GeneralLinear

universe u

variable (K : Type u) [Field K] (n : ℕ)

attribute [local instance] standardComodule

/-- The standard representation of `GLₙ`. -/
local notation "V" => FGComoduleCat.of (R := K) (C := coordinateHopfAlgebra K n) (Fin n → K)

/-- The representation `V^⊗m ⊗ det ^ a` of `GLₙ`, for the standard representation `V`. -/
@[expose]
noncomputable def tensorPowDet (p : ℕ × ℤ) :
    FGComoduleCat.{u, u, u} K (coordinateHopfAlgebra K n) :=
  tensorPow (FGComoduleCat.of (Fin n → K)) p.1 ⊗
    FGComoduleCat.line (determinantGroupLike K n ^ p.2)

/-- The span of the matrix coefficients of the representations `V^⊗m ⊗ det ^ a`. -/
private noncomputable def coefficientSpan : Submodule K (coordinateHopfAlgebra K n) :=
  ⨆ p : ℕ × ℤ, Comodule.matrixCoefficientSubmodule (R := K) (C := coordinateHopfAlgebra K n)
    (M := tensorPowDet K n p)

private theorem matrixCoefficientSubmodule_tensorPowDet (p : ℕ × ℤ) :
    Comodule.matrixCoefficientSubmodule (R := K) (C := coordinateHopfAlgebra K n)
        (M := tensorPowDet K n p) =
      Comodule.matrixCoefficientSubmodule (R := K) (C := coordinateHopfAlgebra K n)
          (M := ↥(tensorPow V p.1)) *
        Submodule.span K
          {((determinantGroupLike K n ^ p.2 : GroupLike K (coordinateHopfAlgebra K n)) :
            coordinateHopfAlgebra K n)} := by
  rw [tensorPowDet, FGComoduleCat.matrixCoefficientSubmodule_tensorObj,
    FGComoduleCat.matrixCoefficientSubmodule_line]

private theorem mul_mem_coefficientSpan {x y : coordinateHopfAlgebra K n}
    (hx : x ∈ coefficientSpan K n) (hy : y ∈ coefficientSpan K n) :
    x * y ∈ coefficientSpan K n := by
  have h : coefficientSpan K n * coefficientSpan K n ≤ coefficientSpan K n := by
    rw [coefficientSpan, Submodule.iSup_mul]
    refine iSup_le fun p => ?_
    rw [Submodule.mul_iSup]
    refine iSup_le fun q => ?_
    refine le_trans (le_of_eq ?_) (le_iSup _ (q.1 + p.1, p.2 + q.2))
    rw [matrixCoefficientSubmodule_tensorPowDet, matrixCoefficientSubmodule_tensorPowDet,
      matrixCoefficientSubmodule_tensorPowDet, mul_mul_mul_comm,
      FGComoduleCat.mul_matrixCoefficientSubmodule_tensorPow, Submodule.span_mul_span,
      Set.singleton_mul_singleton, ← GroupLike.val_mul, zpow_add]
  exact h (Submodule.mul_mem_mul hx hy)

private theorem mem_coefficientSpan (p : ℕ × ℤ) {x y : coordinateHopfAlgebra K n}
    (hx : x ∈ Comodule.matrixCoefficientSubmodule (R := K) (C := coordinateHopfAlgebra K n)
      (M := ↥(tensorPow V p.1)))
    (hy : y = ((determinantGroupLike K n ^ p.2 : GroupLike K (coordinateHopfAlgebra K n)) :
      coordinateHopfAlgebra K n)) : x * y ∈ coefficientSpan K n := by
  refine (le_iSup _ p : _ ≤ coefficientSpan K n) ?_
  rw [matrixCoefficientSubmodule_tensorPowDet]
  exact Submodule.mul_mem_mul hx (hy ▸ Submodule.mem_span_singleton_self _)

private theorem one_mem_matrixCoefficientSubmodule_tensorPow_zero :
    (1 : coordinateHopfAlgebra K n) ∈ Comodule.matrixCoefficientSubmodule (R := K)
      (C := coordinateHopfAlgebra K n) (M := ↥(tensorPow V 0)) := by
  have h : ∀ M : FGComoduleCat.{u, u, u} K (coordinateHopfAlgebra K n), M = 𝟙_ _ →
      (1 : coordinateHopfAlgebra K n) ∈ Comodule.matrixCoefficientSubmodule (R := K)
        (C := coordinateHopfAlgebra K n) (M := M) := by
    rintro _ rfl
    rw [FGComoduleCat.matrixCoefficientSubmodule_tensorUnit]
    exact Submodule.mem_span_singleton_self 1
  exact h _ (tensorPow_zero V)

private theorem one_mem_coefficientSpan : 1 ∈ coefficientSpan K n := by
  rw [← mul_one (1 : coordinateHopfAlgebra K n)]
  exact mem_coefficientSpan K n (0, 0) (one_mem_matrixCoefficientSubmodule_tensorPow_zero K n)
    (by simp)

private theorem genericMatrix_mem_coefficientSpan (i j : Fin n) :
    genericMatrix K n i j ∈ coefficientSpan K n := by
  rw [← mul_one (genericMatrix K n i j)]
  refine mem_coefficientSpan K n (1, 0) ?_ (by simp)
  rw [tensorPow_succ, FGComoduleCat.matrixCoefficientSubmodule_tensorObj,
    ← mul_one (genericMatrix K n i j)]
  refine Submodule.mul_mem_mul ?_ (one_mem_matrixCoefficientSubmodule_tensorPow_zero K n)
  rw [genericMatrix_eq_matrixCoefficient]
  exact Comodule.matrixCoefficient_mem_submodule _ _

private theorem antipode_determinant_mem_coefficientSpan :
    HopfAlgebra.antipode K (determinantGroupLike K n : coordinateHopfAlgebra K n) ∈
      coefficientSpan K n := by
  rw [← one_mul (HopfAlgebra.antipode K _)]
  exact mem_coefficientSpan K n (0, -1) (one_mem_matrixCoefficientSubmodule_tensorPow_zero K n)
    (by rw [zpow_neg_one, GroupLike.val_inv])

/-- **The matrix coefficients of the representations `V^⊗m ⊗ det ^ a` span the coordinate algebra of
`GLₙ`.** -/
theorem iSup_matrixCoefficientSubmodule_tensorPowDet :
    ⨆ p : ℕ × ℤ, Comodule.matrixCoefficientSubmodule (R := K) (C := coordinateHopfAlgebra K n)
      (M := tensorPowDet K n p) = ⊤ := by
  let S : Subalgebra K (coordinateHopfAlgebra K n) :=
    (coefficientSpan K n).toSubalgebra (one_mem_coefficientSpan K n)
      fun _ _ => mul_mem_coefficientSpan K n
  have h : S = ⊤ := by
    rw [eq_top_iff, ← adjoin_genericMatrix_union_antipode_determinant K n, Algebra.adjoin_le_iff]
    rintro _ (⟨ij, rfl⟩ | rfl)
    · exact genericMatrix_mem_coefficientSpan K n ij.1 ij.2
    · exact antipode_determinant_mem_coefficientSpan K n
  exact eq_top_iff.mpr fun x _ => (h ▸ Algebra.mem_top : x ∈ S)

/-- **Every finite-dimensional representation of `GLₙ` is a quotient of a subrepresentation of a
finite direct sum of representations `V^⊗m ⊗ det ^ a`**, where `V` is the standard
representation. -/
theorem exists_mono_epi_tensorPowDet (M : FGComoduleCat.{u, u, u} K (coordinateHopfAlgebra K n)) :
    ∃ (ι : Type) (_ : Finite ι) (g : ι → ℕ × ℤ)
      (Z : FGComoduleCat.{u, u, u} K (coordinateHopfAlgebra K n))
      (i : Z ⟶ ⨁ fun j ↦ tensorPowDet K n (g j)) (p : Z ⟶ M), Mono i ∧ Epi p :=
  FGComoduleCat.matrixCoefficientSubmodule_le_iSup_iff_exists_mono_epi.mp
    (le_top.trans_eq (iSup_matrixCoefficientSubmodule_tensorPowDet K n).symm)

/-- **In characteristic zero, every finite-dimensional representation of `GLₙ` is a direct summand
of a finite direct sum of representations `V^⊗m ⊗ det ^ a`.** -/
theorem exists_retract_tensorPowDet [CharZero K]
    (M : FGComoduleCat.{u, u, u} K (coordinateHopfAlgebra K n)) :
    ∃ (ι : Type) (_ : Finite ι) (g : ι → ℕ × ℤ),
      Nonempty (Retract M (⨁ fun j ↦ tensorPowDet K n (g j))) := by
  obtain ⟨ι, hι, g, Z, i, p, hi, hp⟩ := exists_mono_epi_tensorPowDet K n M
  have hred : Coalgebra.IsLinearlyReductive.{u, u, u} K (coordinateHopfAlgebra K n) :=
    (linearlyReductiveCommHopfAlgProperty_iff K _).1
      (linearlyReductiveCommHopfAlgProperty_coordinateHopfAlgebra K n)
  have : IsSplitMono i :=
    FGComoduleCat.isSplitMono_of_isCompletelyReducible hred.isCompletelyReducible i
  have : IsSplitEpi p := (FGComoduleCat.incl.isSplitEpi_iff p).mp
    (ComoduleCat.isSplitEpi_of_isLinearlyReductive hred (FGComoduleCat.incl.map p))
  exact ⟨ι, hι, g, ⟨{ i := section_ p ≫ i, r := retraction i ≫ p, retract := by simp }⟩⟩

end TauCeti.GeneralLinear
