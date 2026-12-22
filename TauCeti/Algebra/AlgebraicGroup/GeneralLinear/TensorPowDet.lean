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
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Projective

/-!
# Tensor powers and determinants generate the representations of `GLₙ`

Let `V` be the standard representation of `GLₙ` over a commutative ring, and `D_a` the line on which
`GLₙ` acts by `det ^ a`, `a ∈ ℤ`. The matrix coefficients of the representations `V^⊗m ⊗ D_a` span
the coordinate algebra: those of `V^⊗m ⊗ D_a` are the products with `det ^ a` of the homogeneous
polynomials of degree `m` in the entries of the generic matrix. So over a field every
finite-dimensional representation of `GLₙ` is a quotient of a subrepresentation of a finite direct
sum of representations `V^⊗m ⊗ D_a`.

Over a field of characteristic zero every representation is completely reducible, so every
finite-dimensional representation is a direct summand of such a sum.

## References

* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §3.5.
-/

public section

open CategoryTheory MonoidalCategory Limits

namespace TauCeti.GeneralLinear

universe u

section CommRing

variable (R : Type u) [CommRing R] (n : ℕ)

attribute [local instance] standardComodule

/-- The standard representation of `GLₙ`. -/
local notation "V" => FGComoduleCat.of (R := R) (C := coordinateHopfAlgebra R n) (Fin n → R)

/-- The representation `V^⊗m ⊗ det ^ a` of `GLₙ`, for the standard representation `V`. -/
@[expose]
noncomputable def tensorPowDet (p : ℕ × ℤ) :
    FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R n) :=
  tensorPow (FGComoduleCat.of (Fin n → R)) p.1 ⊗
    FGComoduleCat.line (determinantGroupLike R n ^ p.2)

private theorem projective_standard : Module.Projective R ↥V :=
  inferInstanceAs (Module.Projective R (Fin n → R))

private theorem projective_tensorPow (m : ℕ) : Module.Projective R ↥(tensorPow V m) := by
  have h : FGComoduleCat.isProjective R (coordinateHopfAlgebra R n) (tensorPow V m) := by
    induction m with
    | zero => exact ObjectProperty.prop_unit _
    | succ m ih =>
      exact ObjectProperty.prop_tensor (P₁ := FGComoduleCat.isProjective R _)
        ((FGComoduleCat.isProjective_iff V).mpr (projective_standard R n)) ih
  exact (FGComoduleCat.isProjective_iff _).mp h

/-- The coefficients of two tensor powers of `V` multiply into those of the tensor power of the
summed degree. Over a field this is `FGComoduleCat.mul_matrixCoefficientSubmodule_tensorPow`. -/
private theorem mul_matrixCoefficientSubmodule_tensorPow (m k : ℕ) :
    Comodule.matrixCoefficientSubmodule (R := R) (C := coordinateHopfAlgebra R n)
        (M := ↥(tensorPow V m)) *
      Comodule.matrixCoefficientSubmodule (R := R) (C := coordinateHopfAlgebra R n)
        (M := ↥(tensorPow V k)) =
      Comodule.matrixCoefficientSubmodule (R := R) (C := coordinateHopfAlgebra R n)
        (M := ↥(tensorPow V (k + m))) := by
  have := projective_tensorPow R n m
  rw [← FGComoduleCat.matrixCoefficientSubmodule_tensorObj,
    FGComoduleCat.matrixCoefficientSubmodule_eq_of_iso (tensorPowAddIso V m k)]

/-- The span of the matrix coefficients of the representations `V^⊗m ⊗ det ^ a`. -/
private noncomputable def coefficientSpan : Submodule R (coordinateHopfAlgebra R n) :=
  ⨆ p : ℕ × ℤ, Comodule.matrixCoefficientSubmodule (R := R) (C := coordinateHopfAlgebra R n)
    (M := tensorPowDet R n p)

private theorem matrixCoefficientSubmodule_tensorPowDet (p : ℕ × ℤ) :
    Comodule.matrixCoefficientSubmodule (R := R) (C := coordinateHopfAlgebra R n)
        (M := tensorPowDet R n p) =
      Comodule.matrixCoefficientSubmodule (R := R) (C := coordinateHopfAlgebra R n)
          (M := ↥(tensorPow V p.1)) *
        Submodule.span R
          {((determinantGroupLike R n ^ p.2 : GroupLike R (coordinateHopfAlgebra R n)) :
            coordinateHopfAlgebra R n)} := by
  have := projective_tensorPow R n p.1
  rw [tensorPowDet, FGComoduleCat.matrixCoefficientSubmodule_tensorObj,
    FGComoduleCat.matrixCoefficientSubmodule_line]

private theorem mul_mem_coefficientSpan {x y : coordinateHopfAlgebra R n}
    (hx : x ∈ coefficientSpan R n) (hy : y ∈ coefficientSpan R n) :
    x * y ∈ coefficientSpan R n := by
  have h : coefficientSpan R n * coefficientSpan R n ≤ coefficientSpan R n := by
    rw [coefficientSpan, Submodule.iSup_mul]
    refine iSup_le fun p => ?_
    rw [Submodule.mul_iSup]
    refine iSup_le fun q => ?_
    refine le_trans (le_of_eq ?_) (le_iSup _ (q.1 + p.1, p.2 + q.2))
    rw [matrixCoefficientSubmodule_tensorPowDet, matrixCoefficientSubmodule_tensorPowDet,
      matrixCoefficientSubmodule_tensorPowDet, mul_mul_mul_comm,
      mul_matrixCoefficientSubmodule_tensorPow, Submodule.span_mul_span,
      Set.singleton_mul_singleton, ← GroupLike.val_mul, zpow_add]
  exact h (Submodule.mul_mem_mul hx hy)

private theorem mem_coefficientSpan (p : ℕ × ℤ) {x y : coordinateHopfAlgebra R n}
    (hx : x ∈ Comodule.matrixCoefficientSubmodule (R := R) (C := coordinateHopfAlgebra R n)
      (M := ↥(tensorPow V p.1)))
    (hy : y = ((determinantGroupLike R n ^ p.2 : GroupLike R (coordinateHopfAlgebra R n)) :
      coordinateHopfAlgebra R n)) : x * y ∈ coefficientSpan R n := by
  refine (le_iSup _ p : _ ≤ coefficientSpan R n) ?_
  rw [matrixCoefficientSubmodule_tensorPowDet]
  exact Submodule.mul_mem_mul hx (hy ▸ Submodule.mem_span_singleton_self _)

private theorem one_mem_matrixCoefficientSubmodule_tensorPow_zero :
    (1 : coordinateHopfAlgebra R n) ∈ Comodule.matrixCoefficientSubmodule (R := R)
      (C := coordinateHopfAlgebra R n) (M := ↥(tensorPow V 0)) := by
  have h : ∀ M : FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R n), M = 𝟙_ _ →
      (1 : coordinateHopfAlgebra R n) ∈ Comodule.matrixCoefficientSubmodule (R := R)
        (C := coordinateHopfAlgebra R n) (M := M) := by
    rintro _ rfl
    rw [FGComoduleCat.matrixCoefficientSubmodule_tensorUnit]
    exact Submodule.mem_span_singleton_self 1
  exact h _ (tensorPow_zero V)

private theorem one_mem_coefficientSpan : 1 ∈ coefficientSpan R n := by
  rw [← mul_one (1 : coordinateHopfAlgebra R n)]
  exact mem_coefficientSpan R n (0, 0) (one_mem_matrixCoefficientSubmodule_tensorPow_zero R n)
    (by simp)

private theorem genericMatrix_mem_coefficientSpan (i j : Fin n) :
    genericMatrix R n i j ∈ coefficientSpan R n := by
  rw [← mul_one (genericMatrix R n i j)]
  refine mem_coefficientSpan R n (1, 0) ?_ (by simp)
  have := projective_standard R n
  rw [tensorPow_succ, FGComoduleCat.matrixCoefficientSubmodule_tensorObj,
    ← mul_one (genericMatrix R n i j)]
  refine Submodule.mul_mem_mul ?_ (one_mem_matrixCoefficientSubmodule_tensorPow_zero R n)
  rw [genericMatrix_eq_matrixCoefficient]
  exact Comodule.matrixCoefficient_mem_submodule _ _

private theorem antipode_determinant_mem_coefficientSpan :
    HopfAlgebra.antipode R (determinantGroupLike R n : coordinateHopfAlgebra R n) ∈
      coefficientSpan R n := by
  rw [← one_mul (HopfAlgebra.antipode R _)]
  exact mem_coefficientSpan R n (0, -1) (one_mem_matrixCoefficientSubmodule_tensorPow_zero R n)
    (by rw [zpow_neg_one, GroupLike.val_inv])

/-- **The matrix coefficients of the representations `V^⊗m ⊗ det ^ a` span the coordinate algebra of
`GLₙ`**, over every commutative ring. -/
theorem iSup_matrixCoefficientSubmodule_tensorPowDet :
    ⨆ p : ℕ × ℤ, Comodule.matrixCoefficientSubmodule (R := R) (C := coordinateHopfAlgebra R n)
      (M := tensorPowDet R n p) = ⊤ := by
  let S : Subalgebra R (coordinateHopfAlgebra R n) :=
    (coefficientSpan R n).toSubalgebra (one_mem_coefficientSpan R n)
      fun _ _ => mul_mem_coefficientSpan R n
  have h : S = ⊤ := by
    rw [eq_top_iff, ← adjoin_genericMatrix_union_antipode_determinant R n, Algebra.adjoin_le_iff]
    rintro _ (⟨ij, rfl⟩ | rfl)
    · exact genericMatrix_mem_coefficientSpan R n ij.1 ij.2
    · exact antipode_determinant_mem_coefficientSpan R n
  exact eq_top_iff.mpr fun x _ => (h ▸ Algebra.mem_top : x ∈ S)

end CommRing

section Field

variable (K : Type u) [Field K] (n : ℕ)

attribute [local instance] standardComodule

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

end Field

end TauCeti.GeneralLinear
