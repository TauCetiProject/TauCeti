/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Center.Semisimple
public import TauCeti.CategoryTheory.Semisimple.FrobeniusPerron

/-!
# Frobenius–Perron dimension of the Drinfeld centre

The object underlying the induction of `X` to the Drinfeld centre has Frobenius–Perron dimension
`FPdim(C) * FPdim(X)`, by its biproduct decomposition into `S ⊗ (X ⊗ Sᘁ)` over simple classes `S`.
When the centre is finite semisimple, its forgetful functor preserves Frobenius–Perron dimensions.
Frobenius reciprocity for simple multiplicities then gives
`FPdim(Center C) = FPdim(C)^2` by summing over the simple classes of both categories.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15],
  Theorem 6.2.1, Lemma 6.2.4, Proposition 7.16.5, and Theorem 7.16.6.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w wZ wK v u

namespace TauCeti

variable (k : Type wK) [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [IsFiniteSemisimpleCategory C]
  [Simple (𝟙_ C)] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Fintype (SimpleClasses C)]
  [EssentiallySmall.{w} C]

attribute [local instance] Abelian.hasFiniteBiproducts

open CategoryTheory.Center

omit [MonoidalLinear k C] in
-- Give this rule priority over frobeniusPerronDim_biproduct since inductionObj is an abbrev.
/-- The underlying object of centre induction has Frobenius–Perron dimension equal to that of
the original object times the Frobenius–Perron dimension of the category. -/
@[simp high]
theorem frobeniusPerronDim_inductionObj (X : C) :
    frobeniusPerronDim k (inductionObj X) =
      frobeniusPerronGlobalDim k C * frobeniusPerronDim k X := by
  rw [frobeniusPerronDim_biproduct, frobeniusPerronGlobalDim_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  simp only [inductionSummand, frobeniusPerronDim_tensorObj, frobeniusPerronDim_rightDual]
  ring

variable [IsFiniteSemisimpleCategory (Center C)] [EssentiallySmall.{wZ} (Center C)]

/-- In a finite semisimple Drinfeld centre, induction multiplies Frobenius–Perron dimension by
the Frobenius–Perron dimension of the base category. -/
@[simp]
theorem frobeniusPerronDim_inductionCenterObj [Finite (SimpleClasses (Center C))] (X : C) :
    frobeniusPerronDim k (inductionCenterObj k X) =
      frobeniusPerronGlobalDim k C * frobeniusPerronDim k X := by
  rw [← (forget C).frobeniusPerronDim_obj (k := k), forget_obj,
    inductionCenterObj_fst]
  exact frobeniusPerronDim_inductionObj k X

variable (C) in
/-- The Frobenius–Perron dimension of a finite semisimple Drinfeld centre is the square of the
Frobenius–Perron dimension of its base fusion category. -/
theorem frobeniusPerronGlobalDim_center [Fintype (SimpleClasses (Center C))] :
    frobeniusPerronGlobalDim k (Center C) = frobeniusPerronGlobalDim k C ^ 2 := by
  let baseDim (S : SimpleClasses C) := frobeniusPerronDim k S.repr
  let centerDim (T : SimpleClasses (Center C)) := frobeniusPerronDim k T.repr
  let multiplicity (T : SimpleClasses (Center C)) (S : SimpleClasses C) :=
    (simpleMultiplicities T.repr.1 S : ℝ)
  have hforget (T : SimpleClasses (Center C)) :
      centerDim T = ∑ S, multiplicity T S * baseDim S := by
    simpa only [centerDim, baseDim, multiplicity, forget_obj] using
      ((forget C).frobeniusPerronDim_obj (k := k) T.repr).symm.trans
        (frobeniusPerronDim_eq_sum k ((forget C).obj T.repr))
  have hinduction (S : SimpleClasses C) :
      ∑ T, multiplicity T S * centerDim T = frobeniusPerronGlobalDim k C * baseDim S := by
    rw [← frobeniusPerronDim_inductionCenterObj k S.repr, frobeniusPerronDim_eq_sum]
    simp only [multiplicity, centerDim,
      simpleMultiplicities_inductionCenterObj_apply, SimpleClasses.classOf_repr]
  calc
    frobeniusPerronGlobalDim k (Center C) =
        ∑ T, centerDim T * ∑ S, multiplicity T S * baseDim S := by
      rw [frobeniusPerronGlobalDim_def]
      exact Finset.sum_congr rfl fun T _ ↦ by rw [← hforget T, sq]
    _ = ∑ S, (∑ T, multiplicity T S * centerDim T) * baseDim S := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun T _ ↦ by ring
    _ = frobeniusPerronGlobalDim k C ^ 2 := by
      simp_rw [hinduction, mul_assoc, ← sq]
      rw [← Finset.mul_sum, ← frobeniusPerronGlobalDim_def, sq]

end TauCeti
