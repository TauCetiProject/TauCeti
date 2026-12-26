/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteHopfModuleCat.RightRigid
public import TauCeti.CategoryTheory.Monoidal.Rigid.Subcategory
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Dual

/-!
# Right duals in the category of type-1 modules

Let `U_k` be the specialized integral form over a field `k` for which it is a Hopf algebra
(`IsIntegralFormTensorSeparated D k`), at any `q ∈ kˣ`. The dual of a finite-dimensional type-1
module, with `U_k` acting through the antipode, is type-1 (`IsTypeOne.dual`). So the category
`Rep_q(G)` of finite-dimensional type-1 modules (`TypeOneModuleCat D k`) is closed under right duals
in the category of finite-dimensional `U_k`-modules. By
`CategoryTheory.ObjectProperty.fullRightRigidSubcategory` it is a right rigid monoidal category, and
its duals, evaluations and coevaluations are those of finite-dimensional `U_k`-modules.

The weight space of `Mᘁ` of weight `μ` consists of the functionals on `M` which vanish on `M_λ` for
every `λ ≠ -μ`. Its dimension is that of `M_(-μ)`.

Left duals use the inverse of the antipode, and they are not constructed here.

## Main results

* The instance of `CategoryTheory.ObjectProperty.IsClosedUnderRightDuals` for the property
  `TauCeti.FiniteHopfModuleCat.isTypeOne`, which makes `Rep_q(G)` right rigid.
* `TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat.mem_grading_rightDual_piece_iff`: the weight
  spaces of the right dual.
* `TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat.finrank_grading_rightDual_piece`: their
  dimensions.

## References

* G. Lusztig, *Introduction to quantum groups*, Birkhäuser (1993), Chapters 3 and 31.
-/

public section

open CategoryTheory LaurentPolynomial

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

open BialgebraModule

universe u v w

variable {ι : Type v} {X Y : Type w} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι]
  [DecidableEq X] {D : CartanDatum ι X Y} {k : Type u} [Field k] [Algebra ℤ[T;T⁻¹] k]
  [IsIntegralFormTensorSeparated D k]

/-- The right dual of a type-1 module is type-1. So `Rep_q(G)` is a right rigid category, with the
right duals of finite-dimensional `U_k`-modules. -/
instance : (FiniteHopfModuleCat.isTypeOne D k).IsClosedUnderRightDuals where
  -- The right dual of `M` in `FiniteHopfModuleCat` is by definition the module `Dual k U_k M`.
  prop_rightDual hM := hM.dual

namespace TypeOneModuleCat

/-- The weight grading of the right dual of `M` is the dual of the weight grading of `M`. -/
theorem grading_rightDual (M : TypeOneModuleCat D k) :
    (Mᘁ : TypeOneModuleCat D k).grading =
      (M.grading.dual (M.grading.finite_dualPiece_ne_bot M.grading.finite_piece_ne_bot)).map
        (dualEquiv k (IntegralFormBaseChange D k) M.obj).symm :=
  -- The underlying module of `Mᘁ` is by definition `Dual k U_k M.obj`.
  (eq_grading (Mᘁ : TypeOneModuleCat D k) (M.satisfiesWeightLaws_grading.dual _)).symm

/-- A functional on `M` has weight `μ` in the right dual of `M` if and only if it vanishes on `M_λ`
for every `λ ≠ -μ`. -/
theorem mem_grading_rightDual_piece_iff (M : TypeOneModuleCat D k) {μ : X}
    {φ : (Mᘁ : TypeOneModuleCat D k).obj} :
    φ ∈ (Mᘁ : TypeOneModuleCat D k).grading.piece μ ↔
      ∀ l, ∀ m ∈ M.grading.piece l, l ≠ -μ →
        dualEquiv k (IntegralFormBaseChange D k) M.obj φ m = 0 := by
  rw [grading_rightDual]
  exact mem_map_dual_piece_iff

/-- The weight space of weight `μ` of the right dual of `M` has the dimension of `M_(-μ)`. -/
theorem finrank_grading_rightDual_piece (M : TypeOneModuleCat D k) (μ : X) :
    Module.finrank k ((Mᘁ : TypeOneModuleCat D k).grading.piece μ) =
      Module.finrank k (M.grading.piece (-μ)) := by
  rw [grading_rightDual, InternalGrading.map_piece]
  refine (LinearEquiv.finrank_map_eq
    (dualEquiv k (IntegralFormBaseChange D k) M.obj).symm _).trans ?_
  rw [InternalGrading.dual_piece, (M.grading.dualPieceEquiv μ).finrank_eq,
    Subspace.dual_finrank_eq]

end TypeOneModuleCat

end QuantizedEnvelopingAlgebra

end TauCeti
