/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteHopfModuleCat.Rigid
public import TauCeti.CategoryTheory.Monoidal.Rigid.Subcategory
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Antipode
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Dual

/-!
# The rigid category of type-1 modules

Let `U_k` be the specialized integral form over a field `k` for which it is a Hopf algebra
(`IsIntegralFormTensorSeparated D k`), at any `q ∈ kˣ`. Its antipode `S` is bijective
(`antipode_bijective_integralFormBaseChange`), so the finite-dimensional `U_k`-modules form a rigid
category. The right and left duals of `M` are its linear dual, with `U_k` acting through `S` and
through `S⁻¹`.

Both duals of a finite-dimensional type-1 module are type-1 (`IsTypeOne.dual`,
`IsTypeOne.leftDual`). So the category `Rep_q(G)` of finite-dimensional type-1 modules
(`TypeOneModuleCat D k`) is closed under duals in the category of finite-dimensional `U_k`-modules.
By `CategoryTheory.ObjectProperty.fullRigidSubcategory` it is a rigid monoidal category, and its
duals, evaluations and coevaluations are those of finite-dimensional `U_k`-modules. This holds for
every Cartan datum.

The weight spaces of `Mᘁ` and `ᘁM` of weight `μ` consist of the functionals on `M` which vanish on
`M_λ` for every `λ ≠ -μ`. Their dimension is that of `M_(-μ)`.

## Main results

* The instance of `CategoryTheory.RigidCategory` for the finite-dimensional `U_k`-modules.
* The instances of `CategoryTheory.ObjectProperty.IsClosedUnderRightDuals` and
  `CategoryTheory.ObjectProperty.IsClosedUnderLeftDuals` for the property
  `TauCeti.FiniteHopfModuleCat.isTypeOne`, which make `Rep_q(G)` rigid.
* `TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat.mem_grading_rightDual_piece_iff`,
  `TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat.mem_grading_leftDual_piece_iff`: the weight
  spaces of the duals.
* `TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat.finrank_grading_rightDual_piece`,
  `TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat.finrank_grading_leftDual_piece`: their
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

omit [DecidableEq X] in
/-- The finite-dimensional `U_k`-modules form a rigid category, since the antipode of `U_k` is
bijective. The right duals are those of `FiniteHopfModuleCat.instRightRigidCategory`. -/
noncomputable instance : RigidCategory (FiniteHopfModuleCat k (IntegralFormBaseChange D k)) :=
  FiniteHopfModuleCat.rigidCategory (antipode_bijective_integralFormBaseChange D k)

/-- The left dual of a type-1 module is type-1. So **`Rep_q(G)` is a rigid category**, with the
duals of finite-dimensional `U_k`-modules. -/
instance : (FiniteHopfModuleCat.isTypeOne D k).IsClosedUnderLeftDuals where
  -- The left dual of `M` in `FiniteHopfModuleCat` is by definition the module `LeftDual k U_k M _`.
  prop_leftDual hM := hM.leftDual (antipode_bijective_integralFormBaseChange D k)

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
  exact M.grading.mem_dual_map_symm_piece_iff _ _

/-- The weight space of weight `μ` of the right dual of `M` has the dimension of `M_(-μ)`. -/
theorem finrank_grading_rightDual_piece (M : TypeOneModuleCat D k) (μ : X) :
    Module.finrank k ((Mᘁ : TypeOneModuleCat D k).grading.piece μ) =
      Module.finrank k (M.grading.piece (-μ)) := by
  rw [grading_rightDual]
  exact M.grading.finrank_dual_map_symm_piece _ _ μ

/-- The weight grading of the left dual of `M` is the dual of the weight grading of `M`. -/
theorem grading_leftDual (M : TypeOneModuleCat D k) :
    (ᘁM : TypeOneModuleCat D k).grading =
      (M.grading.dual (M.grading.finite_dualPiece_ne_bot M.grading.finite_piece_ne_bot)).map
        (leftDualEquiv k (IntegralFormBaseChange D k) M.obj
          (antipode_bijective_integralFormBaseChange D k)).symm :=
  -- The underlying module of `ᘁM` is by definition `LeftDual k U_k M.obj _`.
  (eq_grading (ᘁM : TypeOneModuleCat D k) (M.satisfiesWeightLaws_grading.leftDual _ _)).symm

/-- A functional on `M` has weight `μ` in the left dual of `M` if and only if it vanishes on `M_λ`
for every `λ ≠ -μ`. -/
theorem mem_grading_leftDual_piece_iff (M : TypeOneModuleCat D k) {μ : X}
    {φ : (ᘁM : TypeOneModuleCat D k).obj} :
    φ ∈ (ᘁM : TypeOneModuleCat D k).grading.piece μ ↔
      ∀ l, ∀ m ∈ M.grading.piece l, l ≠ -μ →
        leftDualEquiv k (IntegralFormBaseChange D k) M.obj
          (antipode_bijective_integralFormBaseChange D k) φ m = 0 := by
  rw [grading_leftDual]
  exact M.grading.mem_dual_map_symm_piece_iff _ _

/-- The weight space of weight `μ` of the left dual of `M` has the dimension of `M_(-μ)`. -/
theorem finrank_grading_leftDual_piece (M : TypeOneModuleCat D k) (μ : X) :
    Module.finrank k ((ᘁM : TypeOneModuleCat D k).grading.piece μ) =
      Module.finrank k (M.grading.piece (-μ)) := by
  rw [grading_leftDual]
  exact M.grading.finrank_dual_map_symm_piece _ _ μ

end TypeOneModuleCat

end QuantizedEnvelopingAlgebra

end TauCeti
