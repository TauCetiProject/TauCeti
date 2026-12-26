/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Dual.Lattice
public import TauCeti.LinearAlgebra.BilinearForm.BaseChange
public import TauCeti.LinearAlgebra.Determinant.SMul

/-!
# Symplectic lattices with an adjoint order action

A `SymplecticOLattice O V` is a full integral lattice in a rational vector space `V`,
stable under an action of a ring `O` with involution. Its rational alternating form is
nondegenerate and makes the actions of `a` and `star a` adjoint. Integrality of the
rational form gives the integer-valued pairing `SymplecticOLattice.integralPairing`.

The ambient-space presentation retains the rationalization explicitly:
`Submodule.rationalizationEquiv` identifies `ℚ ⊗[ℤ] L.lattice` with `V`.
The action need not be faithful, and the zero lattice is permitted.

Over any commutative rational algebra, the inverse of `IsBaseChange.cancelBaseChange` for the
lattice inclusion identifies the scalar extension of the integer lattice with that of the
ambient rational space. This identification preserves the pairing, intertwines the order
action and is natural in the algebra.

The dual is constructed from `LinearMap.BilinForm.dualSubmodule`. Adjointness makes
it an `O`-submodule. It is a full lattice containing the original lattice, with finite
index, and its natural pairing with the original lattice is perfect over `ℤ`.

## References

* K.-W. Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, §1.2.1.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti

variable (O V : Type*) [Ring O] [StarRing O] [AddCommGroup V] [Module ℚ V]
  [Module O V]

/-- A full `O`-stable lattice in a rational vector space, equipped with an integral,
nondegenerate alternating form for which `a` and `star a` are adjoint. -/
structure SymplecticOLattice where
  /-- The underlying order-stable submodule. -/
  toSubmodule : Submodule O V
  /-- The underlying integer lattice spans the rational vector space. -/
  isFullLattice : (toSubmodule.restrictScalars ℤ).IsFullLattice ℚ
  /-- The rational alternating pairing. -/
  pairing : LinearMap.BilinForm ℚ V
  /-- The pairing is alternating. -/
  isAlt : pairing.IsAlt
  /-- The pairing is nondegenerate over the rationals. -/
  nondegenerate : pairing.Nondegenerate
  /-- The pairing takes integral values on lattice vectors. -/
  integral : ∀ x ∈ toSubmodule, ∀ y ∈ toSubmodule, pairing x y ∈ (1 : Submodule ℤ ℚ)
  /-- The involution gives the adjoint of the order action. -/
  adjoint : ∀ (a : O) (x y : V), pairing (a • x) y = pairing x (star a • y)

namespace SymplecticOLattice

variable {O V} (L : SymplecticOLattice O V)

/-- The underlying full integer lattice. -/
def lattice : Submodule ℤ V := L.toSubmodule.restrictScalars ℤ

@[simp]
theorem mem_lattice {x : V} : x ∈ L.lattice ↔ x ∈ L.toSubmodule := Iff.rfl

instance : L.lattice.IsFullLattice ℚ := L.isFullLattice

instance : Module.Free ℤ L.lattice := Submodule.IsLattice.free ℚ L.lattice

instance : Module.Finite ℤ L.lattice := Submodule.IsLattice.finite ℚ L.lattice

instance : Module O L.lattice := inferInstanceAs (Module O L.toSubmodule)

/-- The order action on the lattice agrees with the ambient action. -/
@[simp]
theorem coe_smul (a : O) (x : L.lattice) : ((a • x : L.lattice) : V) = a • (x : V) :=
  (rfl)

/-- A symplectic order-lattice is determined by its submodule and its rational pairing. -/
@[ext]
theorem ext {L M : SymplecticOLattice O V} (h : L.toSubmodule = M.toSubmodule)
    (hpairing : L.pairing = M.pairing) : L = M := by
  cases L
  cases M
  cases h
  cases hpairing
  rfl

/-- The dual lattice, stable under the order action by adjointness. -/
def dual : Submodule O V where
  __ := L.pairing.dualSubmodule L.lattice |>.toAddSubgroup
  smul_mem' a x hx y hy := by
    rw [L.adjoint]
    exact hx _ (L.toSubmodule.smul_mem (star a) hy)

/-- Membership in the dual is integrality of pairing with every lattice vector. -/
theorem mem_dual {x : V} : x ∈ L.dual ↔
    ∀ y ∈ L.toSubmodule, L.pairing x y ∈ (1 : Submodule ℤ ℚ) :=
  -- Both dual constructions retain the same carrier; restricting scalars also preserves it.
  L.pairing.mem_dualSubmodule

/-- Forgetting the order action on the dual recovers Mathlib's dual submodule. -/
@[simp]
theorem dual_restrictScalars : L.dual.restrictScalars ℤ =
    L.pairing.dualSubmodule L.lattice := by
  ext
  rfl

/-- The integral lattice lies in its dual. -/
theorem le_dual : L.toSubmodule ≤ L.dual := fun x hx => L.mem_dual.mpr (L.integral x hx)

instance : (L.dual.restrictScalars ℤ).IsFullLattice ℚ := by
  rw [L.dual_restrictScalars]
  exact L.pairing.isFullLattice_dualSubmodule L.nondegenerate L.lattice

/-- The dual index is the index of the integral lattice in its dual. -/
def dualIndex : ℕ := L.lattice.toAddSubgroup.relIndex L.dual.toAddSubgroup

/-- The dual index is the relative index of the lattice in its dual, as additive groups. -/
theorem dualIndex_def : L.dualIndex = L.lattice.toAddSubgroup.relIndex L.dual.toAddSubgroup :=
  (rfl)

/-- The dual index only depends on the underlying integer lattice and rational pairing. -/
theorem dualIndex_congr {O' : Type*} [Ring O'] [StarRing O'] [Module O' V]
    (M : SymplecticOLattice O' V)
    (hL : M.lattice = L.lattice) (hp : M.pairing = L.pairing) : M.dualIndex = L.dualIndex := by
  rw [dualIndex_def, dualIndex_def, hL]
  congr 1
  -- Restricting scalars preserves the underlying additive subgroup of each dual.
  change (M.dual.restrictScalars ℤ).toAddSubgroup = (L.dual.restrictScalars ℤ).toAddSubgroup
  rw [dual_restrictScalars, dual_restrictScalars, hL, hp]

/-- The dual index is nonzero: the original lattice has finite index in its dual. -/
theorem dualIndex_ne_zero : L.dualIndex ≠ 0 :=
  -- Restricting scalars preserves the underlying additive subgroup of the dual.
  AddSubgroup.relIndex_ne_zero (H := L.lattice.toAddSubgroup)
    (K := (L.dual.restrictScalars ℤ).toAddSubgroup)

/-- The dual index is the cardinality of the discriminant module. -/
theorem dualIndex_eq_natCard : L.dualIndex =
    Nat.card (L.dual ⧸ L.toSubmodule.comap L.dual.subtype) :=
  -- relIndex is the cardinality of the additive quotient by addSubgroupOf, which is comap
  -- along the subtype. Submodule quotients use that same underlying additive quotient.
  (rfl)

/-- Index one is equivalent to self-duality of the integral lattice. -/
@[simp]
theorem dualIndex_eq_one_iff : L.dualIndex = 1 ↔ L.dual = L.toSubmodule := by
  rw [dualIndex, AddSubgroup.relIndex_eq_one]
  exact ⟨fun h => le_antisymm h L.le_dual, fun h => h.le⟩

/-- The quotient of the dual lattice by the original lattice is finite. -/
instance : Finite (L.dual ⧸ L.toSubmodule.comap L.dual.subtype) := by
  exact Nat.finite_of_card_ne_zero L.dualIndex_ne_zero

/-- The integer-valued form on the lattice, with its given integral normalization. -/
def integralPairing : LinearMap.BilinForm ℤ L.lattice :=
  (L.pairing.dualSubmoduleToDual L.lattice).comp
    (Submodule.inclusion ((Submodule.restrictScalars_mono ℤ L.le_dual).trans_eq
      L.dual_restrictScalars))

/-- Extending an integral pairing value to the rationals recovers the rational form. -/
@[simp]
theorem integralPairing_spec (x y : L.lattice) :
    (L.integralPairing x y : ℚ) = L.pairing x y := by
  exact L.pairing.dualSubmodulePairing_spec (R := ℤ) _ _

/-- The integral pairing is alternating, including at the zero lattice. -/
theorem integralPairing_isAlt : L.integralPairing.IsAlt := by
  intro x
  apply Int.cast_injective (α := ℚ)
  simp [L.isAlt x]

/-- The integral pairing makes the order involution the adjoint operation. -/
theorem integralPairing_adjoint (a : O) (x y : L.lattice) :
    L.integralPairing (a • x) y = L.integralPairing x (star a • y) := by
  apply Int.cast_injective (α := ℚ)
  simp only [L.integralPairing_spec, L.coe_smul]
  exact L.adjoint a x y

/-- The pairing identifies the dual lattice with the integer linear dual of the lattice. -/
def dualEquivDual : L.dual ≃ₗ[ℤ] Module.Dual ℤ L.lattice :=
  ((Submodule.restrictScalarsEquiv ℤ O V L.dual).restrictScalars ℤ).symm.trans
    ((LinearEquiv.ofEq _ _ L.dual_restrictScalars).trans
      (L.pairing.dualSubmoduleEquivDual L.nondegenerate L.lattice))

/-- Evaluation of the perfect pairing is the given rational pairing, read integrally. -/
@[simp]
theorem dualEquivDual_apply_spec (x : L.dual) (y : L.lattice) :
    (L.dualEquivDual x y : ℚ) = L.pairing x y := by
  simp only [dualEquivDual, LinearEquiv.trans_apply,
    LinearMap.BilinForm.dualSubmoduleEquivDual_apply,
    LinearMap.BilinForm.dualSubmoduleToDual_apply_apply]
  -- The transports of submodules retain the ambient vector and change only membership proofs.
  exact L.pairing.dualSubmodulePairing_spec (R := ℤ) _ _

/-- Extension of the integral pairing to any commutative ring. It may become degenerate. -/
def baseChange (R : Type*) [CommRing R] :
    LinearMap.BilinForm R (R ⊗[ℤ] L.lattice) := L.integralPairing.baseChange R

/-- The extended pairing is the base change of the integral pairing. -/
theorem baseChange_def (R : Type*) [CommRing R] :
    L.baseChange R = L.integralPairing.baseChange R :=
  (rfl)

/-- The extended pairing on pure tensors, retaining the integral normalization. -/
@[simp]
theorem baseChange_tmul {R : Type*} [CommRing R] (a b : R) (x y : L.lattice) :
    L.baseChange R (a ⊗ₜ[ℤ] x) (b ⊗ₜ[ℤ] y) = (L.integralPairing x y) • (a * b) :=
  L.integralPairing.baseChange_tmul a x b y

/-- Alternation is preserved by scalar extension, even over nonflat coefficient rings. -/
theorem baseChange_isAlt (R : Type*) [CommRing R] : (L.baseChange R).IsAlt :=
  L.integralPairing_isAlt.baseChange

/-- Adjointness of the order involution is preserved over every coefficient ring. -/
theorem baseChange_adjoint (R : Type*) [CommRing R] (a : O)
    (x y : R ⊗[ℤ] L.lattice) :
    L.baseChange R (baseChangeToModuleEnd ℤ R O L.lattice a x) y =
      L.baseChange R x (baseChangeToModuleEnd ℤ R O L.lattice (star a) y) := by
  simp only [baseChangeToModuleEnd_apply]
  exact LinearMap.IsAdjointPair.baseChange (A := R)
    (f := DistribSMul.toLinearMap ℤ L.lattice a)
    (g := DistribSMul.toLinearMap ℤ L.lattice (star a))
    (L.integralPairing_adjoint a) x y

section BaseChange

variable (A : Type*) [CommRing A] [Algebra ℚ A]

/-- The base-change equivalence preserves the pairing, including its integral normalization. -/
@[simp]
theorem pairing_baseChange_cancelBaseChange_symm (x y : A ⊗[ℤ] L.lattice) :
    L.pairing.baseChange A
      (((L.lattice.isBaseChange_subtype (K := ℚ)).cancelBaseChange A A).symm x)
      (((L.lattice.isBaseChange_subtype (K := ℚ)).cancelBaseChange A A).symm y) =
        L.baseChange A x y := by
  let h := (L.lattice.isBaseChange_subtype (K := ℚ)).comp (TensorProduct.isBaseChange ℚ V A)
  have he : ((L.lattice.isBaseChange_subtype (K := ℚ)).cancelBaseChange A A).symm = h.equiv := by
    apply LinearEquiv.toLinearMap_inj.mp
    refine TensorProduct.AlgebraTensorModule.ext fun a z => ?_
    simp [TensorProduct.smul_tmul']
  rw [he, baseChange]
  refine h.bilinForm_baseChange L.integralPairing (L.pairing.baseChange A) (fun z w => ?_) x y
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, TensorProduct.mk_apply,
    Submodule.subtype_apply, LinearMap.BilinForm.baseChange_tmul, one_mul]
  rw [Algebra.smul_def, mul_one, IsScalarTower.algebraMap_apply ℤ ℚ A]
  exact congrArg (algebraMap ℚ A) (L.integralPairing_spec z w).symm

/-- The canonical base-change equivalence intertwines the order action. -/
@[simp]
theorem cancelBaseChange_symm_baseChange_toLinearMap (a : O) (x : A ⊗[ℤ] L.lattice) :
    ((L.lattice.isBaseChange_subtype (K := ℚ)).cancelBaseChange A A).symm
      ((DistribSMul.toLinearMap ℤ L.lattice a).baseChange A x) =
      (DistribSMul.toLinearMap ℚ V a).baseChange A
        (((L.lattice.isBaseChange_subtype (K := ℚ)).cancelBaseChange A A).symm x) := by
  have h := L.lattice.isBaseChange_subtype (K := ℚ)
  have hcomm : (DistribSMul.toLinearMap ℚ V a).restrictScalars ℤ ∘ₗ L.lattice.subtype =
      L.lattice.subtype ∘ₗ DistribSMul.toLinearMap ℤ L.lattice a := by
    ext z
    simp
  rw [LinearEquiv.symm_apply_eq, LinearMap.baseChange_eq_lTensor, LinearMap.baseChange_eq_lTensor,
    h.cancelBaseChange_lTensor h A hcomm, LinearEquiv.apply_symm_apply]

variable {A} {B : Type*} [CommRing B] [Algebra ℚ B]

/-- The canonical base-change equivalence is natural in the rational algebra. -/
theorem cancelBaseChange_symm_rTensor (φ : A →ₐ[ℚ] B) (x : A ⊗[ℤ] L.lattice) :
    ((L.lattice.isBaseChange_subtype (K := ℚ)).cancelBaseChange B B).symm
      ((φ : A →+* B).toIntAlgHom.toLinearMap.rTensor L.lattice x) =
      φ.toLinearMap.rTensor V
        (((L.lattice.isBaseChange_subtype (K := ℚ)).cancelBaseChange A A).symm x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a x => simp

end BaseChange

/-- Rationalizing the integral pairing recovers the original rational pairing. -/
theorem pairing_rationalizationEquiv (x y : ℚ ⊗[ℤ] L.lattice) :
    L.pairing (Submodule.rationalizationEquiv L.lattice x)
      (Submodule.rationalizationEquiv L.lattice y) = L.baseChange ℚ x y := by
  rw [Submodule.rationalizationEquiv_eq]
  exact IsBaseChange.bilinForm_baseChange (Submodule.isBaseChange_subtype L.lattice)
    L.integralPairing L.pairing (fun z w ↦ (L.integralPairing_spec z w).symm) x y

/-- The integral pairing on a nonzero symplectic lattice is nonzero. -/
theorem integralPairing_ne_zero [Nontrivial V] : L.integralPairing ≠ 0 := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  refine hx (L.nondegenerate.1 x fun y ↦ ?_)
  let e : ℚ ⊗[ℤ] L.lattice ≃ₗ[ℚ] V := Submodule.rationalizationEquiv L.lattice
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨y, rfl⟩ := e.surjective y
  rw [L.pairing_rationalizationEquiv, baseChange_def, h]
  simp

variable (O V) in
/-- The zero symplectic lattice, over any ring with involution. -/
def zero [Subsingleton V] : SymplecticOLattice O V where
  toSubmodule := ⊥
  isFullLattice := Submodule.IsFullLattice.of_subsingleton _
  pairing := 0
  isAlt := LinearMap.BilinForm.isAlt_zero
  nondegenerate := ⟨fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  integral := by simp
  adjoint := by simp

/-- The zero lattice has dual index one. -/
@[simp]
theorem dualIndex_zero [Subsingleton V] : (zero O V).dualIndex = 1 :=
  (zero O V).dualIndex_eq_one_iff.mpr (Subsingleton.elim _ _)

end SymplecticOLattice

end TauCeti
