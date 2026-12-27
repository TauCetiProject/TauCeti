/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# An additive subgroup as a `ℤ`-submodule

An additive subgroup `S` of an additive commutative group and the `ℤ`-submodule
`S.toIntSubmodule` have the same elements, so they are `ℤ`-linearly equivalent
(`AddSubgroup.toIntSubmoduleEquiv`), and so are the quotients by them
(`AddSubgroup.quotientToIntSubmoduleEquiv`). Module-theoretic facts about one transfer to the other.

## Main definitions

* `AddSubgroup.toIntSubmoduleEquiv`: the `ℤ`-linear equivalence `S.toIntSubmodule ≃ₗ[ℤ] S`.
* `AddSubgroup.quotientToIntSubmoduleEquiv`: the `ℤ`-linear equivalence
  `(M ⧸ S.toIntSubmodule) ≃ₗ[ℤ] M ⧸ S`.
-/

public section

variable {M : Type*} [AddCommGroup M]

namespace AddSubgroup

/-- An additive subgroup and its `ℤ`-submodule have the same elements. -/
@[simp]
theorem mem_toIntSubmodule {S : AddSubgroup M} {x : M} : x ∈ S.toIntSubmodule ↔ x ∈ S := by
  rw [← SetLike.mem_coe, coe_toIntSubmodule, SetLike.mem_coe]

/-- An additive subgroup and its `ℤ`-submodule have the same elements, so they are `ℤ`-linearly
equivalent. -/
def toIntSubmoduleEquiv (S : AddSubgroup M) : S.toIntSubmodule ≃ₗ[ℤ] S where
  toFun x := ⟨x.val, x.property⟩
  invFun x := ⟨x.val, x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := Subtype.ext (by simp)
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem coe_toIntSubmoduleEquiv_apply (S : AddSubgroup M) (x : S.toIntSubmodule) :
    (S.toIntSubmoduleEquiv x : M) = x :=
  (rfl)

@[simp]
theorem coe_toIntSubmoduleEquiv_symm_apply (S : AddSubgroup M) (x : S) :
    (S.toIntSubmoduleEquiv.symm x : M) = x :=
  (rfl)

/-- The quotient by the `ℤ`-submodule of an additive subgroup is the quotient by the subgroup. -/
noncomputable def quotientToIntSubmoduleEquiv (S : AddSubgroup M) :
    (M ⧸ S.toIntSubmodule) ≃ₗ[ℤ] M ⧸ S :=
  (Submodule.quotEquivOfEq _ _ <| by ext; simp).trans <|
    (QuotientAddGroup.mk' S).toIntLinearMap.quotKerEquivOfSurjective
      (by simpa using QuotientAddGroup.mk'_surjective S)

@[simp]
theorem quotientToIntSubmoduleEquiv_mk (S : AddSubgroup M) (x : M) :
    S.quotientToIntSubmoduleEquiv (Submodule.Quotient.mk x) = (x : M ⧸ S) := by
  rw [quotientToIntSubmoduleEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk, AddMonoidHom.coe_toIntLinearMap,
    QuotientAddGroup.mk'_apply]

@[simp]
theorem quotientToIntSubmoduleEquiv_symm_mk (S : AddSubgroup M) (x : M) :
    S.quotientToIntSubmoduleEquiv.symm (x : M ⧸ S) = Submodule.Quotient.mk x := by
  rw [LinearEquiv.symm_apply_eq, quotientToIntSubmoduleEquiv_mk]

end AddSubgroup
