/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.FixedSubmodule.WeaklySemisimple
public import Mathlib.LinearAlgebra.FixedSubmodule
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Scalar extension of fixed vectors

Extending the inclusion of a fixed submodule gives a canonical map into the fixed
submodule after scalar extension. This construction and
`Module.End.IsWeaklySemisimple.baseChange` require no flatness assumption.
-/

public section

open TensorProduct

namespace LinearMap

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The natural comparison from scalar-extended fixed vectors to fixed vectors of the
scalar-extended endomorphism. -/
def fixedSubmoduleBaseChange (f : M →ₗ[R] M) (A : Type*) [Semiring A] [Algebra R A] :
    A ⊗[R] f.fixedSubmodule →ₗ[A] (f.baseChange A).fixedSubmodule :=
  (f.fixedSubmodule.subtype.baseChange A).codRestrict _ fun x ↦ by
    have h : f ∘ₗ f.fixedSubmodule.subtype = f.fixedSubmodule.subtype := by
      ext v
      exact v.property
    rw [mem_fixedSubmodule_iff]
    have hA := congrArg (LinearMap.baseChange A) h
    rw [baseChange_comp] at hA
    exact LinearMap.congr_fun hA x

/-- The comparison is the scalar extension of the original inclusion on ambient vectors. -/
@[simp]
theorem coe_fixedSubmoduleBaseChange (f : M →ₗ[R] M) (A : Type*) [Semiring A]
    [Algebra R A] (x : A ⊗[R] f.fixedSubmodule) :
    (f.fixedSubmoduleBaseChange A x : A ⊗[R] M) = f.fixedSubmodule.subtype.baseChange A x := by
  rfl

/-- A pure tensor of a fixed vector maps to the same ambient pure tensor. -/
theorem fixedSubmoduleBaseChange_tmul (f : M →ₗ[R] M) (A : Type*) [Semiring A]
    [Algebra R A] (a : A) (v : f.fixedSubmodule) :
    (f.fixedSubmoduleBaseChange A (a ⊗ₜ[R] v) : A ⊗[R] M) = a ⊗ₜ[R] (v : M) := by
  rfl

/-- Composing the comparison with the target inclusion recovers the extended inclusion. -/
@[simp]
theorem subtype_comp_fixedSubmoduleBaseChange (f : M →ₗ[R] M) (A : Type*) [Semiring A]
    [Algebra R A] :
    (f.baseChange A).fixedSubmodule.subtype ∘ₗ f.fixedSubmoduleBaseChange A =
      f.fixedSubmodule.subtype.baseChange A := by
  rfl

end LinearMap

/-- The scalar extension of `p` is the range of its scalar-extended inclusion. -/
theorem Submodule.baseChange_eq_range {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] (p : Submodule R M) (A : Type*) [Semiring A] [Algebra R A] :
    p.baseChange A = LinearMap.range (p.subtype.baseChange A) := by
  rw [LinearMap.range_baseChange, p.range_subtype]
namespace Module.End

open LinearMap Submodule

/-- Weak semisimplicity on a finite module is preserved by scalar extension to any commutative
algebra: the extended fixed vectors and the extended range of `f - 1` still span. -/
theorem IsWeaklySemisimple.baseChange
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    {f : End R M} (hf : f.IsWeaklySemisimple) (A : Type*) [CommRing A] [Algebra R A] :
    IsWeaklySemisimple (f.baseChange A) := by
  apply (isWeaklySemisimple_iff_surjective _).mpr
  rw [surjective_invariantCoinvariantMap_iff, codisjoint_iff]
  have htop := congrArg (Submodule.baseChange A)
    ((isWeaklySemisimple_iff_isCompl f).mp hf).sup_eq_top
  rw [baseChange_sup, baseChange_top, ← range_baseChange, baseChange_sub,
    baseChange_one] at htop
  have hfix : f.fixedSubmodule.baseChange A ≤ (f.baseChange A).fixedSubmodule := by
    rw [Submodule.baseChange_eq_range, ← subtype_comp_fixedSubmoduleBaseChange]
    exact (range_comp_le_range _ _).trans_eq (range_subtype _)
  exact top_unique (htop ▸ sup_le_sup_right hfix _)

end Module.End
