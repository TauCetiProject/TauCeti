/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.FixedSubmodule.WeaklySemisimple
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import TauCeti.LinearAlgebra.LinearMap.Range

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

open LinearMap Submodule Module.End in
/-- Weak semisimplicity is preserved by scalar extension without flatness or finiteness. -/
theorem Module.End.IsWeaklySemisimple.baseChange
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {f : End R M} (hf : f.IsWeaklySemisimple) (A : Type*) [Ring A] [Algebra R A] :
    IsWeaklySemisimple (f.baseChange A) := by
  let g := f - 1
  let i := (range g).subtype
  let q := g.rangeRestrict
  have hc : IsCompl (ker g) (range g) := by
    simpa only [fixedSubmodule_eq_ker, ← one_eq_id, g] using
      (isWeaklySemisimple_iff_isCompl f).mp hf
  have hb := g.rangeRestrict_comp_subtype_bijective_of_isCompl hc
  let e := (LinearEquiv.ofBijective (q.comp i) hb).lTensor A
  have he : ⇑((q.baseChange A).comp (i.baseChange A)) = ⇑e := by
    rw [← baseChange_comp, baseChange_eq_lTensor]
    exact congrArg DFunLike.coe (LinearEquiv.coe_lTensor A (LinearEquiv.ofBijective _ hb)).symm
  have hg : (i.baseChange A).comp (q.baseChange A) = f.baseChange A - 1 := by
    rw [← baseChange_comp, g.subtype_comp_rangeRestrict, baseChange_sub, baseChange_one]
  rw [isWeaklySemisimple_iff_isCompl, fixedSubmodule_eq_ker, ← one_eq_id, ← hg]
  constructor
  · rw [Submodule.disjoint_def]
    rintro x hx ⟨y, rfl⟩
    have hi : Function.Injective (i.baseChange A) := by
      have hqi : Function.Injective ((q.baseChange A).comp (i.baseChange A)) := he ▸ e.injective
      rw [coe_comp] at hqi
      exact hqi.of_comp
    have hzero : q.baseChange A y = 0 := e.injective (hi (by
      simpa only [comp_apply, ← he, map_zero] using mem_ker.mp hx))
    rw [comp_apply, hzero, map_zero]
  · rw [Submodule.codisjoint_iff_exists_add_eq]
    intro x
    obtain ⟨y, hy⟩ := e.surjective (q.baseChange A x)
    rw [← he, comp_apply] at hy
    refine ⟨x - i.baseChange A y, i.baseChange A y, ?_, ⟨i.baseChange A
      (e.symm y), ?_⟩, sub_add_cancel _ _⟩
    · simp only [mem_ker, comp_apply, map_sub, hy, sub_self]
    · rw [comp_apply, ← comp_apply (q.baseChange A), he, LinearEquiv.apply_symm_apply]
