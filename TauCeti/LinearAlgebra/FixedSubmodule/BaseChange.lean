/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.FixedSubmodule.WeaklySemisimple
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Prod
import TauCeti.LinearAlgebra.End.RangePow

/-!
# Scalar extension of fixed vectors

Extending the inclusion of a fixed submodule gives a canonical map into the fixed
submodule after scalar extension. `LinearMap.fixedSubmodule_baseChange_eq_ker`
identifies the latter with the kernel of the scalar extension of `f - 1`.
The comparison map and
`Module.End.IsWeaklySemisimple.baseChange` require no flatness assumption.
-/

public section

open TensorProduct

namespace LinearMap

section Semiring

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
variable (f : M →ₗ[R] M) (A : Type*) [Semiring A] [Algebra R A]

/-- The natural comparison from scalar-extended fixed vectors to fixed vectors of the
scalar-extended endomorphism. -/
def fixedSubmoduleBaseChange :
    A ⊗[R] f.fixedSubmodule →ₗ[A] (f.baseChange A).fixedSubmodule :=
  (f.fixedSubmodule.subtype.baseChange A).codRestrict _ fun x ↦ by
    rw [mem_fixedSubmodule_iff, ← comp_apply, ← baseChange_comp]
    have h : f ∘ₗ f.fixedSubmodule.subtype = f.fixedSubmodule.subtype :=
      LinearMap.ext fun v ↦ v.property
    rw [h]

/-- The comparison is the scalar extension of the original inclusion on ambient vectors. -/
@[simp]
theorem coe_fixedSubmoduleBaseChange (x : A ⊗[R] f.fixedSubmodule) :
    (f.fixedSubmoduleBaseChange A x : A ⊗[R] M) = f.fixedSubmodule.subtype.baseChange A x :=
  (rfl)

/-- A pure tensor of a fixed vector maps to the same ambient pure tensor. -/
theorem fixedSubmoduleBaseChange_tmul (a : A) (v : f.fixedSubmodule) :
    (f.fixedSubmoduleBaseChange A (a ⊗ₜ[R] v) : A ⊗[R] M) = a ⊗ₜ[R] (v : M) :=
  (rfl)

/-- Composing the comparison with the target inclusion recovers the extended inclusion. -/
@[simp]
theorem subtype_comp_fixedSubmoduleBaseChange :
    (f.baseChange A).fixedSubmodule.subtype ∘ₗ f.fixedSubmoduleBaseChange A =
      f.fixedSubmodule.subtype.baseChange A :=
  (rfl)

end Semiring

/-- After scalar extension, the fixed submodule is the kernel of the extension of `f - 1`. -/
theorem fixedSubmodule_baseChange_eq_ker {R M : Type*} [CommSemiring R] [AddCommGroup M]
    [Module R M] (f : M →ₗ[R] M) (A : Type*) [Semiring A] [Algebra R A] :
    (f.baseChange A).fixedSubmodule = ker ((f - 1).baseChange A) := by
  ext x
  simp only [mem_fixedSubmodule_iff, mem_ker]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · calc (f - 1).baseChange A x
      _ = f.baseChange A x + (-1 : M →ₗ[R] M).baseChange A x := by
        rw [sub_eq_add_neg, baseChange_add, LinearMap.add_apply]
      _ = (1 : M →ₗ[R] M).baseChange A x + (-1 : M →ₗ[R] M).baseChange A x := by
        rw [hx, baseChange_one, one_apply_eq_self]
      _ = 0 := by
        rw [← LinearMap.add_apply, ← baseChange_add, add_neg_cancel, baseChange_zero,
          LinearMap.zero_apply]
  · calc f.baseChange A x
      _ = ((f - 1) + 1).baseChange A x := by rw [sub_add_cancel]
      _ = (f - 1).baseChange A x + (1 : M →ₗ[R] M).baseChange A x := by
        rw [baseChange_add, LinearMap.add_apply]
      _ = x := by rw [hx, zero_add, baseChange_one, one_apply_eq_self]

end LinearMap

namespace Module.End

open LinearMap Submodule

/-- Weak semisimplicity is preserved by scalar extension without flatness or finiteness. -/
theorem IsWeaklySemisimple.baseChange {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {f : End R M} (hf : f.IsWeaklySemisimple) (A : Type*) [Ring A] [Algebra R A] :
    IsWeaklySemisimple (f.baseChange A) := by
  let g := f - 1
  have hc : IsCompl (ker g) (range g) := by
    simpa only [fixedSubmodule_eq_ker, ← one_eq_id, g] using
      (isWeaklySemisimple_iff_isCompl f).mp hf
  have hqi : g.rangeRestrict.comp (range g).subtype =
      (g.kerComplementEquivRange hc.symm).toLinearMap :=
    LinearMap.ext fun _ ↦ Subtype.ext (g.kerComplementEquivRange_apply_coe hc.symm _).symm
  have he : Function.Bijective
      ((g.rangeRestrict.baseChange A).comp ((range g).subtype.baseChange A)) := by
    rw [← baseChange_comp, hqi, ← LinearEquiv.coe_baseChange]
    exact ((g.kerComplementEquivRange hc.symm).baseChange R A _ _).bijective
  have hg : ((range g).subtype.baseChange A).comp (g.rangeRestrict.baseChange A) =
      g.baseChange A := by
    rw [← baseChange_comp, g.subtype_comp_rangeRestrict]
  rw [isWeaklySemisimple_iff_isCompl, f.fixedSubmodule_baseChange_eq_ker,
    ← baseChange_one, ← baseChange_sub, ← hg]
  exact ((range g).subtype.baseChange A).isCompl_ker_range_comp_of_bijective _ he

end Module.End
