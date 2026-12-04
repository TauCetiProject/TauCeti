/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.FixedSubmodule.WeaklySemisimple
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Prod
import TauCeti.LinearAlgebra.LinearMap.Range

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

/-- After scalar extension, the fixed submodule is the kernel of the extension of `f - 1`. -/
theorem LinearMap.fixedSubmodule_baseChange_eq_ker
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (f : M →ₗ[R] M) (A : Type*) [Ring A] [Algebra R A] :
    (f.baseChange A).fixedSubmodule = LinearMap.ker ((f - 1).baseChange A) := by
  rw [LinearMap.fixedSubmodule_eq_ker, ← Module.End.one_eq_id,
    LinearMap.baseChange_sub, LinearMap.baseChange_one]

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
  have hqi : q.comp i = (g.kerComplementEquivRange hc.symm).toLinearMap := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    simp only [q, i, comp_apply, rangeRestrict, codRestrict_apply, Submodule.subtype_apply,
      LinearEquiv.coe_toLinearMap, kerComplementEquivRange_apply_coe]
  have he : Function.Bijective ((q.baseChange A).comp (i.baseChange A)) := by
    rw [← baseChange_comp, hqi, baseChange_eq_lTensor, ← LinearEquiv.coe_lTensor]
    exact ((g.kerComplementEquivRange hc.symm).lTensor A).bijective
  have hg : (i.baseChange A).comp (q.baseChange A) = g.baseChange A := by
    rw [← baseChange_comp, g.subtype_comp_rangeRestrict]
  rw [isWeaklySemisimple_iff_isCompl, f.fixedSubmodule_baseChange_eq_ker,
    ← baseChange_one, ← baseChange_sub, ← hg]
  exact (i.baseChange A).isCompl_ker_range_comp_of_bijective (q.baseChange A) he
