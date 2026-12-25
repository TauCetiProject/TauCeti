/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Subrepresentation.Quotient

/-!
# Cokernels of intertwining maps and extension of scalars

The cokernel of an intertwining map `f : ρ → σ` of representations of a monoid is the quotient
`f.range.quotient` of `σ` by the range of `f`. This file proves that its formation commutes with
every extension of scalars, flat or not, because the tensor product is right exact.

## Main definitions

* `Representation.IntertwiningMap.quotientRangeBaseChangeEquiv`: the cokernel of `A ⊗ f` is
  `A ⊗ coker f`.
-/

public section

open TensorProduct

namespace Representation.IntertwiningMap

variable {R G V W : Type*} [CommRing R] [Monoid G] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] {ρ : Representation R G V} {σ : Representation R G W}

/-- The kernel of the extension of scalars of the projection onto the cokernel of `f` is the range
of the extension of scalars of `f`. -/
theorem ker_baseChange_mkQ_range (f : ρ.IntertwiningMap σ) (A : Type*) [Ring A] [Algebra R A] :
    (f.range.mkQ.baseChange A).ker = (f.baseChange A).range := by
  have hf : Function.Exact f.toLinearMap f.range.mkQ.toLinearMap :=
    LinearMap.exact_iff.2 <| by rw [Subrepresentation.toLinearMap_mkQ, Submodule.ker_mkQ,
      range_toSubmodule]
  refine Subrepresentation.toSubmodule_injective ?_
  rw [ker_toSubmodule, range_toSubmodule _ _ (f.baseChange A), toLinearMap_baseChange,
    toLinearMap_baseChange, ← LinearMap.exact_iff, LinearMap.baseChange_eq_lTensor,
    LinearMap.baseChange_eq_lTensor]
  exact lTensor_exact A hf f.range.mkQ_surjective

/-- **Cokernels commute with extension of scalars.** The cokernel of the extension of scalars
`A ⊗ f` of an intertwining map `f` is the extension of scalars of the cokernel of `f`, for every
algebra `A`. -/
noncomputable def quotientRangeBaseChangeEquiv (f : ρ.IntertwiningMap σ) (A : Type*) [Ring A]
    [Algebra R A] :
    (f.baseChange A).range.quotient.Equiv (f.range.quotient.baseChange A) :=
  equivOfSurjectiveOfKerEq (f.baseChange A).range.mkQ (f.range.mkQ.baseChange A)
    (f.baseChange A).range.mkQ_surjective
    (by
      rw [coe_baseChange]
      exact LinearMap.baseChange_surjective A f.range.mkQ_surjective)
    (by
      rw [ker_baseChange_mkQ_range]
      ext x
      simp)

/-- The comparison of cokernels sends the class of `a ⊗ w` to `a ⊗ [w]`. -/
@[simp]
theorem quotientRangeBaseChangeEquiv_mk_tmul (f : ρ.IntertwiningMap σ) (A : Type*) [Ring A]
    [Algebra R A] (a : A) (w : W) :
    f.quotientRangeBaseChangeEquiv A (Submodule.Quotient.mk (a ⊗ₜ[R] w)) =
      a ⊗ₜ[R] Submodule.Quotient.mk w := by
  rw [quotientRangeBaseChangeEquiv]
  simpa using equivOfSurjectiveOfKerEq_apply (f.baseChange A).range.mkQ (f.range.mkQ.baseChange A)
    _ _ _ (a ⊗ₜ[R] w)

/-- The inverse of the comparison of cokernels sends `a ⊗ [w]` to the class of `a ⊗ w`. -/
@[simp]
theorem quotientRangeBaseChangeEquiv_symm_tmul_mk (f : ρ.IntertwiningMap σ) (A : Type*) [Ring A]
    [Algebra R A] (a : A) (w : W) :
    (f.quotientRangeBaseChangeEquiv A).symm (a ⊗ₜ[R] Submodule.Quotient.mk w) =
      Submodule.Quotient.mk (a ⊗ₜ[R] w) := by
  rw [← quotientRangeBaseChangeEquiv_mk_tmul, Equiv.symm_apply_apply]

end Representation.IntertwiningMap
