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
`f.range.quotient` of `σ` by the range of `f`. This file proves that it depends only on `f` up to
isomorphism, and that its formation commutes with every extension of scalars, flat or not, because
the tensor product is right exact.

## Main definitions

* `Representation.IntertwiningMap.quotientRangeCongr`: isomorphic intertwining maps have
  isomorphic cokernels.
* `Representation.IntertwiningMap.quotientRangeBaseChangeEquiv`: the cokernel of `A ⊗ f` is
  `A ⊗ coker f`.
-/

public section

open TensorProduct

namespace Representation.IntertwiningMap

variable {R G V W V' W' : Type*} [Monoid G] [AddCommGroup V] [AddCommGroup W] [AddCommGroup V']
  [AddCommGroup W']

section Congr

variable [Ring R] [Module R V] [Module R W] [Module R V'] [Module R W'] {ρ : Representation R G V}
  {σ : Representation R G W} {ρ' : Representation R G V'} {σ' : Representation R G W'}

/-- An isomorphism between two intertwining maps `f` and `f'` induces an isomorphism between their
cokernels. -/
noncomputable def quotientRangeCongr (f : ρ.IntertwiningMap σ) (f' : ρ'.IntertwiningMap σ')
    (e₁ : ρ.Equiv ρ') (e₂ : σ.Equiv σ') (h : ∀ v, e₂ (f v) = f' (e₁ v)) :
    f.range.quotient.Equiv f'.range.quotient :=
  .mk (Submodule.Quotient.equiv _ _ e₂.toLinearEquiv <| by
      have h' : e₂.toLinearEquiv ∘ₗ f.toLinearMap = f'.toLinearMap ∘ₗ e₁.toLinearEquiv :=
        LinearMap.ext h
      rw [range_toSubmodule, range_toSubmodule, ← LinearMap.range_comp, h',
        LinearMap.range_comp_of_range_eq_top _ e₁.toLinearEquiv.range]) fun g ↦ by
    ext w
    exact congrArg Submodule.Quotient.mk
      (IntertwiningMap.isIntertwining _ _ e₂.toIntertwiningMap g w)

/-- The isomorphism of cokernels induced by an isomorphism of intertwining maps, on classes. -/
@[simp]
theorem quotientRangeCongr_mk (f : ρ.IntertwiningMap σ) (f' : ρ'.IntertwiningMap σ')
    (e₁ : ρ.Equiv ρ') (e₂ : σ.Equiv σ') (h : ∀ v, e₂ (f v) = f' (e₁ v)) (w : W) :
    quotientRangeCongr f f' e₁ e₂ h (Submodule.Quotient.mk w) = Submodule.Quotient.mk (e₂ w) :=
  -- `quotientRangeCongr` is `Submodule.Quotient.equiv`, which computes on classes.
  (rfl)

end Congr

section BaseChange

variable [CommRing R] [Module R V] [Module R W] {ρ : Representation R G V}
  {σ : Representation R G W}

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

end BaseChange

end Representation.IntertwiningMap
