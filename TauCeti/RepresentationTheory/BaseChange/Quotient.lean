/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Subrepresentation.Quotient
import TauCeti.LinearAlgebra.TensorProduct.Quotient

/-!
# Cokernels of intertwining maps and extension of scalars

The cokernel of an intertwining map `f : ρ → σ` of representations of a monoid is the quotient
`f.range.quotient` of `σ` by the range of `f`. This file proves that its formation commutes with
every extension of scalars, flat or not: `LinearMap.cokernelBaseChangeEquiv` is equivariant.

## Main definitions

* `Representation.IntertwiningMap.quotientRangeBaseChangeEquiv`: the cokernel of `A ⊗ f` is
  `A ⊗ coker f`.
-/

public section

open TensorProduct

namespace Representation.IntertwiningMap

variable {R G V W : Type*} [CommRing R] [Monoid G] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] {ρ : Representation R G V} {σ : Representation R G W}

/-- **Cokernels commute with extension of scalars.** The cokernel of the extension of scalars
`A ⊗ f` of an intertwining map `f` is the extension of scalars of the cokernel of `f`, for every
commutative algebra `A`. The underlying linear equivalence is the inverse of
`LinearMap.cokernelBaseChangeEquiv`. -/
noncomputable def quotientRangeBaseChangeEquiv (f : ρ.IntertwiningMap σ) (A : Type*) [CommRing A]
    [Algebra R A] :
    (f.baseChange A).range.quotient.Equiv (f.range.quotient.baseChange A) :=
  let e : ((A ⊗[R] W) ⧸ (f.baseChange A).range.toSubmodule) ≃ₗ[A] A ⊗[R] (W ⧸ f.range.toSubmodule) :=
    (Submodule.quotEquivOfEq _ _ <| by rw [range_toSubmodule, toLinearMap_baseChange]).trans
      (f.toLinearMap.cokernelBaseChangeEquiv (S := A)).symm
  .mk e fun g ↦ by
    -- On classes `quotEquivOfEq` is the identity, so `e` computes as the linear equivalence does.
    have he (w : W) : e (Submodule.Quotient.mk (1 ⊗ₜ[R] w)) = 1 ⊗ₜ[R] Submodule.Quotient.mk w :=
      f.toLinearMap.cokernelBaseChangeEquiv_symm_mk_tmul 1 w
    -- `quotient_apply_mk` is stated for `⟦w⟧`, which is `Submodule.Quotient.mk w` by definition.
    have hf (w : W) : f.range.quotient g (Submodule.Quotient.mk w) =
        Submodule.Quotient.mk (σ g w) := f.range.quotient_apply_mk g w
    have hf' (w : A ⊗[R] W) : (f.baseChange A).range.quotient g (Submodule.Quotient.mk w) =
        Submodule.Quotient.mk (σ.baseChange A g w) := (f.baseChange A).range.quotient_apply_mk g w
    ext w
    simp [he, hf, hf', baseChange_apply]

/-- The comparison of cokernels sends the class of `a ⊗ w` to `a ⊗ [w]`. -/
@[simp]
theorem quotientRangeBaseChangeEquiv_mk_tmul (f : ρ.IntertwiningMap σ) (A : Type*) [CommRing A]
    [Algebra R A] (a : A) (w : W) :
    f.quotientRangeBaseChangeEquiv A (Submodule.Quotient.mk (a ⊗ₜ[R] w)) =
      a ⊗ₜ[R] Submodule.Quotient.mk w :=
  -- On classes `quotientRangeBaseChangeEquiv` is this linear equivalence, by definition.
  f.toLinearMap.cokernelBaseChangeEquiv_symm_mk_tmul a w

/-- The inverse of the comparison of cokernels sends `a ⊗ [w]` to the class of `a ⊗ w`. -/
@[simp]
theorem quotientRangeBaseChangeEquiv_symm_tmul_mk (f : ρ.IntertwiningMap σ) (A : Type*)
    [CommRing A] [Algebra R A] (a : A) (w : W) :
    (f.quotientRangeBaseChangeEquiv A).symm (a ⊗ₜ[R] Submodule.Quotient.mk w) =
      Submodule.Quotient.mk (a ⊗ₜ[R] w) := by
  rw [← quotientRangeBaseChangeEquiv_mk_tmul, Equiv.symm_apply_apply]

end Representation.IntertwiningMap
