/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.SeparableClosure
public import TauCeti.FieldTheory.Separable.AlgHom

/-!
# Algebra maps into the relative separable closure

For a separable `F`-algebra `A`, the inclusion of the relative separable closure of `F` in
`E` induces a bijection on algebra maps from `A`. Its inverse changes only the codomain.
For example an embedding of a finite extension of `ℚ_p` into an algebraic closure of
`ℚ_p` labels the same map into the separable closure used for the absolute Galois group.

The direction of `separableClosure.algHomEquiv` follows `normalClosure.algHomEquiv`.
-/

public section

namespace separableClosure

variable {F A E : Type*} [Field F] [Ring A] [Algebra F A] [Algebra.IsSeparable F A]
  [Field E] [Algebra F E]

/-- Algebra maps from a separable algebra factor uniquely through the relative separable
closure. The source need not be a field and the maps need not be injective. -/
@[expose] def algHomEquiv :
    (A →ₐ[F] separableClosure F E) ≃ (A →ₐ[F] E) where
  toFun := (separableClosure F E).val.comp
  invFun f := f.codRestrict _ fun x ↦
    mem_separableClosure_iff.mpr (IsSeparable.algHom f (Algebra.IsSeparable.isSeparable F x))

@[simp] theorem algHomEquiv_apply_apply (f : A →ₐ[F] separableClosure F E) (x : A) :
    algHomEquiv f x = (f x : E) :=
  rfl

@[simp] theorem coe_algHomEquiv_symm_apply (f : A →ₐ[F] E) (x : A) :
    (algHomEquiv.symm f x : E) = f x :=
  rfl

/-- Restricting a label along an algebra map commutes with changing its codomain. -/
theorem algHomEquiv_symm_comp {B : Type*} [Ring B] [Algebra F B] [Algebra.IsSeparable F B]
    (f : A →ₐ[F] E) (g : B →ₐ[F] A) :
    algHomEquiv.symm (f.comp g) = (algHomEquiv.symm f).comp g :=
  rfl

/-- Transporting a label by a field isomorphism acts on its factorization by the induced
isomorphism of relative separable closures. -/
theorem algHomEquiv_symm_algEquiv_comp {K : Type*} [Field K] [Algebra F K]
    (e : E ≃ₐ[F] K) (f : A →ₐ[F] E) :
    algHomEquiv.symm (e.toAlgHom.comp f) =
      e.separableClosure.toAlgHom.comp (algHomEquiv.symm f) :=
  rfl

end separableClosure
