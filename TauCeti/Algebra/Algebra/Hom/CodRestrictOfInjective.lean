/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
import TauCeti.Algebra.Algebra.Subalgebra.Basic

/-!
# Factoring an algebra homomorphism through an injective homomorphism

An algebra homomorphism `f : A → C` whose values lie in the range of an injective algebra
homomorphism `i : B → C` factors uniquely through `i`. This is the algebra version of
`LinearMap.codRestrictOfInjective` and `RingHom.codRestrictOfInjective`. The case where `f` is the
inclusion of a subalgebra is `Subalgebra.codRestrictOfInjective`; the general case is that one for
the range of `f`.

## Main declarations

* `AlgHom.codRestrictOfInjective`: the factorization of `f` through `i`.
* `AlgHom.codRestrictOfInjective_comp_apply` and `AlgHom.codRestrictOfInjective_comp`: composing
  the factorization with `i` recovers `f`.
* `AlgHom.eq_codRestrictOfInjective`: the factorization is unique.
* `AlgHom.exists_subalgebra_apply_eq`: for any `f : A → C`, a homomorphism `e : B → D` can be
  evaluated on the subalgebra of the elements of `A` whose image in `C` comes from `B`. An example
  is the specialization at `t = 0` of the elements whose image in the field of rational functions
  `k(t)` is a polynomial.
-/

public section

namespace AlgHom

variable {R A B C : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
  [Semiring C] [Algebra R C]

/-- The factorization of an algebra homomorphism `f : A →ₐ[R] C` through an injective algebra
homomorphism `i : B →ₐ[R] C` whose range contains the values of `f`. -/
noncomputable def codRestrictOfInjective (f : A →ₐ[R] C) (i : B →ₐ[R] C)
    (hi : Function.Injective i) (hf : ∀ a, f a ∈ i.range) : A →ₐ[R] B :=
  (f.range.codRestrictOfInjective i hi fun _ ⟨a, ha⟩ ↦ ha ▸ hf a).comp f.rangeRestrict

/-- Applying `i` to the factorization of `f` through `i` recovers `f`. -/
@[simp]
theorem codRestrictOfInjective_comp_apply (f : A →ₐ[R] C) (i : B →ₐ[R] C)
    (hi : Function.Injective i) (hf : ∀ a, f a ∈ i.range) (a : A) :
    i (f.codRestrictOfInjective i hi hf a) = f a := by
  rw [codRestrictOfInjective, comp_apply, Subalgebra.codRestrictOfInjective_comp_apply,
    coe_codRestrict]

/-- Composing `i` with the factorization of `f` through `i` recovers `f`. -/
@[simp]
theorem codRestrictOfInjective_comp (f : A →ₐ[R] C) (i : B →ₐ[R] C)
    (hi : Function.Injective i) (hf : ∀ a, f a ∈ i.range) :
    i.comp (f.codRestrictOfInjective i hi hf) = f :=
  AlgHom.ext (f.codRestrictOfInjective_comp_apply i hi hf)

/-- The factorization of `f` through `i` is the only homomorphism whose composite with `i` is
`f`. -/
theorem eq_codRestrictOfInjective {f : A →ₐ[R] C} {i : B →ₐ[R] C} (hi : Function.Injective i)
    (hf : ∀ a, f a ∈ i.range) {g : A →ₐ[R] B} (hg : i.comp g = f) :
    g = f.codRestrictOfInjective i hi hf :=
  (AlgHom.cancel_left hi).mp (hg.trans (f.codRestrictOfInjective_comp i hi hf).symm)

/-- Let `f : A → C` and `e : B → D` be algebra homomorphisms, and let `i : B → C` be an injective
one. The elements of `A` whose image in `C` comes from `B` form a subalgebra `S`, and there is an
algebra homomorphism `S → D` whose value at `x` is `e b` if `f x = i b`. -/
theorem exists_subalgebra_apply_eq {D : Type*} [Semiring D] [Algebra R D] (f : A →ₐ[R] C)
    {i : B →ₐ[R] C} (hi : Function.Injective i) (e : B →ₐ[R] D) :
    ∃ (S : Subalgebra R A) (g : S →ₐ[R] D), (∀ x, x ∈ S ↔ f x ∈ i.range) ∧
      ∀ x b, f x = i b → ∃ hx : x ∈ S, g ⟨x, hx⟩ = e b :=
  ⟨i.range.comap f,
    e.comp ((f.comp (i.range.comap f).val).codRestrictOfInjective i hi Subtype.property),
    fun _ ↦ Subalgebra.mem_comap .., fun _ b hxb ↦ ⟨⟨b, hxb.symm⟩,
      congrArg e (hi ((codRestrictOfInjective_comp_apply _ i hi Subtype.property _).trans hxb))⟩⟩

end AlgHom
