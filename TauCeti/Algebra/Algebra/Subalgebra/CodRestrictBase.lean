/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice

import TauCeti.Algebra.Algebra.Subalgebra.Lattice

/-!
# Algebra maps with values in the image of the base ring

Let `A` be an `R`-algebra such that `R → A` is injective. An algebra map `S → A` over `R` whose
values lie in the image of `R` is the composite of an algebra map `S → R` with `R → A`. An example
is the counit of a Hopf algebra over the fraction field of `R`, restricted to a form over `R`.

More generally, let `f : S → B` and `e : P → C` be algebra maps over `R`, and let `P` be embedded in
`B`. Then `e` can be evaluated at the elements of `S` whose image in `B` lies in `P`. An example is
the specialization at `t = 0` of the elements of `S` whose image in the field of rational functions
`k(t)` is a polynomial.

## Main definitions

* `AlgHom.codRestrictBase`: the map `S → R`.

## Main results

* `AlgHom.algebraMap_codRestrictBase`: its composite with `R → A` is the given map.
* `AlgHom.exists_subalgebra_apply_eq`: evaluation of `e : P → C` on the subalgebra of the elements
  of `S` whose image in `B` lies in `P`.
-/

public section

namespace AlgHom

variable {R A S : Type*} [CommSemiring R] [Semiring A] [Semiring S] [Algebra R A] [Algebra R S]
  [FaithfulSMul R A]

/-- An algebra map `φ : S → A` over `R` with values in the image of `R`, as a map to `R`, for an
injective map `R → A`. -/
noncomputable def codRestrictBase (φ : S →ₐ[R] A) (h : ∀ x, φ x ∈ (⊥ : Subalgebra R A)) :
    S →ₐ[R] R :=
  (Algebra.botEquivOfInjective (FaithfulSMul.algebraMap_injective R A)).toAlgHom.comp
    (φ.codRestrict _ h)

/-- The composite of `φ.codRestrictBase h : S → R` with `R → A` is `φ`. -/
@[simp]
theorem algebraMap_codRestrictBase (φ : S →ₐ[R] A) (h : ∀ x, φ x ∈ (⊥ : Subalgebra R A)) (x : S) :
    algebraMap R A (φ.codRestrictBase h x) = φ x := by
  rw [codRestrictBase, comp_apply]
  exact (Algebra.algebraMap_botEquivOfInjective _ _).trans (coe_codRestrict φ _ h x)

omit [FaithfulSMul R A] in
/-- Let `f : S → A` and `e : P → C` be algebra maps over `R`, and let `i : P → A` be an injective
one. On the subalgebra `S'` of the elements of `S` whose image in `A` comes from `P` there is an
algebra map `S' → C` whose value at `x` is `e p` if `f x = i p`. -/
theorem exists_subalgebra_apply_eq {P C : Type*} [Semiring P] [Semiring C] [Algebra R P]
    [Algebra R C] (f : S →ₐ[R] A) {i : P →ₐ[R] A} (hi : Function.Injective i) (e : P →ₐ[R] C) :
    ∃ (S' : Subalgebra R S) (g : S' →ₐ[R] C),
      ∀ x p, f x = i p → ∃ hx : x ∈ S', g ⟨x, hx⟩ = e p := by
  let f' : i.range.comap f →ₐ[R] i.range :=
    (f.comp (i.range.comap f).val).codRestrict i.range fun x ↦ x.property
  refine ⟨i.range.comap f, (e.comp (AlgEquiv.ofInjective i hi).symm.toAlgHom).comp f',
    fun x p hxp ↦ ⟨⟨p, hxp.symm⟩, ?_⟩⟩
  have : f' ⟨x, p, hxp.symm⟩ = AlgEquiv.ofInjective i hi p :=
    Subtype.ext ((coe_codRestrict _ _ _ _).trans hxp)
  simp [this]

end AlgHom
