/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.RingTheory.Ideal.Maps

/-!
# The kernel of a change of coefficients of monoid algebras

A homomorphism `f : R →+* S` of semirings, not necessarily commutative, induces a homomorphism
`R[M] →+* S[M]` of monoid algebras, which applies `f` to the coefficients. The coefficients of the
elements of the `n`th power of its kernel lie in the `n`th power of `ker f`. In particular the
kernel is a nilpotent ideal when `ker f` is. The additive versions contain the case `M = ℤ` of
Laurent polynomials.

For commutative `R` the kernel is the extension of `ker f` to `R[M]`
(`MonoidAlgebra.ker_mapRingHom`).

## Main results

* `MonoidAlgebra.coeff_mem_ker_pow`: the coefficients of the elements of the powers of the kernel.
* `MonoidAlgebra.isNilpotent_ker_mapRingHom`: the kernel is nilpotent when `ker f` is.
-/

public section

namespace MonoidAlgebra

variable {R S M : Type*} [Semiring R] [Semiring S] [Monoid M] {f : R →+* S}

/-- An element of a monoid algebra is killed by a change of coefficients exactly when all its
coefficients are. -/
@[to_additive (dont_translate := R S)
/-- An element of an additive monoid algebra is killed by a change of coefficients exactly when all
its coefficients are. -/]
theorem mem_ker_mapRingHom_iff {x : MonoidAlgebra R M} :
    x ∈ RingHom.ker (mapRingHom M f) ↔ ∀ m, x.coeff m ∈ RingHom.ker f := by
  rw [RingHom.mem_ker, ← coeff_inj]
  simp [Finsupp.ext_iff, coeff_mapRingHom]

/-- The coefficients of an element of the `n`th power of the kernel of a change of coefficients `f`
lie in `(ker f) ^ n`. -/
@[to_additive (dont_translate := R S)
/-- The coefficients of an element of the `n`th power of the kernel of a change of coefficients `f`
lie in `(ker f) ^ n`. -/]
theorem coeff_mem_ker_pow {n : ℕ} {x : MonoidAlgebra R M}
    (hx : x ∈ RingHom.ker (mapRingHom M f) ^ n) (m : M) : x.coeff m ∈ RingHom.ker f ^ n := by
  classical
  induction n generalizing x m with
  | zero => simp [Submodule.pow_zero, Ideal.one_eq_top]
  | succ n ih =>
    rw [Submodule.pow_succ] at hx ⊢
    induction hx using Submodule.mul_induction_on' generalizing m with
    | mem_mul_mem y hy z hz =>
      rw [coeff_mul]
      refine sum_mem fun a _ ↦ sum_mem fun b _ ↦ ?_
      dsimp only
      split_ifs
      · exact Ideal.mul_mem_mul (ih hy a) (mem_ker_mapRingHom_iff.1 hz b)
      · exact zero_mem _
    | add y _ z _ hy hz => simpa using add_mem (hy m) (hz m)

/-- If the kernel of a homomorphism of coefficient semirings is nilpotent, then so is the kernel of
the induced homomorphism of monoid algebras. -/
@[to_additive (dont_translate := R S)
/-- If the kernel of a homomorphism of coefficient semirings is nilpotent, then so is the kernel of
the induced homomorphism of additive monoid algebras, such as Laurent polynomials. -/]
theorem isNilpotent_ker_mapRingHom (hf : IsNilpotent (RingHom.ker f)) :
    IsNilpotent (RingHom.ker (mapRingHom M f)) := by
  obtain ⟨n, hn⟩ := hf
  refine ⟨n, (Submodule.eq_bot_iff _).2 fun x hx ↦ ?_⟩
  ext m
  simpa [hn] using coeff_mem_ker_pow hx m

end MonoidAlgebra
