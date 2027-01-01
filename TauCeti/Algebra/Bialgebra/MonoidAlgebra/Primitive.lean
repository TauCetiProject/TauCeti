/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import Mathlib.RingTheory.Bialgebra.Primitive
import TauCeti.Algebra.Coalgebra.MonoidAlgebra
import TauCeti.Algebra.MonoidAlgebra.TensorProduct

/-!
# Primitive elements of monoid algebras

A monoid algebra `R[M]` has no nonzero primitive elements (`MonoidAlgebra.isPrimitiveElem_iff`),
because it is the diagonal coalgebra on `M`. For a commutative group `M`, whose group algebra is the
coordinate ring of the diagonalizable group `D(M)`, this says that every homomorphism `D(M) → 𝔾ₐ`
is trivial, over any commutative base ring. For instance there is no nontrivial homomorphism
`μ_p → 𝔾ₐ` in characteristic `p`.
-/

public section

namespace MonoidAlgebra

open Coalgebra

variable {R M : Type*} [CommSemiring R] [Monoid M]

/-- **A monoid algebra has no nonzero primitive elements.** -/
@[to_additive (dont_translate := R) (attr := simp)
/-- **An additive monoid algebra has no nonzero primitive elements.** -/]
theorem isPrimitiveElem_iff {x : MonoidAlgebra R M} :
    Bialgebra.IsPrimitiveElem R x ↔ x = 0 := by
  classical
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ .zero⟩
  -- Compare the coefficients of `Δ x = 1 ⊗ x + x ⊗ 1` at the diagonal indices `(m, m)`.
  have h {m : M} (hm : m ≠ 1) : x.coeff m = 0 := by
    simpa [hx.comul_eq_tmul_add_tmul, coeff_tensorEquiv_tmul, one_def, hm.symm] using
      (tensorEquiv_comul_apply x m m).symm
  have h₁ : x = single 1 (x.coeff 1) := by
    ext m
    by_cases hm : m = 1
    · simp [hm]
    · simp [h hm, Ne.symm hm]
  have h₂ : x.coeff 1 = 0 := by
    have := hx.counit_eq_zero
    rw [h₁] at this
    simpa using this
  rw [h₁, h₂, single_zero]

end MonoidAlgebra
