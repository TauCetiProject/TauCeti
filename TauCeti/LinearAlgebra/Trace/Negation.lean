/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Trace.Basic
public import TauCeti.Algebra.Module.EvenFunction
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The trace of pullback by negation

On functions on a finite additive group without elements of order two, such as a finite vector
space of characteristic different from two, pullback by negation has trace one: among the delta
functions only the delta function at zero is fixed.
This nonzero trace fixes the scalar ambiguity of parity in the finite Weil representation.

Since the even projector `TauCeti.evenPart` is the average of the identity and this pullback, its
trace, which is the dimension of the even functions, is `(|X| + 1) / 2`
(`TauCeti.two_mul_finrank_range_evenPart`). The gap of one between `|X|` and twice this dimension
is what makes the parity-determinant normalization of the finite Weil representation unique.
-/

public section

namespace LinearMap

/-- Pullback by negation on functions on a finite additive group has trace one if the group has no
nonzero element of order two, that is, if multiplication by two is injective. In particular this
applies to finite vector spaces in characteristic not two. -/
theorem trace_funLeft_neg (K : Type*) {X : Type*} [CommSemiring K] [AddCommGroup X] [Finite X]
    (h2 : ∀ x : X, x + x = 0 → x = 0) :
    trace K (X → K) (funLeft K K (fun x : X ↦ -x)) = 1 := by
  classical
  let := Fintype.ofFinite X
  have hneg (x : X) : -x = x ↔ x = 0 := by
    refine ⟨fun hx ↦ h2 x ?_, by rintro rfl; simp⟩
    simpa only [hx] using neg_add_cancel x
  rw [trace_eq_natCard_of_apply_basis_eq (Pi.basisFun K X) (π := fun x ↦ -x) ?_]
  · simp [hneg]
  · intro x
    ext y
    simp [Pi.basisFun_apply, Pi.single_apply, neg_eq_iff_eq_neg]

end LinearMap

namespace TauCeti

/-- **The dimension of the even functions.** On functions on a finite additive group without
nonzero elements of order two, such as a finite vector space of characteristic different from two,
the even functions have dimension `(|X| + 1) / 2`: twice the rank of the even projector is
`|X| + 1`. -/
theorem two_mul_finrank_range_evenPart (K : Type*) {X : Type*} [Field K] [CharZero K]
    [Invertible (2 : K)] [AddCommGroup X] [Finite X] (h2 : ∀ x : X, x + x = 0 → x = 0) :
    2 * Module.finrank K (LinearMap.range (evenPart K X K)) = Nat.card X + 1 := by
  let := Fintype.ofFinite X
  have hrank : LinearMap.trace K (X → K) (evenPart K X K) =
      Module.finrank K (LinearMap.range (evenPart K X K)) :=
    (LinearMap.IsIdempotentElem.isProj_range _ isIdempotentElem_evenPart).trace
  have htr : LinearMap.trace K (X → K) (evenPart K X K) = ⅟2 * (Nat.card X + 1) := by
    rw [evenPart_def, halfOneAdd_def, map_smul, map_add, LinearMap.trace_one,
      LinearMap.trace_funLeft_neg K h2, Module.finrank_fintype_fun_eq_card,
      Nat.card_eq_fintype_card, smul_eq_mul]
  apply Nat.cast_injective (R := K)
  rw [Nat.cast_mul, ← hrank, htr, ← mul_assoc, Nat.cast_ofNat, mul_invOf_self, one_mul,
    Nat.cast_add, Nat.cast_one]

end TauCeti
