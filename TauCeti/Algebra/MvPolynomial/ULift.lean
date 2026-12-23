/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Ring.ULift
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Order.ULift
import TauCeti.Algebra.MvPolynomial.Eval

/-!
# Signs of integer polynomials on a universe lift

Mathlib orders the universe lift `ULift K` of a linearly ordered commutative ring `K` through
`ULift.down`. For this order, `ULift.up` is a strictly monotone ring isomorphism, so evaluating an
integer polynomial at `ULift.up ∘ z` has the same sign as evaluating it at `z`
(`MvPolynomial.sign_aeval_uliftUp_comp`). Consequently a sign condition on integer polynomials in
unknowns and parameters is solvable in `ULift K` at lifted parameters exactly when it is solvable in
`K` (`TauCeti.exists_sign_aeval_sumElim_ulift_iff`). This lets ordered fields of different
universes be compared inside a common universe.
-/

public section

universe u v

namespace MvPolynomial

/-- Evaluating an integer polynomial at `ULift.up ∘ z` has the same sign as evaluating it at `z`,
for the order on `ULift K` through `ULift.down`. -/
@[simp]
theorem sign_aeval_uliftUp_comp {K : Type u} [CommRing K] [LinearOrder K] {σ : Type*}
    (p : MvPolynomial σ ℤ) (z : σ → K) :
    SignType.sign (aeval (ULift.up.{v} ∘ z) p) = SignType.sign (aeval z p) := by
  let e : K ≃+* ULift.{v} K := ULift.ringEquiv.symm
  have he : StrictMono e := fun _ _ h ↦ h
  rw [show (ULift.up ∘ z : σ → ULift.{v} K) = e.toRingHom ∘ z from rfl, aeval_ringHom_comp]
  exact he.sign_comp _

end MvPolynomial

namespace TauCeti

open MvPolynomial SignType

/-- Passing from a linearly ordered commutative ring to its universe lift leaves the solvability
of an integer system with parameters unchanged. -/
theorem exists_sign_aeval_sumElim_ulift_iff {K : Type u} [CommRing K] [LinearOrder K]
    {σ κ ι : Type*} (p : ι → MvPolynomial (κ ⊕ σ) ℤ)
    (Φ : (ι → SignType) → Prop) (x : σ → K) :
    (∃ y : κ → ULift.{v} K, Φ fun i => sign (aeval (Sum.elim y (ULift.up ∘ x)) (p i))) ↔
      ∃ y : κ → K, Φ fun i => sign (aeval (Sum.elim y x) (p i)) := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨ULift.down ∘ y, ?_⟩
    have hz : Sum.elim y (ULift.up ∘ x) = ULift.up ∘ Sum.elim (ULift.down ∘ y) x := by
      ext (j | j) <;> rfl
    simpa only [hz, sign_aeval_uliftUp_comp] using hy
  · rintro ⟨y, hy⟩
    refine ⟨ULift.up ∘ y, ?_⟩
    simpa only [← Sum.comp_elim, sign_aeval_uliftUp_comp] using hy

end TauCeti
