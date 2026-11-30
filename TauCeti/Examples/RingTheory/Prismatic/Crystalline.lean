/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.RingTheory.Prismatic.Crystalline

/-!
# Checks for the crystalline prisms `(ℤ_p, (p))` and `(W(k), (p))`

The Frobenius lift of the prism `(ℤ_[p], (p))` is the identity, and the prism is perfect and
bounded. The Frobenius lift of `(W(k), (p))` is the Witt vector Frobenius. The reduction
`ℤ_[p] ⧸ (p)` of `(ℤ_[p], (p))` is `ZMod p`: in it `p = 0`, and it has exactly `p` elements.
-/

public section

namespace TauCeti.CrystallinePrismChecks

open DeltaRing

variable (p : ℕ) [Fact p.Prime]

/-- The Frobenius lift of the prism `(ℤ_[p], (p))` is the identity. -/
example : frobenius p ℤ_[p] = RingHom.id ℤ_[p] :=
  frobenius_padicInt

/-- The prism `(ℤ_[p], (p))` is perfect and bounded. -/
example : IsPerfect p ℤ_[p] ∧ (Prism.padicInt (p := p)).IsBounded :=
  ⟨isPerfect_padicInt, Prism.isBounded_padicInt⟩

/-- The Frobenius lift of the prism `(W(k), (p))` is the Witt vector Frobenius. -/
example (k : Type*) [CommRing k] [CharP k p] [PerfectRing k p] :
    frobenius p (WittVector p k) = WittVector.frobenius :=
  frobenius_wittVector

/-- The reduction of `(ℤ_[p], (p))` is `ZMod p`, through the reduction map
`PadicInt.toZMod`. -/
noncomputable def reductionEquiv : ℤ_[p] ⧸ (Prism.padicInt (p := p)).ideal ≃+* ZMod p :=
  (Ideal.quotEquivOfEq (by
    rw [Prism.padicInt_ideal, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p])).trans
    (RingHom.quotientKerEquivOfSurjective fun x ↦ by
      obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective x
      exact ⟨n, map_natCast _ n⟩)

/-- In the reduction of `(ℤ_[p], (p))`, `p = 0`. -/
theorem natCast_eq_zero : (p : ℤ_[p] ⧸ (Prism.padicInt (p := p)).ideal) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem, Prism.padicInt_ideal]
  exact Ideal.mem_span_singleton_self _

/-- The reduction of `(ℤ_[p], (p))` has exactly `p` elements. -/
theorem card_reduction : Nat.card (ℤ_[p] ⧸ (Prism.padicInt (p := p)).ideal) = p := by
  rw [Nat.card_congr (reductionEquiv p).toEquiv, Nat.card_zmod]

end TauCeti.CrystallinePrismChecks
