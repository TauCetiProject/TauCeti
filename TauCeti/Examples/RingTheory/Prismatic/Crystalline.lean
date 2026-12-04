/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.RingTheory.Prismatic.Crystalline
public import TauCeti.RingTheory.Prismatic.Orientation

/-!
# Checks for the crystalline prisms `(ℤ_p, (p))` and `(W(k), (p))`

The Frobenius lift of the prism `(ℤ_[p], (p))` is the identity, and the prism is perfect and
bounded. The Frobenius lift of `(W(k), (p))` is the Witt vector Frobenius. The reduction
`ℤ_[p] ⧸ (p)` of `(ℤ_[p], (p))` is `ZMod p`: in it `p = 0`, and it has exactly `p` elements.
The prism `(ℤ_[p], (p))` is crystalline, and it is oriented by `p`, with `δ p = 1 - p ^ (p - 1)`.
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

/-- The reduction of `(ℤ_[p], (p))` is `ZMod p`, through the reduction map `PadicInt.toZMod`. -/
example : ∃ e : ℤ_[p] ⧸ (Prism.padicInt (p := p)).ideal ≃+* ZMod p,
    ∀ x, e (Ideal.Quotient.mk _ x) = PadicInt.toZMod x :=
  ⟨((Ideal.quotEquivOfEq (by rw [Prism.padicInt_ideal, IsLocalRing.ker_residue,
      PadicInt.maximalIdeal_eq_span_p])).trans
      (RingHom.quotientKerEquivOfSurjective IsLocalRing.residue_surjective)).trans
    PadicInt.residueField, fun _ ↦ by
    simp [PadicInt.toZMod_eq_residueField_comp_residue]⟩

/-- In the reduction of `(ℤ_[p], (p))`, `p = 0`. -/
example : (p : ℤ_[p] ⧸ (Prism.padicInt (p := p)).ideal) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem, Prism.padicInt_ideal]
  exact Ideal.mem_span_singleton_self _

/-- The reduction of `(ℤ_[p], (p))` has exactly `p` elements. -/
example : Nat.card (ℤ_[p] ⧸ (Prism.padicInt (p := p)).ideal) = p := by
  rw [Prism.padicInt_ideal, ← PadicInt.maximalIdeal_eq_span_p, ← IsLocalRing.ker_residue]
  exact (Nat.card_congr ((RingHom.quotientKerEquivOfSurjective
    IsLocalRing.residue_surjective).trans PadicInt.residueField).toEquiv).trans (Nat.card_zmod p)

/-- The prism `(ℤ_[p], (p))` is crystalline. -/
example : (Prism.padicInt (p := p)).IsCrystalline :=
  Prism.isCrystalline_padicInt

/-- The prism `(ℤ_[p], (p))` is oriented by `p`, and `δ p = 1 - p ^ (p - 1)`. -/
example : ∃ d : Prism.Orientation (Prism.padicInt (p := p)),
    d.gen = p ∧ delta p d.gen = 1 - (p : ℤ_[p]) ^ (p - 1) :=
  ⟨.crystalline Prism.isCrystalline_padicInt, Prism.Orientation.crystalline_gen _,
    Prism.Orientation.delta_crystalline_gen _⟩

end TauCeti.CrystallinePrismChecks
