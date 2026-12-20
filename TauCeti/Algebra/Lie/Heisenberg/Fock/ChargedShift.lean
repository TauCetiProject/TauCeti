/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.ChargedMode

/-!
# Charged modes and linear charge shifts

The commutator holds at every integer mode on the entire tensor carrier. At zero it
records the additive change of charge weight; nonzero modes commute with the shift.
The positive sign agrees with Frenkel, *Vertex algebras and algebraic curves*,
arXiv:math/0007054v4, §3.3, printed page 875-13: the shift sends charge `mu` to
`mu + lam`. That page states nonzero-mode commutation; the zero-mode identity is
derived from its highest-weight and shift conventions, rather than quoted there.
This extends the existing carrier and charged-mode APIs without a new algebra or field.
-/

public section

noncomputable section

namespace TauCeti.HeisenbergFockSpace

variable {R H L : Type*} [CommRing R] [AddCommGroup H] [Module R H] [AddCommGroup L]

/-- The charged-mode shift commutator on all states, including mixed charge sectors. -/
theorem chargedMode_shift_commutator (B : LinearMap.BilinForm R H)
    (q : L →+ (H →ₗ[R] R)) (n : ℤ) (h : H) (lam : L)
    (x : ChargeCarrier R H L) :
    chargedMode B q n h (carrierShift lam x) -
        carrierShift lam (chargedMode B q n h x) =
      if n = 0 then q lam h • carrierShift lam x else 0 := by
  by_cases hn : n = 0
  · subst n
    simpa only [chargedMode_zero, chargeWeightAt_apply, ite_true] using
      chargeZeroMode_shift_commutator (chargeWeightAt q h) lam x
  · rw [chargedMode_of_ne_zero B q hn, ite_eq_right hn]
    exact sub_eq_zero.mpr (carrierShift_modeOperator B lam ⟨n, hn⟩ h x).symm

end TauCeti.HeisenbergFockSpace
