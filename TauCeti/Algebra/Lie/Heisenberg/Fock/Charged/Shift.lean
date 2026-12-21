/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Charged.Mode

/-!
# Charged modes and linear charge shifts

For lattice charges, the tensor carrier models the direct sum of charged Fock modules
underlying a lattice vertex algebra. Its shifts and charged modes are inputs to the vertex
operators on that space.

The commutator of the charged mode `chargedMode B q n h` with the charge shift
`carrierShift lam` is computed for every integer `n` on the entire tensor carrier. At zero it
records the additive change of charge weight; nonzero modes commute with the shift.
The shift sends charge `mu` to `mu + lam`, so the zero-mode commutator has coefficient
`q lam h` with a positive sign.

Frenkel, *Vertex algebras and algebraic curves*, arXiv:math/0007054v4, §3.3,
printed page 875-13 states this shift direction and nonzero-mode commutation for
complex rank-one Fock modules.
-/

public section

noncomputable section

namespace TauCeti.HeisenbergFockSpace

variable {R H L : Type*} [CommRing R] [AddCommGroup H] [Module R H] [AddCommGroup L]

/-- The charged-mode shift commutator on all states, including mixed charge sectors. -/
theorem chargedMode_carrierShift_commutator (B : LinearMap.BilinForm R H)
    (q : L →+ (H →ₗ[R] R)) (n : ℤ) (h : H) (lam : L)
    (x : ChargeCarrier R H L) :
    chargedMode B q n h (carrierShift lam x) -
        carrierShift lam (chargedMode B q n h x) =
      if n = 0 then q lam h • carrierShift lam x else 0 := by
  by_cases hn : n = 0
  · subst n
    simpa only [chargedMode_zero, chargeWeightAt_apply, ite_true] using
      chargeZeroMode_carrierShift_commutator (chargeWeightAt q h) lam x
  · rw [chargedMode_of_ne_zero B q hn, ite_eq_right hn]
    exact sub_eq_zero.mpr (carrierShift_rTensor lam (modeOperator B n h) x).symm

end TauCeti.HeisenbergFockSpace
