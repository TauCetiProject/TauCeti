/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Charged.Weighted.ExponentialField

/-!
# Charge-zero-mode covariance of the full weighted exponential field

Every coefficient of the field moves the original charge by `lam`. An additive
charge functional consequently gives the commutator `q lam` times that coefficient,
on the entire mixed Fock carrier. The creation and annihilation factors, integer
exponent function, and scalar weights remain arbitrary algebraic data.

Bakalov and Kac, *Twisted Modules over Lattice Vertex Algebras*, arXiv:math/0402315v3
(31 March 2004), §4.1, printed page 9, equation (4.13), give the
current–charged-field commutator. Its zero-current-mode specialization has weight
`(h|lam)`. This module proves the corresponding coefficient identity for an additive
`q`; it does not assert the other current modes, lattice pairing compatibility,
charged–charged locality, or reconstruction of a vertex algebra.
-/

public section
noncomputable section
namespace TauCeti.HeisenbergFockSpace
open scoped VertexOperator

variable {R H L : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup H] [Module R H]
  [AddCommMonoid L]

/-- Every full weighted field coefficient has the positive charge-zero-mode commutator. -/
theorem lie_chargeZeroMode_ncoeff_weightedChargedExponentialField (q : L →+ R)
    (χ : L → L → R) (B : LinearMap.BilinForm R H) (h : H) (w : L → ℤ)
    (lam : L) (n : ℤ) :
    ⁅chargeZeroMode (H := H) q, (weightedChargedExponentialField χ B h w lam)[[n]]⁆ =
      q lam • (weightedChargedExponentialField χ B h w lam)[[n]] := by
  rw [LieRing.of_associative_ring_bracket, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
  apply chargeCarrier_linearMap_ext
  intro mu p
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    ncoeff_weightedChargedExponentialField_chargeSector, chargeZeroMode_chargeSector,
    map_smul, smul_smul]
  rw [map_add, mul_add, add_smul, mul_comm (χ lam mu) (q mu), add_sub_cancel_right,
    mul_comm (χ lam mu) (q lam)]

/-- Every mixed carrier state satisfies the same normalized-coefficient charge commutator. -/
theorem chargeZeroMode_ncoeff_weightedChargedExponentialField_apply (q : L →+ R)
    (χ : L → L → R) (B : LinearMap.BilinForm R H) (h : H) (w : L → ℤ)
    (lam : L) (n : ℤ) (x : ChargeCarrier R H L) :
    chargeZeroMode q (((weightedChargedExponentialField χ B h w lam)[[n]]) x) -
        ((weightedChargedExponentialField χ B h w lam)[[n]]) (chargeZeroMode q x) =
      q lam • ((weightedChargedExponentialField χ B h w lam)[[n]]) x := by
  have hx := LinearMap.congr_fun
    (lie_chargeZeroMode_ncoeff_weightedChargedExponentialField q χ B h w lam n) x
  simpa only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
    mul_apply_eq_comp, LinearMap.smul_apply] using hx


end TauCeti.HeisenbergFockSpace
