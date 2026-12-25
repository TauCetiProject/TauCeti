/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Charged.Weighted.ExponentialField
import TauCeti.Algebra.Lie.Heisenberg.Fock.Oscillator.Mode

/-!
# Current covariance of the weighted charged exponential field

Every coefficient of the field moves the original charge by `lam`. An additive
charge functional therefore gives the zero-mode commutator on the entire charged carrier.
For a symmetric pairing `B` and charge weight `q lam = B.flip h`, every current mode
`u(m)` has commutator `B u h • Y[[m + n]]` with the normalized coefficient `Y[[n]]`.

Bakalov and Kac, *Twisted Modules over Lattice Vertex Algebras*, arXiv:math/0402315v3
(31 March 2004), §4.1, printed page 9, equation (4.13), give the
current–charged-field commutator. Here the pairing, charge weight, integer exponent
function and scalar shift weights are algebraic data.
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

/-- For a symmetric pairing `B` and charge weight `q lam = B.flip h`, the normalized coefficients
satisfy `⁅u(m), Y[[n]]⁆ = B u h • Y[[m + n]]`. -/
theorem lie_chargedMode_ncoeff_weightedChargedExponentialField
    (B : LinearMap.BilinForm R H) (hB : B.IsSymm) (q : L →+ (H →ₗ[R] R))
    (χ : L → L → R) (h : H) (w : L → ℤ) (lam : L)
    (hq : q lam = B.flip h) (u : H) (m n : ℤ) :
    ⁅chargedMode B q m u, (weightedChargedExponentialField χ B h w lam)[[n]]⁆ =
      B u h • (weightedChargedExponentialField χ B h w lam)[[m + n]] := by
  by_cases hm : m = 0
  · subst m
    have hqu : q lam u = B u h := congrArg (fun f : H →ₗ[R] R ↦ f u) hq
    simpa only [chargedMode_zero, chargeWeightAt_apply, hqu, zero_add] using
      lie_chargeZeroMode_ncoeff_weightedChargedExponentialField
        (chargeWeightAt q u) χ B h w lam n
  · -- The associative endomorphism Lie bracket is composition minus reverse composition.
    rw [LieRing.of_associative_ring_bracket, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
    apply chargeCarrier_linearMap_ext
    intro mu p
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      ncoeff_weightedChargedExponentialField_chargeSector_oscillator, map_smul,
      chargedMode_chargeSector_of_ne_zero B q hm]
    have hc := modeOperator_oscillatorExponentialField_coeff B hB u h hm p (-n - 1 - w mu)
    have he : -n - 1 - w mu - m = -(m + n) - 1 - w mu := by omega
    rw [he] at hc
    have hs := congrArg (fun v ↦ χ lam mu • chargeSector (lam + mu) v) hc
    simp only [map_sub, smul_sub, map_smul, smul_smul] at hs
    simpa only [smul_smul, mul_comm (χ lam mu) (B u h)] using hs

end TauCeti.HeisenbergFockSpace
