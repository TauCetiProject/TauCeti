/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Oscillator.Creation
public import TauCeti.Algebra.Lie.Heisenberg.Fock.Oscillator.PositiveMode
public import TauCeti.Algebra.Lie.Heisenberg.Fock.Charged.Weighted.FieldCharge

/-!
# Integer current covariance of the full weighted charged field

For a symmetric pairing `B` and charge weight `q lam = B.flip h`, the commutator of the
current mode `u(m)` with `Y[[n]]` is `B u h • Y[[m + n]]` on the entire charged carrier.

This is the mode form of Bakalov and Kac, *Twisted Modules over Lattice Vertex Algebras*,
arXiv:math/0402315v3, §4.1, printed page 9, equation (4.13). Here the pairing `B`,
charge weight `q`, and scalar shift weights `χ` are algebraic data; the statement
concerns the current commutator, independently of charged-field locality.
-/

public section
noncomputable section

namespace TauCeti.HeisenbergFockSpace

open scoped VertexOperator
open _root_.SymmetricAlgebra

variable {R H L : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup H] [Module R H]
  [AddCommMonoid L]

private theorem modeOperator_oscillator_coeff (B : LinearMap.BilinForm R H)
    (hB : B.IsSymm) (u h : H) {m : ℤ} (hm : m ≠ 0)
    (p : HeisenbergFockSpace R H) (k : ℤ) :
    modeOperator B m u ((oscillatorExponentialField B h p).coeff k) -
        (oscillatorExponentialField B h (modeOperator B m u p)).coeff k =
      B u h • (oscillatorExponentialField B h p).coeff (k - m) := by
  cases m with
  | ofNat j =>
    cases j with
    | zero => exact (hm rfl).elim
    | succ j =>
      rw [modeOperator_ofNat_succ]
      have hc := congrArg (fun f : HahnSeries ℤ (HeisenbergFockSpace R H) ↦ f.coeff k)
        (oscillatorExponentialField_annihilation B j u h p)
      simpa only [modeOperator_ofNat_succ, HahnSeries.coeff_sub, HahnSeries.map_coeff,
        HahnSeries.coeff_single_mul, Algebra.smul_def, Int.ofNat_eq_natCast,
        Derivation.coeFn_coe] using hc
  | negSucc j =>
    rw [modeOperator_negSucc]
    simp only [LinearMap.mulLeft_apply]
    have hc := congrArg (fun f : HahnSeries ℤ (HeisenbergFockSpace R H) ↦ f.coeff k)
      (oscillatorExponentialField_creation B h (Finsupp.single j u) p)
    simpa only [positiveExponentialContraction_eval_inverse, HahnSeries.coeff_sub,
      HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero, Algebra.smul_def,
      hB.eq h u, Int.negSucc_eq, Finsupp.sum_single_index, map_zero,
      HahnSeries.single_eq_zero, Int.natCast_add, Int.natCast_one] using hc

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
    have hc := modeOperator_oscillator_coeff B hB u h hm p (-n - 1 - w mu)
    have he : -n - 1 - w mu - m = -(m + n) - 1 - w mu := by omega
    rw [he] at hc
    have hs := congrArg (fun v ↦ χ lam mu • chargeSector (lam + mu) v) hc
    simp only [map_sub, smul_sub, map_smul, smul_smul] at hs
    simpa only [smul_smul, mul_comm (χ lam mu) (B u h)] using hs

end TauCeti.HeisenbergFockSpace
