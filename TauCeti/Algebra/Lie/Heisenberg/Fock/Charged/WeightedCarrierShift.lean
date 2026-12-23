/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Charged.Sector
public import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Weighted shifts on the full charged Fock carrier

An arbitrary scalar weight `χ lam mu` multiplies the oscillator state in charge `mu`
and moves it to charge `lam + mu`. The finite-support tensor equivalence and
`Finsupp.lsum` define this linear map on every mixed charged state, without a global
charge cutoff, a finite rank assumption, or invertibility of the weights.

The cocycle identity gives the composition law with `kap` acting before `lam`.
Left normalization gives the identity shift. These two results use separate hypotheses;
neither the construction nor composition requires a trivial weight.

Bakalov and Kac, *Twisted Modules over Lattice Vertex Algebras*, arXiv:math/0402315v3
(31 March 2004), §4.1, printed pages 8–9, equations (4.3) and (4.6), give the complex
lattice multiplication and left action with coefficient `ε(lam, mu)`. Here the ring,
charge monoid and weights are general algebraic data. This module supplies the weighted
carrier action, without asserting a lattice vertex algebra or locality.
-/

public section

noncomputable section

namespace TauCeti.HeisenbergFockSpace

variable {R H L : Type*} [CommRing R] [AddCommGroup H] [Module R H] [AddCommMonoid L]

open Classical in
/-- Weight every charge component by `χ lam mu` and shift it to `lam + mu`. -/
def weightedCarrierShift (χ : L → L → R) (lam : L) : Module.End R (ChargeCarrier R H L) :=
  Finsupp.lsum R (fun mu => χ lam mu • chargeSector (lam + mu)) ∘ₗ
    (TensorProduct.finsuppScalarRight R R (HeisenbergFockSpace R H) L).toLinearMap

open Classical in
/-- Every mixed state is shifted by the finite sum of its weighted oscillator components. -/
theorem weightedCarrierShift_apply (χ : L → L → R) (lam : L) (x : ChargeCarrier R H L) :
    weightedCarrierShift χ lam x =
      (TensorProduct.finsuppScalarRight R R (HeisenbergFockSpace R H) L x).sum
        (fun mu p => χ lam mu • chargeSector (lam + mu) p) := by
  classical
  simp only [weightedCarrierShift, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.lsum_apply]
  apply Finsupp.sum_congr
  intro mu _
  exact LinearMap.smul_apply ..

/-- A weighted shift acts on the entire oscillator state in a pure charge sector. -/
@[simp↓]
theorem weightedCarrierShift_chargeSector (χ : L → L → R) (lam mu : L)
    (p : HeisenbergFockSpace R H) :
    weightedCarrierShift χ lam (chargeSector mu p) = χ lam mu • chargeSector (lam + mu) p := by
  classical
  simp only [weightedCarrierShift, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    chargeSector_apply, TensorProduct.finsuppScalarRight_apply_tmul,
    Finsupp.sum_single_index, zero_smul, Finsupp.single_zero, one_smul,
    Finsupp.lsum_single, LinearMap.smul_apply]

/-- Left normalization makes the zero weighted shift the identity on all mixed states. -/
theorem weightedCarrierShift_zero (χ : L → L → R) (hzero : ∀ mu, χ 0 mu = 1) :
    weightedCarrierShift (H := H) χ 0 = LinearMap.id := by
  apply chargeCarrier_linearMap_ext
  intro mu p
  simp only [weightedCarrierShift_chargeSector, hzero, zero_add, one_smul, LinearMap.id_apply]

/-- The cocycle law gives the bundled composition, with the right shift acting first. -/
theorem weightedCarrierShift_comp (χ : L → L → R)
    (hcocycle : ∀ lam kap mu, χ lam kap * χ (lam + kap) mu = χ kap mu * χ lam (kap + mu))
    (lam kap : L) :
    (weightedCarrierShift (H := H) χ lam).comp (weightedCarrierShift χ kap) =
      χ lam kap • weightedCarrierShift χ (lam + kap) := by
  apply chargeCarrier_linearMap_ext
  intro mu p
  simp only [LinearMap.comp_apply, weightedCarrierShift_chargeSector, map_smul,
    LinearMap.smul_apply, smul_smul, ← hcocycle lam kap mu, add_assoc]

end TauCeti.HeisenbergFockSpace
