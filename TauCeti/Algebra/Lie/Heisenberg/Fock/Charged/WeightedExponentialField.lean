/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Charged.ExponentialField
public import TauCeti.Algebra.Lie.Heisenberg.Fock.Oscillator.Basic
public import TauCeti.Algebra.Lie.Heisenberg.Fock.Charged.WeightedCarrierShift

/-!
# Weighted charged exponential fields on the complete carrier

The ordered creation and annihilation factors first act in the original charge sector.
The weighted carrier shift then acts on every resulting coefficient. Its scalar weight
is evaluated at the input charge, while the exponent retains that same input charge.
All finite mixtures of oscillator states are included, without a mode or rank cutoff.

Bakalov and Kac, *Twisted Modules over Lattice Vertex Algebras*, arXiv:math/0402315v3
(31 March 2004), §4.1, printed pages 8–9, equations (4.6) and (4.12), give the complex
lattice shift and this factor order. Here the creation vector, integer exponent function,
and scalar weights are separate algebraic data. The lattice pairing compatibility,
cocycle sign, locality, and reconstruction remain separate obligations.
-/

public section
noncomputable section

namespace TauCeti.HeisenbergFockSpace

variable {R H L : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup H] [Module R H]
  [AddCommMonoid L]

/-- Apply the weighted shift to every coefficient of the full unshifted exponential field. -/
def weightedChargedExponentialField (χ : L → L → R) (B : LinearMap.BilinForm R H)
    (h : H) (w : L → ℤ) (lam : L) : VertexOperator R (ChargeCarrier R H L) where
  toFun x := HahnModule.of R
    (((HahnModule.of R).symm (chargedExponentialField B h w x)).map
      (weightedCarrierShift χ lam))
  map_add' x y := by
    apply HahnModule.ext
    funext k
    simp
  map_smul' r x := by
    apply HahnModule.ext
    funext k
    simp only [map_smul, RingHom.id_apply]
    -- Expose the identity HahnModule coefficient wrapper so the shift map_smul law applies.
    change (weightedCarrierShift χ lam)
      (r • ((HahnModule.of R).symm (chargedExponentialField B h w x)).coeff k) =
        r • (weightedCarrierShift χ lam)
          (((HahnModule.of R).symm (chargedExponentialField B h w x)).coeff k)
    exact map_smul (weightedCarrierShift χ lam) r _

open scoped VertexOperator in
/-- Every normalized coefficient is the weighted shift of the unshifted field coefficient. -/
theorem ncoeff_weightedChargedExponentialField (χ : L → L → R)
    (B : LinearMap.BilinForm R H) (h : H) (w : L → ℤ) (lam : L) (n : ℤ) :
    (weightedChargedExponentialField χ B h w lam)[[n]] =
      (weightedCarrierShift χ lam).comp ((chargedExponentialField B h w)[[n]]) := by
  apply LinearMap.ext
  intro x
  rw [VertexOperator.ncoeff_apply, HVertexOperator.coeff_apply_apply,
    LinearMap.comp_apply, VertexOperator.ncoeff_apply, HVertexOperator.coeff_apply_apply]
  -- HahnModule.of is the coefficient wrapper; its inverse cancels before the map coefficient law.
  change (((HahnModule.of R).symm (HahnModule.of R
    (((HahnModule.of R).symm (chargedExponentialField B h w x)).map
      (weightedCarrierShift χ lam)))).coeff (-n - 1)) = _
  rw [Equiv.symm_apply_apply, HahnSeries.map_coeff]

open scoped VertexOperator in
/-- The pure-sector coefficient has the input weight and the ordered three-factor coefficient. -/
theorem ncoeff_weightedChargedExponentialField_chargeSector (χ : L → L → R)
    (B : LinearMap.BilinForm R H) (h : H) (w : L → ℤ) (lam mu : L)
    (p : HeisenbergFockSpace R H) (n : ℤ) :
    ((weightedChargedExponentialField χ B h w lam)[[n]]) (chargeSector mu p) =
      χ lam mu • chargeSector (lam + mu)
        ((HahnSeries.single (w mu) 1 *
          HahnSeries.ofPowerSeries ℤ (HeisenbergFockSpace R H) (creationExponential h) *
          positiveExponentialLaurent B h p).coeff (-n - 1)) := by
  rw [ncoeff_weightedChargedExponentialField, LinearMap.comp_apply,
    ncoeff_chargedExponentialField_chargeSector, weightedCarrierShift_chargeSector]

open scoped VertexOperator in
/-- The coefficient in a pure charge sector is a weighted oscillator coefficient. -/
theorem ncoeff_weightedChargedExponentialField_chargeSector_oscillator (χ : L → L → R)
    (B : LinearMap.BilinForm R H) (h : H) (w : L → ℤ) (lam mu : L)
    (p : HeisenbergFockSpace R H) (n : ℤ) :
    ((weightedChargedExponentialField χ B h w lam)[[n]]) (chargeSector mu p) =
      χ lam mu • chargeSector (lam + mu)
        ((oscillatorExponentialField B h p).coeff (-n - 1 - w mu)) := by
  rw [ncoeff_weightedChargedExponentialField_chargeSector, mul_assoc,
    HahnSeries.coeff_single_mul, one_mul]
  rw [oscillatorExponentialField_apply]

open scoped VertexOperator in
open Classical in
/-- All coefficients of any mixed state are the finite sum of its weighted sector contributions. -/
theorem ncoeff_weightedChargedExponentialField_mixed (χ : L → L → R)
    (B : LinearMap.BilinForm R H) (h : H) (w : L → ℤ) (lam : L)
    (x : ChargeCarrier R H L) (n : ℤ) :
    ((weightedChargedExponentialField χ B h w lam)[[n]]) x =
      (TensorProduct.finsuppScalarRight R R (HeisenbergFockSpace R H) L x).sum
        (fun mu p => χ lam mu • chargeSector (lam + mu)
          ((HahnSeries.single (w mu) 1 *
            HahnSeries.ofPowerSeries ℤ (HeisenbergFockSpace R H) (creationExponential h) *
            positiveExponentialLaurent B h p).coeff (-n - 1))) := by
  classical
  rw [map_eq_sum_chargeSector]
  apply Finsupp.sum_congr
  intro mu _
  exact ncoeff_weightedChargedExponentialField_chargeSector χ B h w lam mu _ n

open scoped VertexOperator in
/-- The original charge exponent has the translated vacuum multiplied by its input weight. -/
theorem ncoeff_weightedChargedExponentialField_vacuum (χ : L → L → R)
    (B : LinearMap.BilinForm R H) (h : H) (w : L → ℤ) (lam mu : L) :
    ((weightedChargedExponentialField χ B h w lam)[[-w mu - 1]])
      (chargeSector mu (1 : HeisenbergFockSpace R H)) =
        χ lam mu • chargeSector (lam + mu) 1 := by
  rw [ncoeff_weightedChargedExponentialField, LinearMap.comp_apply,
    ncoeff_chargedExponentialField_vacuum, weightedCarrierShift_chargeSector]

open scoped VertexOperator in
/-- Zero creation parameter gives every oscillator state a weighted shifted monomial. -/
theorem ncoeff_weightedChargedExponentialField_zero_chargeSector (χ : L → L → R)
    (B : LinearMap.BilinForm R H) (w : L → ℤ) (lam mu : L)
    (p : HeisenbergFockSpace R H) (n : ℤ) :
    ((weightedChargedExponentialField χ B 0 w lam)[[n]]) (chargeSector mu p) =
      if w mu = -n - 1 then χ lam mu • chargeSector (lam + mu) p else 0 := by
  rw [ncoeff_weightedChargedExponentialField, LinearMap.comp_apply,
    ncoeff_chargedExponentialField_zero_chargeSector]
  split <;> simp [weightedCarrierShift_chargeSector]

end TauCeti.HeisenbergFockSpace
