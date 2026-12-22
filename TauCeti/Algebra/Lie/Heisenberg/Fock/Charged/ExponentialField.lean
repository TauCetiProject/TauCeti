/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Creation.Product
public import TauCeti.Algebra.Lie.Heisenberg.Fock.PositiveLaurent
public import TauCeti.Algebra.Lie.Heisenberg.Fock.Charged.Sector
public import TauCeti.Algebra.Vertex.VertexOperator
public import Mathlib.RingTheory.HahnSeries.PowerSeries

/-!
# Charged exponential fields on the full tensor carrier

The annihilation factor first produces a polynomial in the inverse variable on every
oscillator state. The creation power series then multiplies its Laurent interpretation.
The original sector supplies the integer exponent, and the resulting coefficients are
included in the original charge sector. Finite charge support makes the construction
linear on the entire mixed carrier.

Frenkel, arXiv:math/0007054v4, printed page 875-13 specifies this factor order in the
complex rank-one lattice model. This algebraic construction takes an integer exponent
function as data. Locality, a lattice cocycle, and a complete vertex-algebra assignment
are separate obligations.
-/

public section
noncomputable section
attribute [local instance 2000] HahnSeries.instAlgebra

namespace TauCeti.HeisenbergFockSpace
variable {R H L : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup H] [Module R H]

open Classical in
/-- The complete ordered exponential expression, with a supplied integral sector exponent. -/
def chargedExponentialField (B : LinearMap.BilinForm R H) (h : H) (w : L → ℤ)
    : VertexOperator R (ChargeCarrier R H L) :=
  ({ toFun := HahnModule.of R
     map_add' := HahnModule.of_add
     map_smul' := HahnModule.of_smul } :
    HahnSeries ℤ (ChargeCarrier R H L) →ₗ[R] HahnModule ℤ R (ChargeCarrier R H L)) ∘ₗ
  (Finsupp.lsum R fun mu =>
    { toFun := fun p =>
        (((HahnSeries.single (w mu) 1 *
          HahnSeries.ofPowerSeries ℤ (HeisenbergFockSpace R H) (creationExponential h)) *
          positiveExponentialLaurent B h p).map (chargeSector mu))
      map_add' := by
        intro p q
        apply HahnSeries.ext
        funext k
        simp [map_add, mul_add]
      map_smul' := by
        intro r p
        apply HahnSeries.ext
        funext k
        simp [map_smul] }) ∘ₗ
    (TensorProduct.finsuppScalarRight R R (HeisenbergFockSpace R H) L).toLinearMap

/-- Every oscillator state at a fixed charge is acted on by the ordered three factors. -/
theorem chargedExponentialField_chargeSector (B : LinearMap.BilinForm R H) (h : H)
    (w : L → ℤ) (mu : L) (p : HeisenbergFockSpace R H) :
    chargedExponentialField B h w (chargeSector mu p) = HahnModule.of R
      (((HahnSeries.single (w mu) 1 *
        HahnSeries.ofPowerSeries ℤ (HeisenbergFockSpace R H) (creationExponential h)) *
        positiveExponentialLaurent B h p).map (chargeSector mu)) := by
  classical
  simp only [chargedExponentialField, LinearMap.comp_apply, chargeSector_apply,
    LinearEquiv.coe_toLinearMap, TensorProduct.finsuppScalarRight_apply_tmul,
    Finsupp.lsum_apply, zero_smul, Finsupp.single_zero, Finsupp.sum_single_index,
    one_smul, map_zero]
  -- The outer linear map has HahnModule.of R as its declared function.
  rfl

open scoped VertexOperator in
/-- All normalized coefficients retain the original exponent and the original sector. -/
theorem ncoeff_chargedExponentialField_chargeSector (B : LinearMap.BilinForm R H) (h : H)
    (w : L → ℤ) (mu : L) (p : HeisenbergFockSpace R H) (n : ℤ) :
    ((chargedExponentialField B h w)[[n]]) (chargeSector mu p) =
      chargeSector mu
        ((HahnSeries.single (w mu) 1 *
          HahnSeries.ofPowerSeries ℤ (HeisenbergFockSpace R H) (creationExponential h) *
          positiveExponentialLaurent B h p).coeff (-n - 1)) := by
  rw [VertexOperator.ncoeff_apply, HVertexOperator.coeff_apply_apply,
    chargedExponentialField_chargeSector]
  simp

/-- The full expression on each charge vacuum has the creation factor and the original exponent. -/
theorem chargedExponentialField_vacuum (B : LinearMap.BilinForm R H) (h : H)
    (w : L → ℤ) (mu : L) :
    chargedExponentialField B h w (chargeSector mu (1 : HeisenbergFockSpace R H)) =
      HahnModule.of R
        ((HahnSeries.single (w mu) 1 *
          HahnSeries.ofPowerSeries ℤ (HeisenbergFockSpace R H) (creationExponential h)).map
          (chargeSector mu)) := by
  rw [chargedExponentialField_chargeSector, map_one (positiveExponentialLaurent B h), mul_one]

open Classical in
omit [Algebra ℚ R] in
/-- Every linear map of a mixed state is the finite sum of its charge-sector values. -/
theorem map_eq_sum_chargeSector {M : Type*} [AddCommMonoid M] [Module R M]
    (f : ChargeCarrier R H L →ₗ[R] M) (x : ChargeCarrier R H L) :
    f x = (TensorProduct.finsuppScalarRight R R (HeisenbergFockSpace R H) L x).sum
      (fun mu p => f (chargeSector mu p)) := by
  symm
  classical
  rw [← map_finsuppSum]
  congr 1
  let e : ChargeCarrier R H L ≃ₗ[R] (L →₀ HeisenbergFockSpace R H) :=
    TensorProduct.finsuppScalarRight R R (HeisenbergFockSpace R H) L
  -- Use the local name e for the canonical tensor-coordinate equivalence.
  change (e x).sum (fun mu p => chargeSector mu p) = x
  calc
    (e x).sum (fun mu p => chargeSector mu p) =
        (e x).sum (fun mu p => e.symm (Finsupp.single mu p)) := by
      apply Finsupp.sum_congr
      intro mu _
      simp only [e, chargeSector_apply, TensorProduct.finsuppScalarRight_symm_apply_single]
    _ = e.symm ((e x).sum (fun mu p => Finsupp.single mu p)) :=
      (map_finsuppSum e.symm _ _).symm
    _ = x := by rw [Finsupp.sum_single, e.symm_apply_apply]


open scoped VertexOperator in
open Classical in
/-- On every mixed carrier state, all normalized coefficients are a finite charge-sector sum. -/
theorem ncoeff_chargedExponentialField (B : LinearMap.BilinForm R H) (h : H)
    (w : L → ℤ) (x : ChargeCarrier R H L) (n : ℤ) :
    ((chargedExponentialField B h w)[[n]]) x =
      (TensorProduct.finsuppScalarRight R R (HeisenbergFockSpace R H) L x).sum
        (fun mu p => chargeSector mu
          ((HahnSeries.single (w mu) 1 *
            HahnSeries.ofPowerSeries ℤ (HeisenbergFockSpace R H) (creationExponential h) *
            positiveExponentialLaurent B h p).coeff (-n - 1))) := by
  classical
  rw [map_eq_sum_chargeSector]
  apply Finsupp.sum_congr
  intro mu _
  exact ncoeff_chargedExponentialField_chargeSector B h w mu _ n

open scoped VertexOperator in
/-- The coefficient at the original sector exponent is its original charge vacuum. -/
theorem ncoeff_chargedExponentialField_vacuum (B : LinearMap.BilinForm R H) (h : H)
    (w : L → ℤ) (mu : L) :
    ((chargedExponentialField B h w)[[-w mu - 1]])
      (chargeSector mu (1 : HeisenbergFockSpace R H)) = chargeSector mu 1 := by
  rw [ncoeff_chargedExponentialField_chargeSector,
    map_one (positiveExponentialLaurent B h), mul_one]
  have hk : -(-w mu - 1) - 1 = w mu := by omega
  rw [hk, HahnSeries.coeff_single_mul]
  have hc : (HahnSeries.ofPowerSeries ℤ (HeisenbergFockSpace R H)
      (creationExponential h)).coeff (0 : ℤ) = 1 := by
    simpa only [Nat.cast_zero, PowerSeries.coeff_zero_eq_constantCoeff,
      constantCoeff_creationExponential] using
      (HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (creationExponential (R := R) h) 0)
  simp only [sub_self, one_mul, hc]

open scoped VertexOperator in
/-- At zero oscillator charge, every sector coefficient is a shifted integer monomial. -/
theorem ncoeff_chargedExponentialField_zero_chargeSector (B : LinearMap.BilinForm R H)
    (w : L → ℤ) (mu : L) (p : HeisenbergFockSpace R H) (n : ℤ) :
    ((chargedExponentialField B 0 w)[[n]]) (chargeSector mu p) =
      if w mu = -n - 1 then chargeSector mu p else 0 := by
  classical
  rw [ncoeff_chargedExponentialField_chargeSector, creationExponential_zero,
    map_one (HahnSeries.ofPowerSeries ℤ (HeisenbergFockSpace R H)), mul_one,
    positiveExponentialLaurent_zero]
  by_cases hn : w mu = -n - 1 <;>
    simp [HahnSeries.C_apply, HahnSeries.single_mul_single, eq_comm, hn]

open scoped VertexOperator in
open Classical in
/-- Zero oscillator charge gives the full mixed carrier a finite sum of shifted monomials. -/
theorem ncoeff_chargedExponentialField_zero (B : LinearMap.BilinForm R H)
    (w : L → ℤ) (x : ChargeCarrier R H L) (n : ℤ) :
    ((chargedExponentialField B 0 w)[[n]]) x =
      (TensorProduct.finsuppScalarRight R R (HeisenbergFockSpace R H) L x).sum
        (fun mu p => if w mu = -n - 1 then chargeSector mu p else 0) := by
  classical
  rw [ncoeff_chargedExponentialField]
  apply Finsupp.sum_congr
  intro mu _
  exact (ncoeff_chargedExponentialField_chargeSector B 0 w mu _ n).symm.trans
    (ncoeff_chargedExponentialField_zero_chargeSector B w mu _ n)

end TauCeti.HeisenbergFockSpace
