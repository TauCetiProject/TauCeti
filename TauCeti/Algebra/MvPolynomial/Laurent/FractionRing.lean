/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.Algebra.MvPolynomial.Laurent.Polynomial
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-!
# Laurent polynomials inside the polynomial fraction field

The variables of a polynomial ring over a domain become units in its fraction field.
Evaluating at these units embeds the Laurent ring in the same fraction field and extends
the canonical inclusion of polynomials. As with the one-variable comparison
`TauCeti.laurentToRatFunc`, this realizes a fraction field of the Laurent ring.
-/

public section

namespace TauCeti.LaurentRing

variable {R K : Type*} [CommRing R] [IsDomain R]

/-- The canonical embedding of Laurent polynomials in the fraction field of polynomials. -/
noncomputable def toPolynomialFractionRing :
    LaurentRing R K →ₐ[R] FractionRing (MvPolynomial K R) :=
  aeval fun i ↦ Units.mk0 (algebraMap (MvPolynomial K R) _ (MvPolynomial.X i))
    (fun h ↦ MvPolynomial.X_ne_zero i <| (IsFractionRing.to_map_eq_zero_iff).mp h)

/-- The fraction-field embedding sends a Laurent variable to the corresponding polynomial
variable in the fraction field. -/
@[simp]
theorem toPolynomialFractionRing_X (i : K) :
    toPolynomialFractionRing (X i : LaurentRing R K) =
      algebraMap (MvPolynomial K R) _ (MvPolynomial.X i) := by
  simp [toPolynomialFractionRing]

/-- The fraction-field embedding sends a product of integer powers of Laurent variables to the
same product of integer powers of the polynomial variables. -/
theorem toPolynomialFractionRing_prod_unitX_zpow {ι : Type*} (s : Finset ι) (f : ι → K)
    (n : ι → ℤ) :
    toPolynomialFractionRing
        ((∏ i ∈ s, unitX (f i) ^ n i : (LaurentRing R K)ˣ) : LaurentRing R K) =
      ∏ i ∈ s, algebraMap (MvPolynomial K R) (FractionRing (MvPolynomial K R))
        (MvPolynomial.X (f i)) ^ n i := by
  rw [Units.coe_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [toPolynomialFractionRing, Units.val_zpow_eq_zpow_val]

/-- On polynomials, the Laurent embedding is the usual map into the fraction field. -/
@[simp]
theorem toPolynomialFractionRing_toLaurent (p : MvPolynomial K R) :
    toPolynomialFractionRing (MvPolynomial.toLaurent p) = algebraMap (MvPolynomial K R) _ p := by
  have h : toPolynomialFractionRing.comp MvPolynomial.toLaurent =
      IsScalarTower.toAlgHom R (MvPolynomial K R) (FractionRing (MvPolynomial K R)) :=
    MvPolynomial.algHom_ext fun i ↦ by simp
  exact DFunLike.congr_fun h p

/-- The polynomial fraction field is also a fraction field of the Laurent ring, using the
canonical embedding as its algebra map. -/
theorem isFractionRing_toPolynomialFractionRing :
    letI : Algebra (LaurentRing R K) (FractionRing (MvPolynomial K R)) :=
      toPolynomialFractionRing.toRingHom.toAlgebra
    IsFractionRing (LaurentRing R K) (FractionRing (MvPolynomial K R)) := by
  let _ : Algebra (LaurentRing R K) (FractionRing (MvPolynomial K R)) :=
    toPolynomialFractionRing.toRingHom.toAlgebra
  have : IsScalarTower (MvPolynomial K R) (LaurentRing R K) (FractionRing (MvPolynomial K R)) :=
    .of_algebraMap_eq fun p ↦ (toPolynomialFractionRing_toLaurent p).symm
  exact IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
    (Submonoid.closure (Set.range (MvPolynomial.X : K → MvPolynomial K R)))
    (LaurentRing R K) (FractionRing (MvPolynomial K R))

/-- Distinct Laurent polynomials give distinct rational functions. -/
theorem toPolynomialFractionRing_injective :
    Function.Injective (toPolynomialFractionRing (R := R) (K := K)) :=
  letI : Algebra (LaurentRing R K) (FractionRing (MvPolynomial K R)) :=
    toPolynomialFractionRing.toRingHom.toAlgebra
  have := isFractionRing_toPolynomialFractionRing (R := R) (K := K)
  IsFractionRing.injective (LaurentRing R K) (FractionRing (MvPolynomial K R))

end TauCeti.LaurentRing
