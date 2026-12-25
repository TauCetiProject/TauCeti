/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import TauCeti.Algebra.MvPolynomial.Laurent.FiniteType
public import TauCeti.Algebra.MvPolynomial.Laurent.Polynomial
public import TauCeti.RingTheory.KrullDimension.FiniteType
public import TauCeti.RingTheory.RegularLocalRing.Basic

/-!
# Krull dimension and regularity of Laurent rings

The Laurent ring `TauCeti.LaurentRing R K` is the localization of the polynomial ring
`MvPolynomial K R` at the monomials (`TauCeti.LaurentRing.isLocalization`). This file transports
two properties of polynomial rings in finitely many variables along that localization.

* Over a regular ring `R`, the Laurent ring in finitely many variables is a regular ring, so its
  local rings are regular local rings, hence Cohen–Macaulay.
* Over a field `k`, the Laurent ring in the variables `K` has Krull dimension `Nat.card K`, the
  dimension of the torus `(kˣ)^K`, and every maximal ideal has this height.

These are the facts that make the local rings of the torus at its points regular local rings of
dimension the number of variables, which is what intersection multiplicities of `Nat.card K`
Laurent polynomials on the torus rest on.

## Main results

* `TauCeti.LaurentRing.isRegularRing`: over a regular ring, the Laurent ring in finitely many
  variables is a regular ring.
* `TauCeti.LaurentRing.ringKrullDim_eq_natCard`: over a field, the Laurent ring in finitely many
  variables `K` has Krull dimension `Nat.card K`.
* `TauCeti.LaurentRing.height_eq_natCard_of_isMaximal`: over a field, every maximal ideal of the
  Laurent ring in finitely many variables `K` has height `Nat.card K`.
-/

public section

namespace TauCeti.LaurentRing

/-- Over a regular ring, the Laurent ring in finitely many variables is a regular ring: it is a
localization of the polynomial ring, which is regular. -/
instance isRegularRing {R K : Type*} [CommRing R] [IsRegularRing R] [Finite K] :
    IsRegularRing (LaurentRing R K) :=
  IsRegularRing.of_isLocalization
    (Submonoid.closure (Set.range (MvPolynomial.X : K → MvPolynomial K R))) _

variable {k K : Type*} [Field k] [Finite K]

/-- Over a field, the Laurent ring in finitely many variables `K` has Krull dimension
`Nat.card K`, the dimension of the polynomial ring of which it is a localization away from the
product of the variables. -/
@[simp]
theorem ringKrullDim_eq_natCard : ringKrullDim (LaurentRing k K) = Nat.card K := by
  have := Fintype.ofFinite K
  have hX : (∏ i, MvPolynomial.X i : MvPolynomial K k) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ ↦ MvPolynomial.X_ne_zero i
  rw [ringKrullDim_localization_away k hX (LaurentRing k K),
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add]

/-- Over a field, every maximal ideal of the Laurent ring in finitely many variables `K` has
height `Nat.card K`: the Laurent ring is a finitely generated domain, so all its maximal ideals
have height its Krull dimension. -/
@[simp]
theorem height_eq_natCard_of_isMaximal (M : Ideal (LaurentRing k K)) [M.IsMaximal] :
    M.height = Nat.card K := by
  have h := height_eq_ringKrullDim_of_isMaximal k M
  rw [ringKrullDim_eq_natCard] at h
  exact_mod_cast h

end TauCeti.LaurentRing
