/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import TauCeti.Algebra.MonoidAlgebra.KrullDimension
public import TauCeti.Algebra.MvPolynomial.Laurent.FiniteType
public import TauCeti.Algebra.MvPolynomial.Laurent.Polynomial
public import TauCeti.RingTheory.KrullDimension.FiniteType
public import TauCeti.RingTheory.RegularLocalRing.Basic

/-!
# Krull dimension and regularity of Laurent rings

The Laurent ring `TauCeti.LaurentRing R K` is the localization of the polynomial ring
`MvPolynomial K R` at the monomials (`TauCeti.LaurentRing.isLocalization`), and the group algebra
of the free abelian group `K →₀ ℤ`. This file records two consequences in finitely many variables.

* Over a regular ring `R`, the Laurent ring in finitely many variables is a regular ring, so its
  local rings are regular local rings, hence Cohen–Macaulay: regularity passes to the
  localization of the polynomial ring.
* Over a field `k`, the Laurent ring in the variables `K` has Krull dimension `Nat.card K`, the
  dimension of the torus `(kˣ)^K`, and every maximal ideal has this height: this is the rank of
  `K →₀ ℤ`, by `TauCeti.AddMonoidAlgebra.ringKrullDim_eq_finrank`.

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
`Nat.card K`. This is the case `G = K →₀ ℤ` of
`TauCeti.AddMonoidAlgebra.ringKrullDim_eq_finrank`, the Krull dimension of the group algebra of
a finitely generated torsion-free abelian group. -/
theorem ringKrullDim_eq_natCard : ringKrullDim (LaurentRing k K) = Nat.card K := by
  have := Fintype.ofFinite K
  rw [AddMonoidAlgebra.ringKrullDim_eq_finrank, Module.finrank_finsupp_self,
    Nat.card_eq_fintype_card]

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
