/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.RationalMap.ReducedForms

/-!
# The standard Cremona map

The standard Cremona map of `ℙ^d` is `[∏_{j ≠ 0} x_j : ⋯ : ∏_{j ≠ d} x_j]`. Its forms have no common
factor, so they are its reduced forms and its degree is `d`. For `d = 2` it is
`[x₁x₂ : x₀x₂ : x₀x₁]`, of degree two.

## Main definitions

* `AlgebraicGeometry.Proj.cremonaForm I R i`: the form `∏_{j ≠ i} x_j`, of degree `|I| - 1`.

## Main results

* `AlgebraicGeometry.Proj.isJointlyRelPrime_cremonaForm`: these forms have no common factor.
* `AlgebraicGeometry.Scheme.RationalMap.formsDegree_rationalMapOfForms_cremonaForm`: the
  Cremona map has degree `|I| - 1`.

## References

* J. H. Silverman, *Dynamical degree, arithmetic entropy, and canonical heights for dominant
  rational self-maps of projective space*, Ergodic Theory Dynam. Systems 34 (2014), §1.
-/

public section

open TauCeti (IsJointlyRelPrime)

noncomputable section

namespace AlgebraicGeometry

open Proj

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable (I R : Type u) [Fintype I] [DecidableEq I] [CommRing R]

/-- The form `∏_{j ≠ i} x_j` of the standard Cremona map, of degree `|I| - 1`. -/
def Proj.cremonaForm (i : I) : MvPolynomial.homogeneousSubmodule I R (Fintype.card I - 1) :=
  ⟨∏ j ∈ Finset.univ.erase i, MvPolynomial.X j, by
    have h := MvPolynomial.IsHomogeneous.prod (Finset.univ.erase i)
      (fun j ↦ (MvPolynomial.X j : MvPolynomial I R)) (fun _ ↦ 1)
      fun j _ ↦ MvPolynomial.isHomogeneous_X R j
    rwa [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ] at h⟩

@[simp]
theorem Proj.coe_cremonaForm (i : I) :
    (cremonaForm I R i : MvPolynomial I R) = ∏ j ∈ Finset.univ.erase i, MvPolynomial.X j := (rfl)

variable [IsDomain R] [UniqueFactorizationMonoid R]

/-- The forms of the standard Cremona map have no common factor: an irreducible common factor would
be a coordinate `x_j`, which does not divide `∏_{l ≠ j} x_l`. -/
theorem Proj.isJointlyRelPrime_cremonaForm [Nonempty I] :
    IsJointlyRelPrime fun i ↦ (cremonaForm I R i : MvPolynomial I R) := by
  refine TauCeti.isJointlyRelPrime_iff.mpr fun d hd ↦ ?_
  by_contra hu
  have hX (j : I) : Prime (MvPolynomial.X j : MvPolynomial I R) := MvPolynomial.prime_X
  let i := Classical.arbitrary I
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero
    (by simpa only [coe_cremonaForm] using Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hX j).ne_zero)
    (hd i)
  obtain ⟨p, hp, hpd⟩ := WfDvdMonoid.exists_irreducible_factor hu hd0
  have hpF (j : I) : p ∣ ∏ l ∈ Finset.univ.erase j, (MvPolynomial.X l : MvPolynomial I R) :=
    coe_cremonaForm I R j ▸ hpd.trans (hd j)
  obtain ⟨j, -, hpj⟩ := hp.prime.exists_mem_finset_dvd (hpF i)
  obtain ⟨l, hl, hjl⟩ := (hX j).exists_mem_finset_dvd
    ((hp.associated_of_dvd (hX j).irreducible hpj).symm.dvd.trans (hpF j))
  exact Finset.ne_of_mem_erase hl (MvPolynomial.X_dvd_X.mp hjl).symm

/-- **The degree of the standard Cremona map** of `ℙ^d` is `d`, the number of coordinates less
one. -/
@[simp]
theorem Scheme.RationalMap.formsDegree_rationalMapOfForms_cremonaForm
    (h : Dense (formsDomain (cremonaForm I R) :
      Set (Proj (MvPolynomial.homogeneousSubmodule I R)))) :
    (rationalMapOfForms (cremonaForm I R) h).formsDegree = Fintype.card I - 1 := by
  cases isEmpty_or_nonempty I
  · have := formsDegree_rationalMapOfForms_le h
    simpa using this
  · exact formsDegree_rationalMapOfForms (isJointlyRelPrime_cremonaForm I R)

end AlgebraicGeometry
