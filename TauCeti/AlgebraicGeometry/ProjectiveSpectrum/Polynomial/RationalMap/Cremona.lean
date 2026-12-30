/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.RationalMap.Composition
import TauCeti.AlgebraicGeometry.Birational.Composition
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

/-!
# The standard Cremona map

The standard Cremona map of `ℙ^d` is `[∏_{j ≠ 0} x_j : ⋯ : ∏_{j ≠ d} x_j]`. Its forms have no common
factor, so they are its reduced forms and its degree is `d`. For `d = 2` it is
`[x₁x₂ : x₀x₂ : x₀x₁]`, of degree two.

It is an involution: for `d ≥ 1`, substituting its forms in themselves gives the coordinates, all
multiplied by `(∏ⱼ x_j) ^ (d - 1)`, and this common factor cancels. So for `d ≥ 2` the degree of
its square is `1`, not `d ^ 2`.

## Main definitions

* `AlgebraicGeometry.Proj.cremonaForm I R i`: the form `∏_{j ≠ i} x_j`, of degree `|I| - 1`.

## Main results

* `AlgebraicGeometry.Proj.isJointlyRelPrime_cremonaForm`: these forms have no common factor.
* `AlgebraicGeometry.Scheme.RationalMap.formsDegree_rationalMapOfForms_cremonaForm`: the
  Cremona map has degree `|I| - 1`.
* `AlgebraicGeometry.Proj.isDominant_rationalMapOfForms_cremonaForm`: the Cremona map is dominant.
* `AlgebraicGeometry.Proj.rationalMapOfForms_cremonaForm_comp_self`: the Cremona map composed with
  itself is the identity.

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

section Involution

omit [IsDomain R] [UniqueFactorizationMonoid R] in
/-- Substituting the forms `∏_{j ≠ i} x_j` of the Cremona map in themselves gives the coordinates
`x_i`, all multiplied by the form `(∏ x_j) ^ (|I| - 2)`. -/
theorem Proj.coe_compForms_cremonaForm [Nontrivial I] (i : I) :
    (compForms (cremonaForm I R) (cremonaForm I R) i : MvPolynomial I R) =
      (∏ j, MvPolynomial.X j) ^ (Fintype.card I - 2) * MvPolynomial.X i := by
  have hprod (j : I) : (cremonaForm I R j : MvPolynomial I R) * MvPolynomial.X j =
      ∏ l, MvPolynomial.X l := by
    rw [coe_cremonaForm, Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  have hi : IsRightRegular (cremonaForm I R i : MvPolynomial I R) := by
    rw [coe_cremonaForm]
    exact (MvPolynomial.isRegular_prod_X _).right
  have hcard : Fintype.card I - 1 = Fintype.card I - 2 + 1 := by
    have := Fintype.one_lt_card (α := I)
    omega
  -- Multiply by the form `F i`: both sides become `(∏ x_j) ^ (|I| - 1)`.
  refine hi ?_
  beta_reduce
  rw [mul_assoc, mul_comm (MvPolynomial.X i), hprod, ← pow_succ, ← hcard, coe_compForms]
  rw [coe_cremonaForm I R i, map_prod, ← Finset.prod_mul_distrib]
  simp only [MvPolynomial.aeval_X, hprod, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]

omit [IsDomain R] [UniqueFactorizationMonoid R] in
/-- On `ℙ⁰` the Cremona map is the identity: every family of one form defines the same map. -/
private theorem rationalMapOfForms_cremonaForm_of_subsingleton [Subsingleton I]
    (h : Dense (formsDomain (cremonaForm I R) :
      Set (Proj (MvPolynomial.homogeneousSubmodule I R)))) :
    rationalMapOfForms (cremonaForm I R) h = Scheme.RationalMap.id _ := by
  rw [← rationalMapOfForms_X dense_formsDomain_X]
  exact rationalMapOfForms_eq_of_mul_eq_mul _ _ _ _ fun i j ↦ by rw [Subsingleton.elim i j]

omit [UniqueFactorizationMonoid R] in
/-- The Cremona map is dominant. -/
instance Proj.isDominant_rationalMapOfForms_cremonaForm [Nonempty I]
    (h : Dense (formsDomain (cremonaForm I R) :
      Set (Proj (MvPolynomial.homogeneousSubmodule I R)))) :
    (rationalMapOfForms (cremonaForm I R) h).IsDominant := by
  cases subsingleton_or_nontrivial I
  · rw [rationalMapOfForms_cremonaForm_of_subsingleton I R h]
    infer_instance
  refine (isDominant_rationalMapOfForms_iff_aeval_ne_zero _ h).mpr fun n P hP hP0 h0 ↦ hP0 ?_
  -- Substituting the forms `F` of the Cremona map in `P(F) = 0` gives a multiple of `P`.
  have h1 := congrArg (MvPolynomial.aeval fun i ↦ (cremonaForm I R i : MvPolynomial I R)) h0
  rw [map_zero, MvPolynomial.comp_aeval_apply] at h1
  simp only [← coe_compForms, coe_compForms_cremonaForm] at h1
  rw [MvPolynomial.aeval_def, MvPolynomial.IsHomogeneous.eval₂_const_mul hP,
    ← MvPolynomial.aeval_def, MvPolynomial.aeval_X_left_apply] at h1
  exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ (pow_ne_zero _
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ MvPolynomial.X_ne_zero j)))

omit [UniqueFactorizationMonoid R] in
/-- **The standard Cremona map is an involution**: `σ ∘ σ = id`. -/
@[simp]
theorem Proj.rationalMapOfForms_cremonaForm_comp_self [Nonempty I]
    (h : Dense (formsDomain (cremonaForm I R) :
      Set (Proj (MvPolynomial.homogeneousSubmodule I R)))) :
    (rationalMapOfForms (cremonaForm I R) h).comp (rationalMapOfForms (cremonaForm I R) h) =
      Scheme.RationalMap.id _ := by
  cases subsingleton_or_nontrivial I
  · rw [Scheme.RationalMap.comp_congr_left (rationalMapOfForms_cremonaForm_of_subsingleton I R h),
      Scheme.RationalMap.id_comp,
      rationalMapOfForms_cremonaForm_of_subsingleton]
  rw [rationalMapOfForms_comp _ _ h h (dense_formsDomain_compForms _ _ h h),
    ← rationalMapOfForms_X dense_formsDomain_X]
  refine rationalMapOfForms_eq_of_mul_eq_mul _ _ _ _ fun i j ↦ ?_
  rw [coe_compForms_cremonaForm, coe_compForms_cremonaForm]
  ring

end Involution

end AlgebraicGeometry
