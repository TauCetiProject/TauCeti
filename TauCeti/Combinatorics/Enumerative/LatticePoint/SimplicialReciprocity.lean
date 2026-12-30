/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.Laurent.InvVars
public import TauCeti.Combinatorics.Enumerative.LatticePoint.Parallelepiped
import TauCeti.RingTheory.MvPolynomial.OneSubMonomial
import TauCeti.RingTheory.MvPowerSeries.RationalValue

/-!
# Reciprocity for simplicial monoids

Let `α` be a finite family of linearly independent vectors `αₖ : ι → ℕ`, with simplicial monoid
`M(α)` and interior `M⁺(α)` (`TauCeti.simplicialMonoid`, `TauCeti.simplicialInterior`). Their
generating functions are rational: with the half-open parallelepipeds `D(α)` and `D⁺(α)`,

`M(α)(x) = (∑_{β ∈ D(α)} x^β) / ∏ₖ (1 - x^(αₖ))` and
`M⁺(α)(x) = (∑_{β ∈ D⁺(α)} x^β) / ∏ₖ (1 - x^(αₖ))`

as rational functions. **Stanley's reciprocity theorem for simplicial monoids** compares the two:

`M⁺(α)(x) = (-1)^#κ M(α)(1/x)`,

where `F ↦ F(1/x)` is the substitution `xᵢ ↦ xᵢ⁻¹` of rational functions, `MvPolynomial.invVars`.
It is the local form of Stanley's reciprocity theorem for the monoid of solutions of a linear
homogeneous Diophantine system, which follows by cutting the cone of solutions into simplicial
cones.

The identity is one of rational functions: a rational power series is identified with its value,
the quotient `A / B` in the field of rational functions for any presentation `F * B = A` by
polynomials with `B ≠ 0`, which does not depend on the presentation
(`MvPowerSeries.mul_coe_eq_coe_iff_div_eq_div`). Inverting the variables in the denominator
`∏ₖ (1 - x^(αₖ))` gives `(-1)^#κ x^(-s)` times itself, where `s = ∑ₖ αₖ`. In the numerator, it
gives `∑_{β ∈ D(α)} x^(-β) = x^(-s) ∑_{β ∈ D(α)} x^(s - β)`, which is `x^(-s)` times the numerator
for `M⁺(α)`, because `β ↦ s - β` carries `D(α)` onto `D⁺(α)`
(`TauCeti.fundamentalParallelepipedBar_eq_image`). This part needs no linear independence
(`TauCeti.invVars_sum_fundamentalParallelepiped_div_prod`).

## Main results

* `TauCeti.genFun_simplicialMonoid_mul_coe_eq_coe_iff`,
  `TauCeti.genFun_simplicialInterior_mul_coe_eq_coe_iff`: the values of the generating functions
  of `M(α)` and `M⁺(α)` as rational functions.
* `TauCeti.invVars_sum_fundamentalParallelepiped`: inverting the variables in the sum of the
  monomials over `D(α)` gives `x^(-s)` times the sum over `D⁺(α)`.
* `TauCeti.invVars_sum_fundamentalParallelepiped_div_prod`: the reciprocity between the two
  rational functions, for every finite family.
* `TauCeti.genFun_simplicialInterior_mul_coe_eq_coe_iff_invVars`: **Stanley's reciprocity
  theorem for simplicial monoids**, `M⁺(α)(x) = (-1)^#κ M(α)(1/x)` as rational functions.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, 2nd ed., Cambridge University Press, 2012,
  §4.5, Lemma 4.5.13.
* M. Beck and S. Robins, *Computing the Continuous Discretely*, 2nd ed., Springer, 2015, §4.2,
  Theorem 4.2.
* R. P. Stanley, *Combinatorial reciprocity theorems*, Adv. Math. 14 (1974), 194–253.
-/

public section

open Finset MvPolynomial
open MvPowerSeries (genFun)

namespace TauCeti

variable {ι κ : Type*} [Finite ι] [Fintype κ] (R : Type*) [CommRing R] {α : κ → ι → ℕ}

/-! ### The values of the generating functions -/

section Value

/-- The denominator `∏ₖ (1 - x^(αₖ))` of a linearly independent family is not zero. -/
private theorem prod_one_sub_monomial_ne_zero [Nontrivial R]
    (hα : LinearIndependent ℚ fun k i => (α k i : ℚ)) :
    ∏ k, (1 - monomial (Finsupp.equivFunOnFinite.symm (α k)) (1 : R)) ≠ 0 := by
  refine fun h => one_ne_zero (α := R) ?_
  rw [← constantCoeff_prod_one_sub_monomial (s := (univ : Finset κ)) (fun k _ => ?_)
    fun _ => (1 : R), h, map_zero]
  refine mt (Equiv.symm_apply_eq _).1 fun h0 => hα.ne_zero k (funext fun i => ?_)
  simp [h0]

/-- The identity `M(α)(x) ∏ₖ (1 - x^(αₖ)) = ∑_{β ∈ D(α)} x^β` of
`TauCeti.genFun_simplicialMonoid_mul_prod`, with both factors on the right written as
polynomials. -/
private theorem genFun_simplicialMonoid_mul_coe_prod
    (hα : LinearIndependent ℚ fun k i => (α k i : ℚ)) :
    genFun R (simplicialMonoid α : Set (ι → ℕ)) *
        ((∏ k, (1 - monomial (Finsupp.equivFunOnFinite.symm (α k)) (1 : R)) :
          MvPolynomial ι R) : MvPowerSeries ι R) =
      ((∑ β ∈ (finite_fundamentalParallelepiped α).toFinset,
        monomial (Finsupp.equivFunOnFinite.symm β) (1 : R) : MvPolynomial ι R) :
          MvPowerSeries ι R) := by
  rw [← coeToMvPowerSeries.ringHom_apply, ← coeToMvPowerSeries.ringHom_apply, map_prod, map_sum]
  simp only [map_sub, map_one, coeToMvPowerSeries.ringHom_apply, coe_monomial]
  exact genFun_simplicialMonoid_mul_prod R hα

/-- The identity `M⁺(α)(x) ∏ₖ (1 - x^(αₖ)) = ∑_{β ∈ D⁺(α)} x^β` of
`TauCeti.genFun_simplicialInterior_mul_prod`, with both factors on the right written as
polynomials. -/
private theorem genFun_simplicialInterior_mul_coe_prod
    (hα : LinearIndependent ℚ fun k i => (α k i : ℚ)) :
    genFun R (simplicialInterior α) *
        ((∏ k, (1 - monomial (Finsupp.equivFunOnFinite.symm (α k)) (1 : R)) :
          MvPolynomial ι R) : MvPowerSeries ι R) =
      ((∑ β ∈ (finite_fundamentalParallelepipedBar α).toFinset,
        monomial (Finsupp.equivFunOnFinite.symm β) (1 : R) : MvPolynomial ι R) :
          MvPowerSeries ι R) := by
  rw [← coeToMvPowerSeries.ringHom_apply, ← coeToMvPowerSeries.ringHom_apply, map_prod, map_sum]
  simp only [map_sub, map_one, coeToMvPowerSeries.ringHom_apply, coe_monomial]
  exact genFun_simplicialInterior_mul_prod R hα

/-- **The value of the generating function of a simplicial monoid**: for a linearly independent
family `α` and polynomials `A` and `B ≠ 0`, `M(α)(x) B = A` holds exactly when
`A / B = (∑_{β ∈ D(α)} x^β) / ∏ₖ (1 - x^(αₖ))` in the field of rational functions. -/
theorem genFun_simplicialMonoid_mul_coe_eq_coe_iff [IsDomain R]
    (hα : LinearIndependent ℚ fun k i => (α k i : ℚ)) {A B : MvPolynomial ι R} (hB : B ≠ 0) :
    genFun R (simplicialMonoid α : Set (ι → ℕ)) * B = A ↔
      algebraMap (MvPolynomial ι R) (FractionRing (MvPolynomial ι R)) A / algebraMap _ _ B =
        algebraMap _ _ (∑ β ∈ (finite_fundamentalParallelepiped α).toFinset,
            monomial (Finsupp.equivFunOnFinite.symm β) (1 : R)) /
          algebraMap _ _ (∏ k, (1 - monomial (Finsupp.equivFunOnFinite.symm (α k)) (1 : R))) :=
  MvPowerSeries.mul_coe_eq_coe_iff_div_eq_div (genFun_simplicialMonoid_mul_coe_prod R hα)
    (prod_one_sub_monomial_ne_zero R hα) hB

/-- **The value of the generating function of the interior of a simplicial monoid**: for a
linearly independent family `α` and polynomials `A` and `B ≠ 0`, `M⁺(α)(x) B = A` holds exactly
when `A / B = (∑_{β ∈ D⁺(α)} x^β) / ∏ₖ (1 - x^(αₖ))` in the field of rational functions. -/
theorem genFun_simplicialInterior_mul_coe_eq_coe_iff [IsDomain R]
    (hα : LinearIndependent ℚ fun k i => (α k i : ℚ)) {A B : MvPolynomial ι R} (hB : B ≠ 0) :
    genFun R (simplicialInterior α) * B = A ↔
      algebraMap (MvPolynomial ι R) (FractionRing (MvPolynomial ι R)) A / algebraMap _ _ B =
        algebraMap _ _ (∑ β ∈ (finite_fundamentalParallelepipedBar α).toFinset,
            monomial (Finsupp.equivFunOnFinite.symm β) (1 : R)) /
          algebraMap _ _ (∏ k, (1 - monomial (Finsupp.equivFunOnFinite.symm (α k)) (1 : R))) :=
  MvPowerSeries.mul_coe_eq_coe_iff_div_eq_div (genFun_simplicialInterior_mul_coe_prod R hα)
    (prod_one_sub_monomial_ne_zero R hα) hB

end Value

/-! ### Inverting the variables -/

section InvVars

variable [IsDomain R]

/-- **Inverting the variables in the parallelepiped polynomial**: for every finite family `α` with
sum `s = ∑ₖ αₖ`, inverting the variables in `∑_{β ∈ D(α)} x^β` gives
`x^(-s) ∑_{β ∈ D⁺(α)} x^β`. -/
theorem invVars_sum_fundamentalParallelepiped (α : κ → ι → ℕ) :
    invVars (algebraMap (MvPolynomial ι R) (FractionRing (MvPolynomial ι R))
        (∑ β ∈ (finite_fundamentalParallelepiped α).toFinset,
          monomial (Finsupp.equivFunOnFinite.symm β) (1 : R))) =
      (algebraMap (MvPolynomial ι R) _
          (monomial (Finsupp.equivFunOnFinite.symm (∑ k, α k)) (1 : R)))⁻¹ *
        algebraMap _ _ (∑ β ∈ (finite_fundamentalParallelepipedBar α).toFinset,
          monomial (Finsupp.equivFunOnFinite.symm β) (1 : R)) := by
  classical
  set s := ∑ k, α k
  have hD : (finite_fundamentalParallelepipedBar α).toFinset =
      (finite_fundamentalParallelepiped α).toFinset.image (s - ·) := by
    ext γ
    simp [fundamentalParallelepipedBar_eq_image, s]
  have hle : ∀ β ∈ (finite_fundamentalParallelepiped α).toFinset, β ≤ s := fun β hβ =>
    le_sum_of_mem_ratCombinations (fun _ hx => le_of_lt (Set.mem_Ico.1 hx).2) <| by
      rw [← fundamentalParallelepiped_eq_ratCombinations]
      exact (Set.Finite.mem_toFinset _).1 hβ
  have hinj : Set.InjOn (s - ·) ((finite_fundamentalParallelepiped α).toFinset : Set (ι → ℕ)) :=
    fun β hβ β' hβ' h => funext fun i => by
      have := congrFun h i
      have := hle β hβ i
      have := hle β' hβ' i
      simp only [Pi.sub_apply] at *
      omega
  rw [hD, sum_image hinj, map_sum (algebraMap _ _), map_sum invVars, map_sum (algebraMap _ _),
    mul_sum]
  refine sum_congr rfl fun β hβ => ?_
  have hs : monomial (Finsupp.equivFunOnFinite.symm s) (1 : R) =
      monomial (Finsupp.equivFunOnFinite.symm (s - β)) 1 *
        monomial (Finsupp.equivFunOnFinite.symm β) 1 := by
    rw [monomial_mul_monomial, one_mul]
    exact congrArg (monomial · (1 : R))
      (Finsupp.ext fun i => by simp [tsub_add_cancel_of_le (hle β hβ i)])
  have hm (γ : ι → ℕ) : algebraMap (MvPolynomial ι R) (FractionRing (MvPolynomial ι R))
      (monomial (Finsupp.equivFunOnFinite.symm γ) (1 : R)) ≠ 0 := by
    simp
  rw [invVars_algebraMap_monomial, hs, map_mul]
  field_simp [hm]

/-- **Reciprocity for the rational function of a simplicial monoid**: for every finite family `α`,
inverting the variables in `(∑_{β ∈ D(α)} x^β) / ∏ₖ (1 - x^(αₖ))` gives `(-1)^#κ` times
`(∑_{β ∈ D⁺(α)} x^β) / ∏ₖ (1 - x^(αₖ))`. -/
theorem invVars_sum_fundamentalParallelepiped_div_prod (α : κ → ι → ℕ) :
    invVars (algebraMap (MvPolynomial ι R) (FractionRing (MvPolynomial ι R))
        (∑ β ∈ (finite_fundamentalParallelepiped α).toFinset,
          monomial (Finsupp.equivFunOnFinite.symm β) (1 : R)) /
        algebraMap _ _ (∏ k, (1 - monomial (Finsupp.equivFunOnFinite.symm (α k)) (1 : R)))) =
      (-1) ^ Fintype.card κ *
        (algebraMap (MvPolynomial ι R) (FractionRing (MvPolynomial ι R))
            (∑ β ∈ (finite_fundamentalParallelepipedBar α).toFinset,
              monomial (Finsupp.equivFunOnFinite.symm β) (1 : R)) /
          algebraMap _ _ (∏ k, (1 - monomial (Finsupp.equivFunOnFinite.symm (α k)) (1 : R)))) := by
  have hs : (∏ k, algebraMap (MvPolynomial ι R) (FractionRing (MvPolynomial ι R))
      (monomial (Finsupp.equivFunOnFinite.symm (α k)) (1 : R))) =
        algebraMap _ _ (monomial (Finsupp.equivFunOnFinite.symm (∑ k, α k)) (1 : R)) := by
    rw [← map_prod, ← monomial_sum_one]
    exact congrArg (fun d => algebraMap _ _ (monomial d (1 : R)))
      (Finsupp.ext fun i => by simp [Finset.sum_apply])
  have hm : algebraMap (MvPolynomial ι R) (FractionRing (MvPolynomial ι R))
      (monomial (Finsupp.equivFunOnFinite.symm (∑ k, α k)) (1 : R)) ≠ 0 := by
    simp
  rw [map_div₀, invVars_sum_fundamentalParallelepiped, map_prod]
  simp only [map_sub, map_one]
  rw [invVars_prod_one_sub_monomial, card_univ, hs]
  rcases eq_or_ne (∏ k, (1 - algebraMap (MvPolynomial ι R) (FractionRing (MvPolynomial ι R))
    (monomial (Finsupp.equivFunOnFinite.symm (α k)) (1 : R)))) 0 with h0 | h0
  · simp [h0]
  · field_simp
    rw [← pow_mul, pow_mul', neg_one_sq, one_pow, mul_one]

end InvVars

/-! ### Reciprocity -/

/-- **Stanley's reciprocity theorem for simplicial monoids** (Stanley, Lemma 4.5.13): for a
linearly independent family `α` of `#κ` vectors, `M⁺(α)(x) = (-1)^#κ M(α)(1/x)` as rational
functions. That is, if `M(α)(x) B = A` for polynomials `A` and `B ≠ 0`, then for polynomials `A'`
and `B' ≠ 0`, `M⁺(α)(x) B' = A'` holds exactly when `A' / B' = (-1)^#κ (A / B)(1/x)`. -/
theorem genFun_simplicialInterior_mul_coe_eq_coe_iff_invVars [IsDomain R]
    (hα : LinearIndependent ℚ fun k i => (α k i : ℚ)) {A B A' B' : MvPolynomial ι R}
    (hM : genFun R (simplicialMonoid α : Set (ι → ℕ)) * B = A) (hB : B ≠ 0) (hB' : B' ≠ 0) :
    genFun R (simplicialInterior α) * B' = A' ↔
      algebraMap (MvPolynomial ι R) (FractionRing (MvPolynomial ι R)) A' / algebraMap _ _ B' =
        (-1) ^ Fintype.card κ * invVars (algebraMap _ _ A / algebraMap _ _ B) := by
  rw [genFun_simplicialInterior_mul_coe_eq_coe_iff R hα hB',
    (genFun_simplicialMonoid_mul_coe_eq_coe_iff R hα hB).1 hM,
    invVars_sum_fundamentalParallelepiped_div_prod, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg,
    one_pow, one_mul]

end TauCeti
