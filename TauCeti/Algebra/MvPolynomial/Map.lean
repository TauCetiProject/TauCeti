/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.BigOperators.Fin

/-!
# Changing coefficients as a semilinear map

For a ring homomorphism `f : R →+* S` of commutative semirings, changing the coefficients of the
polynomials in the variables `σ` along `f` with `MvPolynomial.map f` is additive and sends
`r • p` to `f r • map f p`, so it is an `f`-semilinear map
(`MvPolynomial.mapSemilinear`).

The polynomials with coefficients in the image of `ℕ` are the finite sums of monomials with
coefficient `1`, repetitions allowed (`MvPolynomial.exists_eq_sum_monomial_one_of_mem_range_map`);
over `ℤ` they are the polynomials with nonnegative coefficients
(`MvPolynomial.mem_range_map_natCast_iff`).
-/

public section

namespace MvPolynomial

variable {σ R S : Type*} [CommSemiring R] [CommSemiring S]

variable (σ) in
/-- `MvPolynomial.map f` on the polynomials in the variables `σ`, as an `f`-semilinear map. -/
noncomputable def mapSemilinear (f : R →+* S) : MvPolynomial σ R →ₛₗ[f] MvPolynomial σ S where
  toFun := map f
  map_add' := map_add _
  map_smul' r p := by simp [smul_eq_C_mul]

/-- The semilinear change of coefficients applies `MvPolynomial.map f`. -/
@[simp]
theorem mapSemilinear_apply (f : R →+* S) (p : MvPolynomial σ R) :
    mapSemilinear σ f p = map f p :=
  (rfl)

/-- **A polynomial with natural-number coefficients is a sum of monomials with coefficient `1`**,
in which the monomial `xᵉ` occurs as often as its coefficient says. -/
theorem exists_eq_sum_monomial_one_of_mem_range_map {p : MvPolynomial σ R}
    (hp : p ∈ Set.range (map (Nat.castRingHom R))) :
    ∃ (k : ℕ) (s : Fin k → σ →₀ ℕ), p = ∑ i, monomial (s i) 1 := by
  obtain ⟨q, rfl⟩ := hp
  induction q using induction_on' with
  | monomial u a => exact ⟨a, fun _ => u, by simp [smul_monomial]⟩
  | add q r hq hr =>
    obtain ⟨k, s, hs⟩ := hq
    obtain ⟨l, t, ht⟩ := hr
    exact ⟨k + l, Fin.append s t, by simp [Fin.sum_univ_add, hs, ht]⟩

/-- **An integer polynomial has natural-number coefficients exactly when all of its coefficients
are nonnegative.** -/
theorem mem_range_map_natCast_iff {p : MvPolynomial σ ℤ} :
    p ∈ Set.range (map (Nat.castRingHom ℤ)) ↔ ∀ m, 0 ≤ p.coeff m := by
  refine ⟨?_, fun hp => ⟨AddMonoidAlgebra.ofCoeff (p.coeff.mapRange Int.toNat rfl), ?_⟩⟩
  · rintro ⟨q, rfl⟩ m
    rw [coeff_map]
    exact Int.natCast_nonneg _
  · ext m
    simp [coeff_map, hp m]

end MvPolynomial
