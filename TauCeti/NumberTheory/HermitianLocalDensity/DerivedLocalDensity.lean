/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HermitianLocalDensity.SiegelPolynomial

/-!
# The derived local density of an integral Hermitian lattice

Let `L` be an integral Hermitian lattice over a local ring `R` (`TauCeti.IntegralHermitianLattice`)
and `D_L(X) = ∑_{L'} X ^ (2 length(L' / L)) m_q(t(L'); X)` its normalized Siegel polynomial,
summed over the integral overlattices `L'` of `L`
(`TauCeti.IntegralHermitianLattice.normalizedSiegelPolynomial`). The **derived local density** of
`L` is

`∂Den(L) = -D_L'(1)`,

the negative derivative of `D_L` at `X = 1`
(`TauCeti.IntegralHermitianLattice.derivedLocalDensity`). For an unramified quadratic extension
`F / F₀` of local fields with `R = O_F` and `q = #k_{F₀}`, `D_L` interpolates the normalized
local densities of `L`, and `∂Den(L)` is the analytic side of the Kudla–Rapoport identity
`Int(L) = ∂Den(L)` for a full-rank lattice in the nonsplit hermitian space.

Since the Cho–Yamauchi weight `m_q(a; X)` vanishes at `X = 1` unless `a = 0`, where it is `1`, the
overlattice formula gives, when `L` has finitely many integral overlattices:

* `D_L(1)` is the number of integral overlattices of type `0`, that is of self-dual ones
  (`TauCeti.IntegralHermitianLattice.eval_one_normalizedSiegelPolynomial`);
* `∂Den(L) = ∑_{L'} m(t(L')) - 2 ∑_{t(L') = 0} length(L' / L)`, where
  `m(a) = -m_q(a; X)'` at `X = 1` is the derivative weight, `0` for `a = 0` and
  `∏_{i = 1}^{a - 1} (1 - (-q) ^ i)` for `a ≥ 1`
  (`TauCeti.IntegralHermitianLattice.derivedLocalDensity_eq_sum`).

If `L` has odd valuation, over a discrete valuation ring with fraction field `K` and for a
nondegenerate form, no integral overlattice is self-dual, since `val(L) = val(L') +
2 length(L' / L)`. Then `D_L(1) = 0`
(`TauCeti.IntegralHermitianLattice.eval_one_normalizedSiegelPolynomial_of_odd`) and `∂Den(L)` is
the sum of the derivative weights of the types of the integral overlattices of `L`
(`TauCeti.IntegralHermitianLattice.derivedLocalDensity_eq_sum_of_odd`), the Cho–Yamauchi formula
for the derived local density. This is the case of a full-rank lattice in the nonsplit unramified
hermitian space, whose valuation is odd. In rank one, a lattice `R e` with `H e e = u ϖ ^ a` and
`a` odd has `∂Den(L) = (a + 1) / 2`
(`TauCeti.IntegralHermitianLattice.derivedLocalDensity_of_carrier_eq_span_singleton`).

## Main definitions

* `TauCeti.IntegralHermitianLattice.derivedLocalDensity`: `∂Den(L) = -D_L'(1)`.

## Main statements

* `TauCeti.IntegralHermitianLattice.eval_one_normalizedSiegelPolynomial`: `D_L(1)` counts the
  integral overlattices of type `0`.
* `TauCeti.IntegralHermitianLattice.derivedLocalDensity_eq_sum`: the overlattice formula for
  `∂Den(L)`.
* `TauCeti.IntegralHermitianLattice.eval_one_normalizedSiegelPolynomial_of_odd`,
  `TauCeti.IntegralHermitianLattice.derivedLocalDensity_eq_sum_of_odd`: in odd valuation,
  `D_L(1) = 0` and `∂Den(L) = ∑_{L'} m(t(L'))`.
* `TauCeti.IntegralHermitianLattice.derivedLocalDensity_of_carrier_eq_span_singleton`: in rank one
  and odd valuation `a`, `∂Den(L) = (a + 1) / 2`.
* `TauCeti.IntegralHermitianLattice.derivedLocalDensity_map`,
  `TauCeti.IntegralHermitianLattice.map_derivedLocalDensity`,
  `TauCeti.IntegralHermitianLattice.IsSelfDual.derivedLocalDensity_eq_zero`: invariance under
  isometries, change of coefficients, and `∂Den(L) = 0` for a self-dual lattice.

## References

* Sungmun Cho and Takuya Yamauchi, *A reformulation of the Siegel series and intersection
  numbers*, Math. Ann. 377 (2020), §3.
* Chao Li and Wei Zhang, *Kudla–Rapoport cycles and derivatives of local densities*, J. Amer.
  Math. Soc. 35 (2022), §3.2 (Definition 3.2.1) and §3.5 (Theorem 3.5.1).
-/

public section

open Finset IsLocalRing Module Polynomial

namespace TauCeti

namespace IntegralHermitianLattice

variable {K V S : Type*} [Field K] [StarRing K] [AddCommGroup V] [Module K V] {R : Subring K}
  {H : V →ₛₗ[starRingEnd K] V →ₗ[K] K} [CommRing S]

/-- The Cho–Yamauchi weight at `X = 1` is `1` for the empty type and `0` otherwise. -/
private theorem eval_one_choYamauchiWeight (q : S) (a : ℕ) :
    (choYamauchiWeight q a).eval 1 = if a = 0 then 1 else 0 := by
  split_ifs with ha
  · rw [ha, choYamauchiWeight_zero, eval_one]
  · exact choYamauchiWeight_eval_one q ha

section LocalRing

variable [IsLocalRing R]

/-- The **derived local density** `∂Den(L) = -D_L'(1)` of an integral Hermitian lattice `L` with
parameter `q`: the negative derivative at `X = 1` of the normalized Siegel polynomial `D_L`. -/
noncomputable def derivedLocalDensity (L : IntegralHermitianLattice R H) (q : S) : S :=
  -(derivative (L.normalizedSiegelPolynomial q)).eval 1

/-- The defining formula of the derived local density. -/
theorem derivedLocalDensity_def (L : IntegralHermitianLattice R H) (q : S) :
    L.derivedLocalDensity q = -(derivative (L.normalizedSiegelPolynomial q)).eval 1 :=
  (rfl)

/-- **Self-dual lattices.** A self-dual lattice has `∂Den(L) = 0`, since `D_L = 1`. -/
theorem IsSelfDual.derivedLocalDensity_eq_zero {L : IntegralHermitianLattice R H}
    (hL : L.IsSelfDual) (q : S) : L.derivedLocalDensity q = 0 := by
  rw [derivedLocalDensity_def, hL.normalizedSiegelPolynomial_eq_one, derivative_one, eval_zero,
    neg_zero]

/-- **Isometry invariance.** Transport along an isometry preserves the derived local density. -/
@[simp]
theorem derivedLocalDensity_map {W : Type*} [AddCommGroup W] [Module K W]
    {G : W →ₛₗ[starRingEnd K] W →ₗ[K] K} (L : IntegralHermitianLattice R H) (e : V ≃ₗ[K] W)
    (he : ∀ x y, G (e x) (e y) = H x y) (q : S) :
    (L.map e he).derivedLocalDensity q = L.derivedLocalDensity q := by
  rw [derivedLocalDensity_def, derivedLocalDensity_def, normalizedSiegelPolynomial_map]

/-- **Change of coefficients.** A ring homomorphism `f` maps the derived local density with
parameter `q` to the one with parameter `f q`. -/
@[simp]
theorem map_derivedLocalDensity {S' : Type*} [CommRing S'] (L : IntegralHermitianLattice R H)
    (f : S →+* S') (q : S) : f (L.derivedLocalDensity q) = L.derivedLocalDensity (f q) := by
  rw [derivedLocalDensity_def, derivedLocalDensity_def, map_neg, ← eval_one_map, ← derivative_map,
    map_normalizedSiegelPolynomial]

/-- **The value at `X = 1`.** If `L` has finitely many integral overlattices, `D_L(1)` is the
number of those of type `0`, that is, for a nondegenerate form over a discrete valuation ring, of
the self-dual ones (`TauCeti.IntegralHermitianLattice.type_eq_zero_iff`). -/
theorem eval_one_normalizedSiegelPolynomial (L : IntegralHermitianLattice R H)
    (hfin : L.overlattices.Finite) (q : S) :
    (L.normalizedSiegelPolynomial q).eval 1 = #{L' ∈ hfin.toFinset | L'.type = 0} := by
  rw [normalizedSiegelPolynomial_eq_sum L hfin, eval_finsetSum, natCast_card_filter]
  simp only [eval_mul, eval_pow, eval_X, one_pow, one_mul, eval_one_choYamauchiWeight]

/-- If no integral overlattice of `L` has type `0`, then `D_L(1) = 0`. -/
theorem eval_one_normalizedSiegelPolynomial_of_forall_type_ne_zero
    (L : IntegralHermitianLattice R H) (h : ∀ L' ∈ L.overlattices, L'.type ≠ 0) (q : S) :
    (L.normalizedSiegelPolynomial q).eval 1 = 0 := by
  by_cases hfin : L.overlattices.Finite
  · rw [eval_one_normalizedSiegelPolynomial L hfin, filter_false_of_mem fun L' hL' ↦
      h L' (hfin.mem_toFinset.1 hL'), card_empty, Nat.cast_zero]
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact Subsingleton.elim _ _
  -- With infinitely many integral overlattices the `finsum` defining `D_L` is `0`, since no
  -- summand vanishes.
  rw [normalizedSiegelPolynomial_def, finsum_mem_eq_zero_of_infinite, eval_zero]
  rwa [Set.inter_eq_left.2 fun L' _ ↦ X_pow_mul_choYamauchiWeight_ne_zero _ _ _]

/-- **The overlattice formula for the derived local density.** If `L` has finitely many integral
overlattices, then `∂Den(L) = ∑_{L'} m(t(L')) - 2 ∑_{t(L') = 0} length(L' / L)`, where
`m(a) = -m_q(a; X)'` at `X = 1` is the derivative weight of the type `a`. -/
theorem derivedLocalDensity_eq_sum (L : IntegralHermitianLattice R H)
    (hfin : L.overlattices.Finite) (q : S) :
    L.derivedLocalDensity q =
      ∑ L' ∈ hfin.toFinset, -(derivative (choYamauchiWeight q L'.type)).eval 1 -
        2 * ∑ L' ∈ hfin.toFinset with L'.type = 0,
        ((length R (L'.carrier ⧸ L.carrier.comap L'.carrier.subtype)).toNat : S) := by
  rw [derivedLocalDensity_def, normalizedSiegelPolynomial_eq_sum L hfin, derivative_sum,
    eval_finsetSum, sum_filter, mul_sum, ← sum_neg_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun L' _ ↦ ?_
  simp only [derivative_mul, derivative_X_pow, eval_add, eval_mul, eval_C, eval_pow, eval_X,
    one_pow, mul_one, one_mul, eval_one_choYamauchiWeight]
  split_ifs <;> push_cast <;> ring

/-- If no integral overlattice of `L` has type `0` and there are finitely many, then `∂Den(L)` is
the sum `∑_{L'} m(t(L'))` of the derivative weights of their types. -/
theorem derivedLocalDensity_eq_sum_of_forall_type_ne_zero (L : IntegralHermitianLattice R H)
    (hfin : L.overlattices.Finite) (h : ∀ L' ∈ L.overlattices, L'.type ≠ 0) (q : S) :
    L.derivedLocalDensity q =
      ∑ L' ∈ hfin.toFinset, -(derivative (choYamauchiWeight q L'.type)).eval 1 := by
  rw [derivedLocalDensity_eq_sum L hfin, filter_false_of_mem fun L' hL' ↦
    h L' (hfin.mem_toFinset.1 hL'), sum_empty, mul_zero, sub_zero]

end LocalRing

section DiscreteValuationRing

variable [IsDiscreteValuationRing R]

section Odd

variable [IsFractionRing R K]

/-- **The value at `X = 1` in odd valuation.** If `L` has odd valuation for a nondegenerate form,
then `D_L(1) = 0`: no integral overlattice of `L` is self-dual. -/
theorem eval_one_normalizedSiegelPolynomial_of_odd {L : IntegralHermitianLattice R H}
    (hH : H.SeparatingLeft) (hL : Odd L.valuation) (q : S) :
    (L.normalizedSiegelPolynomial q).eval 1 = 0 :=
  L.eval_one_normalizedSiegelPolynomial_of_forall_type_ne_zero (fun _ h ↦
    (type_eq_zero_iff hH).not.2 (not_isSelfDual_of_mem_overlattices hH hL h)) q

/-- **The Cho–Yamauchi formula for the derived local density.** If `L` has odd valuation for a
nondegenerate form and finitely many integral overlattices, then `∂Den(L) = ∑_{L'} m(t(L'))`, the
sum over the integral overlattices `L'` of `L` of the derivative weights `m(a) = -m_q(a; X)'` at
`X = 1` of their types. -/
theorem derivedLocalDensity_eq_sum_of_odd {L : IntegralHermitianLattice R H}
    (hH : H.SeparatingLeft) (hL : Odd L.valuation) (hfin : L.overlattices.Finite) (q : S) :
    L.derivedLocalDensity q =
      ∑ L' ∈ hfin.toFinset, -(derivative (choYamauchiWeight q L'.type)).eval 1 :=
  L.derivedLocalDensity_eq_sum_of_forall_type_ne_zero hfin (fun _ h ↦
    (type_eq_zero_iff hH).not.2 (not_isSelfDual_of_mem_overlattices hH hL h)) q

end Odd

/-- The negative derivative at `X = 1` of `∑_{i ≤ 2 k + 1} (-X) ^ i` is `k + 1`. -/
private theorem neg_eval_one_derivative_sum_range_neg_X_pow (k : ℕ) :
    -(derivative (∑ i ∈ range (2 * k + 1 + 1), (-X : S[X]) ^ i)).eval 1 = k + 1 := by
  induction k with
  | zero => simp [sum_range_succ]
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 + 1 = 2 * k + 1 + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      derivative_add, derivative_add, eval_add, eval_add, neg_add, neg_add, ih]
    simp [neg_pow (X : S[X]), pow_succ, pow_mul]
    ring

/-- **Lattices of rank one.** If `L = R e` and `H e e = u ϖ ^ a` for a uniformizer `ϖ`, a unit `u`
and an odd exponent `a`, then `∂Den(L) = (a + 1) / 2`, the number of integral overlattices
`R (ϖ ^ j)⁻¹ e`, `2 j < a`, all of type one. -/
theorem derivedLocalDensity_of_carrier_eq_span_singleton {L : IntegralHermitianLattice R H}
    {e : V} (hL : L.carrier = R ∙ e) {ϖ : R} (hϖ : Irreducible ϖ) (u : Rˣ) {a : ℕ} (ha : Odd a)
    (hee : H e e = ((u * ϖ ^ a : R) : K)) (q : S) :
    L.derivedLocalDensity q = ((a + 1) / 2 : ℕ) := by
  obtain ⟨k, rfl⟩ := ha
  rw [derivedLocalDensity_def, normalizedSiegelPolynomial_eq_sum_range_neg_X_pow hL hϖ u hee,
    neg_eval_one_derivative_sum_range_neg_X_pow, show (2 * k + 1 + 1) / 2 = k + 1 by omega,
    Nat.cast_add_one]

end DiscreteValuationRing

end IntegralHermitianLattice

end TauCeti
