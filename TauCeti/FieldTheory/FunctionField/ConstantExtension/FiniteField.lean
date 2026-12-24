/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Fibre
import TauCeti.Data.Nat.GCD
import TauCeti.FieldTheory.Finite.Minpoly.BaseChange

/-!
# Places in a constant field extension over a finite field

Let `F / k` be an algebraic function field over a finite field `k` with exact constant field, let
`k' / k` be a finite extension of degree `r`, and let `F' = F · k'` be the constant field
extension. A place `P` of `F / k` of degree `d` splits in `F'` into `gcd(d, r)` places, each of
degree `d / gcd(d, r)` over `k'`.

The residue field of a place `P'` over `P` is the compositum `F_P · k'`
(`TauCeti.Place.adjoin_range_algebraMap_residueField_eq_top_of_constantCompositum_eq_top`), a
compositum of finite fields of degrees `d` and `r` over `k`, so its degree over `k'` is
`d / gcd(d, r)` (`TauCeti.FiniteField.finrank_eq_div_gcd_of_adjoin_range_eq_top`). The degrees
of the places over `P` add up to `d`
(`TauCeti.Place.finsum_degree_restrict_eq_degree_of_constantCompositum_eq_top`), so there are
`gcd(d, r)` of them. In particular `P'` is rational exactly when `d ∣ r`.

This splitting law is what relates the place counts of `F` and of its constant field
extensions, and hence their zeta functions.

## Main results

* `TauCeti.Place.degree_eq_div_gcd_of_constantCompositum_eq_top`: a place over a place of degree
  `d` has degree `d / gcd(d, r)`.
* `TauCeti.Place.degree_dvd_iff_of_constantCompositum_eq_top`: `deg P' ∣ n ↔ d ∣ r * n`.
* `TauCeti.Place.ncard_setOf_restrict_eq_eq_gcd_of_constantCompositum_eq_top`: there are exactly
  `gcd(d, r)` places over a place of degree `d`.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section V.1, Lemma 5.1.9.
-/

public section

namespace TauCeti

namespace Place

universe u u' v v'

variable {k : Type u} {k' : Type u'} {F : Type v} {F' : Type v'}
variable [Field k] [Field k'] [Field F] [Field F']
variable [Algebra k k'] [Algebra k F] [Algebra k F'] [Algebra k' F'] [Algebra F F']
variable [IsScalarTower k k' F'] [IsScalarTower k F F']

variable [Finite k']

/-- **The degree of a place in a constant field extension over a finite field**: if `k` is
finite and the exact constant field of `F`, and `F' = F · k'` for a finite extension `k' / k`,
then a place `P'` of `F' / k'` over a place `P` of `F / k` of degree `d` has degree
`d / gcd(d, [k' : k])`. -/
theorem degree_eq_div_gcd_of_constantCompositum_eq_top (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (h : constantCompositum F k' F' = ⊤) (P' : Place k' F') :
    letI := isAlgebraic_of_constantCompositum_eq_top (k := k) (k' := k') h
    P'.degree =
      (P'.restrict k F).degree / Nat.gcd (P'.restrict k F).degree (Module.finrank k k') := by
  let := isAlgebraic_of_constantCompositum_eq_top (k := k) (k' := k') h
  let _ := integersAlgebraBase k P'
  have := isScalarTower_integersAlgebraBase k P'
  have := isScalarTower_integers_restrict k F P'
  rw [degree_eq_finrank, degree_eq_finrank]
  exact FiniteField.finrank_eq_div_gcd_of_adjoin_range_eq_top (k := k)
    (adjoin_range_algebraMap_residueField_eq_top_of_constantCompositum_eq_top hF hex h P')

/-- **Divisibility of the degree of a place in a constant field extension over a finite field**:
under the hypotheses of `TauCeti.Place.degree_eq_div_gcd_of_constantCompositum_eq_top`,
`deg P' ∣ n` exactly when `deg P ∣ [k' : k] * n`, where `P` is the place below `P'`. -/
theorem degree_dvd_iff_of_constantCompositum_eq_top (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (h : constantCompositum F k' F' = ⊤) (P' : Place k' F')
    (n : ℕ) :
    letI := isAlgebraic_of_constantCompositum_eq_top (k := k) (k' := k') h
    P'.degree ∣ n ↔ (P'.restrict k F).degree ∣ Module.finrank k k' * n := by
  let := isAlgebraic_of_constantCompositum_eq_top (k := k) (k' := k') h
  rw [degree_eq_div_gcd_of_constantCompositum_eq_top hF hex h P',
    Nat.dvd_mul_left_iff_div_gcd_dvd
      (Nat.one_le_iff_ne_zero.mp ((P'.restrict k F).one_le_degree_of_isFunctionField hF))]

/-- **Rational places in a constant field extension over a finite field**: under the hypotheses
of `TauCeti.Place.degree_eq_div_gcd_of_constantCompositum_eq_top`, a place `P'` of `F' / k'` is
rational exactly when the degree of the place below it divides `[k' : k]`. -/
theorem degree_eq_one_iff_of_constantCompositum_eq_top (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (h : constantCompositum F k' F' = ⊤) (P' : Place k' F') :
    letI := isAlgebraic_of_constantCompositum_eq_top (k := k) (k' := k') h
    P'.degree = 1 ↔ (P'.restrict k F).degree ∣ Module.finrank k k' := by
  rw [← Nat.dvd_one, degree_dvd_iff_of_constantCompositum_eq_top hF hex h P', mul_one]

/-- **The number of places over a place in a constant field extension over a finite field**: if
`k` is finite and the exact constant field of `F`, and `F' = F · k'` for a finite extension
`k' / k`, then exactly `gcd(deg P, [k' : k])` places of `F' / k'` lie over a place `P` of
`F / k`. -/
theorem ncard_setOf_restrict_eq_eq_gcd_of_constantCompositum_eq_top (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (h : constantCompositum F k' F' = ⊤) (P : Place k F) :
    letI := isAlgebraic_of_constantCompositum_eq_top (k := k) (k' := k') h
    {P' : Place k' F' | P'.restrict k F = P}.ncard = Nat.gcd P.degree (Module.finrank k k') := by
  let := isAlgebraic_of_constantCompositum_eq_top (k := k) (k' := k') h
  have hfin := finite_setOf_restrict_eq_of_constantCompositum_eq_top hF h P
  have hd := P.one_le_degree_of_isFunctionField hF
  have hpos : 0 < P.degree / Nat.gcd P.degree (Module.finrank k k') :=
    Nat.div_pos (Nat.gcd_le_left _ hd) (Nat.gcd_pos_of_pos_left _ hd)
  -- The places over `P` all have degree `deg P / gcd(deg P, [k' : k])` and degrees adding up to
  -- `deg P`.
  have hsum := finsum_degree_restrict_eq_degree_of_constantCompositum_eq_top hF hex h P
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_congr rfl fun P' hP' ↦ by
    rw [degree_eq_div_gcd_of_constantCompositum_eq_top hF hex h P',
      (Set.Finite.mem_toFinset _).mp hP'], Finset.sum_const, smul_eq_mul,
    ← Set.ncard_eq_toFinset_card _ hfin] at hsum
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  rw [hsum, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]

end Place

end TauCeti
