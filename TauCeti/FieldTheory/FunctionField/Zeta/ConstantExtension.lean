/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.ConstantExtension.FiniteField
public import TauCeti.FieldTheory.FunctionField.Zeta.Basic
import TauCeti.FieldTheory.FunctionField.Place.BoundedDegree

/-!
# Point counts of constant field extensions

Let `F / k` be an algebraic function field over a finite field `k` with exact constant field, and
let `F' = F · k'` be its constant field extension by a finite extension `k' / k` of degree `r`.
The weighted place counts `N_n = ∑_{d ∣ n} d B_d` of `TauCeti.pointCount` satisfy

`N_n(F' / k') = N_{r n}(F / k)`.

In particular `N_r(F / k)` is the number of rational places of `F · k'`: this is the meaning of
`N_r` as the number of points of the curve over the extension of `k` of degree `r`, which the
logarithmic derivative of the zeta series records (`TauCeti.X_mul_derivative_zetaSeries`).

The proof writes `N_n` as the sum of `deg P` over the places with `deg P ∣ n`
(`TauCeti.pointCount_eq_finsum`) and sorts the places of `F'` by the place of `F` below them.
A place `P'` over a place `P` of degree `d` has `deg P' ∣ n` exactly when `d ∣ r n`
(`TauCeti.Place.degree_dvd_iff_of_constantCompositum_eq_top`), and the degrees of the places over
`P` add up to `d`
(`TauCeti.Place.finsum_degree_restrict_eq_degree_of_constantCompositum_eq_top`).

The comparison of `N_r` with the number of points of a projective model of `F` over the
extension of `k` of degree `r` is not made here.

## Main results

* `TauCeti.pointCount_eq_pointCount_mul_finrank_of_constantCompositum_eq_top`:
  `N_n(F · k') = N_{[k' : k] n}(F)`.
* `TauCeti.placeCount_one_eq_pointCount_of_constantCompositum_eq_top`: `F · k'` has
  `N_{[k' : k]}(F)` rational places.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section V.1, Lemma 5.1.9.
-/

public section

namespace TauCeti

universe u u' v v'

variable {k : Type u} {k' : Type u'} {F : Type v} {F' : Type v'}
variable [Field k] [Field k'] [Field F] [Field F']
variable [Algebra k k'] [Algebra k F] [Algebra k F'] [Algebra k' F'] [Algebra F F']
variable [IsScalarTower k k' F'] [IsScalarTower k F F']
variable [Finite k']

/-- **The point counts of a constant field extension**: if `k` is finite and the exact constant
field of `F`, and `F' = F · k'` for a finite extension `k' / k`, then
`N_n(F' / k') = N_{[k' : k] n}(F / k)` for every `n`, where `N` is the weighted place count
`TauCeti.pointCount`. -/
theorem pointCount_eq_pointCount_mul_finrank_of_constantCompositum_eq_top
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (h : constantCompositum F k' F' = ⊤) (n : ℕ) :
    pointCount k' F' n = pointCount k F (Module.finrank k k' * n) := by
  classical
  let := isAlgebraic_of_constantCompositum_eq_top (k := k) (k' := k') h
  have : Finite k := Finite.of_injective _ (algebraMap k k').injective
  have hF' := hF.of_constantCompositum_eq_top h
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hr : Module.finrank k k' ≠ 0 := Module.finrank_pos.ne'
  have hS' : {P' : Place k' F' | P'.degree ∣ n}.Finite :=
    (Place.finite_setOf_degree_le hF' n).subset fun P' hP' ↦
      Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hP'
  have hS : {P : Place k F | P.degree ∣ Module.finrank k k' * n}.Finite :=
    (Place.finite_setOf_degree_le hF _).subset fun P hP ↦
      Nat.le_of_dvd (Nat.pos_of_ne_zero (mul_ne_zero hr hn)) hP
  rw [pointCount_eq_finsum hF', pointCount_eq_finsum hF, finsum_mem_eq_finite_toFinset_sum _ hS',
    finsum_mem_eq_finite_toFinset_sum _ hS]
  -- Sort the places of `F'` with degree dividing `n` by the place of `F` below them.
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun P' : Place k' F' ↦ P'.restrict k F)
    (t := hS.toFinset) fun P' hP' ↦ hS.mem_toFinset.mpr
      ((Place.degree_dvd_iff_of_constantCompositum_eq_top hF hex h P' n).mp
        (hS'.mem_toFinset.mp hP'))]
  refine Finset.sum_congr rfl fun P hP ↦ ?_
  -- Every place over `P` has degree dividing `n`, so the fibre is all of the places over `P`.
  have hfib := Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top hF h P
  rw [← Place.finsum_degree_restrict_eq_degree_of_constantCompositum_eq_top hF hex h P,
    finsum_mem_eq_finite_toFinset_sum _ hfib]
  refine Finset.sum_congr (Finset.ext fun P' ↦ ?_) fun _ _ ↦ rfl
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  refine ⟨And.right, fun hP' ↦ ⟨?_, hP'⟩⟩
  rw [Place.degree_dvd_iff_of_constantCompositum_eq_top hF hex h P' n, hP']
  exact hS.mem_toFinset.mp hP

/-- **The rational places of a constant field extension**: if `k` is finite and the exact
constant field of `F`, and `F' = F · k'` for a finite extension `k' / k` of degree `r`, then
`F' / k'` has `N_r(F / k)` places of degree one, where `N` is the weighted place count
`TauCeti.pointCount`. -/
theorem placeCount_one_eq_pointCount_of_constantCompositum_eq_top (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (h : constantCompositum F k' F' = ⊤) :
    placeCount k' F' 1 = pointCount k F (Module.finrank k k') := by
  rw [← pointCount_one,
    pointCount_eq_pointCount_mul_finrank_of_constantCompositum_eq_top hF hex h, mul_one]

end TauCeti
