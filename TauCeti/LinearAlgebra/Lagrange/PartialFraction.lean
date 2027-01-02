/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
import TauCeti.LinearAlgebra.Lagrange

/-!
# Partial fractions of a quotient of nodal polynomials of the same degree

Let `v i`, `i ∈ s`, be distinct nodes in a field and let `w k`, `k ∈ t`, be as many points. The
difference of the monic polynomials `∏ₖ (X - w k)` and `∏ᵢ (X - v i)` has smaller degree than the
second one, so it is its own Lagrange interpolant at the nodes. This gives the partial fraction
expansion

`∏ₖ (x - w k) / ∏ᵢ (x - v i) = 1 + ∑ᵢ dᵢ / (x - v i)`,
`dᵢ = ∏ₖ (v i - w k) / ∏_{j ≠ i} (v i - v j)`,

and, comparing the coefficients of `X ^ (#s - 1)`, the sum `∑ᵢ dᵢ = ∑ᵢ v i - ∑ₖ w k`.

## Main results

* `Lagrange.degree_nodal_sub_nodal_lt` and `Lagrange.coeff_nodal_sub_nodal`: the degree and the
  coefficient of `X ^ (#s - 1)` of the difference of the nodal polynomials.
* `Lagrange.nodal_sub_nodal_eq_interpolate`: the difference of the nodal polynomials is an
  interpolant.
* `Lagrange.prod_sub_div_prod_sub_eq_one_add_sum`: the partial fraction expansion.
* `Lagrange.sum_nodalWeight_mul_eval_nodal_of_card_eq`: the sum of the residues.
* `Lagrange.sum_sub_sum_eq_of_sum_div_sub_eq_one`: if as many distinct points `w k` as there are
  nodes satisfy the secular equation `∑ᵢ c i / (w k - v i) = 1`, then
  `∑ₖ w k - ∑ᵢ v i = ∑ᵢ c i`.
-/

public section

open Finset Polynomial

namespace Lagrange

variable {ι κ : Type*} {s : Finset ι} {t : Finset κ}

section CommRing

variable {R : Type*} [CommRing R]

/-- The nodal polynomials of two families of equally many points differ by a polynomial of smaller
degree. -/
theorem degree_nodal_sub_nodal_lt (hst : #t = #s) (w : κ → R) (v : ι → R) :
    (nodal t w - nodal s v).degree < #s := by
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Subsingleton.elim (nodal t w - nodal s v) 0, degree_zero]
    exact WithBot.bot_lt_coe _
  have h : (nodal t w).degree = (nodal s v).degree := by rw [degree_nodal, degree_nodal, hst]
  rw [← degree_nodal (v := v), ← h]
  exact degree_sub_lt_left h nodal_ne_zero
    (by rw [nodal_monic.leadingCoeff, nodal_monic.leadingCoeff])

/-- For two families of equally many points, the coefficient of `X ^ (#s - 1)` in the difference of
the nodal polynomials is the difference of the sums of the points. -/
theorem coeff_nodal_sub_nodal (hst : #t = #s) (w : κ → R) (v : ι → R) :
    (nodal t w - nodal s v).coeff (#s - 1) = ∑ i ∈ s, v i - ∑ k ∈ t, w k := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · obtain rfl : t = ∅ := by simpa using hst
    simp
  have hw : (nodal t w).coeff (#s - 1) = -∑ k ∈ t, w k := by
    rw [← hst, nodal_eq, prod_X_sub_C_coeff_card_pred _ _ (hst ▸ hs.card_pos)]
  rw [coeff_sub, hw, nodal_eq, prod_X_sub_C_coeff_card_pred _ _ hs.card_pos]
  ring

end CommRing

section Field

variable {F : Type*} [Field F] {v : ι → F}

/-- For as many points `w k` as there are distinct nodes `v i`, the difference of the two nodal
polynomials is the Lagrange interpolant, at the nodes, of the nodal polynomial of the points. -/
theorem nodal_sub_nodal_eq_interpolate [DecidableEq ι] (hv : Set.InjOn v s) (hst : #t = #s)
    (w : κ → F) :
    nodal t w - nodal s v = interpolate s v fun i ↦ (nodal t w).eval (v i) :=
  eq_interpolate_of_eval_eq _ hv (degree_nodal_sub_nodal_lt hst w v) fun i hi ↦ by
    rw [eval_sub, eval_nodal_at_node hi, sub_zero]

/-- **Partial fractions of a quotient of two monic polynomials of the same degree**, given by
their roots: for distinct nodes `v i`, as many points `w k`, and `x` not a node,
`∏ₖ (x - w k) / ∏ᵢ (x - v i) = 1 + ∑ᵢ dᵢ / (x - v i)`, where
`dᵢ = ∏ₖ (v i - w k) / ∏_{j ≠ i} (v i - v j)`. -/
theorem prod_sub_div_prod_sub_eq_one_add_sum [DecidableEq ι] (hv : Set.InjOn v s)
    (hst : #t = #s) (w : κ → F) {x : F} (hx : ∀ i ∈ s, x ≠ v i) :
    (∏ k ∈ t, (x - w k)) / ∏ i ∈ s, (x - v i) =
      1 + ∑ i ∈ s, nodalWeight s v i * (nodal t w).eval (v i) / (x - v i) := by
  have hne : (nodal s v).eval x ≠ 0 := eval_nodal_not_at_node hx
  have h := congrArg (eval x) (nodal_sub_nodal_eq_interpolate hv hst w)
  rw [eval_sub, eval_interpolate_not_at_node _ hx, sub_eq_iff_eq_add'] at h
  rw [← eval_nodal, ← eval_nodal, h, add_div, div_self hne, mul_div_cancel_left₀ _ hne]
  exact congrArg _ (sum_congr rfl fun i _ ↦ by rw [mul_right_comm, div_eq_mul_inv])

/-- For distinct nodes `v i` and as many points `w k`, the residues
`∏ₖ (v i - w k) / ∏_{j ≠ i} (v i - v j)` of `∏ₖ (X - w k) / ∏ᵢ (X - v i)` at the nodes sum to
`∑ᵢ v i - ∑ₖ w k`. -/
theorem sum_nodalWeight_mul_eval_nodal_of_card_eq [DecidableEq ι] (hv : Set.InjOn v s)
    (hst : #t = #s) (w : κ → F) :
    ∑ i ∈ s, nodalWeight s v i * (nodal t w).eval (v i) = ∑ i ∈ s, v i - ∑ k ∈ t, w k := by
  rw [← coeff_nodal_sub_nodal hst w v, nodal_sub_nodal_eq_interpolate hv hst w,
    coeff_interpolate_card_sub_one]
  exact sum_congr rfl fun i _ ↦ mul_comm _ _

/-- **The sum of the roots of a secular equation.** Let `v i` be nodes and let `w k` be as many
distinct points, none of them a node, with `∑ᵢ c i / (w k - v i) = 1` for every `k`. Then
`∑ₖ w k - ∑ᵢ v i = ∑ᵢ c i`. -/
theorem sum_sub_sum_eq_of_sum_div_sub_eq_one (hst : #t = #s) {w : κ → F}
    (hw : Set.InjOn w t) (hwv : ∀ k ∈ t, ∀ i ∈ s, w k ≠ v i) {c : ι → F}
    (h : ∀ k ∈ t, ∑ i ∈ s, c i / (w k - v i) = 1) :
    ∑ k ∈ t, w k - ∑ i ∈ s, v i = ∑ i ∈ s, c i := by
  classical
  -- The difference of the nodal polynomials and the polynomial `∑ᵢ c i ∏_{j ≠ i} (X - v j)` have
  -- degree less than `#t` and take opposite values at the points `w k`.
  have key : nodal t w - nodal s v = -∑ i ∈ s, C (c i) * nodal (s.erase i) v := by
    refine eq_of_degrees_lt_of_eval_index_eq t hw (hst ▸ degree_nodal_sub_nodal_lt hst w v) ?_
      fun k hk ↦ ?_
    · rw [degree_neg]
      refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2
        fun i hi ↦ ?_)
      rw [← smul_eq_C_mul]
      refine (degree_smul_le _ _).trans_lt ?_
      rw [degree_nodal, hst]
      exact_mod_cast card_erase_lt_of_mem hi
    · rw [eval_sub, eval_nodal_at_node hk, zero_sub, eval_neg, eval_finsetSum, neg_inj,
        ← mul_one (eval _ _), ← h k hk, mul_sum]
      refine sum_congr rfl fun i hi ↦ ?_
      rw [eval_nodal_eq_mul_eval_nodal_erase hi, eval_mul, eval_C]
      have := sub_ne_zero.2 (hwv k hk i hi)
      field_simp
  have hcoeff : ∀ i ∈ s, (C (c i) * nodal (s.erase i) v).coeff (#s - 1) = c i := fun i hi ↦ by
    rw [coeff_C_mul, ← card_erase_of_mem hi, ← natDegree_nodal (s := s.erase i) (v := v),
      nodal_monic.coeff_natDegree, mul_one]
  rw [← neg_sub, ← coeff_nodal_sub_nodal hst w v, key, coeff_neg, neg_neg, finsetSum_coeff,
    sum_congr rfl hcoeff]

end Field

end Lagrange
