/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ButcherTree.Labelling
public import TauCeti.RingTheory.PowerSeries.Log.Basic
public import TauCeti.RingTheory.PowerSeries.TreeFunction
import TauCeti.Combinatorics.ButcherTree.Finite
import TauCeti.RingTheory.PowerSeries.DifferentialEquation.Basic
import TauCeti.RingTheory.PowerSeries.Expand

/-!
# Sums over the rooted trees of a given order

For a function `a` on rooted trees with values in a commutative `ℚ`-algebra, consider the power
series `S_a = ∑_t (a(t) / σ(t)) X^|t|`, the sum over all rooted trees `t` with order `|t|` and
symmetry `σ(t)`. Since a rooted tree is a root with a multiset of rooted trees, and `σ` contains the
factorials of the multiplicities of the children, these series satisfy

`X exp(S_a) = S_b`, where `b([t₁, …, t_m]) = a(t₁) ⋯ a(t_m)`.

For `a = 1` this says that `S_1` solves `T = X e^T`, so it is the tree function
`∑_{n ≥ 1} nⁿ⁻¹ Xⁿ / n!`. For `a = 1 / γ`, with `γ` the density, it says that `S_{1/γ}` has the
derivative `exp(S_{1/γ})`, so it is `-log (1 - X)`. Comparing coefficients gives the two classical
sums over the rooted trees of order `n ≥ 1`:

`∑_{|t| = n} n! / σ(t) = nⁿ⁻¹` and `∑_{|t| = n} n! / (σ(t) γ(t)) = (n - 1)!`.

## Main definitions

* `TauCeti.ButcherTree.symmetrySeries a`: the series `∑_t (a(t) / σ(t)) X^|t|`.

## Main results

* `TauCeti.ButcherTree.X_mul_exp_subst_symmetrySeries`: `X exp(S_a) = S_b` with
  `b(t) = ∏ a(tᵢ)` over the children `tᵢ` of `t`.
* `TauCeti.ButcherTree.symmetrySeries_one`: `S_1` is the tree function.
* `TauCeti.ButcherTree.derivative_symmetrySeries_inv_density`: `S_{1/γ}` solves `B′ = e^B`.
* `TauCeti.ButcherTree.symmetrySeries_inv_density`: `S_{1/γ}` is the logarithm of
  `∑ₙ Xⁿ = 1 / (1 - X)`.
* `TauCeti.ButcherTree.sum_factorial_div_symmetry`: the two sums above.
* `TauCeti.ButcherTree.sum_monotoneLabelingCoeff`: the coefficients `α(t) = n! / (σ(t) γ(t))` of the
  rooted trees of order `n ≥ 1` add up to `(n - 1)!`.

## References

* J. C. Butcher, *Numerical Methods for Ordinary Differential Equations*, 3rd ed., Wiley, 2016,
  Theorem 305B, p. 156.
-/

public section

open Finset PowerSeries

namespace TauCeti.ButcherTree

noncomputable section

section Coefficients

variable {A : Type*}

/-- The generating series `∑_t (a(t) / σ(t)) X^|t|` of a function `a` on rooted trees, each tree
weighted by the inverse of its symmetry. There are finitely many rooted trees of each order, so the
coefficients are finite sums. -/
def symmetrySeries [AddCommMonoid A] [SMul ℚ A] (a : ButcherTree → A) : A⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ᶠ t : {t : ButcherTree // t.order = n}, (t.val.symmetry : ℚ)⁻¹ • a t.val

/-- The coefficient of `Xⁿ` in `symmetrySeries a` is the sum of `a(t) / σ(t)` over the rooted trees
of order `n`. -/
theorem coeff_symmetrySeries [Semiring A] [SMul ℚ A] (a : ButcherTree → A) (n : ℕ) :
    coeff n (symmetrySeries a) =
      ∑ᶠ t : {t : ButcherTree // t.order = n}, (t.val.symmetry : ℚ)⁻¹ • a t.val := by
  rw [symmetrySeries, coeff_mk]

/-- There is no rooted tree of order `0`, so `symmetrySeries a` has no constant term. -/
@[simp]
theorem constantCoeff_symmetrySeries [Semiring A] [SMul ℚ A] (a : ButcherTree → A) :
    constantCoeff (symmetrySeries a) = 0 := by
  have : IsEmpty {t : ButcherTree // t.order = 0} :=
    ⟨fun t ↦ Nat.ne_of_gt t.val.one_le_order t.property⟩
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_symmetrySeries, finsum_of_isEmpty]

/-- Up to order `n`, `symmetrySeries a` is a finite sum of monomials over any finite set of rooted
trees that contains those of order at most `n`. -/
private theorem X_pow_dvd_symmetrySeries_sub [Ring A] [SMul ℚ A] {a : ButcherTree → A} {n : ℕ}
    {s : Finset ButcherTree} (hs : ∀ t : ButcherTree, t.order ≤ n → t ∈ s) :
    X ^ (n + 1) ∣ symmetrySeries a -
      ∑ t ∈ s, C ((t.symmetry : ℚ)⁻¹ • a t) * X ^ t.order := by
  classical
  refine X_pow_dvd_iff.2 fun m hm ↦ ?_
  have h : (∑ᶠ t : {t : ButcherTree // t.order = m}, (t.val.symmetry : ℚ)⁻¹ • a t.val) =
      ∑ t ∈ s with t.order = m, (t.symmetry : ℚ)⁻¹ • a t := by
    refine (finsum_subtype_eq_finsum_cond (f := fun t ↦ (t.symmetry : ℚ)⁻¹ • a t) _).trans
      (finsum_cond_eq_sum_of_cond_iff _ fun {t} _ ↦ ?_)
    rw [Finset.mem_filter]
    exact ⟨fun ht ↦ ⟨hs t (by omega), ht⟩, And.right⟩
  rw [map_sub, coeff_symmetrySeries, h, map_sum, Finset.sum_filter, sub_eq_zero]
  exact Finset.sum_congr rfl fun t _ ↦ by simp [coeff_X_pow, eq_comm]

end Coefficients

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- The term `∏ᵢ a(tᵢ) / σ(t)` of the tree `t` whose children `tᵢ` have the multiplicities `l`, as a
product of coefficients of exponential series. -/
private theorem inv_symmetry_smul_prod_node (a : ButcherTree → A) {s : Finset ButcherTree}
    {l : ButcherTree →₀ ℕ} (hl : l.support ⊆ s) :
    ((node l.toMultiset).symmetry : ℚ)⁻¹ • (l.toMultiset.map a).prod =
      ∏ t ∈ s, coeff (l t) (rescale ((t.symmetry : ℚ)⁻¹ • a t) (exp A)) := by
  classical
  simp only [symmetry_node, Finset.prod_multiset_map_count, Finsupp.toFinset_toMultiset,
    Finsupp.count_toMultiset, coeff_rescale, coeff_exp]
  rw [← Finset.prod_subset hl fun t _ ht ↦ by simp [Finsupp.notMem_support_iff.1 ht],
    Algebra.smul_def, ← Finset.prod_mul_distrib, Nat.cast_prod, ← Finset.prod_inv_distrib, map_prod,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  simp only [Nat.cast_mul, Nat.cast_pow, mul_inv, map_mul, Algebra.smul_def, mul_pow, one_div,
    inv_pow, ← map_pow]
  ring

/-- **The exponential formula for rooted trees.** A rooted tree is a root with a multiset of rooted
trees, so `X exp(∑_t (a(t) / σ(t)) X^|t|)` is the generating series
`∑_t (∏ᵢ a(tᵢ) / σ(t)) X^|t|`, the product over the children `tᵢ` of `t`. -/
theorem X_mul_exp_subst_symmetrySeries (a : ButcherTree → A) :
    X * (exp A).subst (symmetrySeries a) =
      symmetrySeries fun t ↦ (t.children.map a).prod := by
  ext n
  rcases n with _ | n
  · simp
  let s := (finite_setOf_order_le n).toFinset
  have hs (t : ButcherTree) (ht : t.order ≤ n) : t ∈ s :=
    (finite_setOf_order_le n).mem_toFinset.2 ht
  have hexp : (exp A).subst (∑ t ∈ s, C ((t.symmetry : ℚ)⁻¹ • a t) * X ^ t.order) =
      ∏ t ∈ s, expand (orderPNat t) (orderPNat t).ne_zero
        (rescale ((t.symmetry : ℚ)⁻¹ • a t) (exp A)) := by
    rw [subst_exp_sum fun t _ ↦ .of_constantCoeff_zero' (by simp [Nat.ne_of_gt t.one_le_order])]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    rw [subst_C_mul_X_pow _ (Nat.ne_of_gt t.one_le_order)]
    simp only [coe_orderPNat]
  have hdvd := X_pow_dvd_iff.1 (X_pow_dvd_subst_sub_subst (constantCoeff_symmetrySeries a)
    (X_pow_dvd_symmetrySeries_sub hs) (exp A)) n n.lt_succ_self
  rw [map_sub, sub_eq_zero] at hdvd
  rw [coeff_succ_X_mul, hdvd, hexp, coeff_prod_expand, coeff_symmetrySeries,
    ← finsum_comp_equiv (childMultiplicityEquiv hs), finsum_eq_sum_of_fintype,
    ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [childMultiplicityEquiv_apply_val, children_node,
    inv_symmetry_smul_prod_node a (mem_weightedFinsuppAntidiag.1 l.property).1]

/-- **The tree function is the generating series of rooted trees with the weights `1 / σ`**:
`∑_t X^|t| / σ(t)` is the solution `∑_{n ≥ 1} nⁿ⁻¹ Xⁿ / n!` of `T = X e^T`. -/
@[simp]
theorem symmetrySeries_one : symmetrySeries (1 : ButcherTree → A) = treeFunction A := by
  refine eq_treeFunction ?_
  rw [X_mul_exp_subst_symmetrySeries]
  simp [Pi.one_def]

/-- The series `B = ∑_t X^|t| / (σ(t) γ(t))`, for `γ` the density, solves `B′ = e^B`: removing the
root of a tree `t` divides the density by `|t|`. -/
theorem derivative_symmetrySeries_inv_density :
    d⁄dX (symmetrySeries fun t ↦ algebraMap ℚ A (t.density : ℚ)⁻¹) =
      (exp A).subst (symmetrySeries fun t ↦ algebraMap ℚ A (t.density : ℚ)⁻¹) := by
  ext n
  rw [← coeff_succ_X_mul n ((exp A).subst _), X_mul_exp_subst_symmetrySeries, coeff_derivative,
    coeff_symmetrySeries, coeff_symmetrySeries, finsum_mul' _ _ (Set.toFinite _)]
  refine finsum_congr fun t ↦ ?_
  have hd := density_node t.val.children
  rw [node_children, t.property] at hd
  have hprod : (t.val.children.map fun u ↦ algebraMap ℚ A (u.density : ℚ)⁻¹).prod =
      algebraMap ℚ A ((t.val.children.map density).prod : ℚ)⁻¹ := by
    rw [Nat.cast_multiset_prod, ← Multiset.prod_map_inv, map_multiset_prod]
    simp only [Multiset.map_map, Function.comp_def]
  have hn : (n : A) + 1 = algebraMap ℚ A (n + 1) := by simp
  rw [hprod, hd, smul_mul_assoc, hn, ← map_mul, Nat.cast_mul, Nat.cast_add_one, mul_inv,
    mul_right_comm, inv_mul_cancel₀ (Nat.cast_add_one_ne_zero n), one_mul]

/-- `∑_t X^|t| / (σ(t) γ(t))` is the logarithm of `∑ₙ Xⁿ = 1 / (1 - X)`, for `γ` the density. -/
theorem symmetrySeries_inv_density :
    symmetrySeries (fun t ↦ algebraMap ℚ A (t.density : ℚ)⁻¹) = logOf (PowerSeries.mk 1) := by
  have : HasUniqueDiv A := .of_module_rat A
  have hgeom : (PowerSeries.mk 1 : A⟦X⟧) * (1 - X) = 1 := mk_one_mul_one_sub_eq_one A
  refine eq_of_derivative_eq_subst (h := exp A) (constantCoeff_symmetrySeries _)
    (constantCoeff_logOf (by simp)) derivative_symmetrySeries_inv_density ?_
  rw [subst_exp_logOf (by simp)]
  exact (isUnit_iff_exists_inv.2 ⟨_, (mul_comm _ _).trans hgeom⟩).mul_right_cancel
    (derivative_logOf_mk_one_mul_one_sub_X.trans hgeom.symm)

/-- **The sums of `n! / (σ(t) γ(t))` and of `n! / σ(t)` over the rooted trees of order `n`**
(Butcher, Theorem 305B): for `n ≥ 1` they are `(n - 1)!` and `nⁿ⁻¹`. -/
theorem sum_factorial_div_symmetry {n : ℕ} (hn : 1 ≤ n) :
    ∑ᶠ t : {t : ButcherTree // t.order = n},
        (n.factorial : ℚ) / (t.val.symmetry * t.val.density) = (n - 1).factorial ∧
      ∑ᶠ t : {t : ButcherTree // t.order = n}, (n.factorial : ℚ) / t.val.symmetry =
        (n : ℚ) ^ (n - 1) := by
  have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  constructor
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h := congrArg (coeff m) (derivative_symmetrySeries_inv_density (A := ℚ))
    rw [symmetrySeries_inv_density, subst_exp_logOf (by simp), ← symmetrySeries_inv_density,
      coeff_derivative, coeff_symmetrySeries, coeff_mk, Pi.one_apply] at h
    have h' := congrArg (· * (m.factorial : ℚ)) h
    simp only [one_mul, mul_assoc, finsum_mul] at h'
    rw [Nat.add_sub_cancel, ← h']
    refine finsum_congr fun t ↦ ?_
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, Algebra.algebraMap_self_apply,
      smul_eq_mul, div_eq_mul_inv, mul_inv]
    ring
  · have h := congrArg (coeff n) (symmetrySeries_one (A := ℚ))
    rw [coeff_symmetrySeries, coeff_treeFunction, ite_eq_right (Nat.ne_of_gt hn),
      Algebra.algebraMap_self_apply, eq_div_iff hfac, mul_comm, mul_finsum] at h
    simpa [div_eq_mul_inv] using h

/-- The monotone labelling coefficients `α(t) = n! / (σ(t) γ(t))` of the rooted trees `t` of order
`n ≥ 1` add up to `(n - 1)!`. -/
theorem sum_monotoneLabelingCoeff {n : ℕ} (hn : 1 ≤ n) :
    ∑ᶠ t : {t : ButcherTree // t.order = n}, t.val.monotoneLabelingCoeff = (n - 1).factorial := by
  refine Nat.cast_injective (R := ℚ) ?_
  have hcast := (Nat.castAddMonoidHom ℚ).map_finsum
    (f := fun t : {t : ButcherTree // t.order = n} ↦ t.val.monotoneLabelingCoeff) (Set.toFinite _)
  simp only [Nat.coe_castAddMonoidHom] at hcast
  rw [← (sum_factorial_div_symmetry hn).1, hcast]
  refine finsum_congr fun t ↦ ?_
  have ht := t.val.symmetry_mul_density_mul_monotoneLabelingCoeff
  have h0 : (t.val.symmetry * t.val.density : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos t.val.symmetry_pos t.val.density_pos).ne'
  rw [t.property] at ht
  rw [eq_div_iff h0, mul_comm]
  exact_mod_cast ht

end

end TauCeti.ButcherTree
