/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Interval.Finset.Nat
public import TauCeti.Analysis.Spline.BSpline.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Order.Interval.Set.Infinite
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.Algebra.Polynomial.HasseDeriv
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Marsden's identity and the de Boor–Fix dual functionals

For a nondecreasing knot sequence `t : ℕ → ℝ`, write `N_{i,k} = bSpline t k i` and
`ψ_{i,k}(y) = (y - t (i + 1)) ⋯ (y - t (i + k))`.

* **Marsden's identity**: for `x ∈ [t k, t n)` and every `y`,
  `(y - x) ^ k = ∑_{i < n} ψ_{i,k}(y) N_{i,k}(x)`. It is proved by induction on `k` with the
  Cox–de Boor recurrence, as the partition of unity, which is its leading coefficient in `y`.
* **The de Boor–Fix functionals**
  `λᵢ f = (1 / k!) ∑_{ν ≤ k} (-1) ^ ν ψ_{i,k}^{(k - ν)}(ξ) f^{(ν)}(ξ)` are dual to the B-splines:
  `λᵢ N_{j,k} = δᵢⱼ` at every point `ξ ∈ (t i, t (i + k + 1))` that is not a knot. On the knot
  interval of `ξ` the B-splines are polynomials; Marsden's identity expands `(y - x) ^ k` in them,
  and the functional applied to `x ↦ (y - x) ^ k` is `ψ_{i,k}(y)` by Taylor's formula. Comparing
  coefficients uses the linear independence of the `ψ_{j,k}` with `l - k ≤ j ≤ l` on a knot
  interval `(t l, t (l + 1))`. When `ξ` lies in one of the first `k` knot intervals, the knot
  sequence is first extended to the left.

## Main definitions

* `TauCeti.deBoorFix t k i ξ f`: the de Boor–Fix functional, with `TauCeti.deBoorFix_def`.

## Main results

* `TauCeti.marsden_identity`: Marsden's identity.
* `TauCeti.marsden_identity_bSplinePoly`: Marsden's identity for the polynomial pieces on a
  nondegenerate knot interval, as an identity of polynomials.
* `TauCeti.deBoorFix_zero`, `TauCeti.deBoorFix_congr`, `TauCeti.deBoorFix_shift_knots`: in degree
  `0` the functional is evaluation; it only depends on the germ of `f` at `ξ`; shifting the knots
  shifts its index.
* `TauCeti.deBoorFix_sub_pow`: the functional maps `x ↦ (y - x) ^ k` to `ψ_{i,k}(y)`.
* `TauCeti.deBoorFix_bSpline`: the duality `λᵢ N_{j,k} = δᵢⱼ`.

## References

* L. L. Schumaker, *Spline Functions: Basic Theory*, 3rd ed., Cambridge University Press, 2007,
  Theorem 4.21, p. 125.
* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer, 1993, Chapter 5, (3.6),
  p. 141, (3.9) and Theorem 3.2, p. 142, and (3.10), p. 143.
-/

public section

noncomputable section

open Polynomial Set

namespace TauCeti

/-- Products over `Icc 1 k` are products over `range k` of the shifted factors. -/
private theorem prod_Icc_one_eq_prod_range {M : Type*} [CommMonoid M] (g : ℕ → M) (k : ℕ) :
    ∏ j ∈ Finset.Icc 1 k, g j = ∏ j ∈ Finset.range k, g (j + 1) := by
  rw [Finset.range_eq_Ico, Finset.prod_Ico_add' g 0 k 1, zero_add,
    Finset.Ico_add_one_right_eq_Icc]

/-- **Marsden's identity**: for nondecreasing knots and `x ∈ [t k, t n)`, every power
`(y - x) ^ k` is the combination of the B-splines of degree `k` with indices `0, …, n - 1` whose
coefficients are the values `ψ_{i,k}(y) = (y - t (i + 1)) ⋯ (y - t (i + k))`. -/
theorem marsden_identity {t : ℕ → ℝ} (ht : Monotone t) {k n : ℕ} {x : ℝ}
    (hx : x ∈ Ico (t k) (t n)) (y : ℝ) :
    (y - x) ^ k =
      ∑ i ∈ Finset.range n, (∏ j ∈ Finset.Icc 1 k, (y - t (i + j))) * bSpline t k i x := by
  simp_rw [prod_Icc_one_eq_prod_range]
  induction k with
  | zero =>
    simp only [pow_zero, Finset.prod_range_zero, one_mul]
    exact (sum_bSpline_eq_one ht hx).symm
  | succ k ih =>
    set ψ : ℕ → ℝ := fun i => ∏ j ∈ Finset.range k, (y - t (i + (j + 1)))
    have htop (i : ℕ) : ∏ j ∈ Finset.range (k + 1), (y - t (i + (j + 1))) =
        ψ i * (y - t (i + k + 1)) := by
      rw [Finset.prod_range_succ, add_assoc]
    have hbot (i : ℕ) : ∏ j ∈ Finset.range (k + 1), (y - t (i + (j + 1))) =
        (y - t (i + 1)) * ψ (i + 1) := by
      rw [Finset.prod_range_succ', mul_comm, zero_add]
      congr 1
      exact Finset.prod_congr rfl fun j _ => by rw [show i + (j + 1 + 1) = i + 1 + (j + 1) by omega]
    let F := fun i : ℕ => ψ i * (y - t (i + k + 1)) * ((x - t i) / (t (i + k + 1) - t i)) *
      bSpline t k i x
    let G := fun i : ℕ => (y - t i) * ψ i * ((t (i + k + 1) - x) / (t (i + k + 1) - t i)) *
      bSpline t k i x
    have hFG (i : ℕ) : F i + G i = (y - x) * (ψ i * bSpline t k i x) := by
      dsimp only [F, G]
      by_cases hi : x ∈ Ico (t i) (t (i + k + 1))
      · have hd : t (i + k + 1) - t i ≠ 0 := sub_ne_zero.2 (hi.1.trans_lt hi.2).ne'
        field_simp
        ring
      · rw [bSpline_eq_zero_of_notMem ht k i hi]
        ring
    have hG0 : G 0 = 0 := by
      have hnot : x ∉ Ico (t 0) (t (0 + k + 1)) := fun h =>
        not_lt.2 hx.1 (by simpa only [Nat.zero_add] using h.2)
      dsimp only [G]
      rw [bSpline_eq_zero_of_notMem ht k 0 hnot, mul_zero]
    have hGn : G n = 0 := by
      simp only [G, bSpline_eq_zero_of_notMem ht k n fun h => not_le.2 hx.2 h.1, mul_zero]
    have hsum := (Finset.sum_range_succ' G n).symm.trans (Finset.sum_range_succ G n)
    rw [hG0, hGn, add_zero, add_zero] at hsum
    calc
      _ = (y - x) * ∑ i ∈ Finset.range n, ψ i * bSpline t k i x := by
        rw [pow_succ', ih ⟨(ht (Nat.le_succ k)).trans hx.1, hx.2⟩]
      _ = ∑ i ∈ Finset.range n, (F i + G i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => (hFG i).symm
      _ = ∑ i ∈ Finset.range n, (F i + G (i + 1)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum]
      _ = _ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [bSpline_succ, F, G, show i + 1 + k + 1 = i + k + 2 by omega]
        rw [← hbot, htop]
        ring

/-- The de Boor–Fix functional of index `i` and degree `k` at the point `ξ`:
`λ f = (1 / k!) ∑_{ν ≤ k} (-1) ^ ν ψ^{(k - ν)}(ξ) f^{(ν)}(ξ)`, where
`ψ = (X - t (i + 1)) ⋯ (X - t (i + k))`. -/
def deBoorFix (t : ℕ → ℝ) (k i : ℕ) (ξ : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ ν ∈ Finset.range (k + 1),
    (-1) ^ ν * (derivative^[k - ν] (∏ j ∈ Finset.Icc 1 k, (X - C (t (i + j))))).eval ξ *
      iteratedDeriv ν f ξ / k.factorial

/-- The defining formula of the de Boor–Fix functional. -/
theorem deBoorFix_def (t : ℕ → ℝ) (k i : ℕ) (ξ : ℝ) (f : ℝ → ℝ) :
    deBoorFix t k i ξ f = ∑ ν ∈ Finset.range (k + 1),
      (-1) ^ ν * (derivative^[k - ν] (∏ j ∈ Finset.Icc 1 k, (X - C (t (i + j))))).eval ξ *
        iteratedDeriv ν f ξ / k.factorial := by
  rw [deBoorFix]

/-- In degree `0` the de Boor–Fix functional is evaluation at `ξ`. -/
@[simp]
theorem deBoorFix_zero (t : ℕ → ℝ) (i : ℕ) (ξ : ℝ) (f : ℝ → ℝ) : deBoorFix t 0 i ξ f = f ξ := by
  simp [deBoorFix_def]

/-- The de Boor–Fix functional at `ξ` only depends on the germ of `f` at `ξ`. -/
theorem deBoorFix_congr (t : ℕ → ℝ) (k i : ℕ) {ξ : ℝ} {f g : ℝ → ℝ} (h : f =ᶠ[nhds ξ] g) :
    deBoorFix t k i ξ f = deBoorFix t k i ξ g := by
  simp only [deBoorFix_def, h.iteratedDeriv_eq]

/-- Shifting the knot sequence by `s` shifts the index of the de Boor–Fix functional by `s`. -/
theorem deBoorFix_shift_knots (t : ℕ → ℝ) (s k i : ℕ) (ξ : ℝ) (f : ℝ → ℝ) :
    deBoorFix (fun m => t (m + s)) k i ξ f = deBoorFix t k (i + s) ξ f := by
  simp only [deBoorFix_def, Nat.add_right_comm i _ s]

/-- The de Boor–Fix functional on polynomial functions, as a linear map. -/
private def deBoorFixPoly (t : ℕ → ℝ) (k i : ℕ) (ξ : ℝ) : ℝ[X] →ₗ[ℝ] ℝ :=
  ∑ ν ∈ Finset.range (k + 1),
    ((-1) ^ ν * (derivative^[k - ν] (∏ j ∈ Finset.Icc 1 k, (X - C (t (i + j))))).eval ξ /
      k.factorial) • (leval ξ ∘ₗ derivative ^ ν)

/-- On a polynomial function the de Boor–Fix functional is `deBoorFixPoly`. -/
private theorem deBoorFix_eval (t : ℕ → ℝ) (k i : ℕ) (ξ : ℝ) (p : ℝ[X]) :
    deBoorFix t k i ξ (fun x => p.eval x) = deBoorFixPoly t k i ξ p := by
  simp only [deBoorFix_def, deBoorFixPoly, Polynomial.iteratedDeriv, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, pow_apply_eq_iterate, leval_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun ν _ => by ring

/-- The de Boor–Fix functional applied to `x ↦ (y - x) ^ k` gives
`ψ_{i,k}(y) = (y - t (i + 1)) ⋯ (y - t (i + k))`, for every knot sequence and every `ξ`. -/
theorem deBoorFix_sub_pow (t : ℕ → ℝ) (k i : ℕ) (ξ y : ℝ) :
    deBoorFix t k i ξ (fun x => (y - x) ^ k) = ∏ j ∈ Finset.Icc 1 k, (y - t (i + j)) := by
  set ψ : ℝ[X] := ∏ j ∈ Finset.Icc 1 k, (X - C (t (i + j)))
  have hψ : ψ.natDegree < k + 1 := by
    refine (natDegree_prod_le _ _).trans_lt ?_
    simp
  have hy : (∏ j ∈ Finset.Icc 1 k, (y - t (i + j))) = ψ.eval y := by
    simp [ψ, eval_prod]
  have hf : (fun x => (y - x) ^ k) = fun x => ((X ^ k).comp (C (-1) * X + C y)).eval x := by
    simp [neg_add_eq_sub]
  rw [hy, eval_eq_sum_range_iterate_derivative_eval hψ ξ y, hf, deBoorFix_def,
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun ν hν => ?_
  have hν' : ν ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hν)
  rw [Nat.add_sub_cancel, Polynomial.iteratedDeriv]
  beta_reduce
  rw [eval_iterate_derivative_comp_C_mul_X_add_C, iterate_derivative_X_pow_eq_smul, eval_smul,
    eval_pow, eval_X, smul_eq_mul, Nat.sub_sub_self hν', neg_one_mul, neg_add_eq_sub]
  have hfac := Nat.factorial_mul_descFactorial (Nat.sub_le k ν)
  rw [Nat.sub_sub_self hν'] at hfac
  have hν0 : (ν.factorial : ℝ) ≠ 0 := by positivity
  have hd : (k.descFactorial (k - ν) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.2 (Nat.sub_le k ν)).ne'
  rw [← hfac, Nat.cast_mul]
  field_simp
  rw [← pow_mul, Even.neg_one_pow ⟨k - ν, by ring⟩, one_mul]
  exact mul_comm _ _

/-- Products of linear factors with left roots `a r, …, a (k - 1)` and right roots
`b 0, …, b (r - 1)`, for `r ≤ k`, are linearly independent when no left root is a right root:
evaluating at `b 0` kills every product but the first, and dividing by `X - b 0` reduces `k`. -/
private theorem eq_zero_of_sum_C_mul_prod_eq_zero (k : ℕ) (a b : ℕ → ℝ)
    (hab : ∀ p < k, ∀ m, a p ≠ b m) (c : ℕ → ℝ)
    (h : ∑ r ∈ Finset.range (k + 1), C (c r) *
      ((∏ m ∈ Finset.range (k - r), (X - C (a (r + m)))) *
        ∏ m ∈ Finset.range r, (X - C (b m))) = 0) :
    ∀ r < k + 1, c r = 0 := by
  induction k generalizing a b c with
  | zero => simpa using h
  | succ k ih =>
    rw [Finset.sum_range_succ'] at h
    have hfac (r : ℕ) : ∏ m ∈ Finset.range (r + 1), (X - C (b m)) =
        (X - C (b 0)) * ∏ m ∈ Finset.range r, (X - C (b (m + 1))) := by
      rw [Finset.prod_range_succ', mul_comm]
    simp_rw [hfac, Nat.add_sub_add_right, ← mul_assoc, mul_comm _ (X - C (b 0)), mul_assoc,
      ← Finset.mul_sum] at h
    have h0 : c 0 = 0 := by
      have he := congrArg (eval (b 0)) h
      simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, zero_add,
        Finset.prod_range_zero, mul_one, eval_zero, eval_prod, Nat.sub_zero] at he
      refine (mul_eq_zero.1 he).resolve_right ?_
      refine Finset.prod_ne_zero_iff.2 fun m hm => sub_ne_zero.2 (hab m (by simpa using hm) 0).symm
    rw [h0, map_zero, zero_mul, add_zero, mul_eq_zero] at h
    have h' := h.resolve_left (X_sub_C_ne_zero _)
    have hrest := ih (fun p => a (p + 1)) (fun m => b (m + 1))
      (fun p hp m => hab (p + 1) (by omega) (m + 1)) (fun r => c (r + 1))
      (by simpa only [Nat.add_right_comm _ 1, add_assoc] using h')
    intro r hr
    rcases r with _ | r
    · exact h0
    · exact hrest r (by omega)

/-- The polynomials `ψ_{j,k} = (X - t (j + 1)) ⋯ (X - t (j + k))` with `l - k ≤ j ≤ l` are linearly
independent when `t l < t (l + 1)`. -/
private theorem eq_zero_of_sum_C_mul_prod_Icc_eq_zero {t : ℕ → ℝ} (ht : Monotone t) {k l : ℕ}
    (hkl : k ≤ l) (hl : t l < t (l + 1)) (c : ℕ → ℝ)
    (h : ∑ r ∈ Finset.range (k + 1),
      C (c r) * ∏ j ∈ Finset.Icc 1 k, (X - C (t (l - k + r + j))) = 0) :
    ∀ r < k + 1, c r = 0 := by
  refine eq_zero_of_sum_C_mul_prod_eq_zero k (fun p => t (l - k + 1 + p)) (fun m => t (l + 1 + m))
    (fun p hp m => ?_) c ?_
  · exact ((ht (by omega)).trans_lt (hl.trans_le (ht (by omega)))).ne
  · rw [← h]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' : r ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
    rw [prod_Icc_one_eq_prod_range, ← Nat.sub_add_cancel hr', Finset.prod_range_add,
      Nat.sub_add_cancel hr']
    congr 2
    · exact Finset.prod_congr rfl fun m _ => by rw [show l - k + r + (m + 1) = l - k + 1 + (r + m)
        by omega]
    · exact Finset.prod_congr rfl fun m _ => by rw [show l - k + r + (k - r + m + 1) = l + 1 + m
        by omega]

/-- A point of `(t i, t (i + k + 1))` that is not a knot lies in an open knot interval
`(t l, t (l + 1))` with `i ≤ l ≤ i + k`. -/
private theorem exists_mem_Ioo_of_forall_ne {t : ℕ → ℝ} (ht : Monotone t) {k i : ℕ} {ξ : ℝ}
    (hξ : ξ ∈ Ioo (t i) (t (i + k + 1))) (hξt : ∀ m, t m ≠ ξ) :
    ∃ l, i ≤ l ∧ l ≤ i + k ∧ ξ ∈ Ioo (t l) (t (l + 1)) := by
  classical
  have hex : ∃ m, ξ < t m := ⟨_, hξ.2⟩
  have hi : i < Nat.find hex := by
    by_contra h
    exact (Nat.find_spec hex).not_ge ((ht (not_lt.1 h)).trans hξ.1.le)
  refine ⟨Nat.find hex - 1, by omega, ?_, ?_, ?_⟩
  · have := Nat.find_min' hex hξ.2
    omega
  · exact lt_of_le_of_ne (not_lt.1 (Nat.find_min hex (by omega))) (hξt _)
  · rw [Nat.sub_add_cancel (by omega)]
    exact Nat.find_spec hex

/-- **Marsden's identity for the polynomial pieces**: on a knot interval `[t l, t (l + 1))` with
`t l < t (l + 1)` and `k ≤ l`, the polynomial `(y - X) ^ k` is the combination of the pieces
`bSplinePoly t k j l`, `j ≤ l`, with the coefficients `ψ_{j,k}(y)`. -/
theorem marsden_identity_bSplinePoly {t : ℕ → ℝ} (ht : Monotone t) {k l : ℕ} (hkl : k ≤ l)
    (hl : t l < t (l + 1)) (y : ℝ) :
    (C y - X) ^ k = ∑ j ∈ Finset.range (l + 1),
      C (∏ m ∈ Finset.Icc 1 k, (y - t (j + m))) * bSplinePoly t k j l := by
  refine eq_of_infinite_eval_eq _ _ ((Ioo_infinite hl).mono fun x hx => ?_)
  simp only [mem_ofPred_eq, eval_pow, eval_sub, eval_C, eval_X, eval_finsetSum, eval_mul]
  rw [marsden_identity ht ⟨(ht hkl).trans hx.1.le, hx.2⟩ y]
  exact Finset.sum_congr rfl fun j _ => by
    rw [bSpline_eq_eval_bSplinePoly ht k j l (Ioo_subset_Ico_self hx)]

/-- At a point `ξ` of a knot interval `(t l, t (l + 1))` with `k ≤ l`, applying `λᵢ` to Marsden's
identity writes `ψ_{i,k}` as the combination of the `ψ_{j,k}`, `j ≤ l`, with the coefficients
`λᵢ N_{j,k}`. -/
private theorem prod_Icc_X_sub_C_eq_sum {t : ℕ → ℝ} (ht : Monotone t) {k l : ℕ} (i : ℕ) {ξ : ℝ}
    (hkl : k ≤ l) (hξ : ξ ∈ Ioo (t l) (t (l + 1))) :
    ∏ m ∈ Finset.Icc 1 k, (X - C (t (i + m))) = ∑ j ∈ Finset.range (l + 1),
      C (deBoorFix t k i ξ (bSpline t k j)) * ∏ m ∈ Finset.Icc 1 k, (X - C (t (j + m))) := by
  have hU : Ioo (t l) (t (l + 1)) ∈ nhds ξ := Ioo_mem_nhds hξ.1 hξ.2
  have hloc (j : ℕ) : deBoorFix t k i ξ (bSpline t k j) =
      deBoorFixPoly t k i ξ (bSplinePoly t k j l) := by
    rw [← deBoorFix_eval]
    exact deBoorFix_congr t k i (Filter.eventually_of_mem hU fun x hx =>
      bSpline_eq_eval_bSplinePoly ht k j l (Ioo_subset_Ico_self hx))
  refine Polynomial.funext fun y => ?_
  have h := congrArg (deBoorFixPoly t k i ξ) (marsden_identity_bSplinePoly ht hkl
    (hξ.1.trans hξ.2) y)
  have hp : deBoorFix t k i ξ (fun x => ((C y - X) ^ k).eval x) =
      ∏ m ∈ Finset.Icc 1 k, (y - t (i + m)) := by
    simp only [eval_pow, eval_sub, eval_C, eval_X]
    exact deBoorFix_sub_pow t k i ξ y
  rw [← deBoorFix_eval, hp, map_sum] at h
  simp only [eval_prod, eval_sub, eval_X, eval_C, eval_finsetSum, eval_mul]
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul, ← hloc, mul_comm]

/-- The duality `λᵢ N_{j,k} = δᵢⱼ` at a point `ξ` of an open knot interval `(t l, t (l + 1))`
with `k ≤ l` and `i ≤ l ≤ i + k`. -/
private theorem deBoorFix_bSpline_of_le {t : ℕ → ℝ} (ht : Monotone t) {k l i : ℕ} {ξ : ℝ}
    (hkl : k ≤ l) (hξ : ξ ∈ Ioo (t l) (t (l + 1))) (hil : i ≤ l) (hli : l ≤ i + k) (j : ℕ) :
    deBoorFix t k i ξ (bSpline t k j) = if i = j then 1 else 0 := by
  have hU : Ioo (t l) (t (l + 1)) ∈ nhds ξ := Ioo_mem_nhds hξ.1 hξ.2
  have hzero (j : ℕ) (hj : j + k < l ∨ l < j) : deBoorFix t k i ξ (bSpline t k j) = 0 := by
    rw [deBoorFix_congr t k i (g := fun x => (0 : ℝ[X]).eval x)
      (Filter.eventually_of_mem hU fun x hx => ?_), deBoorFix_eval, map_zero]
    dsimp only
    rw [eval_zero]
    refine bSpline_eq_zero_of_notMem ht k j fun hm => ?_
    rcases hj with hj | hj
    · exact (hm.2.trans_le (ht (by omega : j + k + 1 ≤ l))).not_gt hx.1
    · exact (hx.2.trans_le (ht (by omega : l + 1 ≤ j))).not_ge hm.1
  have hpsi := prod_Icc_X_sub_C_eq_sum ht i hkl hξ
  rw [show l + 1 = l - k + (k + 1) by omega, Finset.sum_range_add,
    Finset.sum_eq_zero fun j hj => by
      rw [hzero j (Or.inl (by simp only [Finset.mem_range] at hj; omega)), map_zero, zero_mul],
    zero_add] at hpsi
  have hi : ∏ m ∈ Finset.Icc 1 k, (X - C (t (i + m))) = ∑ r ∈ Finset.range (k + 1),
      C (if l - k + r = i then 1 else 0) * ∏ m ∈ Finset.Icc 1 k, (X - C (t (l - k + r + m))) := by
    rw [Finset.sum_eq_single (i - (l - k))]
    · rw [show l - k + (i - (l - k)) = i by omega]
      simp
    · intro r _ hr
      simp [show l - k + r ≠ i by omega]
    · intro h
      simp only [Finset.mem_range] at h
      omega
  have hc := eq_zero_of_sum_C_mul_prod_Icc_eq_zero ht hkl (hξ.1.trans hξ.2)
    (fun r => deBoorFix t k i ξ (bSpline t k (l - k + r)) - if l - k + r = i then 1 else 0) (by
      simp_rw [map_sub, sub_mul, Finset.sum_sub_distrib, ← hpsi, ← hi, sub_self])
  by_cases hj : l - k ≤ j ∧ j ≤ l
  · have h := hc (j - (l - k)) (by omega)
    rw [show l - k + (j - (l - k)) = j by omega, sub_eq_zero] at h
    rw [h]
    exact if_congr eq_comm rfl rfl
  · rw [hzero j (by omega)]
    simp [show i ≠ j by omega]

/-- **Duality of the de Boor–Fix functionals and the B-splines**: for nondecreasing knots and a
point `ξ ∈ (t i, t (i + k + 1))` that is not a knot, `λᵢ N_{j,k} = δᵢⱼ` for every `j`. -/
theorem deBoorFix_bSpline {t : ℕ → ℝ} (ht : Monotone t) (k i j : ℕ) {ξ : ℝ}
    (hξ : ξ ∈ Ioo (t i) (t (i + k + 1))) (hξt : ∀ m, t m ≠ ξ) :
    deBoorFix t k i ξ (bSpline t k j) = if i = j then 1 else 0 := by
  obtain ⟨l, hil, hli, hl⟩ := exists_mem_Ioo_of_forall_ne ht hξ hξt
  -- Extend the knots by `k` knots to the left, so that the knot interval has index at least `k`.
  set t' : ℕ → ℝ := fun m => if m < k then t 0 - 1 else t (m - k) with ht'_def
  have ht' : Monotone t' := by
    intro m₁ m₂ h
    simp only [ht'_def]
    split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · linarith [ht (Nat.zero_le (m₂ - k))]
    · omega
    · exact ht (by omega)
  have htt : t = fun m => t' (m + k) := by
    funext m
    simp [ht'_def]
  have hl' : ξ ∈ Ioo (t' (l + k)) (t' (l + k + 1)) := by
    simpa [ht'_def, Nat.add_right_comm l k 1] using hl
  rw [htt, deBoorFix_shift_knots, bSpline_shift_knots,
    deBoorFix_bSpline_of_le ht' (by omega) hl' (by omega) (by omega)]
  exact if_congr (add_left_inj k) rfl rfl

end TauCeti
