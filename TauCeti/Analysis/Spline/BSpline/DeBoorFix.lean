/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.Spline.BSpline.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Order.Interval.Set.Infinite
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Spline.BSpline.Marsden
import TauCeti.RingTheory.Polynomial.DegreeLT

/-!
# The de Boor–Fix dual functionals

For B-splines of degree `k` on a nondecreasing knot sequence `t`, the de Boor–Fix functional of
index `i` at a point `ξ` is

`λᵢ f = (1/k!) ∑_{ν ≤ k} (-1)^ν ψ_{i,k}^{(k-ν)}(ξ) f^{(ν)}(ξ)`,
where `ψ_{i,k} = (X - t (i + 1)) ⋯ (X - t (i + k))`.

If `ξ ∈ (t i, t (i + k + 1))` is not a knot, then `λᵢ N_{j,k} = δᵢⱼ` for every `j`: the
functionals `λᵢ` are dual to the B-splines. This duality is the standard route to the linear
independence of the B-splines and to the coefficients of a spline in the B-spline basis.

## Main definitions

* `TauCeti.deBoorFix t k i ξ f`: the de Boor–Fix functional `λᵢ f` at `ξ`.

## Main results

* `TauCeti.deBoorFix_bSpline`: the duality `λᵢ N_{j,k} = δᵢⱼ`.

## Implementation notes

On a polynomial `q`, the functional is a pairing `⟨ψ_{i,k}, q⟩` of polynomials of degree at most
`k`, and `⟨φ, (y - X) ^ k⟩ = φ(y)` by Taylor's formula at `ξ`. Near `ξ` the B-splines agree with
their polynomial pieces on the knot interval `(t l, t (l + 1))` containing `ξ`, and Marsden's
identity on that interval reads `(y - X) ^ k = ∑ₐ ψ_{l-k+a,k}(y) N_{l-k+a,k}`, `a ≤ k`. Pairing
it with a polynomial `φ` of degree at most `k` expresses `φ` in the `k + 1` polynomials
`ψ_{l-k+a,k}`, which therefore span the polynomials of degree at most `k` and are linearly
independent; comparing coefficients gives the duality. When `l < k`, the knot sequence is first
extended to the left by `k` copies of `t 0`.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer, 1993, Chapter 5,
  (3.9), Theorem 3.2 and (3.10).
* C. de Boor and G. J. Fix, *Spline approximation by quasiinterpolants*, J. Approx. Theory 8
  (1973), 19–45.
-/

public section

noncomputable section

open Polynomial Set Filter Topology

namespace TauCeti

/-- The de Boor–Fix functional of index `i` for the B-splines of degree `k` on the knots `t`, at
the point `ξ`: `λᵢ f = (1/k!) ∑_{ν ≤ k} (-1)^ν ψ_{i,k}^{(k-ν)}(ξ) f^{(ν)}(ξ)`, where
`ψ_{i,k} = (X - t (i + 1)) ⋯ (X - t (i + k))`. -/
def deBoorFix (t : ℕ → ℝ) (k i : ℕ) (ξ : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ ν ∈ Finset.range (k + 1),
    (-1) ^ ν * (derivative^[k - ν] (∏ j ∈ Finset.Icc 1 k, (X - C (t (i + j))))).eval ξ *
      iteratedDeriv ν f ξ / k.factorial

/-- In degree `0` the de Boor–Fix functional is evaluation at `ξ`. -/
@[simp] theorem deBoorFix_zero (t : ℕ → ℝ) (i : ℕ) (ξ : ℝ) (f : ℝ → ℝ) :
    deBoorFix t 0 i ξ f = f ξ := by
  simp [deBoorFix]

/-- The bilinear pairing of polynomials of degree at most `k` behind the de Boor–Fix functionals:
`⟨φ, q⟩ = (1/k!) ∑_{ν ≤ k} (-1)^ν φ^{(k-ν)}(ξ) q^{(ν)}(ξ)`. -/
private def pairing (k : ℕ) (ξ : ℝ) (φ q : ℝ[X]) : ℝ :=
  ∑ ν ∈ Finset.range (k + 1),
    (-1) ^ ν * (derivative^[k - ν] φ).eval ξ * (derivative^[ν] q).eval ξ / k.factorial

/-- The de Boor–Fix functional of a function that agrees with a polynomial `q` near `ξ` is the
pairing of `ψ_{i,k}` with `q`. -/
private theorem deBoorFix_eq_pairing {t : ℕ → ℝ} {k i : ℕ} {ξ : ℝ} {f : ℝ → ℝ} {q : ℝ[X]}
    (hf : f =ᶠ[𝓝 ξ] fun x => q.eval x) :
    deBoorFix t k i ξ f = pairing k ξ (∏ j ∈ Finset.Icc 1 k, (X - C (t (i + j)))) q := by
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [hf.iteratedDeriv_eq ν, Polynomial.iteratedDeriv]

/-- The pairing is linear in its second argument. -/
private theorem pairing_sum {ι : Type*} (s : Finset ι) (k : ℕ) (ξ : ℝ) (φ : ℝ[X]) (c : ι → ℝ)
    (q : ι → ℝ[X]) :
    pairing k ξ φ (∑ a ∈ s, c a • q a) = ∑ a ∈ s, c a * pairing k ξ φ (q a) := by
  simp only [pairing, iterate_derivative_sum, iterate_derivative_smul, eval_finsetSum, eval_smul,
    smul_eq_mul, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun ν _ => ?_
  ring

/-- The pairing with the power `(y - X) ^ k` evaluates a polynomial of degree at most `k` at `y`:
this is Taylor's formula at `ξ`. -/
private theorem pairing_C_sub_X_pow {k : ℕ} (ξ y : ℝ) {φ : ℝ[X]} (hφ : φ.natDegree ≤ k) :
    pairing k ξ φ ((C y - X) ^ k) = φ.eval y := by
  have hterm (ν : ℕ) (hν : ν ∈ Finset.range (k + 1)) :
      (-1) ^ ν * (derivative^[k - ν] φ).eval ξ *
          (derivative^[ν] ((C y - X) ^ k)).eval ξ / k.factorial =
        (taylor ξ φ).coeff (k - ν) * (y - ξ) ^ (k - ν) := by
    have hνk : ν ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hν)
    have hfact := Nat.factorial_mul_descFactorial hνk
    have hderiv :
        (derivative^[k - ν] φ).eval ξ = (k - ν).factorial * (taylor ξ φ).coeff (k - ν) := by
      rw [taylor_coeff, ← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul, nsmul_eq_mul]
    have hpow : (C y - X) ^ k = C ((-1) ^ k) * (X - C y) ^ k := by
      rw [C_pow, C_neg, C_1, ← mul_pow, neg_one_mul, neg_sub]
    rw [hderiv, hpow, iterate_derivative_C_mul, iterate_derivative_X_sub_pow]
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, nsmul_eq_mul, eval_natCast]
    have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
    have hsign : (-1 : ℝ) ^ ν * (-1) ^ k * (ξ - y) ^ (k - ν) = (y - ξ) ^ (k - ν) := by
      rw [show ξ - y = -1 * (y - ξ) by ring, mul_pow, ← mul_assoc, mul_assoc ((-1 : ℝ) ^ ν),
        ← pow_add, ← pow_add, show ν + (k + (k - ν)) = 2 * k by omega, pow_mul]
      norm_num
    rw [div_eq_iff hk, ← hfact, Nat.cast_mul, ← hsign]
    ring
  have hreflect := Finset.sum_range_reflect (fun m => (taylor ξ φ).coeff m * (y - ξ) ^ m) (k + 1)
  simp only [Nat.add_sub_cancel] at hreflect
  rw [pairing, Finset.sum_congr rfl hterm, hreflect,
    ← eval_eq_sum_range' (by rw [natDegree_taylor]; omega), taylor_eval, sub_add_cancel]

/-- Marsden's identity on a knot interval `[t l, t (l + 1))` with `k ≤ l`: only the `k + 1`
B-splines with indices `l - k, …, l` contribute. -/
private theorem marsden_identity_window {t : ℕ → ℝ} (ht : Monotone t) {k l : ℕ} (hkl : k ≤ l)
    {x : ℝ} (hx : x ∈ Ico (t l) (t (l + 1))) (y : ℝ) :
    (y - x) ^ k = ∑ a : Fin (k + 1),
      (∏ j ∈ Finset.Icc 1 k, (y - t (l - k + a + j))) * bSpline t k (l - k + a) x := by
  rw [marsden_identity ht ⟨(ht hkl).trans hx.1, hx.2⟩ y, show l + 1 = l - k + (k + 1) by omega,
    Finset.sum_range_add, Fin.sum_univ_eq_sum_range
      (fun a => (∏ j ∈ Finset.Icc 1 k, (y - t (l - k + a + j))) * bSpline t k (l - k + a) x),
    add_eq_right]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi' : i + k + 1 ≤ l := by have := Finset.mem_range.1 hi; omega
  rw [bSpline_eq_zero_of_notMem ht k i fun h => not_lt.2 ((ht hi').trans hx.1) h.2, mul_zero]

/-- Marsden's identity for the polynomial pieces on a nonempty knot interval
`[t l, t (l + 1))` with `k ≤ l`. -/
private theorem marsden_identity_window_poly {t : ℕ → ℝ} (ht : Monotone t) {k l : ℕ}
    (hkl : k ≤ l) (hl : t l < t (l + 1)) (y : ℝ) :
    (C y - X) ^ k = ∑ a : Fin (k + 1),
      (∏ j ∈ Finset.Icc 1 k, (y - t (l - k + a + j))) • bSplinePoly t k (l - k + a) l := by
  refine eq_of_infinite_eval_eq _ _ ((Set.Ico_infinite hl).mono fun x hx => ?_)
  simp only [Set.mem_ofPred_eq, eval_pow, eval_sub, eval_C, eval_X, eval_finsetSum, eval_smul,
    smul_eq_mul]
  rw [marsden_identity_window ht hkl hx y]
  exact Finset.sum_congr rfl fun a _ => by rw [bSpline_eq_eval_bSplinePoly ht k _ l hx]

/-- On a nonempty knot interval `[t l, t (l + 1))` with `k ≤ l`, every polynomial of degree at
most `k` is a combination of the `ψ_{l - k + a, k}`, with coefficients given by the pairing with
the polynomial pieces of the B-splines. -/
private theorem eq_sum_pairing_smul {t : ℕ → ℝ} (ht : Monotone t) {k l : ℕ} (hkl : k ≤ l)
    (hl : t l < t (l + 1)) (ξ : ℝ) {φ : ℝ[X]} (hφ : φ.natDegree ≤ k) :
    φ = ∑ a : Fin (k + 1), pairing k ξ φ (bSplinePoly t k (l - k + a) l) •
      ∏ j ∈ Finset.Icc 1 k, (X - C (t (l - k + a + j))) := by
  refine Polynomial.funext fun y => ?_
  rw [← pairing_C_sub_X_pow ξ y hφ, marsden_identity_window_poly ht hkl hl y, pairing_sum]
  simp only [eval_finsetSum, eval_smul, smul_eq_mul, eval_prod, eval_sub, eval_X, eval_C, mul_comm]

/-- On a nonempty knot interval `[t l, t (l + 1))` with `k ≤ l`, the polynomials
`ψ_{l - k + a, k}`, `a ≤ k`, are linearly independent. -/
private theorem linearIndependent_window {t : ℕ → ℝ} (ht : Monotone t) {k l : ℕ} (hkl : k ≤ l)
    (hl : t l < t (l + 1)) :
    LinearIndependent ℝ fun a : Fin (k + 1) =>
      ∏ j ∈ Finset.Icc 1 k, (X - C (t (l - k + a + j))) := by
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
  have hspan : Submodule.span ℝ (Set.range fun a : Fin (k + 1) =>
      ∏ j ∈ Finset.Icc 1 k, (X - C (t (l - k + a + j)))) = degreeLE ℝ k := by
    refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun a => ?_)) fun φ hφ => ?_
    · rw [SetLike.mem_coe, mem_degreeLE, ← natDegree_le_iff_degree_le]
      exact (natDegree_prod_le _ _).trans (by simp)
    · rw [mem_degreeLE, ← natDegree_le_iff_degree_le] at hφ
      rw [eq_sum_pairing_smul ht hkl hl 0 hφ]
      exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  rw [Set.finrank, hspan, ← degreeLT_succ_eq_degreeLE, finrank_degreeLT]

/-- The de Boor–Fix duality when `ξ` lies in a knot interval `(t l, t (l + 1))` with `k ≤ l`. -/
private theorem deBoorFix_bSpline_of_le {t : ℕ → ℝ} (ht : Monotone t) {k l i : ℕ} (j : ℕ)
    (hkl : k ≤ l) {ξ : ℝ} (hξ : ξ ∈ Ioo (t l) (t (l + 1))) (hil : i ≤ l) (hli : l ≤ i + k) :
    deBoorFix t k i ξ (bSpline t k j) = if i = j then 1 else 0 := by
  have hl : t l < t (l + 1) := hξ.1.trans hξ.2
  have hev : bSpline t k j =ᶠ[𝓝 ξ] fun x => (bSplinePoly t k j l).eval x :=
    eventually_of_mem (isOpen_Ioo.mem_nhds hξ) fun x hx =>
      bSpline_eq_eval_bSplinePoly ht k j l (Ioo_subset_Ico_self hx)
  rw [deBoorFix_eq_pairing hev]
  set Ψ := fun a : Fin (k + 1) => ∏ m ∈ Finset.Icc 1 k, (X - C (t (l - k + a + m)))
  set a₀ : Fin (k + 1) := ⟨i - (l - k), by omega⟩
  have ha₀ : l - k + (a₀ : ℕ) = i := by simp only [a₀]; omega
  rw [show ∏ m ∈ Finset.Icc 1 k, (X - C (t (i + m))) = Ψ a₀ by simp only [Ψ, ha₀]]
  have hcoef (a : Fin (k + 1)) :
      pairing k ξ (Ψ a₀) (bSplinePoly t k (l - k + a) l) = if a₀ = a then 1 else 0 := by
    have hrep := eq_sum_pairing_smul ht hkl hl ξ (φ := Ψ a₀)
      ((natDegree_prod_le _ _).trans (by simp))
    have h := Fintype.linearIndependent_iff.1 (linearIndependent_window ht hkl hl)
      (fun a => pairing k ξ (Ψ a₀) (bSplinePoly t k (l - k + a) l) - if a₀ = a then 1 else 0)
      (by simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
            Finset.sum_ite_eq, Finset.mem_univ, ite_true]
          rw [← hrep, sub_self])
    exact sub_eq_zero.1 (h a)
  by_cases hj : l - k ≤ j ∧ j ≤ l
  · obtain ⟨b, rfl⟩ : ∃ b : Fin (k + 1), l - k + b = j :=
      ⟨⟨j - (l - k), by omega⟩, by simp only; omega⟩
    rw [hcoef b]
    have hiff : a₀ = b ↔ i = l - k + b := by rw [Fin.ext_iff]; simp only [a₀]; omega
    simp only [hiff]
  · rw [bSplinePoly_eq_zero t (by omega)]
    simp [pairing, show i ≠ j by omega]

/-- **de Boor–Fix duality**: at a point `ξ ∈ (t i, t (i + k + 1))` that is not a knot, the
de Boor–Fix functional `λᵢ` is dual to the B-splines of degree `k`:
`λᵢ N_{j,k} = δᵢⱼ` for every `j`. -/
theorem deBoorFix_bSpline {t : ℕ → ℝ} (ht : Monotone t) (k i j : ℕ) {ξ : ℝ}
    (hξ : ξ ∈ Ioo (t i) (t (i + k + 1))) (hξt : ∀ m, t m ≠ ξ) :
    deBoorFix t k i ξ (bSpline t k j) = if i = j then 1 else 0 := by
  -- `l` is the index of the knot interval `(t l, t (l + 1))` containing `ξ`.
  have hex : ∃ m, ξ < t (m + 1) := ⟨i + k, hξ.2⟩
  set l := Nat.find hex
  have hl1 : ξ < t (l + 1) := Nat.find_spec hex
  have hil : i ≤ l := by
    by_contra h
    exact not_lt.2 ((ht (by omega : l + 1 ≤ i)).trans hξ.1.le) hl1
  have hli : l ≤ i + k := Nat.find_min' hex hξ.2
  have hl0 : t l < ξ := by
    rcases Nat.eq_zero_or_pos l with h | h
    · rw [h]
      exact (ht (Nat.zero_le i)).trans_lt hξ.1
    · have := Nat.find_min hex (show l - 1 < l by omega)
      rw [show l - 1 + 1 = l by omega] at this
      exact (not_lt.1 this).lt_of_ne (hξt l)
  -- Prepending `k` copies of `t 0` to the knots makes the index of the knot interval at
  -- least `k`, so that all B-splines nonzero near `ξ` occur in Marsden's identity.
  set t' : ℕ → ℝ := fun m => t (m - k)
  have ht' : Monotone t' := fun a b h => ht (Nat.sub_le_sub_right h k)
  have hshift : (fun m => t' (m + k)) = t := funext fun m => by simp only [t', Nat.add_sub_cancel]
  have hN : bSpline t k j = bSpline t' k (j + k) :=
    funext fun x => by rw [← bSpline_comp_add_right, hshift]
  have hfun : deBoorFix t' k (i + k) ξ = deBoorFix t k i ξ := by
    funext f
    simp only [deBoorFix, t', show ∀ m, i + k + m - k = i + m from fun m => by omega]
  have hξ' : ξ ∈ Ioo (t' (l + k)) (t' (l + k + 1)) := by
    simp only [t', Nat.add_sub_cancel, show l + k + 1 - k = l + 1 by omega]
    exact ⟨hl0, hl1⟩
  rw [hN, ← hfun, deBoorFix_bSpline_of_le ht' (j + k) (by omega) hξ' (by omega) (by omega)]
  simp only [Nat.add_right_cancel_iff]

end TauCeti
