/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.Spline.BSpline.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Spline.BSpline.Marsden
import TauCeti.Order.Monotone.Basic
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
* `TauCeti.deBoorFixPoly t k i ξ`: the same functional on polynomials, as a linear map
  `ℝ[X] →ₗ[ℝ] ℝ`, with `TauCeti.deBoorFix_eval`.

## Main results

* `Filter.EventuallyEq.deBoorFix_eq`, `TauCeti.deBoorFix_sum_mul`: the functional is local, and
  linear on functions that are `C^k` at `ξ`.
* `TauCeti.deBoorFix_shift_knots`: shifting the knots shifts the index of the functional.
* `TauCeti.deBoorFix_sub_pow`: the functional maps the power `x ↦ (y - x) ^ k` to `ψ_{i,k}(y)`.
* `TauCeti.deBoorFix_bSpline`: the duality `λᵢ N_{j,k} = δᵢⱼ`.
* `TauCeti.deBoorFix_sum_mul_bSpline`: `λᵢ` extracts the coefficient of `N_{i,k}` from a
  combination of B-splines.
* `TauCeti.deBoorFixPoly_eq_of_natDegree_le`: on polynomials of degree at most `k` the functional
  does not depend on the point `ξ`.
* `TauCeti.deBoorFixPoly_bSplinePoly`: the duality for the polynomial pieces of the B-splines on
  a nonempty knot interval, at any point `ξ`.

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

/-- The defining formula of the de Boor–Fix functional. -/
theorem deBoorFix_def (t : ℕ → ℝ) (k i : ℕ) (ξ : ℝ) (f : ℝ → ℝ) :
    deBoorFix t k i ξ f = ∑ ν ∈ Finset.range (k + 1),
      (-1) ^ ν * (derivative^[k - ν] (∏ j ∈ Finset.Icc 1 k, (X - C (t (i + j))))).eval ξ *
        iteratedDeriv ν f ξ / k.factorial :=
  (rfl)

/-- In degree `0` the de Boor–Fix functional is evaluation at `ξ`. -/
@[simp] theorem deBoorFix_zero (t : ℕ → ℝ) (i : ℕ) (ξ : ℝ) (f : ℝ → ℝ) :
    deBoorFix t 0 i ξ f = f ξ := by
  simp [deBoorFix]

/-- Shifting the knot sequence by `s` shifts the index of the de Boor–Fix functional by `s`. -/
theorem deBoorFix_shift_knots (t : ℕ → ℝ) (s k i : ℕ) (ξ : ℝ) (f : ℝ → ℝ) :
    deBoorFix (fun m => t (m + s)) k i ξ f = deBoorFix t k (i + s) ξ f := by
  simp only [deBoorFix_def, Nat.add_right_comm i _ s]

/-- The de Boor–Fix functional on polynomial functions, as a linear map. -/
def deBoorFixPoly (t : ℕ → ℝ) (k i : ℕ) (ξ : ℝ) : ℝ[X] →ₗ[ℝ] ℝ :=
  ∑ ν ∈ Finset.range (k + 1),
    ((-1) ^ ν * (derivative^[k - ν] (∏ j ∈ Finset.Icc 1 k, (X - C (t (i + j))))).eval ξ /
      k.factorial) • (leval ξ ∘ₗ derivative ^ ν)

/-- On a polynomial function the de Boor–Fix functional is the linear map `deBoorFixPoly`. -/
theorem deBoorFix_eval (t : ℕ → ℝ) (k i : ℕ) (ξ : ℝ) (p : ℝ[X]) :
    deBoorFix t k i ξ (fun x => p.eval x) = deBoorFixPoly t k i ξ p := by
  simp only [deBoorFix_def, deBoorFixPoly, Polynomial.iteratedDeriv, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, pow_apply_eq_iterate, leval_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun ν _ => by ring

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

/-- The de Boor–Fix functional is local: it only depends on the germ of `f` at `ξ`. -/
theorem _root_.Filter.EventuallyEq.deBoorFix_eq {f g : ℝ → ℝ} {ξ : ℝ} (hfg : f =ᶠ[𝓝 ξ] g)
    (t : ℕ → ℝ) (k i : ℕ) : deBoorFix t k i ξ f = deBoorFix t k i ξ g :=
  Finset.sum_congr rfl fun ν _ => by rw [hfg.iteratedDeriv_eq ν]

/-- The de Boor–Fix functional is linear on functions that are `C^k` at `ξ`. -/
theorem deBoorFix_sum_mul {ι : Type*} (t : ℕ → ℝ) (k i : ℕ) {ξ : ℝ} (s : Finset ι) (c : ι → ℝ)
    {f : ι → ℝ → ℝ} (hf : ∀ j ∈ s, ContDiffAt ℝ k (f j) ξ) :
    deBoorFix t k i ξ (fun x => ∑ j ∈ s, c j * f j x) =
      ∑ j ∈ s, c j * deBoorFix t k i ξ (f j) := by
  simp only [deBoorFix, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν hν => ?_
  have hνk : (ν : WithTop ℕ∞) ≤ k := by
    exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hν)
  rw [iteratedDeriv_fun_sum fun j hj => contDiffAt_const.mul ((hf j hj).of_le hνk),
    Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedDeriv_const_mul_field]
  ring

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
      rw [← neg_sub X (C y), neg_pow]
      simp
    rw [hderiv, hpow, iterate_derivative_C_mul, iterate_derivative_X_sub_pow]
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, nsmul_eq_mul, eval_natCast]
    have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
    -- The total sign `(-1) ^ (ν + k + (k - ν)) = (-1) ^ (2 * k)` is `1`.
    have hsign : (-1 : ℝ) ^ ν * (-1) ^ k * (ξ - y) ^ (k - ν) = (y - ξ) ^ (k - ν) := by
      rw [← neg_sub y ξ, neg_pow (y - ξ), ← mul_assoc, ← pow_add, ← pow_add,
        Even.neg_one_pow ⟨k, by omega⟩, one_mul]
    rw [div_eq_iff hk, ← hfact, Nat.cast_mul, ← hsign]
    ring
  have hreflect := Finset.sum_range_reflect (fun m => (taylor ξ φ).coeff m * (y - ξ) ^ m) (k + 1)
  simp only [Nat.add_sub_cancel] at hreflect
  rw [pairing, Finset.sum_congr rfl hterm, hreflect,
    ← eval_eq_sum_range' (by rw [natDegree_taylor]; omega), taylor_eval, sub_add_cancel]

/-- The de Boor–Fix functional `λᵢ` maps the power `x ↦ (y - x) ^ k` to
`ψ_{i,k}(y) = (y - t (i + 1)) ⋯ (y - t (i + k))`, for every point `ξ`. -/
theorem deBoorFix_sub_pow (t : ℕ → ℝ) (k i : ℕ) (ξ y : ℝ) :
    deBoorFix t k i ξ (fun x => (y - x) ^ k) = ∏ j ∈ Finset.Icc 1 k, (y - t (i + j)) := by
  rw [deBoorFix_eq_pairing (q := (C y - X) ^ k) (Eventually.of_forall fun x => by simp),
    pairing_C_sub_X_pow ξ y ((natDegree_prod_le _ _).trans (by simp))]
  simp [eval_prod]

/-- On a nonempty knot interval `[t l, t (l + 1))` with `k ≤ l`, every polynomial of degree at
most `k` is a combination of the `ψ_{l - k + a, k}`, with coefficients given by the pairing with
the polynomial pieces of the B-splines. -/
private theorem eq_sum_pairing_smul {t : ℕ → ℝ} (ht : Monotone t) {k l : ℕ} (hkl : k ≤ l)
    (hl : t l < t (l + 1)) (ξ : ℝ) {φ : ℝ[X]} (hφ : φ.natDegree ≤ k) :
    φ = ∑ a : Fin (k + 1), pairing k ξ φ (bSplinePoly t k (l - k + a) l) •
      ∏ j ∈ Finset.Icc 1 k, (X - C (t (l - k + a + j))) := by
  refine Polynomial.funext fun y => ?_
  rw [← pairing_C_sub_X_pow ξ y hφ, marsden_identity_bSplinePoly ht hkl hl y, pairing_sum]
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
  rw [deBoorFix_eq_pairing (bSpline_eventuallyEq_eval_bSplinePoly ht k j l hξ)]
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
  obtain ⟨l, hil, hli, hl0, hl1⟩ := ht.exists_mem_Ioo_of_mem_Ioo hξ hξt
  -- Prepending `k` copies of `t 0` to the knots makes the index of the knot interval at
  -- least `k`, so that all B-splines nonzero near `ξ` occur in Marsden's identity.
  set t' : ℕ → ℝ := fun m => t (m - k)
  have ht' : Monotone t' := fun a b h => ht (Nat.sub_le_sub_right h k)
  have hshift : (fun m => t' (m + k)) = t := funext fun m => by simp only [t', Nat.add_sub_cancel]
  have hN : bSpline t k j = bSpline t' k (j + k) :=
    funext fun x => by rw [← bSpline_comp_add_right, hshift]
  have hfun : deBoorFix t' k (i + k) ξ = deBoorFix t k i ξ := by
    funext f
    rw [← deBoorFix_shift_knots, hshift]
  have hξ' : ξ ∈ Ioo (t' (l + k)) (t' (l + k + 1)) := by
    simp only [t', Nat.add_sub_cancel, show l + k + 1 - k = l + 1 by omega]
    exact ⟨hl0, hl1⟩
  rw [hN, ← hfun, deBoorFix_bSpline_of_le ht' (j + k) (by omega) hξ' (by omega) (by omega)]
  simp only [Nat.add_right_cancel_iff]

/-- The de Boor–Fix functional `λᵢ` extracts the coefficient of `N_{i,k}` from a combination of
B-splines: at a point `ξ ∈ (t i, t (i + k + 1))` that is not a knot,
`λᵢ (∑_{j ∈ s} cⱼ N_{j,k}) = cᵢ` if `i ∈ s`, and `0` otherwise. -/
theorem deBoorFix_sum_mul_bSpline {t : ℕ → ℝ} (ht : Monotone t) (k i : ℕ) {ξ : ℝ}
    (hξ : ξ ∈ Ioo (t i) (t (i + k + 1))) (hξt : ∀ m, t m ≠ ξ) (s : Finset ℕ) (c : ℕ → ℝ) :
    deBoorFix t k i ξ (fun x => ∑ j ∈ s, c j * bSpline t k j x) = if i ∈ s then c i else 0 := by
  obtain ⟨l, -, -, hl⟩ := ht.exists_mem_Ioo_of_mem_Ioo hξ hξt
  have hsmooth (j : ℕ) : ContDiffAt ℝ k (bSpline t k j) ξ := by
    refine ((contDiff_aeval (bSplinePoly t k j l) k).contDiffAt (x := ξ)).congr_of_eventuallyEq ?_
    simpa only [coe_aeval_eq_eval] using bSpline_eventuallyEq_eval_bSplinePoly ht k j l hl
  rw [deBoorFix_sum_mul t k i s c fun j _ => hsmooth j]
  simp only [deBoorFix_bSpline ht k i _ hξ hξt, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]

/-- On polynomials of degree at most `k`, the de Boor–Fix functional does not depend on the point
`ξ`: the derivative of `∑_{ν ≤ k} (-1)^ν ψ_{i,k}^{(k-ν)} q^{(ν)}` telescopes to
`ψ_{i,k}^{(k+1)} q ± ψ_{i,k} q^{(k+1)} = 0`. -/
theorem deBoorFixPoly_eq_of_natDegree_le (t : ℕ → ℝ) (k i : ℕ) (ξ ξ' : ℝ) {q : ℝ[X]}
    (hq : q.natDegree ≤ k) : deBoorFixPoly t k i ξ q = deBoorFixPoly t k i ξ' q := by
  set ψ := ∏ j ∈ Finset.Icc 1 k, (X - C (t (i + j)))
  have hψ : ψ.natDegree ≤ k := (natDegree_prod_le _ _).trans (by simp)
  set Φ : ℝ[X] := ∑ ν ∈ Finset.range (k + 1),
    C ((-1) ^ ν) * (derivative^[k - ν] ψ * derivative^[ν] q)
  have hval (ζ : ℝ) : deBoorFixPoly t k i ζ q = Φ.eval ζ / k.factorial := by
    simp only [deBoorFixPoly, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      pow_apply_eq_iterate, leval_apply, smul_eq_mul, Φ, eval_finsetSum, eval_mul, eval_C,
      Finset.sum_div]
    exact Finset.sum_congr rfl fun ν _ => by ring
  -- `f ν + g ν` is the derivative of the `ν`-th term of `Φ`, and `f (ν + 1) = -g ν`.
  set f : ℕ → ℝ[X] := fun ν => C ((-1) ^ ν) * (derivative^[k + 1 - ν] ψ * derivative^[ν] q)
  set g : ℕ → ℝ[X] := fun ν => C ((-1) ^ ν) * (derivative^[k - ν] ψ * derivative^[ν + 1] q)
  have hterm : ∀ ν ∈ Finset.range (k + 1),
      derivative (C ((-1) ^ ν) * (derivative^[k - ν] ψ * derivative^[ν] q)) = f ν + g ν := by
    intro ν hν
    rw [derivative_C_mul, derivative_mul, ← Function.iterate_succ_apply' derivative,
      ← Function.iterate_succ_apply' derivative ν,
      show (k - ν).succ = k + 1 - ν by have := Finset.mem_range.1 hν; omega, mul_add]
  have hfg : ∀ ν ∈ Finset.range k, f (ν + 1) = -g ν := fun ν _ => by
    simp only [f, g, Nat.add_sub_add_right, pow_succ, mul_neg_one, map_neg, neg_mul]
  have hf0 : f 0 = 0 := by
    simp only [f, iterate_derivative_eq_zero (show ψ.natDegree < k + 1 - 0 by omega), zero_mul,
      mul_zero]
  have hgk : g k = 0 := by
    simp only [g, iterate_derivative_eq_zero (show q.natDegree < k + 1 by omega), mul_zero]
  have hd : derivative Φ = 0 := by
    rw [derivative_sum, Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
      Finset.sum_range_succ' f, Finset.sum_range_succ g, Finset.sum_congr rfl hfg, hf0, hgk,
      Finset.sum_neg_distrib]
    ring
  rw [hval, hval, eq_C_of_derivative_eq_zero hd, eval_C, eval_C]

/-- **de Boor–Fix duality for the polynomial pieces.** If the knot interval `[t l, t (l + 1))` of
a nondecreasing knot sequence is nonempty and `i ≤ l ≤ i + k`, then the de Boor–Fix functional
`λᵢ`, at any point `ξ`, applied to the polynomial piece of `N_{j,k}` on `[t l, t (l + 1))`, gives
`δᵢⱼ`. -/
theorem deBoorFixPoly_bSplinePoly {t : ℕ → ℝ} (ht : Monotone t) (k i j : ℕ) {l : ℕ}
    (hl : t l < t (l + 1)) (hil : i ≤ l) (hli : l ≤ i + k) (ξ : ℝ) :
    deBoorFixPoly t k i ξ (bSplinePoly t k j l) = if i = j then 1 else 0 := by
  obtain ⟨ξ₀, hξ₀⟩ := exists_between hl
  rw [deBoorFixPoly_eq_of_natDegree_le t k i ξ ξ₀ (natDegree_bSplinePoly_le t k j l),
    ← deBoorFix_eval, ← (bSpline_eventuallyEq_eval_bSplinePoly ht k j l hξ₀).deBoorFix_eq]
  exact deBoorFix_bSpline ht k i j ⟨(ht hil).trans_lt hξ₀.1, hξ₀.2.trans_le (ht (by omega))⟩
    fun m => ht.ne_of_lt_of_lt_nat l hξ₀.1 hξ₀.2 m

end TauCeti
