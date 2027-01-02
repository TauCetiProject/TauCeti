/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.RatFunc.Basic
public import TauCeti.Analysis.Polynomial.BestApproximation
import TauCeti.FieldTheory.RatFunc.NumDenom
import TauCeti.Topology.Order.IntermediateValue

/-!
# Rational functions of type `(m, n)` on an interval

A rational function has type `(m, n)` when, in lowest terms, its numerator has degree at most `m`
and its denominator has degree at most `n`. This file defines the real rational functions of type
`(m, n)` without poles on `[a, b]`, and the set `TauCeti.rationalSet a b m n` of continuous
functions on `[a, b]` that they induce. The distance of `f` from this set in the supremum norm,
`Metric.infDist f (rationalSet a b m n)`, is the error `E_{mn}(f)` of best uniform approximation of
`f` by rational functions of type `(m, n)`.

Unlike the polynomials of degree at most `m` (`TauCeti.polyDegLE`), the rational functions of type
`(m, n)` with `n ≥ 1` are not closed under addition, so `TauCeti.rationalSet` is only a set.

## Main definitions

* `TauCeti.IsRationalOn`: a rational function is of type `(m, n)` and has no pole on `[a, b]`.
* `TauCeti.rationalSet`: the continuous functions on `[a, b]` given by such rational functions.

## Main statements

* `TauCeti.mem_rationalSet_iff_exists_polynomial`: membership may be tested on any quotient of
  polynomials of the right degrees, not only on quotients in lowest terms.
* `TauCeti.exists_eq_div_forall_eval_pos_of_mem_rationalSet`: such a quotient may be chosen with
  a denominator positive on `[a, b]`.
* `TauCeti.rationalSet_mono`: `rationalSet a b m n` increases with `m` and `n`.
* `TauCeti.rationalSet_zero_right`: the functions of type `(m, 0)` are the polynomials of degree at
  most `m`.
* `TauCeti.rationalSet_eq_univ_of_le`: for `b ≤ a`, every continuous function on `[a, b]` is a
  rational function of every type `(m, n)`.

## References

* L. N. Trefethen, *Approximation Theory and Approximation Practice*, SIAM, 2013, Chapter 24.
-/

public section

noncomputable section

open Polynomial Set

namespace TauCeti

variable {a b : ℝ} {m n m' n' : ℕ}

/-- The rational function `r` is of type `(m, n)`, that is, its numerator and denominator in lowest
terms have degrees at most `m` and `n`, and it has no pole on `[a, b]`. -/
def IsRationalOn (a b : ℝ) (m n : ℕ) (r : RatFunc ℝ) : Prop :=
  r.num.natDegree ≤ m ∧ r.denom.natDegree ≤ n ∧ ∀ x ∈ Icc a b, r.denom.eval x ≠ 0

theorem isRationalOn_iff {r : RatFunc ℝ} :
    IsRationalOn a b m n r ↔
      r.num.natDegree ≤ m ∧ r.denom.natDegree ≤ n ∧ ∀ x ∈ Icc a b, r.denom.eval x ≠ 0 :=
  (Iff.rfl)

/-- A rational function of type `(m, n)` is of type `(m', n')` for all `m' ≥ m` and `n' ≥ n`. -/
theorem IsRationalOn.mono {r : RatFunc ℝ} (hr : IsRationalOn a b m n r) (hm : m ≤ m')
    (hn : n ≤ n') : IsRationalOn a b m' n' r :=
  ⟨hr.1.trans hm, hr.2.1.trans hn, hr.2.2⟩

/-- The zero function is of every type. -/
@[simp]
theorem isRationalOn_zero : IsRationalOn a b m n 0 := by
  simp [isRationalOn_iff]

/-- A quotient `p / q` of polynomials of degrees at most `m` and `n`, not necessarily in lowest
terms, is of type `(m, n)` and has no pole on `[a, b]` if `q` has no zero there. -/
theorem isRationalOn_div {p q : ℝ[X]} (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n)
    (hq₀ : ∀ x ∈ Icc a b, q.eval x ≠ 0) :
    IsRationalOn a b m n (algebraMap ℝ[X] (RatFunc ℝ) p / algebraMap ℝ[X] (RatFunc ℝ) q) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  have hdvd := RatFunc.denom_div_dvd p q
  exact ⟨(natDegree_le_of_dvd (RatFunc.num_div_dvd p hq0) hp0).trans hp,
    (natDegree_le_of_dvd hdvd hq0).trans hq,
    fun x hx h ↦ hq₀ x hx (eval_eq_zero_of_dvd_of_eval_eq_zero hdvd h)⟩

/-- The real rational functions of type `(m, n)` without poles on `[a, b]`, as continuous functions
on `[a, b]`. -/
def rationalSet (a b : ℝ) (m n : ℕ) : Set C(Icc a b, ℝ) :=
  {g | ∃ r : RatFunc ℝ, IsRationalOn a b m n r ∧
    ∀ x : Icc a b, g x = r.num.eval (x : ℝ) / r.denom.eval (x : ℝ)}

theorem mem_rationalSet {g : C(Icc a b, ℝ)} :
    g ∈ rationalSet a b m n ↔ ∃ r : RatFunc ℝ, IsRationalOn a b m n r ∧
      ∀ x : Icc a b, g x = r.num.eval (x : ℝ) / r.denom.eval (x : ℝ) :=
  (Iff.rfl)

/-- A continuous function on `[a, b]` is a rational function of type `(m, n)` if and only if it is a
quotient `p / q` of polynomials of degrees at most `m` and `n`, with `q` without zeros on `[a, b]`.
The quotient need not be in lowest terms. -/
theorem mem_rationalSet_iff_exists_polynomial {g : C(Icc a b, ℝ)} :
    g ∈ rationalSet a b m n ↔ ∃ p q : ℝ[X], p.natDegree ≤ m ∧ q.natDegree ≤ n ∧
      (∀ x ∈ Icc a b, q.eval x ≠ 0) ∧ ∀ x : Icc a b, g x = p.eval (x : ℝ) / q.eval (x : ℝ) := by
  refine ⟨fun ⟨r, hr, hg⟩ ↦ ⟨r.num, r.denom, hr.1, hr.2.1, hr.2.2, hg⟩, ?_⟩
  rintro ⟨p, q, hp, hq, hq₀, hg⟩
  refine ⟨_, isRationalOn_div hp hq hq₀, fun x ↦ ?_⟩
  rw [hg x, ← RatFunc.eval_id_eq_div, RingHom.eval_algebraMap_div_algebraMap _
    (by simpa using hq₀ x x.property), eval₂_id, eval₂_id]

/-- A rational function of type `(m, n)` without poles on `[a, b]` is a quotient `p / q` of
polynomials of degrees at most `m` and `n` with `q` positive on `[a, b]`. -/
theorem exists_eq_div_forall_eval_pos_of_mem_rationalSet {g : C(Icc a b, ℝ)}
    (hg : g ∈ rationalSet a b m n) :
    ∃ p q : ℝ[X], p.natDegree ≤ m ∧ q.natDegree ≤ n ∧ (∀ x ∈ Icc a b, 0 < q.eval x) ∧
      ∀ x : Icc a b, g x = p.eval (x : ℝ) / q.eval (x : ℝ) := by
  rcases lt_or_ge b a with hba | hab
  · -- `[a, b]` is empty.
    have hx (x : ℝ) (hx : x ∈ Icc a b) : False := (hx.1.trans hx.2).not_gt hba
    exact ⟨0, 1, by simp, by simp, fun x h ↦ (hx x h).elim, fun x ↦ (hx x x.property).elim⟩
  obtain ⟨p, q, hp, hq, hq₀, hpq⟩ := mem_rationalSet_iff_exists_polynomial.1 hg
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  -- Having no zero on `[a, b]`, `q` has the sign of `q a` there.
  have hpos (x : ℝ) (hx : x ∈ Icc a b) : 0 < q.eval a * q.eval x := by
    by_contra! h
    obtain ⟨z, -, hz⟩ := (q.continuous.comp continuous_subtypeVal :
      Continuous fun y : Icc a b ↦ q.eval (y : ℝ)).exists_mem_Icc_eq_zero_of_mul_nonpos
      (show (⟨a, ha⟩ : Icc a b) ≤ ⟨x, hx⟩ from hx.1) h
    exact hq₀ z z.property hz
  refine ⟨C (q.eval a) * p, C (q.eval a) * q, (natDegree_C_mul_le _ _).trans hp,
    (natDegree_C_mul_le _ _).trans hq, fun x hx ↦ by simpa using hpos x hx, fun x ↦ ?_⟩
  rw [hpq x, eval_mul, eval_mul, eval_C, mul_div_mul_left _ _ (hq₀ a ha)]

/-- The set of rational functions of type `(m, n)` increases with `m` and with `n`. -/
theorem rationalSet_mono (hm : m ≤ m') (hn : n ≤ n') :
    rationalSet a b m n ⊆ rationalSet a b m' n' :=
  fun _ ⟨r, hr, hg⟩ ↦ ⟨r, hr.mono hm hn, hg⟩

/-- The rational functions of type `(m, 0)` are the polynomials of degree at most `m`. -/
@[simp]
theorem rationalSet_zero_right : rationalSet a b m 0 = polyDegLE a b m := by
  ext g
  rw [mem_rationalSet_iff_exists_polynomial, SetLike.mem_coe, mem_polyDegLE]
  constructor
  · rintro ⟨p, q, hp, hq, -, hg⟩
    refine ⟨C (q.coeff 0)⁻¹ * p, (natDegree_C_mul_le _ _).trans hp, ContinuousMap.ext fun x ↦ ?_⟩
    rw [hg x, eq_C_of_natDegree_le_zero hq]
    simp [div_eq_inv_mul]
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, 1, hp, by simp, by simp, by simp⟩

/-- Polynomials of degree at most `m` are rational functions of type `(m, n)`. -/
theorem polyDegLE_subset_rationalSet :
    (polyDegLE a b m : Set C(Icc a b, ℝ)) ⊆ rationalSet a b m n :=
  rationalSet_zero_right.symm.subset.trans (rationalSet_mono le_rfl n.zero_le)

/-- The zero function is a rational function of every type. -/
@[simp]
theorem zero_mem_rationalSet : (0 : C(Icc a b, ℝ)) ∈ rationalSet a b m n :=
  polyDegLE_subset_rationalSet (polyDegLE a b m).zero_mem

theorem rationalSet_nonempty : (rationalSet a b m n).Nonempty :=
  ⟨0, zero_mem_rationalSet⟩

/-- For `b ≤ a`, every continuous function on `[a, b]` is constant, hence a rational function of
type `(m, n)` without poles on `[a, b]`. -/
theorem rationalSet_eq_univ_of_le (hba : b ≤ a) : rationalSet a b m n = univ := by
  refine eq_univ_of_forall fun f ↦ ?_
  obtain ⟨p, hp, hfp⟩ := exists_norm_sub_eq_bestApproxError (n := 0) f
  rw [bestApproxError_eq_zero_of_le hba, norm_sub_eq_zero_iff] at hfp
  exact hfp ▸ polyDegLE_subset_rationalSet (toContinuousMapOn_mem_polyDegLE (hp.trans m.zero_le))

/-- For `b ≤ a`, every continuous function on `[a, b]` lies in `rationalSet a b m n`. -/
theorem mem_rationalSet_of_le (hba : b ≤ a) (f : C(Icc a b, ℝ)) : f ∈ rationalSet a b m n :=
  rationalSet_eq_univ_of_le hba ▸ mem_univ f

end TauCeti
