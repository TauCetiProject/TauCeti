/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Polynomial recovery of generalized weight idempotents

Suppose each member of a family of right factors is killed by a power of a corresponding
linear polynomial in an element of an algebra. When distinct roots differ by units, Bézout
identities give polynomials acting as the identity on the factors of one weight and as zero
on the others. Applying this in each coordinate recovers the joint weight factors when they
sum to one. The algebra may be noncommutative.

This is the polynomial projection argument used for cyclotomic Hecke weight spaces in
Brundan and Kleshchev, *Blocks of cyclotomic Hecke algebras and Khovanov–Lauda algebras*,
§§3.1 and 4.1.
-/

public section

open Polynomial

namespace Polynomial

variable {R B : Type*} [CommRing R] [Ring B] [Algebra R B]
  {ι κ : Type*}

/-- A polynomial selecting one generalized weight. If the power of the corresponding linear
factor kills each right factor, the selector acts on it by the Kronecker delta. -/
theorem exists_aeval_mul_eq_ite_of_pow_sub_mul_eq_zero [Finite κ] [DecidableEq κ]
    (x : B) (e : ι → B) (w : ι → κ) (a : κ → R) (N : κ → ℕ)
    (ha : Pairwise fun c d ↦ IsUnit (a c - a d))
    (hN : ∀ i, (x - algebraMap R B (a (w i))) ^ N (w i) * e i = 0) (c : κ) :
    ∃ p : R[X], ∀ i, aeval x p * e i = if w i = c then e i else 0 := by
  let := Fintype.ofFinite κ
  let factor (d : κ) : R[X] := (X - C (a d)) ^ N d
  have hkill (i : ι) : aeval x (factor (w i)) * e i = 0 := by
    simpa [factor] using hN i
  let others := Finset.univ.erase c
  have hcop : IsCoprime (∏ d ∈ others, factor d) (factor c) := by
    refine IsCoprime.prod_left fun d hd ↦ ?_
    exact (isCoprime_X_sub_C_of_isUnit_sub (ha (Finset.ne_of_mem_erase hd))).pow
  obtain ⟨u, v, huv⟩ := hcop
  refine ⟨u * ∏ d ∈ others, factor d, fun i ↦ ?_⟩
  by_cases hi : w i = c
  · rw [ite_eq_left hi]
    have heq : u * (∏ d ∈ others, factor d) = 1 - v * factor c := eq_sub_of_add_eq huv
    rw [heq, map_sub, map_one, map_mul, sub_mul, one_mul, mul_assoc, ← hi, hkill,
      mul_zero, sub_zero]
  · rw [ite_eq_right hi]
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem factor (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
    rw [hq, mul_comm (factor (w i)) q, ← mul_assoc, map_mul, mul_assoc, hkill, mul_zero]

private theorem list_prod_aeval_mul_eq_ite [DecidableEq κ] {σ : Type*} (x : σ → B) (z : B)
    (w v : σ → κ) (p : σ → R[X])
    (hp : ∀ r, aeval (x r) (p r) * z = if w r = v r then z else 0) (rs : List σ) :
    (rs.map fun r ↦ aeval (x r) (p r)).prod * z = if ∀ r ∈ rs, w r = v r then z else 0 := by
  classical
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [List.map_cons, List.prod_cons, mul_assoc, ih]
    by_cases h : ∀ s ∈ rs, w s = v s <;> by_cases hr : w r = v r <;> simp [h, hr, hp r]

/-- Joint generalized weight factors are ordered products of polynomial selectors in the
coordinates. The hypotheses allow some factors to vanish and the coordinates can be taken
in any order listing every index. -/
theorem exists_list_prod_aeval_eq_of_pow_sub_mul_eq_zero [Finite κ]
    {σ : Type*} [Fintype ι] (x : σ → B) (e : ι → B) (w : ι → σ → κ) (hw : w.Injective)
    (he : ∑ i, e i = 1) (a : σ → κ → R) (N : σ → κ → ℕ)
    (ha : ∀ r, Pairwise fun c d ↦ IsUnit (a r c - a r d))
    (hN : ∀ r i, (x r - algebraMap R B (a r (w i r))) ^ N r (w i r) * e i = 0)
    (j : ι) (rs : List σ) (hrs : ∀ r, r ∈ rs) :
    ∃ p : σ → R[X], (rs.map fun r ↦ aeval (x r) (p r)).prod = e j := by
  classical
  choose p hp using fun r ↦ exists_aeval_mul_eq_ite_of_pow_sub_mul_eq_zero
    (x r) e (fun i ↦ w i r) (a r) (N r) (ha r) (hN r) (w j r)
  refine ⟨p, ?_⟩
  have heq (i : ι) : (∀ r ∈ rs, w i r = w j r) ↔ i = j :=
    ⟨fun h ↦ hw (funext fun r ↦ h r (hrs r)), by rintro rfl; simp⟩
  rw [← mul_one ((rs.map fun r ↦ aeval (x r) (p r)).prod), ← he, Finset.mul_sum]
  simp [list_prod_aeval_mul_eq_ite x _ _ _ p (fun r ↦ hp r _) rs, heq]

end Polynomial
