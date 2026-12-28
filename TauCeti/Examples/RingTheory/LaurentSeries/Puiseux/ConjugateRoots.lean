/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Puiseux.ConjugateRoots

import Mathlib.FieldTheory.RatFunc.Degree
import TauCeti.RingTheory.PowerSeries.Hensel
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# Examples of conjugate roots in the Puiseux field

Write `t` for the parameter of `K⸨X⸩` and `Y` for the variable of a polynomial over it.

* The roots of `Y ^ n - t` form one cycle `ζ ^ j t ^ (1 / n)`, `0 ≤ j < n`, where `ζ` is a primitive
  `n`-th root of unity: `± t ^ (1 / 2)` for `n = 2`, and three roots for `n = 3`.
* The roots `± t ^ (1 / 2)` of `(Y ^ 2 - t) ^ 2` are double: the roots of a reducible polynomial
  need not be simple.
* `Y ^ 2 - (1 + t)` is irreducible over `K⟮X⟯`, but in characteristic other than two it is the
  product of two distinct linear factors over `K⸨X⸩`, so its two roots
  `± (1 + t) ^ (1 / 2)` form two cycles of size one.
* `Y ^ 2 - (t + t ^ 2)` is irreducible over `K⸨X⸩`, and its roots
  `± t ^ (1 / 2) (1 + t) ^ (1 / 2)` form one cycle.
-/

public section

open Polynomial TauCeti.puiseuxField
open UniqueFactorizationMonoid
open scoped LaurentSeries RatFunc

namespace TauCeti.ConjugateRootsExample

variable {K : Type*} [Field K]

/-- The roots of `Y ^ n - t` are the monomials `ζ ^ j t ^ (1 / n)`, `0 ≤ j < n`. -/
theorem aroots_X_pow_sub_C_single {n : ℕ+} {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    (X ^ (n : ℕ) - C (HahnSeries.single 1 1) : K⸨X⸩[X]).aroots (puiseuxField K) =
      (Multiset.range n).map fun j ↦ single K (n : ℚ)⁻¹ (ζ ^ j) := by
  have hroot : aeval (levelParameter K n : puiseuxField K)
      (X ^ (n : ℕ) - C (HahnSeries.single 1 1) : K⸨X⸩[X]) = 0 := by
    simp only [map_sub, map_pow, aeval_X, aeval_C, coe_levelParameter_pow, sub_self]
  rw [aroots_eq_map_range_levelKummer (LaurentSeries.irreducible_X_pow_sub_C_single K n)
    (ζ := hζ.toRootsOfUnity) (IsPrimitiveRoot.coe_units_iff.mp hζ) hroot, natDegree_X_pow_sub_C]
  refine Multiset.map_congr rfl fun j _ ↦ ?_
  rw [levelKummer_levelParameter, MulMemClass.coe_mul, coe_levelParameter,
    IntermediateField.coe_algebraMap_apply, ← IsScalarTower.algebraMap_apply K K⸨X⸩,
    algebraMap_mul_single]
  simp

/-- The two roots `± t ^ (1 / 2)` of `Y ^ 2 - t` form one cycle. -/
theorem aroots_X_sq_sub_C_single (h2 : (2 : K) ≠ 0) :
    (X ^ 2 - C (HahnSeries.single 1 1) : K⸨X⸩[X]).aroots (puiseuxField K) =
      {single K (1 / 2) 1, single K (1 / 2) (-1)} := by
  have h := aroots_X_pow_sub_C_single (n := 2) (IsPrimitiveRoot.neg_one_iff.2 h2)
  rw [Multiset.pair_comm]
  simpa [Multiset.range_succ] using h

/-- The three roots of `Y ^ 3 - t` form one cycle. -/
example {ζ : K} (hζ : IsPrimitiveRoot ζ 3) :
    (X ^ 3 - C (HahnSeries.single 1 1) : K⸨X⸩[X]).aroots (puiseuxField K) =
      {single K (1 / 3) 1, single K (1 / 3) ζ, single K (1 / 3) (ζ ^ 2)} := by
  have h := aroots_X_pow_sub_C_single (n := 3) hζ
  simpa [Multiset.range_succ, Multiset.cons_swap, ← Multiset.cons_zero] using h

/-- The roots of `(Y ^ 2 - t) ^ 2` are double. -/
example (h2 : (2 : K) ≠ 0) :
    ((X ^ 2 - C (HahnSeries.single 1 1)) ^ 2 : K⸨X⸩[X]).aroots (puiseuxField K) =
      2 • {single K (1 / 2) 1, single K (1 / 2) (-1)} := by
  rw [aroots_pow, aroots_X_sq_sub_C_single h2]

/-- `Y ^ 2 - (1 + t)` is irreducible over `K⟮X⟯`: a nonzero square has even degree. -/
example : Irreducible (X ^ 2 - C (1 + RatFunc.X) : K⟮X⟯[X]) := by
  refine (irreducible_X_pow_sub_C_iff_of_prime Nat.prime_two).mpr fun b hb ↦ ?_
  have hdeg : RatFunc.intDegree (1 + RatFunc.X : K⟮X⟯) = 1 := by
    rw [← RatFunc.algebraMap_X, ← map_one (algebraMap K[X] K⟮X⟯), ← map_add,
      RatFunc.intDegree_polynomial, add_comm, ← C_1, natDegree_X_add_C, Nat.cast_one]
  have hb0 : b ≠ 0 := by
    rintro rfl
    simp [← hb] at hdeg
  rw [← hb, sq, RatFunc.intDegree_mul hb0 hb0] at hdeg
  omega

/-- In characteristic other than two, `1 + t` is a square in `K⸨X⸩`. -/
private theorem exists_sq_eq_one_add_single (h2 : (2 : K) ≠ 0) :
    ∃ s : K⸨X⸩, s ^ 2 = 1 + HahnSeries.single 1 1 := by
  obtain ⟨v, hv, -⟩ := PowerSeries.exists_pow_eq_of_constantCoeff_eq_pow (n := 2) (c := (1 : K))
    (u := 1 + PowerSeries.X) (by exact_mod_cast h2) one_ne_zero (by simp)
  exact ⟨v, by rw [← PowerSeries.coe_pow, hv]; simp⟩

/-- A square root of `1 + t` is nonzero. -/
private theorem ne_zero_of_sq_eq_one_add_single {s : K⸨X⸩}
    (hs : s ^ 2 = 1 + HahnSeries.single 1 1) : s ≠ 0 := by
  rintro rfl
  simpa using congrArg (HahnSeries.coeff · 0) hs

/-- In characteristic other than two, `Y ^ 2 - (1 + t)` has over `K⸨X⸩` the two distinct
irreducible factors `Y ∓ s`, where `s ^ 2 = 1 + t`. Its roots in the Puiseux field are `s` and `-s`,
one for each factor, so they form two cycles of size one. -/
example [DecidableEq K⸨X⸩] (h2 : (2 : K) ≠ 0) :
    ∃ s : K⸨X⸩, s ^ 2 = 1 + HahnSeries.single 1 1 ∧ s ≠ -s ∧
      primeFactors ((X ^ 2 - C (1 + RatFunc.X) : K⟮X⟯[X]).map (algebraMap K⟮X⟯ K⸨X⸩)) =
        {X - C s, X - C (-s)} ∧
      (X ^ 2 - C (1 + RatFunc.X) : K⟮X⟯[X]).aroots (puiseuxField K) =
        {algebraMap K⸨X⸩ (puiseuxField K) s, algebraMap K⸨X⸩ (puiseuxField K) (-s)} := by
  obtain ⟨s, hs⟩ := exists_sq_eq_one_add_single h2
  have hs0 : s ≠ 0 := ne_zero_of_sq_eq_one_add_single hs
  have hmap : (X ^ 2 - C (1 + RatFunc.X) : K⟮X⟯[X]).map (algebraMap K⟮X⟯ K⸨X⸩) =
      (X - C s) * (X - C (-s)) := by
    have : algebraMap K⟮X⟯ K⸨X⸩ RatFunc.X = HahnSeries.single 1 1 := RatFunc.coe_X
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_C, map_add, map_one, this,
      ← hs, map_pow, map_neg]
    ring
  refine ⟨s, hs, fun h ↦ hs0 ?_, ?_, ?_⟩
  · have h2' : (2 : K⸨X⸩) ≠ 0 := by
      rw [← map_ofNat (algebraMap K K⸨X⸩) 2]
      exact (_root_.map_ne_zero _).mpr h2
    exact (mul_eq_zero.mp (by linear_combination h : (2 : K⸨X⸩) * s = 0)).resolve_left h2'
  · have hlin (a : K⸨X⸩) : primeFactors (X - C a) = {X - C a} := by
      rw [← toFinset_normalizedFactors, normalizedFactors_irreducible (irreducible_X_sub_C a),
        (monic_X_sub_C a).normalize_eq_self, Multiset.toFinset_singleton]
    rw [hmap, primeFactors_mul_eq_union (X_sub_C_ne_zero s) (X_sub_C_ne_zero (-s)), hlin, hlin,
      Finset.insert_eq]
  · rw [← aroots_map (puiseuxField K) K⸨X⸩, hmap,
      aroots_mul (mul_ne_zero (X_sub_C_ne_zero s) (X_sub_C_ne_zero (-s))), aroots_X_sub_C,
      aroots_X_sub_C, Multiset.singleton_add, Multiset.insert_eq_cons]

/-- In characteristic other than two, `Y ^ 2 - (t + t ^ 2)` is irreducible over `K⸨X⸩`, and its
roots `± t ^ (1 / 2) s`, where `s ^ 2 = 1 + t`, form one cycle. -/
example (h2 : (2 : K) ≠ 0) :
    Irreducible (X ^ 2 - C (HahnSeries.single 1 1 + HahnSeries.single 2 1) : K⸨X⸩[X]) ∧
      ∃ s : K⸨X⸩, s ^ 2 = 1 + HahnSeries.single 1 1 ∧
        (X ^ 2 - C (HahnSeries.single 1 1 + HahnSeries.single 2 1) : K⸨X⸩[X]).aroots
            (puiseuxField K) =
          {single K (1 / 2) 1 * algebraMap K⸨X⸩ (puiseuxField K) s,
            -(single K (1 / 2) 1 * algebraMap K⸨X⸩ (puiseuxField K) s)} := by
  obtain ⟨s, hs⟩ := exists_sq_eq_one_add_single h2
  have hts : HahnSeries.single 1 1 + HahnSeries.single 2 1 =
      HahnSeries.single 1 (1 : K) * s ^ 2 := by
    rw [hs, mul_add, mul_one, HahnSeries.single_mul_single]
    norm_num
  have hs0 : s ≠ 0 := ne_zero_of_sq_eq_one_add_single hs
  have hirr : Irreducible
      (X ^ 2 - C (HahnSeries.single 1 1 + HahnSeries.single 2 1) : K⸨X⸩[X]) := by
    -- if `b ^ 2 = t s ^ 2`, then `(b / s) ^ 2 = t`, but `Y ^ 2 - t` is irreducible
    refine (irreducible_X_pow_sub_C_iff_of_prime Nat.prime_two).mpr fun b hb ↦ ?_
    refine (irreducible_X_pow_sub_C_iff_of_prime Nat.prime_two).mp
      (LaurentSeries.irreducible_X_pow_sub_C_single K 2) (b / s) ?_
    rw [div_pow, hb, hts, mul_div_cancel_right₀ _ (pow_ne_zero 2 hs0)]
  refine ⟨hirr, s, hs, ?_⟩
  set η : level K 2 := levelParameter K 2 * algebraMap K⸨X⸩ (level K 2) s
  have hηp : (η : puiseuxField K) =
      single K (1 / 2) 1 * algebraMap K⸨X⸩ (puiseuxField K) s := by
    rw [MulMemClass.coe_mul, coe_levelParameter, IntermediateField.coe_algebraMap_apply]
    norm_num
  have hroot : aeval (η : puiseuxField K)
      (X ^ 2 - C (HahnSeries.single 1 1 + HahnSeries.single 2 1) : K⸨X⸩[X]) = 0 := by
    have hsq : single K (1 / 2) 1 ^ 2 =
        algebraMap K⸨X⸩ (puiseuxField K) (HahnSeries.single 1 1) := by
      rw [single_pow, algebraMap_laurentSeries_single_one]
      norm_num
    rw [map_sub, map_pow, aeval_X, aeval_C, hηp, mul_pow, hsq, hts, map_mul, map_pow, sub_self]
  have hζ : IsPrimitiveRoot (-1 : K) 2 := IsPrimitiveRoot.neg_one_iff.2 h2
  obtain ⟨ζ, hζ1⟩ : ∃ ζ : rootsOfUnity (2 : ℕ+) K, ((ζ : Kˣ) : K) = -1 :=
    ⟨IsPrimitiveRoot.toRootsOfUnity (n := (2 : ℕ+)) hζ, hζ.val_toRootsOfUnity_coe⟩
  have hconj (j : ℕ) : (levelKummer K 2 (ζ ^ j) η : puiseuxField K) =
      (-1) ^ j * (single K (1 / 2) 1 * algebraMap K⸨X⸩ (puiseuxField K) s) := by
    have hζj : (((ζ ^ j : rootsOfUnity (2 : ℕ+) K) : Kˣ) : K) = (-1) ^ j := by
      rw [SubmonoidClass.coe_pow, Units.val_pow_eq_pow_val, hζ1]
    rw [map_mul, AlgEquiv.commutes, levelKummer_levelParameter, hζj, mul_assoc,
      MulMemClass.coe_mul, hηp]
    simp
  have h := aroots_eq_map_range_levelKummer hirr (ζ := ζ)
    (IsPrimitiveRoot.coe_units_iff.mp (hζ1 ▸ hζ)) hroot
  rw [h, natDegree_X_pow_sub_C, Multiset.map_congr rfl fun j _ ↦ hconj j, Multiset.pair_comm]
  simp [Multiset.range_succ]

end TauCeti.ConjugateRootsExample
