/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.Algebra.BigOperators.Ring.Finset

/-!
# Dot product lemmas

A nonnegative vector paired with strictly positive weights has dot product zero precisely when
the vector is zero, and strictly positive dot product when the vector is nonzero. So against
strictly positive weights a vector that dominates another coordinatewise and has no larger pairing
equals it.

Over an infinite integral domain, finitely many nonzero vectors are simultaneously paired
nontrivially with a single vector: no finite union of the hyperplanes `v ⬝ᵥ w = 0` covers the whole
space. The vector can be taken of the form `w i = M ^ e i` for a numbering `e` of the coordinates,
because `w ⬝ᵥ v` is then the value at `M` of a nonzero polynomial with coefficients `v`.

A ring homomorphism carries the bilinear form `v ⬝ᵥ A *ᵥ w` of a (possibly rectangular) matrix
to the form of the image matrix at the image vectors. Over a commutative semiring the same form is
the trace of the rank-one matrix `vecMulVec w v` times `A`.

The dot product of a vector with the characteristic vector of a finset is its sum over the finset.

## Main results

* `RingHom.map_dotProduct_mulVec`: a ring homomorphism commutes with the bilinear form
  `v ⬝ᵥ A *ᵥ w`.
* `Matrix.dotProduct_mulVec_eq_trace_vecMulVec_mul`: the bilinear form `w ⬝ᵥ M *ᵥ v` is the
  trace of `vecMulVec v w * M`.
* `Matrix.abs_dotProduct_mulVec_le_of_abs_le`: bounds a bilinear form using entrywise
  domination of its matrix and the entrywise absolute values of its arguments.
* `Matrix.dotProduct_indicator_one`: the dot product with the characteristic vector of a finset
  `s` is the sum over `s`.
* `Matrix.intCast_dotProduct`: the dot product of the casts of integer vectors is the cast of their
  integer dot product.
* `Matrix.intCast_dotProduct_mulVec`: the form of the cast of an integer matrix, at the casts of
  integer vectors, is the cast of the integer value of the form.
* `Matrix.indicator_one_dotProduct_one`, `Matrix.indicator_one_dotProduct_self`: the
  characteristic vector of a finset `s` pairs with the all-ones vector, and with itself, to `#s`.
* `Matrix.indicator_one_dotProduct_indicator_one`: the dot product of two characteristic vectors
  is the cardinality of the intersection of their finsets.
* `Matrix.mul_dotProduct_mul`: the dot product of two product vectors on `m × n` factors as the
  product of the dot products on `m` and `n`.
* `TauCeti.dotProduct_pos`: the dot product of a strictly positive vector with a nonzero
  nonnegative vector is strictly positive.
* `TauCeti.dotProduct_eq_zero_iff_of_pos`: a nonnegative vector is zero if and only if its pairing
  with strictly positive weights vanishes.
* `TauCeti.eq_of_le_of_dotProduct_le`: against strictly positive weights, a vector `x ≥ y` whose
  pairing is at most that of `y` is `y`.
* `TauCeti.dotProduct_const`: the pairing with a constant vector `t` is the sum of the entries
  times `t`.
* `TauCeti.inf'_mul_sum_le_dotProduct`: a nonnegative vector pairs with `v` to at least the least
  entry of `v` times the sum of its entries.
* `TauCeti.sum_mul_sub_eq_dotProduct_sub`, `TauCeti.sum_mul_sub_eq_sub_dotProduct`: for weights `p`
  of total weight `1`, the `p`-average of the differences `v i - c` is `p ⬝ᵥ v - c`, and that of
  the differences `c - v i` is `c - p ⬝ᵥ v`.
* `TauCeti.dotProduct_ite_eq_zero_of_single_weight`: if a coefficient vector of a single weight
  pairs to zero with `y`, so does its pairing with the part of `y` of every weight.
* `Finset.exists_forall_dotProduct_ne_zero`: over an infinite domain, some vector has nonzero dot
  product with each of finitely many nonzero vectors.
-/

public section

open scoped Finset Matrix

namespace RingHom

variable {m n R S : Type*} [Fintype m] [Fintype n] [NonAssocSemiring R] [NonAssocSemiring S]

/-- A ring homomorphism `f` carries the bilinear form `v ⬝ᵥ A *ᵥ w` of a matrix `A` to the form of
`A.map f` at `f ∘ v` and `f ∘ w`. -/
theorem map_dotProduct_mulVec (f : R →+* S) (A : Matrix m n R) (v : m → R) (w : n → R) :
    f (v ⬝ᵥ A *ᵥ w) = (f ∘ v) ⬝ᵥ A.map f *ᵥ (f ∘ w) := by
  simp only [f.map_dotProduct, Function.comp_def, f.map_mulVec]

end RingHom

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The dot product of the casts of integer vectors is the cast of their integer dot product. -/
theorem intCast_dotProduct {R : Type*} [NonAssocRing R] (v w : m → ℤ) :
    (fun i ↦ (v i : R)) ⬝ᵥ (fun i ↦ (w i : R)) = ((v ⬝ᵥ w : ℤ) : R) :=
  ((Int.castRingHom R).map_dotProduct v w).symm

/-- The form of the cast of an integer matrix, at the casts of integer vectors, is the cast of the
integer value of the form. -/
theorem intCast_dotProduct_mulVec {R : Type*} [NonAssocRing R] (A : Matrix m n ℤ) (v : m → ℤ)
    (w : n → ℤ) :
    (fun i ↦ (v i : R)) ⬝ᵥ A.map (Int.cast : ℤ → R) *ᵥ (fun i ↦ (w i : R)) =
      ((v ⬝ᵥ A *ᵥ w : ℤ) : R) :=
  ((Int.castRingHom R).map_dotProduct_mulVec A v w).symm

/-- The bilinear form `w ⬝ᵥ M *ᵥ v` of a (possibly rectangular) matrix is the trace of the
rank-one matrix `vecMulVec v w` times `M`. -/
theorem dotProduct_mulVec_eq_trace_vecMulVec_mul {R : Type*} [CommSemiring R] (v : n → R)
    (w : m → R) (M : Matrix m n R) : w ⬝ᵥ M *ᵥ v = (vecMulVec v w * M).trace := by
  rw [vecMulVec_mul, trace_vecMulVec, dotProduct_mulVec, dotProduct_comm]

/-- Entrywise domination of `|A i j|` by `B i j` bounds the absolute value of the bilinear form
of `A` by the bilinear form of `B` on the entrywise absolute values of its arguments. -/
theorem abs_dotProduct_mulVec_le_of_abs_le {R : Type*}
    [Ring R] [LinearOrder R] [IsOrderedRing R] (A : Matrix m n R) {B : Matrix m n R}
    (h : ∀ i j, |A i j| ≤ B i j) (x : m → R) (y : n → R) :
    |x ⬝ᵥ (A *ᵥ y)| ≤ (fun i ↦ |x i|) ⬝ᵥ (B *ᵥ fun j ↦ |y j|) := by
  simp only [dot_mulVec_eq_sum_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  simp only [abs_mul]
  gcongr
  exact h i j

/-- The dot product of `x` with the characteristic vector of a finset `s` is the sum of `x`
over `s`. -/
@[simp]
theorem dotProduct_indicator_one {R : Type*} [NonAssocSemiring R] (x : m → R) (s : Finset m) :
    x ⬝ᵥ (s : Set m).indicator 1 = ∑ i ∈ s, x i := by
  classical
  simp [dotProduct, Set.indicator_apply, Finset.sum_ite_mem]

/-- The dot product of the characteristic vector of a finset `s` with `x` is the sum of `x`
over `s`. -/
@[simp]
theorem indicator_one_dotProduct {R : Type*} [NonAssocSemiring R] (s : Finset m) (x : m → R) :
    (s : Set m).indicator 1 ⬝ᵥ x = ∑ i ∈ s, x i := by
  classical
  simp [dotProduct, Set.indicator_apply, Finset.sum_ite_mem]

/-- The characteristic vector of a finset `s` pairs with the all-ones vector to `#s`. -/
theorem indicator_one_dotProduct_one {R : Type*} [NonAssocSemiring R] (s : Finset m) :
    (s : Set m).indicator 1 ⬝ᵥ (1 : m → R) = #s := by
  classical
  simp [dotProduct, Set.indicator_apply]

/-- The characteristic vector of a finset `s` has squared norm `#s`. -/
theorem indicator_one_dotProduct_self {R : Type*} [NonAssocSemiring R] (s : Finset m) :
    (s : Set m).indicator 1 ⬝ᵥ (s : Set m).indicator (1 : m → R) = #s := by
  classical
  simp [dotProduct, Set.indicator_apply]

/-- The dot product of the characteristic vectors of `s` and `t` is the cardinality
of `s ∩ t`. -/
theorem indicator_one_dotProduct_indicator_one {R : Type*} [NonAssocSemiring R] [DecidableEq m]
    (s t : Finset m) : (s : Set m).indicator 1 ⬝ᵥ (t : Set m).indicator (1 : m → R) =
      #(s ∩ t) := by
  rw [indicator_one_dotProduct]
  simp [Set.indicator_apply]

/-- The dot product of two product vectors on `m × n` factors as the product of the dot products
on `m` and `n`. -/
theorem mul_dotProduct_mul {R : Type*} [CommSemiring R] (a c : m → R) (b d : n → R) :
    (fun p : m × n ↦ a p.1 * b p.2) ⬝ᵥ (fun p ↦ c p.1 * d p.2) = (a ⬝ᵥ c) * (b ⬝ᵥ d) := by
  simp only [dotProduct, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_mul_mul_comm _ _ _ _

end Matrix

namespace TauCeti

/-- The dot product of a vector with strictly positive entries and a nonzero nonnegative vector
is strictly positive. -/
theorem dotProduct_pos {n R : Type*} [Fintype n] [Semiring R] [PartialOrder R]
    [IsStrictOrderedRing R] {v y : n → R} (hv : ∀ j, 0 < v j) (hy : 0 ≤ y) (hy0 : y ≠ 0) :
    0 < v ⬝ᵥ y := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy0
  exact Finset.sum_pos' (fun k _ => mul_nonneg (hv k).le (hy k))
    ⟨j, Finset.mem_univ j, mul_pos (hv j) ((hy j).lt_of_ne' hj)⟩

/-- For a vector `c` of strictly positive weights and a nonnegative vector `x`, the pairing
`c ⬝ᵥ x` vanishes only when `x` does. -/
@[simp]
theorem dotProduct_eq_zero_iff_of_pos {ι R : Type*} [Fintype ι] [NonUnitalNonAssocSemiring R]
    [PartialOrder R] [IsOrderedAddMonoid R] [PosMulMono R] [NoZeroDivisors R]
    {c x : ι → R} (hc : ∀ i, 0 < c i) (hx : 0 ≤ x) :
    c ⬝ᵥ x = 0 ↔ x = 0 := by
  simp [dotProduct, Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hc j).le (hx j),
    (hc _).ne', funext_iff]

/-- Against strictly positive weights `v`, a vector `x` dominating `y` coordinatewise whose pairing
with `v` is at most that of `y` is `y`. -/
theorem eq_of_le_of_dotProduct_le {n R : Type*} [Fintype n] [Ring R] [PartialOrder R]
    [IsStrictOrderedRing R] {v x y : n → R} (hv : ∀ j, 0 < v j) (hyx : y ≤ x)
    (h : v ⬝ᵥ x ≤ v ⬝ᵥ y) : x = y := by
  by_contra hne
  have hpos := dotProduct_pos hv (sub_nonneg.2 hyx) (sub_ne_zero.2 hne)
  rw [dotProduct_sub, sub_pos] at hpos
  exact (h.trans_lt hpos).false

/-- The pairing of `v` with the constant vector `t` is the sum of the entries of `v` times `t`. -/
@[simp]
theorem dotProduct_const {n R : Type*} [Fintype n] [NonUnitalNonAssocSemiring R] (v : n → R)
    (t : R) : (v ⬝ᵥ fun _ => t) = (∑ i, v i) * t := by
  simp [dotProduct, Finset.sum_mul]

/-- The pairing of the constant vector `t` with `v` is `t` times the sum of the entries of `v`. -/
@[simp]
theorem const_dotProduct {n R : Type*} [Fintype n] [NonUnitalNonAssocSemiring R] (t : R)
    (v : n → R) : ((fun _ => t) ⬝ᵥ v) = t * ∑ i, v i := by
  simp [dotProduct, Finset.mul_sum]

/-- A nonnegative vector `y` pairs with `v` to at least the least entry of `v` times the sum of the
entries of `y`. -/
theorem inf'_mul_sum_le_dotProduct {n R : Type*} [Fintype n] [Nonempty n] [Semiring R]
    [LinearOrder R] [IsOrderedRing R] (v : n → R) {y : n → R} (hy : 0 ≤ y) :
    Finset.univ.inf' Finset.univ_nonempty v * ∑ i, y i ≤ v ⬝ᵥ y := by
  rw [Finset.mul_sum, dotProduct]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (hy i)

/-- For weights `p` of total weight `1`, the `p`-average of the differences `v i - c` is
`p ⬝ᵥ v - c`. -/
theorem sum_mul_sub_eq_dotProduct_sub {ι R : Type*} [Fintype ι] [NonAssocRing R] {p : ι → R}
    (hp : ∑ i, p i = 1) (v : ι → R) (c : R) : ∑ i, p i * (v i - c) = p ⬝ᵥ v - c := by
  simp only [mul_sub, Finset.sum_sub_distrib, sum_mul_const_of_sum_eq_one hp, dotProduct]

/-- For weights `p` of total weight `1`, the `p`-average of the differences `c - v i` is
`c - p ⬝ᵥ v`. -/
theorem sum_mul_sub_eq_sub_dotProduct {ι R : Type*} [Fintype ι] [NonAssocRing R] {p : ι → R}
    (hp : ∑ i, p i = 1) (v : ι → R) (c : R) : ∑ i, p i * (c - v i) = c - p ⬝ᵥ v := by
  simp only [mul_sub, Finset.sum_sub_distrib, sum_mul_const_of_sum_eq_one hp, dotProduct]

/-- Let `a` be a coefficient vector of a single weight `w` (`a d = 0` unless `u d = w`). If the
combination of the `y d` with coefficients `a` vanishes, then so does its part of every weight
`m`. -/
theorem dotProduct_ite_eq_zero_of_single_weight {R s Λ : Type*}
    [NonUnitalNonAssocSemiring R] [Fintype s] [DecidableEq Λ] (u : s → Λ) (y a : s → R) {w : Λ}
    (hw : ∀ d, u d ≠ w → a d = 0) (hy : a ⬝ᵥ y = 0) (m : Λ) :
    (a ⬝ᵥ fun d ↦ if u d = m then y d else 0) = 0 := by
  simp only [dotProduct, mul_ite, mul_zero, ← Finset.sum_filter] at hy ⊢
  -- Only the weight `w` contributes.
  by_cases hm : m = w
  · subst hm
    rwa [Finset.sum_filter_of_ne fun d _ hd ↦ not_not.mp fun h ↦ hd (by rw [hw d h, zero_mul])]
  · exact Finset.sum_eq_zero fun d hd ↦ by
      rw [hw d ((Finset.mem_filter.mp hd).2 ▸ hm), zero_mul]

end TauCeti

namespace Finset

open Polynomial in
/-- Over an infinite integral domain, for finitely many nonzero vectors `v` there is a vector `w`
with `w ⬝ᵥ v ≠ 0` for each of them. -/
theorem exists_forall_dotProduct_ne_zero {ι R : Type*} [Fintype ι] [CommRing R] [IsDomain R]
    [Infinite R] (V : Finset (ι → R)) (hV : ∀ v ∈ V, v ≠ 0) :
    ∃ w : ι → R, ∀ v ∈ V, w ⬝ᵥ v ≠ 0 := by
  classical
  -- Number the coordinates by `e`; then `(M ^ e ·) ⬝ᵥ v` is the value at `M` of the nonzero
  -- polynomial `P v` whose coefficients are the coordinates of `v`.
  let e := Fintype.equivFin ι
  let P : (ι → R) → R[X] := fun v => ofFn _ (v ∘ e.symm)
  have hP (v : ι → R) (M : R) : (P v).eval M = (fun i => M ^ (e i : ℕ)) ⬝ᵥ v := by
    simp only [P]
    rw [ofFn_eq_sum_monomial, eval_finsetSum, dotProduct, ← e.symm.sum_comp]
    simp [mul_comm]
  have hP0 (v : ι → R) (hv : v ≠ 0) : P v ≠ 0 := by
    intro h
    refine hv (funext fun i => ?_)
    simpa [P] using congrFun ((injective_ofFn _).eq_iff.1 (h.trans (map_zero _).symm)) (e i)
  obtain ⟨M, hM⟩ : ∃ M : R, (∏ v ∈ V, P v).eval M ≠ 0 := by
    by_contra! h
    exact Finset.prod_ne_zero_iff.2 (fun v hv => hP0 v (hV v hv))
      (Polynomial.funext fun M => by simpa using h M)
  rw [eval_prod, Finset.prod_ne_zero_iff] at hM
  exact ⟨fun i => M ^ (e i : ℕ), fun v hv => by rw [← hP]; exact hM v hv⟩

end Finset
