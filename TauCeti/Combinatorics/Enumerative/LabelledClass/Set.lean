/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.LabelledClass.Basic
import TauCeti.Data.Nat.Factorial.Field

/-!
# The labelled set construction

An object of the labelled set construction `SET(A)` on the labels `0, …, n - 1` is a set
partition of the labels together with an `A`-object on each block, the block being relabelled
along its increasing bijection with `Fin #B`. Restricting to partitions with exactly `k` blocks
gives the construction `SETₖ(A)`.

Counting objects block by block, `SET(A)` on `n` labels has `∑_P ∏_{B ∈ P} count_A(#B)` objects,
the block-product sum of the counting sequence of `A`. When `A` has no object on the empty label
set, the exponential formula then turns this into `SET(A)(x) = exp A(x)` for exponential
generating functions, and the `k`-block form of the exponential formula gives
`SETₖ(A)(x) = A(x)ᵏ / k!`.

## Main definitions

* `TauCeti.LabelledClass.set A`: the labelled set construction `SET(A)`.
* `TauCeti.LabelledClass.setCard A k`: the construction `SETₖ(A)` of sets of `k` components.

## Main results

* `TauCeti.LabelledClass.FiniteSizes.set`, `TauCeti.LabelledClass.FiniteSizes.setCard`: both
  constructions preserve finiteness at each size.
* `TauCeti.LabelledClass.count_set`: `SET(A)` is counted by the block-product sum of the counting
  sequence of `A`.
* `TauCeti.LabelledClass.egf_set`: if `A` has finite sizes and no object on the empty label set,
  then `SET(A)(x) = exp A(x)`.
* `TauCeti.LabelledClass.factorial_mul_egf_setCard`: under the same hypotheses,
  `k! · SETₖ(A)(x) = A(x)ᵏ`.

## References

* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Theorem II.1, pp. 103–104.
-/

public section

open Finset PowerSeries
open scoped Nat

universe u

namespace TauCeti

namespace LabelledClass

variable (A : LabelledClass.{u})

/-- The **labelled set construction** `SET(A)`: a set partition of the labels with an `A`-object
on each block, relabelled in increasing order. -/
def set : LabelledClass.{u} :=
  ⟨fun n ↦ Σ P : Finpartition (univ : Finset (Fin n)), (B : P.parts) → A.obj #B.val⟩

/-- The construction `SETₖ(A)` of sets of `k` components: a set partition of the labels into
exactly `k` blocks with an `A`-object on each block. -/
def setCard (k : ℕ) : LabelledClass.{u} :=
  ⟨fun n ↦ Σ P : {P : Finpartition (univ : Finset (Fin n)) // #P.parts = k},
    (B : P.val.parts) → A.obj #B.val⟩

/-- Objects of `SET(A)` decorate the blocks of a set partition of the labels. -/
@[simp]
theorem set_obj (n : ℕ) :
    A.set.obj n = (Σ P : Finpartition (univ : Finset (Fin n)), (B : P.parts) → A.obj #B.val) :=
  (rfl)

/-- Objects of `SETₖ(A)` decorate the blocks of a set partition of the labels into `k` blocks. -/
@[simp]
theorem setCard_obj (k n : ℕ) :
    (A.setCard k).obj n = (Σ P : {P : Finpartition (univ : Finset (Fin n)) // #P.parts = k},
      (B : P.val.parts) → A.obj #B.val) :=
  (rfl)

variable {A}

/-- If `A` has finite sizes, so does `SET(A)`. -/
theorem FiniteSizes.set (hA : A.FiniteSizes) : A.set.FiniteSizes :=
  (finiteSizes_iff _).2 fun n ↦ by
    have : ∀ m, Finite (A.obj m) := (finiteSizes_iff _).1 hA
    rw [set_obj]
    infer_instance

/-- If `A` has finite sizes, so does `SETₖ(A)`. -/
theorem FiniteSizes.setCard (hA : A.FiniteSizes) (k : ℕ) : (A.setCard k).FiniteSizes :=
  (finiteSizes_iff _).2 fun n ↦ by
    have : ∀ m, Finite (A.obj m) := (finiteSizes_iff _).1 hA
    rw [setCard_obj]
    infer_instance

/-- The number of decorations of the blocks of a fixed partition is the product of the numbers
of objects on the blocks. -/
private theorem card_pi_parts {n : ℕ}
    (P : Finpartition (univ : Finset (Fin n))) :
    Nat.card ((B : P.parts) → A.obj #B.val) = ∏ B ∈ P.parts, A.count #B := by
  simp only [Nat.card_pi, ← count_def]
  exact prod_coe_sort P.parts fun B ↦ A.count #B

/-- **`SET(A)` is counted by block products** (Flajolet–Sedgewick, Theorem II.1): the number of
objects of `SET(A)` on `n` labels is the sum, over the set partitions of `Fin n`, of the products
of the numbers of `A`-objects on the blocks. -/
@[simp]
theorem count_set (hA : A.FiniteSizes) (n : ℕ) : A.set.count n = blockProductSum A.count n := by
  have : ∀ m, Finite (A.obj m) := (finiteSizes_iff _).1 hA
  rw [count_def, set_obj, Nat.card_sigma, blockProductSum_def]
  exact sum_congr rfl fun P _ ↦ card_pi_parts P

/-- The number of objects of `SETₖ(A)` on `n` labels is the sum, over the set partitions of
`Fin n` into `k` blocks, of the products of the numbers of `A`-objects on the blocks. -/
@[simp]
theorem count_setCard (hA : A.FiniteSizes) (k n : ℕ) :
    (A.setCard k).count n =
      ∑ P : Finpartition (univ : Finset (Fin n)) with #P.parts = k, ∏ B ∈ P.parts, A.count #B := by
  have : ∀ m, Finite (A.obj m) := (finiteSizes_iff _).1 hA
  rw [count_def, setCard_obj, Nat.card_sigma]
  simp_rw [card_pi_parts]
  rw [← sum_subtype_eq_sum_filter, subtype_univ]

/-- **The labelled set construction** (Flajolet–Sedgewick, Theorem II.1): if `A` has finite
sizes and no object on the empty label set, then `SET(A)(x) = exp A(x)`, the exponential being
the substitution of `A(x)` into `PowerSeries.exp`. -/
theorem egf_set (R : Type*) [CommRing R] [Algebra ℚ R] (hA : A.FiniteSizes)
    (h0 : A.count 0 = 0) : A.set.egf R = (exp R).subst (A.egf R) := by
  have hc : (fun n ↦ (A.set.count n : R)) = blockProductSum fun n ↦ (A.count n : R) := by
    ext n
    rw [count_set hA, blockProductSum_def, blockProductSum_def]
    simp only [Nat.cast_sum, Nat.cast_prod]
  rw [egf_def, hc, egf_blockProductSum _ (by rw [h0, Nat.cast_zero]), egf_def]

/-- The identity `k! · SETₖ(A)(x) = A(x)ᵏ` over `ℚ`, coefficientwise from the `k`-block form of
the exponential formula. -/
private theorem factorial_mul_egf_setCard_rat (hA : A.FiniteSizes) (h0 : A.count 0 = 0)
    (k : ℕ) : (k ! : ℚ⟦X⟧) * (A.setCard k).egf ℚ = A.egf ℚ ^ k := by
  ext n
  have h := factorial_mul_coeff_egf_pow (fun m ↦ (A.count m : ℚ)) (by rw [h0, Nat.cast_zero]) n k
  have hS : ((A.setCard k).count n : ℚ) =
      ∑ P : Finpartition (univ : Finset (Fin n)) with #P.parts = k,
        ∏ B ∈ P.parts, (A.count #B : ℚ) := by
    rw [count_setCard hA]
    simp only [Nat.cast_sum, Nat.cast_prod]
  rw [← egf_def, ← hS] at h
  rw [← map_natCast (C (R := ℚ)), coeff_C_mul, coeff_egf, Algebra.algebraMap_self,
    RingHom.id_apply]
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero) ?_
  rw [h]
  field_simp

/-- **Sets of `k` components** (Flajolet–Sedgewick, Theorem II.1): if `A` has finite sizes and no
object on the empty label set, then `k! · SETₖ(A)(x) = A(x)ᵏ`, that is,
`SETₖ(A)(x) = A(x)ᵏ / k!`. -/
theorem factorial_mul_egf_setCard (R : Type*) [Semiring R] [Algebra ℚ R] (hA : A.FiniteSizes)
    (h0 : A.count 0 = 0) (k : ℕ) : (k ! : R⟦X⟧) * (A.setCard k).egf R = A.egf R ^ k := by
  rw [← map_egf A R, ← map_egf (A.setCard k) R, ← map_natCast (PowerSeries.map (algebraMap ℚ R)),
    ← map_mul, ← map_pow, factorial_mul_egf_setCard_rat hA h0]

end LabelledClass

end TauCeti
