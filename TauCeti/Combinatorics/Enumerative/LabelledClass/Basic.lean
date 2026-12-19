/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams, The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Combinatorics.Enumerative.ExponentialFormula
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.PowerSeries.PiTopology
import TauCeti.Data.Nat.Factorial.Field
import TauCeti.Order.Partition.Surjection
import TauCeti.RingTheory.PowerSeries.Order

/-!
# Labelled combinatorial classes and their exponential generating functions

A *labelled class* assigns to each `n` a type of objects whose atoms carry the labels
`0, …, n - 1`. Its counting sequence `count n` is the number of objects on `n` labels, and its
exponential generating function is `∑ count(n) xⁿ / n!`, a power series over any `ℚ`-algebra.

Constructions on labelled classes redistribute the labels: a component placed on a set `S` of
labels is an object on `#S` labels, relabelled along the increasing bijection `S ≃ Fin #S`. The
constructions therefore index components by blocks of labels and their sizes.

## Main definitions

* `TauCeti.LabelledClass`: a labelled class, given by its types of objects on `n` labels.
* `TauCeti.LabelledClass.count A n`: the number of objects on `n` labels, `Nat.card` of their
  type (so `0` when there are infinitely many).
* `TauCeti.LabelledClass.FiniteSizes A`: there are finitely many objects on each label set.
* `TauCeti.LabelledClass.egf A R`: the exponential generating function over a `ℚ`-algebra `R`.
* `TauCeti.LabelledClass.sum A B`: the disjoint union.
* `TauCeti.LabelledClass.prod A B`: the labelled product, a subset `S` of the labels with an
  `A`-object on `S` and a `B`-object on its complement.
* `TauCeti.LabelledClass.seq A`: the labelled sequence construction, an ordered partition of the
  labels into nonempty blocks with an `A`-object on each block.

## Main results

* `TauCeti.LabelledClass.FiniteSizes.sum` and `TauCeti.LabelledClass.FiniteSizes.prod`: sums and
  labelled products preserve finiteness at each size.
* `TauCeti.LabelledClass.egf_sum` and `TauCeti.LabelledClass.egf_prod`: for classes with finite
  sizes, the corresponding exponential generating functions are `A(x) + B(x)` and `A(x) B(x)`.
* `TauCeti.LabelledClass.egf_seq`: if `A` has finite sizes and no object on the empty label set,
  then `SEQ(A)` has finite sizes and `(1 - A(x)) · SEQ(A)(x) = 1`.

## References

* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Theorem II.1, pp. 103–104.
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press, 1999,
  Proposition 5.1.1.

The definitions and the sequence construction are adapted from B. Braams, `lean-COMB`,
`COMB/GeneratingFunctions/Labelled.lean` (<https://github.com/bjbraams/lean-COMB>).
-/

public section

open Finset PowerSeries
open scoped Nat

universe u

namespace TauCeti

/-- A **labelled combinatorial class**: for each `n`, the type of objects whose atoms carry the
labels `0, …, n - 1`. -/
structure LabelledClass : Type (u + 1) where
  /-- The objects with label set `Fin n`. -/
  obj : ℕ → Type u

namespace LabelledClass

variable (A B : LabelledClass.{u})

/-- The number of objects on `n` labels: `Nat.card` of their type, so `0` when there are
infinitely many. -/
noncomputable def count (n : ℕ) : ℕ :=
  Nat.card (A.obj n)

/-- A labelled class has **finite sizes** when it has finitely many objects on each label set. -/
def FiniteSizes : Prop :=
  ∀ n, Finite (A.obj n)

/-- The **exponential generating function** `∑ count(n) xⁿ / n!` of a labelled class, over a
`ℚ`-algebra `R`. -/
noncomputable def egf (R : Type*) [Semiring R] [Algebra ℚ R] : R⟦X⟧ :=
  TauCeti.egf fun n ↦ (A.count n : R)

/-- The **disjoint union** of two labelled classes. -/
def sum : LabelledClass.{u} :=
  ⟨fun n ↦ A.obj n ⊕ B.obj n⟩

/-- The **labelled product**: a subset `S` of the labels carries an `A`-object on `#S` labels
(relabelled in increasing order) and its complement a `B`-object. -/
def prod : LabelledClass.{u} :=
  ⟨fun n ↦ Σ S : Finset (Fin n), A.obj #S × B.obj (n - #S)⟩

/-- The **labelled sequence construction** `SEQ(A)`: an ordered partition of the labels into `k`
nonempty blocks, given by a surjection onto `Fin k`, with an `A`-object on each block. -/
def seq : LabelledClass.{u} :=
  ⟨fun n ↦ Σ k : ℕ, Σ f : {f : Fin n → Fin k // Function.Surjective f},
    (i : Fin k) → A.obj #{j | f.val j = i}⟩

/-- Objects of a disjoint union are tagged objects of either class. -/
@[simp]
theorem sum_obj (n : ℕ) : (A.sum B).obj n = (A.obj n ⊕ B.obj n) :=
  (rfl)

/-- Objects of a labelled product choose a label subset and an object on each part. -/
@[simp]
theorem prod_obj (n : ℕ) :
    (A.prod B).obj n = (Σ S : Finset (Fin n), A.obj #S × B.obj (n - #S)) :=
  (rfl)

/-- Objects of a sequence decorate the fibres of a surjection onto an ordered label set. -/
@[simp]
theorem seq_obj (n : ℕ) :
    A.seq.obj n = (Σ k : ℕ, Σ f : {f : Fin n → Fin k // Function.Surjective f},
      (i : Fin k) → A.obj #{j | f.val j = i}) :=
  (rfl)

/-- Unfolding `count`. -/
theorem count_def (n : ℕ) : A.count n = Nat.card (A.obj n) :=
  (rfl)

/-- Unfolding `FiniteSizes`. -/
theorem finiteSizes_iff : A.FiniteSizes ↔ ∀ n, Finite (A.obj n) :=
  Iff.rfl

/-- Unfolding `egf`. -/
theorem egf_def (R : Type*) [Semiring R] [Algebra ℚ R] :
    A.egf R = TauCeti.egf fun n ↦ (A.count n : R) :=
  (rfl)

/-- The coefficient of `xⁿ` in the exponential generating function is `count(n) / n!`. -/
@[simp]
theorem coeff_egf (R : Type*) [Semiring R] [Algebra ℚ R] (n : ℕ) :
    coeff n (A.egf R) = algebraMap ℚ R (1 / n !) * A.count n := by
  rw [egf, TauCeti.coeff_egf]

/-- The constant coefficient of the exponential generating function is the number of objects
on the empty label set. -/
@[simp]
theorem constantCoeff_egf (R : Type*) [Semiring R] [Algebra ℚ R] :
    constantCoeff (A.egf R) = A.count 0 := by
  rw [egf, TauCeti.constantCoeff_egf]

/-- The exponential generating function over a `ℚ`-algebra is the image of the one over `ℚ`. -/
@[simp]
theorem map_egf (R : Type*) [Semiring R] [Algebra ℚ R] :
    PowerSeries.map (algebraMap ℚ R) (A.egf ℚ) = A.egf R := by
  ext n
  simp

variable {A B}

/-- The disjoint union of classes with finite sizes has finite sizes. -/
theorem FiniteSizes.sum (hA : A.FiniteSizes) (hB : B.FiniteSizes) : (A.sum B).FiniteSizes := by
  intro n
  have := hA n
  have := hB n
  rw [sum_obj]
  infer_instance

/-- The labelled product of classes with finite sizes has finite sizes. -/
theorem FiniteSizes.prod (hA : A.FiniteSizes) (hB : B.FiniteSizes) : (A.prod B).FiniteSizes := by
  intro n
  have : ∀ m, Finite (A.obj m) := hA
  have : ∀ m, Finite (B.obj m) := hB
  rw [prod_obj]
  infer_instance

/-- The number of objects of a disjoint union is the sum of the numbers of objects. -/
@[simp]
theorem count_sum (hA : A.FiniteSizes) (hB : B.FiniteSizes) (n : ℕ) :
    (A.sum B).count n = A.count n + B.count n := by
  have := hA n
  have := hB n
  rw [count, sum_obj, Nat.card_sum, count, count]

/-- The number of objects of a labelled product on `n` labels is
`∑ₖ C(n, k) count_A(k) count_B(n - k)`. -/
@[simp]
theorem count_prod (hA : A.FiniteSizes) (hB : B.FiniteSizes) (n : ℕ) :
    (A.prod B).count n = hurwitzMul A.count B.count n := by
  have : ∀ m, Finite (A.obj m) := hA; have : ∀ m, Finite (B.obj m) := hB
  -- An object is a subset `S` of the labels and a pair of objects on `#S` and `n - #S` labels.
  rw [count, prod_obj, Nat.card_sigma]
  simp only [Nat.card_prod, ← count_def]
  rw [← powerset_univ, sum_powerset_apply_card (fun k ↦ A.count k * B.count (n - k)), card_univ,
    Fintype.card_fin, hurwitzMul_def]

/-- The exponential generating function of a disjoint union is the sum of the two series. -/
@[simp]
theorem egf_sum (R : Type*) [Semiring R] [Algebra ℚ R] (hA : A.FiniteSizes)
    (hB : B.FiniteSizes) : (A.sum B).egf R = A.egf R + B.egf R := by
  simp_rw [egf, count_sum hA hB, Nat.cast_add]
  exact egf_add (fun n ↦ (A.count n : R)) fun n ↦ (B.count n : R)

/-- The exponential generating function of a labelled product is the product of the two series. -/
@[simp]
theorem egf_prod (R : Type*) [Semiring R] [Algebra ℚ R] (hA : A.FiniteSizes)
    (hB : B.FiniteSizes) : (A.prod B).egf R = A.egf R * B.egf R := by
  simp_rw [egf, count_prod hA hB, egf_mul_egf]
  congr 1
  exact comp_hurwitzMul (Nat.castRingHom R) A.count B.count

/-- Surjectivity bounds the number of blocks of a sequence by the number of labels. -/
private noncomputable def seqBoundedEquiv (A : LabelledClass.{u}) (n : ℕ) :
    (Σ k : Fin (n + 1), Σ f : {f : Fin n → Fin k // Function.Surjective f},
      (i : Fin k) → A.obj #{j | f.val j = i}) ≃
      Σ k : ℕ, Σ f : {f : Fin n → Fin k // Function.Surjective f},
        (i : Fin k) → A.obj #{j | f.val j = i} :=
  have hle (k : ℕ) (x : Σ f : {f : Fin n → Fin k // Function.Surjective f},
      (i : Fin k) → A.obj #{j | f.val j = i}) : k < n + 1 :=
    Nat.lt_succ_of_le (by simpa using Fintype.card_le_of_surjective _ x.1.property)
  -- `Fin.equivSubtype` keeps the value of `k`, so the types of the components agree by `rfl`.
  (Equiv.sigmaCongr Fin.equivSubtype fun _ ↦ Equiv.refl _).trans
    (Equiv.sigmaSubtypeEquivOfSubset _ (· < n + 1) hle)

/-- If `A` has finite sizes, so does `SEQ(A)`: on `n` labels there are at most `n` blocks. -/
theorem FiniteSizes.seq (hA : A.FiniteSizes) : A.seq.FiniteSizes := fun n ↦ by
  have : ∀ m, Finite (A.obj m) := hA
  rw [seq_obj]
  exact Finite.of_equiv _ (seqBoundedEquiv A n)

/-- The number of objects of `SEQ(A)` on `n` labels with `k` blocks, as a sum over all maps
`Fin n → Fin k`: a map that is not surjective has an empty fibre, which carries no object. -/
private theorem card_seq_component (hA : A.FiniteSizes) (h0 : A.count 0 = 0) (n k : ℕ) :
    Nat.card (Σ f : {f : Fin n → Fin k // Function.Surjective f},
      (i : Fin k) → A.obj #{j | f.val j = i}) =
      ∑ f : Fin n → Fin k, ∏ i, A.count #{j | f j = i} := by
  have : ∀ m, Finite (A.obj m) := hA
  rw [Nat.card_sigma]
  simp only [Nat.card_pi, ← count_def]
  exact sum_surjective_prod_fiber (fun B ↦ A.count #B) (by rw [card_empty, h0])

/-- Count labelled sequences by the number of blocks and the map assigning labels to blocks.
An empty fibre contributes zero since there are no objects on the empty label set. -/
@[simp]
theorem count_seq (hA : A.FiniteSizes) (h0 : A.count 0 = 0) (n : ℕ) :
    A.seq.count n = ∑ k ∈ range (n + 1), ∑ f : Fin n → Fin k, ∏ i, A.count #{j | f j = i} := by
  have : ∀ m, Finite (A.obj m) := hA
  rw [count, seq_obj, ← Nat.card_congr (seqBoundedEquiv A n), Nat.card_sigma]
  simp_rw [card_seq_component hA h0]
  exact Fin.sum_univ_eq_sum_range (fun k ↦ ∑ f : Fin n → Fin k, ∏ i, A.count #{j | f j = i}) _

/-- The coefficient of `xⁿ` in `SEQ(A)(x)` is that of `∑_{k ≤ n} A(x)ᵏ`. -/
theorem coeff_egf_seq (R : Type*) [Semiring R] [Algebra ℚ R] (hA : A.FiniteSizes)
    (h0 : A.count 0 = 0) (n : ℕ) :
    coeff n (A.seq.egf R) = ∑ k ∈ range (n + 1), coeff n (A.egf R ^ k) := by
  have hc : (A.seq.count n : ℚ) = n ! * ∑ k ∈ range (n + 1), coeff n (A.egf ℚ ^ k) := by
    rw [count_seq hA h0, Nat.cast_sum, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [egf, ← Fin.prod_const k, factorial_mul_coeff_prod_egf]
    simp only [Nat.cast_sum, Nat.cast_prod]
  have hq : coeff n (A.seq.egf ℚ) = ∑ k ∈ range (n + 1), coeff n (A.egf ℚ ^ k) := by
    rw [coeff_egf, hc, ← mul_assoc, Nat.algebraMap_one_div_mul_natCast_factorial, one_mul]
  simpa only [map_sum, ← coeff_map, map_pow, map_egf] using congrArg (algebraMap ℚ R) hq

open PowerSeries.WithPiTopology in
/-- The sequence identity over `ℚ`, from the geometric series of `A(x)`. -/
private theorem one_sub_egf_mul_egf_seq_rat (hA : A.FiniteSizes) (h0 : A.count 0 = 0) :
    (1 - A.egf ℚ) * A.seq.egf ℚ = 1 := by
  -- Only the convergence of coefficients matters, so `ℚ` is given the discrete topology.
  let : TopologicalSpace ℚ := ⊥
  let : DiscreteTopology ℚ := ⟨rfl⟩
  have hE : constantCoeff (A.egf ℚ) = 0 := by rw [constantCoeff_egf, h0, Nat.cast_zero]
  have hs : HasSum (fun k : ℕ ↦ A.egf ℚ ^ k) (A.seq.egf ℚ) := by
    refine (hasSum_iff_hasSum_coeff ℚ).2 fun n ↦ ?_
    rw [coeff_egf_seq ℚ hA h0]
    refine hasSum_sum_of_ne_finset_zero fun k hk ↦ coeff_pow_eq_zero_of_lt hE ?_
    exact Nat.lt_of_succ_le (not_lt.mp (mt mem_range.mpr hk))
  exact hs.tsum_eq ▸ one_sub_mul_tsum_pow_of_constantCoeff_eq_zero hE

/-- **The labelled sequence construction** (Flajolet–Sedgewick, Theorem II.1): if `A` has finite
sizes and no object on the empty label set, then `SEQ(A)` has finite sizes and
`(1 - A(x)) · SEQ(A)(x) = 1`. -/
theorem egf_seq (R : Type*) [Ring R] [Algebra ℚ R] (hA : A.FiniteSizes) (h0 : A.count 0 = 0) :
    A.seq.FiniteSizes ∧ (1 - A.egf R) * A.seq.egf R = 1 := by
  refine ⟨hA.seq, ?_⟩
  rw [← map_egf A R, ← map_egf A.seq R, ← map_one (PowerSeries.map (algebraMap ℚ R)), ← map_sub,
    ← map_mul, one_sub_egf_mul_egf_seq_rat hA h0]

end LabelledClass

end TauCeti
