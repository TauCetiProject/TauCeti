/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.STree.Basic
public import TauCeti.Combinatorics.Tree.Plane.DegreeSeries
import TauCeti.RingTheory.PowerSeries.Lagrange.PlaneForest
import TauCeti.RingTheory.PowerSeries.CoeffProd
import TauCeti.Combinatorics.Tree.Plane.Enumeration
import TauCeti.Data.List.Finite
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin

/-!
# Counting plane trees by vertices and leaves

Give a leaf weight `t` (the polynomial variable) and an internal vertex weight one if
its outdegree lies in `S`, zero otherwise. The coefficient of `Xⁿ` in `sTreeSeries R S`
records the distribution of the number of leaves among plane `S`-trees of size `n`.

* `coeff_coeff_sTreeSeries` extracts the count for a given pair of sizes.
* `sTreeSeries_eq` and `eq_sTreeSeries` characterize the series by the root decomposition
  `u = X (t + P(u))`, where `P` is `degreeSeries` for the positive elements of `S`.
* `mul_card_sTrees` counts these trees by words with a prescribed number of zeros.
  `natCast_mul_card_sTrees` gives the corresponding coefficient formula.

The functional equation is Stanley, *Enumerative Combinatorics*, vol. 2, first edition,
Proposition 6.2.4, (6.15). We use the plane-tree expansion
`PowerSeries.coeff_lagrangeSolution_eq_finsum` and Lagrange inversion.
-/

public section

open PowerSeries
open scoped Polynomial

namespace TauCeti.PlaneTree

section Series

variable (R : Type*) [Semiring R] (S : Set ℕ)

/-- The generating series of plane `S`-trees with the power series variable marking
vertices and the polynomial variable marking leaves. -/
noncomputable def sTreeSeries : PowerSeries R[X] :=
  mk fun n ↦ ∑ m ∈ Finset.range (n + 1), (Nat.card (sTrees S n m) : R[X]) * Polynomial.X ^ m

theorem coeff_sTreeSeries (n : ℕ) :
    coeff n (sTreeSeries R S) =
      ∑ m ∈ Finset.range (n + 1), (Nat.card (sTrees S n m) : R[X]) * Polynomial.X ^ m := by
  rw [sTreeSeries, coeff_mk]

/-- The coefficient of `tᵐ Xⁿ` counts trees with `n` vertices and `m` leaves. -/
@[simp] theorem coeff_coeff_sTreeSeries (n m : ℕ) :
    (coeff n (sTreeSeries R S)).coeff m = Nat.card (sTrees S n m) := by
  rw [coeff_sTreeSeries, Polynomial.finsetSum_coeff]
  by_cases hm : m ≤ n
  · simp [Polynomial.coeff_X_pow, Finset.mem_range, Nat.lt_succ_of_le hm]
  · have he : sTrees S n m = ∅ := Set.not_nonempty_iff_eq_empty.mp fun h ↦
      hm (mem_Icc_of_sTrees_nonempty h).2
    simp [Polynomial.coeff_X_pow, Finset.mem_range, hm, he]

@[simp] theorem constantCoeff_sTreeSeries : constantCoeff (sTreeSeries R S) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  ext m
  have he : sTrees S 0 m = ∅ := Set.not_nonempty_iff_eq_empty.mp fun h ↦ by
    have := mem_Icc_of_sTrees_nonempty h
    simp at this
  rw [coeff_coeff_sTreeSeries, he]
  simp

-- Each admissible word contributes one monomial, with exponent the number of zeros.
open scoped Classical in
private theorem prod_map_leafWeight (w : List ℕ) :
    (w.map fun d ↦ coeff d (C Polynomial.X + degreeSeries R[X] (S \ {0}))).prod =
      if ∀ d ∈ w, d = 0 ∨ d ∈ S then Polynomial.X ^ w.count 0 else 0 := by
  induction w with
  | nil => simp
  | cons d w ih =>
    rw [List.map_cons, List.prod_cons, ih]
    by_cases hd : d = 0
    · subst d
      simp [pow_succ', mul_ite]
    · by_cases hs : d ∈ S <;> simp [hd, hs, coeff_C]

-- The same coefficient extraction applies to the degrees of trees and to unrestricted words.
private theorem coeff_leafWeight_sum {α : Type*} (A : Set α) (hA : A.Finite)
    (w : α → List ℕ) (m : ℕ) :
    (∑ᶠ a ∈ A, ((w a).map fun d ↦
      coeff d (C Polynomial.X + degreeSeries R[X] (S \ {0}))).prod).coeff m =
      (Nat.card {a // a ∈ A ∧ (∀ d ∈ w a, d = 0 ∨ d ∈ S) ∧ (w a).count 0 = m} : R) := by
  classical
  rw [finsum_mem_eq_finite_toFinset_sum _ hA, Polynomial.finsetSum_coeff]
  let p := fun a ↦ (∀ d ∈ w a, d = 0 ∨ d ∈ S) ∧ (w a).count 0 = m
  have hfin : {a | a ∈ A ∧ p a}.Finite := hA.subset fun _ ha ↦ ha.1
  have hf : hfin.toFinset = hA.toFinset.filter p := by ext; simp
  rw [← Set.coe_ofPred, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin, hf,
    ← Finset.sum_boole]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [prod_map_leafWeight]
  split
  · rename_i ha
    simp only [Polynomial.coeff_X_pow, @eq_comm ℕ m, and_iff_right ha]
  · rename_i ha
    simp [ha]

end Series

section Equation

variable (A : Type*) [CommRing A] (S : Set ℕ)

/-- Marking leaves by `t` replaces the constant term of the degree series by `t`. -/
theorem sTreeSeries_eq_lagrangeSolution :
    sTreeSeries A S = lagrangeSolution (C Polynomial.X + degreeSeries A[X] (S \ {0})) := by
  ext n m
  have hfin : {t : PlaneTree Unit | t.size = n}.Finite :=
    Set.finite_coe_iff.mp (finite_size_eq n)
  rw [coeff_coeff_sTreeSeries, coeff_lagrangeSolution_eq_finsum,
    coeff_leafWeight_sum A S _ hfin degrees]
  exact congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight fun t ↦ by
    simp only [mem_sTrees_iff, isSTree_iff, leafCount_def, Set.mem_ofPred_eq, and_left_comm]))

/-- An `S`-tree is a leaf or an ordered list of subtrees of positive length in `S`
attached to a new root. -/
theorem sTreeSeries_eq :
    sTreeSeries A S = X * (C Polynomial.X +
      (degreeSeries A[X] (S \ {0})).subst (sTreeSeries A S)) := by
  rw [sTreeSeries_eq_lagrangeSolution]
  conv_lhs => rw [lagrangeSolution_eq]
  rw [subst_add (.lagrangeSolution _), subst_C, ← C_apply]

variable {A} in
/-- The root equation determines the series uniquely, including its constant term. -/
theorem eq_sTreeSeries {f : PowerSeries A[X]}
    (h : f = X * (C Polynomial.X + (degreeSeries A[X] (S \ {0})).subst f)) :
    f = sTreeSeries A S := by
  have h0 : constantCoeff f = 0 := by rw [h]; simp
  rw [sTreeSeries_eq_lagrangeSolution]
  apply eq_lagrangeSolution
  rw [subst_add (.of_constantCoeff_zero' h0), subst_C, ← C_apply]
  exact h

end Equation

variable (R : Type*) [Semiring R] (S : Set ℕ)

/-- The coefficient of `tᵐ Xᵏ` in the `n`-th power of the root weight counts words
of length `n` and sum `k` with exactly `m` zeros and all nonzero letters in `S`. -/
theorem coeff_coeff_pow_leafWeight (n k m : ℕ) :
    (coeff k ((C Polynomial.X + degreeSeries R[X] (S \ {0})) ^ n)).coeff m =
      (Nat.card {w : Fin n → ℕ // (∀ i, w i = 0 ∨ w i ∈ S) ∧
        (Finset.univ.filter fun i ↦ w i = 0).card = m ∧ ∑ i, w i = k} : R) := by
  have hfin : {w : List ℕ | w.length = n ∧ w.sum = k}.Finite :=
    (finite_setOf_length_eq_and_sum_le n k).subset fun _ hw ↦ ⟨hw.1, hw.2.le⟩
  rw [coeff_pow_eq_finsum_prod_map, coeff_leafWeight_sum R S _ hfin (fun w ↦ w)]
  rw [← Set.coe_ofPred, ← Set.coe_ofPred]
  refine congrArg Nat.cast (Nat.card_congr (Set.BijOn.equiv List.ofFn ?_).symm)
  refine ⟨?_, List.ofFn_injective.injOn, ?_⟩
  · rintro w ⟨hw, hm, hk⟩
    exact ⟨⟨List.length_ofFn, List.sum_ofFn.trans hk⟩, fun d hd ↦ by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
      exact hw i, (List.count_ofFn w 0).trans hm⟩
  · rintro w ⟨⟨rfl, hk⟩, hw, hm⟩
    refine ⟨w.get, ⟨fun i ↦ hw _ (List.get_mem w i), ?_, ?_⟩, List.ofFn_get w⟩
    · rw [← List.count_ofFn, List.ofFn_get]
      exact hm
    · rw [← List.sum_ofFn, List.ofFn_get]
      exact hk

/-- The number of plane `S`-trees with `n` vertices and `m` leaves, multiplied by `n`,
is the number of degree words of length `n` with sum plus one equal to `n`,
exactly `m` zeros and all remaining letters in `S`. -/
theorem mul_card_sTrees (n m : ℕ) :
    n * Nat.card (sTrees S n m) =
      Nat.card {w : Fin n → ℕ // (∀ i, w i = 0 ∨ w i ∈ S) ∧
        (Finset.univ.filter fun i ↦ w i = 0).card = m ∧ ∑ i, w i + 1 = n} := by
  cases n with
  | zero => simp
  | succ n =>
    -- Extract over the integers so the natural counts can be recovered without division.
    have h := natCast_mul_coeff_lagrangeSolution_pow
      (C Polynomial.X + degreeSeries ℤ[X] (S \ {0})) (Nat.succ_pos n)
    rw [pow_one, Nat.cast_one, one_mul, ← sTreeSeries_eq_lagrangeSolution] at h
    have hc := congrArg (fun p : ℤ[X] ↦ p.coeff m) h
    simp only [Polynomial.coeff_natCast_mul, coeff_coeff_sTreeSeries, Nat.succ_sub_one,
      coeff_coeff_pow_leafWeight] at hc
    simp only [Nat.succ.injEq]
    exact_mod_cast hc

/-- Lagrange inversion counting both vertices and leaves, valid in every semiring. -/
theorem natCast_mul_card_sTrees {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    (n : R) * Nat.card (sTrees S n m) =
      (coeff (n - 1) ((C Polynomial.X + degreeSeries R[X] (S \ {0})) ^ n)).coeff m := by
  rw [coeff_coeff_pow_leafWeight, ← Nat.cast_mul, mul_card_sTrees]
  simp only [eq_tsub_iff_add_eq_of_le hn]

end TauCeti.PlaneTree
