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
import TauCeti.Algebra.Polynomial.Coeff.Finsum
import TauCeti.Data.List.Finite
import Mathlib.Data.Fintype.Fin
import TauCeti.Combinatorics.Enumerative.StarsAndBars

/-!
# Counting plane trees by vertices and leaves

Give a leaf weight `t` (the polynomial variable) and an internal vertex weight one if
its outdegree lies in `S`, zero otherwise. The coefficient of `Xⁿ` in `sTreeSeries R S`
records the distribution of the number of leaves among plane `S`-trees of size `n`.

* `coeff_coeff_sTreeSeries` extracts the count for a given pair of sizes.
* `map_sTreeSeries` changes the coefficient semiring and `sTreeSeries_insert_zero` removes
  a redundant zero from the allowed degrees.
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

variable {R} in
/-- Changing the coefficient semiring preserves the tree series. -/
@[simp] theorem map_sTreeSeries {R' : Type*} [Semiring R'] (g : R →+* R') (S : Set ℕ) :
    PowerSeries.map (Polynomial.mapRingHom g) (sTreeSeries R S) = sTreeSeries R' S := by
  ext n m
  simp [Polynomial.coeff_map]

/-- Leaves are always allowed, so inserting zero does not change the series. -/
@[simp↓] theorem sTreeSeries_insert_zero : sTreeSeries R (insert 0 S) = sTreeSeries R S := by
  ext n m
  simp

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
private theorem prod_map_coeff_C_X_add_degreeSeries (w : List ℕ) :
    (w.map fun d ↦ coeff d (C Polynomial.X + degreeSeries R[X] (S \ {0}))).prod =
      if ∀ d ∈ w, d = 0 ∨ d ∈ S then Polynomial.X ^ w.count 0 else 0 := by
  split
  · rename_i hw
    rw [List.prod_map_eq_pow_single 0]
    · simp
    · intro d hd hmem
      simp [hd, (hw d hmem).resolve_left hd, coeff_C]
  · rename_i hw
    push Not at hw
    obtain ⟨d, hmem, hd, hs⟩ := hw
    exact List.prod_eq_zero (List.mem_map.mpr ⟨d, hmem, by simp [hd, hs, coeff_C]⟩)

-- The same coefficient extraction applies to the degrees of trees and to unrestricted words.
private theorem coeff_finsum_mem_prod_map_C_X_add_degreeSeries {α : Type*}
    (A : Set α) (hA : A.Finite) (w : α → List ℕ) (m : ℕ) :
    (∑ᶠ a ∈ A, ((w a).map fun d ↦
      coeff d (C Polynomial.X + degreeSeries R[X] (S \ {0}))).prod).coeff m =
      (Nat.card {a // a ∈ A ∧ (∀ d ∈ w a, d = 0 ∨ d ∈ S) ∧ (w a).count 0 = m} : R) := by
  classical
  let B := {a | ∀ d ∈ w a, d = 0 ∨ d ∈ S}
  have hprod : (fun a ↦ ((w a).map fun d ↦
      coeff d (C Polynomial.X + degreeSeries R[X] (S \ {0}))).prod) =
      B.indicator (fun a ↦ Polynomial.X ^ (w a).count 0) := by
    funext a
    simp only [prod_map_coeff_C_X_add_degreeSeries, Set.indicator_apply, B, Set.mem_ofPred_eq]
  have hsum : (∑ᶠ a ∈ A, ((w a).map fun d ↦
      coeff d (C Polynomial.X + degreeSeries R[X] (S \ {0}))).prod) =
      ∑ᶠ a ∈ A ∩ B, Polynomial.X ^ (w a).count 0 := by
    simp only [finsum_mem_def, hprod, Set.indicator_indicator]
  -- The coefficient theorem takes integer exponents, here nonnegative counts.
  have hcoeff := Polynomial.coeff_finsum_mem_X_pow_toNat (R := R) (hA.inter_of_left B)
    (fun a ↦ ((w a).count 0 : ℤ)) (fun _ _ ↦ by simp) m
  simp only [Int.toNat_natCast, Int.natCast_inj] at hcoeff
  rw [hsum, hcoeff]
  rw [← Set.coe_ofPred, Nat.card_coe_set_eq]
  congr 2
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, B, and_assoc]

end Series

section Equation

variable (A : Type*) [CommRing A] (S : Set ℕ)

/-- The generating series of plane `S`-trees is the Lagrange solution for the weight
`φ(X) = t + ∑_{j ∈ S, j ≥ 1} Xʲ`. -/
theorem sTreeSeries_eq_lagrangeSolution :
    sTreeSeries A S = lagrangeSolution (C Polynomial.X + degreeSeries A[X] (S \ {0})) := by
  ext n m
  have hfin : {t : PlaneTree Unit | t.size = n}.Finite :=
    Set.finite_coe_iff.mp (finite_size_eq n)
  rw [coeff_coeff_sTreeSeries, coeff_lagrangeSolution_eq_finsum,
    coeff_finsum_mem_prod_map_C_X_add_degreeSeries A S _ hfin degrees]
  exact congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight fun t ↦ by
    simp only [mem_sTrees_iff, isSTree_iff, leafCount_def, Set.mem_ofPred_eq, and_left_comm]))

/-- The generating series `u` of plane `S`-trees satisfies `u = X (t + P(u))`,
where `P(X) = ∑_{j ∈ S, j ≥ 1} Xʲ`. -/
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
theorem coeff_coeff_pow_C_X_add_degreeSeries (n k m : ℕ) :
    (coeff k ((C Polynomial.X + degreeSeries R[X] (S \ {0})) ^ n)).coeff m =
      (Nat.card {w : Fin n → ℕ // (∀ i, w i = 0 ∨ w i ∈ S) ∧
        (Finset.univ.filter fun i ↦ w i = 0).card = m ∧ ∑ i, w i = k} : R) := by
  have hfin : {w : List ℕ | w.length = n ∧ w.sum = k}.Finite :=
    (finite_setOf_length_eq_and_sum_le n k).subset fun _ hw ↦ ⟨hw.1, hw.2.le⟩
  rw [coeff_pow_eq_finsum_prod_map,
    coeff_finsum_mem_prod_map_C_X_add_degreeSeries R S _ hfin (fun w ↦ w)]
  let words := Equiv.subtypeSubtypeEquivSubtypeInter
    (fun w : List ℕ ↦ w.length = n ∧ w.sum = k)
    (fun w ↦ (∀ d ∈ w, d = 0 ∨ d ∈ S) ∧ w.count 0 = m)
  let funcs := Equiv.subtypeSubtypeEquivSubtypeInter
    (fun f : Fin n → ℕ ↦ ∑ i, f i = k)
    (fun f ↦ (∀ i, f i = 0 ∨ f i ∈ S) ∧ (Finset.univ.filter fun i ↦ f i = 0).card = m)
  refine congrArg Nat.cast (Nat.card_congr (words.symm.trans
    ((Equiv.subtypeEquiv (List.lengthSumEquivFinSum n k).symm ?_).symm.trans
      (funcs.trans (Equiv.subtypeEquivRight fun f ↦ ?_)))))
  · intro f
    simp only [List.lengthSumEquivFinSum_symm_apply, List.forall_mem_ofFn_iff, List.count_ofFn]
  · simp only [and_assoc, and_comm]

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
      coeff_coeff_pow_C_X_add_degreeSeries] at hc
    simp only [Nat.succ.injEq]
    exact_mod_cast hc

/-- For `n ≥ 1`, the coefficient of `tᵐ Xⁿ⁻¹` in `(t + ∑_{j ∈ S, j ≥ 1} Xʲ)ⁿ` is `n` times
the number of plane `S`-trees with `n` vertices and `m` leaves, over any semiring. -/
theorem natCast_mul_card_sTrees {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    (n : R) * Nat.card (sTrees S n m) =
      (coeff (n - 1) ((C Polynomial.X + degreeSeries R[X] (S \ {0})) ^ n)).coeff m := by
  rw [coeff_coeff_pow_C_X_add_degreeSeries, ← Nat.cast_mul, mul_card_sTrees]
  simp only [eq_tsub_iff_add_eq_of_le hn]

end TauCeti.PlaneTree
