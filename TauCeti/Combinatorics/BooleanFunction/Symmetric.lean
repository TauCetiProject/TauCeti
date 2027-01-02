/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.BooleanFunction.Basic
public import TauCeti.Combinatorics.BooleanFunction.SignRepresentation
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.FieldTheory.IsRealClosed.Real
import TauCeti.Combinatorics.BooleanFunction.Symmetrization
import TauCeti.FieldTheory.RealClosure.IVT

/-!
# Threshold degree of symmetric Boolean functions

A symmetric Boolean function takes a value `F k` on all inputs of Hamming weight `k`.
Its threshold degree is exactly the number of changes between successive values of `F`
on the attainable weights (`TauCeti.thresholdDegree_symmetric`). In particular, parity
changes at every step, so no single neuron computes parity on two or more bits.

For the upper bound, each change contributes a linear factor vanishing halfway between
the two weights. For the lower bound, Minsky and Papert's symmetrization
(`TauCeti.exists_natDegree_le_eval_mul_choose`) averages a sign-representing polynomial
at each weight. The resulting univariate polynomial has a root strictly between each
pair of successive weights with different values.

## References

* M. Bun and J. Thaler, *Approximate degree in classical and quantum computing*,
  Foundations and Trends in Theoretical Computer Science 15 (2022), §§3.1 and 5.2,
  for the two bounds and the parity theorem of Minsky and Papert.
-/

public section

open Finset MvPolynomial

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- Choosing the initial sign at weight zero and inserting a half-integer root for each
change gives the prescribed strict sign at every weight. -/
private theorem signRepresents_prod_of_symmetric (F : ℕ → Bool) :
    SignRepresents
      (C (if F 0 then 1 else -1) *
        ∏ j ∈ range (Fintype.card ι) with F j ≠ F (j + 1),
          (C (j + (1 / 2 : ℝ)) - ∑ i, X i))
      (fun x : ι → Bool ↦ F #{i | x i = true}) := by
  refine signRepresents_iff.mpr fun x ↦ ?_
  simp only [map_mul, eval_C, map_prod, map_sub, map_sum, eval_X, sum_bit_eq_card_filter]
  set m := #{i | x i = true}
  -- After processing n possible changes, the sign stays at F n beyond weight n.
  have h (n : ℕ) :
      0 < (if F (min m n) then (1 : ℝ) else -1) * ((if F 0 then 1 else -1) *
        ∏ j ∈ range n with F j ≠ F (j + 1), ((j : ℝ) + 1 / 2 - m)) := by
    rw [prod_filter]
    induction n with
    | zero => cases h₀ : F 0 <;> simp [h₀]
    | succ n ih =>
      rw [prod_range_succ, ← mul_assoc (if F 0 then (1 : ℝ) else -1), ← mul_assoc]
      by_cases hmn : m ≤ n
      · rw [min_eq_left hmn] at ih
        rw [min_eq_left (hmn.trans (Nat.le_succ n))]
        refine mul_pos ih ?_
        split_ifs
        · linarith [(Nat.cast_le (α := ℝ)).mpr hmn]
        · exact one_pos
      · have hnm : n + 1 ≤ m := by omega
        rw [min_eq_right hnm]
        rw [min_eq_right (Nat.le_of_succ_le hnm)] at ih
        by_cases he : F n = F (n + 1)
        · simpa [he] using ih
        have hflip : (if F (n + 1) then (1 : ℝ) else -1) = -(if F n then 1 else -1) := by
          rw [Bool.eq_not_of_ne (Ne.symm he)]
          cases F n <;> simp
        rw [ite_eq_left he, hflip, neg_mul]
        refine mul_pos_of_neg_of_neg (neg_neg_of_pos ih) ?_
        have : (n : ℝ) + 1 ≤ m := by exact_mod_cast hnm
        linarith
  have hm : m ≤ Fintype.card ι := card_le_univ _
  specialize h (Fintype.card ι)
  rw [min_eq_left hm] at h
  constructor <;> intro he <;> simpa [he, -ite_mul] using h

/-- Each change of value forces a distinct root of the symmetrization of any
sign-representing polynomial. -/
private theorem card_changes_le_totalDegree {F : ℕ → Bool} {p : MvPolynomial ι ℝ}
    (hp : SignRepresents p (fun x ↦ F #{i | x i = true})) :
    #{j ∈ range (Fintype.card ι) | F j ≠ F (j + 1)} ≤ p.totalDegree := by
  classical
  obtain ⟨q, hd, hq⟩ := exists_natDegree_le_eval_mul_choose p
  have hsign (k : ℕ) (hk : k ≤ Fintype.card ι) :
      0 < (if F k then 1 else -1) * q.eval (k : ℝ) := by
    refine pos_of_mul_pos_left (b := ((Fintype.card ι).choose k : ℝ)) ?_ (by positivity)
    rw [mul_assoc, hq, mul_sum]
    refine sum_pos (fun x hx ↦ ?_) ?_
    · rw [← (mem_filter.mp hx).2]
      cases hF : F #{i | x i = true}
      · simpa using hp.eval_neg (x := x) hF
      · simpa using hp.eval_pos (x := x) hF
    · obtain ⟨s, -, hs⟩ := exists_subset_card_eq (s := univ) (by simpa using hk)
      exact ⟨fun i ↦ decide (i ∈ s), by simp [hs]⟩
  have hq0 : q ≠ 0 := by
    rintro rfl
    simpa using hsign 0 (Nat.zero_le _)
  -- The floors of the real roots include every index of a change.
  suffices {j ∈ range (Fintype.card ι) | F j ≠ F (j + 1)} ⊆ q.roots.toFinset.image Nat.floor by
    calc
      _ ≤ #(q.roots.toFinset.image Nat.floor) := card_le_card this
      _ ≤ #q.roots.toFinset := card_image_le
      _ ≤ q.roots.card := Multiset.toFinset_card_le _
      _ ≤ q.natDegree := q.card_roots'
      _ ≤ p.totalDegree := hd
  intro j hj
  obtain ⟨hj, hne⟩ := mem_filter.mp hj
  have hj' := mem_range.mp hj
  have ha := hsign j hj'.le
  have hb := hsign (j + 1) hj'
  have hneg : q.eval (j : ℝ) * q.eval (j + 1 : ℝ) < 0 := by
    rw [Bool.eq_not_of_ne hne.symm] at hb
    cases h : F j
    · exact mul_neg_of_neg_of_pos (by simpa [h] using ha) (by simpa [h] using hb)
    · exact mul_neg_of_pos_of_neg (by simpa [h] using ha) (by simpa [h] using hb)
  obtain ⟨r, hr, he⟩ := q.exists_root_Ioo_of_mul_neg (lt_add_one _) hneg
  exact mem_image.mpr ⟨r, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq0).mpr he),
    Nat.floor_eq_on_Ico j r ⟨hr.1.le, hr.2⟩⟩

/-- The threshold degree of a symmetric Boolean function is the number of times its
value changes between consecutive Hamming weights, including the steps from weight zero
and up to the full weight. -/
theorem thresholdDegree_symmetric (F : ℕ → Bool) :
    thresholdDegree (fun x : ι → Bool ↦ F #{i | x i = true}) =
      #{j ∈ range (Fintype.card ι) | F j ≠ F (j + 1)} := by
  apply le_antisymm
  · refine (thresholdDegree_le_totalDegree (signRepresents_prod_of_symmetric F)).trans ?_
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, card_eq_sum_ones]
    refine (totalDegree_finsetProd _ _).trans (sum_le_sum fun j _ ↦ ?_)
    refine (totalDegree_sub _ _).trans (max_le (by simp only [totalDegree_C, Nat.zero_le]) ?_)
    exact totalDegree_finsetSum_le fun i _ ↦ (totalDegree_X i).le
  · obtain ⟨p, hd, hp⟩ := exists_totalDegree_eq_thresholdDegree
      (fun x : ι → Bool ↦ F #{i | x i = true})
    exact (card_changes_le_totalDegree hp).trans_eq hd

/-- A single neuron computes parity exactly when there is at most one input bit. -/
@[simp]
theorem isLinearThreshold_parityFn_iff {n : ℕ} :
    IsLinearThreshold (parityFn n) ↔ n ≤ 1 := by
  rw [show parityFn n = fun x ↦ decide (Odd #{i | x i = true}) from
    funext fun _ ↦ parityFn_eq_decide]
  rw [isLinearThreshold_iff_thresholdDegree_le_one,
    thresholdDegree_symmetric (fun k ↦ decide (Odd k))]
  simp only [Fintype.card_fin, Nat.odd_add_one, decide_not]
  simp

end TauCeti
