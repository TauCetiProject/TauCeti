/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import TauCeti.NumberTheory.Height.ScalarSum
public import TauCeti.NumberTheory.UnitEquation.Nondegenerate

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Counting small-height solutions from coordinate-ratio covers

On a locus with a fixed ratio of two coordinates, a nondegenerate homogeneous equation can
be reduced by merging the corresponding terms. In the chart where one coordinate is one,
we keep that coordinate throughout. Projection is injective on each ratio locus and decreases
the scalar-sum height, so the same height cutoff applies in the reduced equation. A uniform
bound for the number of ratio loci at each arity thus gives a product bound for the number of
small-height solutions.

## References

* W. M. Schmidt, *Heights of points on subvarieties of G_m^n*, Theorem 4.
* E. Bombieri and U. Zannier, *Algebraic points on subvarieties of G_m^n*, Theorem 1.
-/

public section

open Finset

namespace TauCeti

universe u

variable {K : Type*} [Field K] [CharZero K]
variable {ι : Type u} [Fintype ι]

/-- Deleting one of the two proportional coordinates embeds a fixed ratio locus into the merged
equation, preserving the coordinate fixed at one and the scalar-sum height cutoff. -/
private theorem encard_normalized_ratio_fiber_le [DecidableEq ι] (a : ι → K) (H : ℝ) {k p q : ι}
    (hpq : p ≠ q) (c : K) {B : ℕ}
    (hred : ∀ (p : ι) (hkp : k ≠ p) (b : {i // i ≠ p} → K),
      {x : {i // i ≠ p} → Kˣ | x ⟨k, hkp⟩ = 1 ∧
        IsNondegenerateHomogeneousSolution b (fun i ↦ (x i : K)) ∧
        scalarSumHeight (fun i ↦ (x i : K)) < H}.encard ≤ B) :
    {x : ι → Kˣ | (x k = 1 ∧ IsNondegenerateHomogeneousSolution a (fun i ↦ (x i : K)) ∧
      scalarSumHeight (fun i ↦ (x i : K)) < H) ∧ (x p : K) = c * x q}.encard ≤ B := by
  -- If the numerator is the fixed coordinate, reverse the ratio and delete the other coordinate.
  wlog hpk : p ≠ k generalizing p q c with ih
  · have hqk : q ≠ k := fun hqk ↦ hpq ((not_ne_iff.mp hpk).trans hqk.symm)
    refine (Set.encard_le_encard ?_).trans (ih hpq.symm c⁻¹ hqk)
    intro x hx
    have hc : c ≠ 0 :=
      left_ne_zero_of_mul fun hz ↦ (x p).ne_zero (hx.2.trans hz)
    exact ⟨hx.1, (eq_inv_mul_iff_mul_eq₀ hc).mpr hx.2.symm⟩
  let b (i : {i // i ≠ p}) := Function.update a q (a q + a p * c) i
  refine (Set.encard_le_encard_of_injOn (f := fun x i ↦ x i.val)
    (t := {x : {i // i ≠ p} → Kˣ | x ⟨k, hpk.symm⟩ = 1 ∧
      IsNondegenerateHomogeneousSolution b (fun i ↦ (x i : K)) ∧
      scalarSumHeight (fun i ↦ (x i : K)) < H}) ?_ ?_).trans (hred p hpk.symm b)
  · intro x hx
    refine ⟨hx.1.1, hx.1.2.1.merge hpq hx.2, lt_of_le_of_lt ?_ hx.1.2.2⟩
    rw [scalarSumHeight_def, scalarSumHeight_def]
    exact sum_le_sum_of_injOn Subtype.val Subtype.val_injective.injOn (subset_univ _)
      (fun _ _ ↦ le_rfl) (fun i _ _ ↦ NumberField.zero_le_absLogHeight₁ (x i : K))
  · intro x hx y hy hxy
    have hagree (i : ι) (hi : i ≠ p) : x i = y i := congrFun hxy ⟨i, hi⟩
    refine funext fun i ↦ ?_
    obtain rfl | hi := eq_or_ne i p
    · apply Units.ext
      rw [hx.2, hy.2, hagree q hpq.symm]
    · exact hagree i hi

omit [CharZero K] in
/-- At most one nondegenerate solution with a fixed coordinate equal to one remains when
the homogeneous equation has at most two coordinates. -/
private theorem encard_normalized_le_one (hcard : Fintype.card ι ≤ 2)
    (k : ι) (a : ι → K) :
    {x : ι → Kˣ | x k = 1 ∧
      IsNondegenerateHomogeneousSolution a (fun i ↦ (x i : K))}.encard ≤ 1 := by
  classical
  refine Set.encard_le_one_iff.mpr fun x y hx hy ↦ ?_
  by_contra hxy
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hxy
  have hjk : j ≠ k := fun h ↦ hj (h ▸ hx.1.trans hy.1.symm)
  have : Nontrivial ι := ⟨⟨j, k, hjk⟩⟩
  have huniv : (univ : Finset ι) = {j, k} :=
    (eq_of_subset_of_card_le (subset_univ _) (by simpa [hjk] using hcard)).symm
  have hsum := hx.2.sum_eq_zero.trans hy.2.sum_eq_zero.symm
  rw [huniv, sum_pair hjk, sum_pair hjk, hx.1, hy.1, add_left_inj] at hsum
  exact hj (Units.ext (mul_left_cancel₀ (left_ne_zero_of_mul (hx.2.ne_zero j)) hsum))

/-- The number of nondegenerate homogeneous solutions with `x k = 1` and scalar-sum height
below `H` is bounded by the product of the coordinate-ratio cover bounds in arities `3`
through `card ι`. At each such arity `m`, the hypothesis asks for a cover by at most `N m`
fixed coordinate-ratio loci for equations whose coefficients are all nonzero. -/
theorem encard_isNondegenerateHomogeneousSolution_le_of_ratio_cover (H : ℝ) (N : ℕ → ℕ)
    (hcover : ∀ (κ : Type u) [Fintype κ], 3 ≤ Fintype.card κ → Fintype.card κ ≤ Fintype.card ι →
      ∀ (k : κ) (a : κ → K), (∀ i, a i ≠ 0) →
        ∃ C : Finset (κ × κ × K), C.card ≤ N (Fintype.card κ) ∧
          (∀ c ∈ C, c.1 ≠ c.2.1) ∧
          ∀ x : κ → Kˣ, x k = 1 →
            IsNondegenerateHomogeneousSolution a (fun i ↦ (x i : K)) →
            scalarSumHeight (fun i ↦ (x i : K)) < H →
            ∃ c ∈ C, (x c.1 : K) = c.2.2 * (x c.2.1 : K))
    (k : ι) (a : ι → K) :
    {x : ι → Kˣ | x k = 1 ∧ IsNondegenerateHomogeneousSolution a (fun i ↦ (x i : K)) ∧
      scalarSumHeight (fun i ↦ (x i : K)) < H}.encard ≤
        (↑(∏ j ∈ Ico 3 (Fintype.card ι + 1), N j) : ℕ∞) := by
  classical
  suffices h : ∀ m ≤ Fintype.card ι, ∀ (κ : Type u) [Fintype κ],
      Fintype.card κ = m → ∀ (k : κ) (a : κ → K),
      {x : κ → Kˣ | x k = 1 ∧ IsNondegenerateHomogeneousSolution a (fun i ↦ (x i : K)) ∧
        scalarSumHeight (fun i ↦ (x i : K)) < H}.encard ≤
          (↑(∏ j ∈ Ico 3 (m + 1), N j) : ℕ∞) from h _ le_rfl ι rfl k a
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hmle κ _ hm k a
    set S := {x : κ → Kˣ | x k = 1 ∧ IsNondegenerateHomogeneousSolution a (fun i ↦ (x i : K)) ∧
      scalarSumHeight (fun i ↦ (x i : K)) < H}
    by_cases hsmall : m ≤ 2
    · simpa [Ico_eq_empty_of_le (show m + 1 ≤ 3 by omega)] using
        (Set.encard_le_encard (s := S) (t := {x : κ → Kˣ | x k = 1 ∧
          IsNondegenerateHomogeneousSolution a (fun i ↦ (x i : K))})
          (fun _ hx ↦ ⟨hx.1, hx.2.1⟩)).trans (encard_normalized_le_one (hm.trans_le hsmall) k a)
    rcases S.eq_empty_or_nonempty with hS | ⟨x, hx⟩
    · simp [hS]
    have : Nontrivial κ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨C, hC, hne, hcov⟩ := hcover κ (by omega) (hm.trans_le hmle) k a
      (fun i ↦ left_ne_zero_of_mul (hx.2.1.ne_zero i))
    let B := ∏ j ∈ Ico 3 m, N j
    have hcount (c : κ × κ × K) (hc : c ∈ C) :
        {x ∈ S | (x c.1 : K) = c.2.2 * x c.2.1}.encard ≤ (B : ℕ∞) := by
      refine encard_normalized_ratio_fiber_le a H (hne c hc) c.2.2 fun p hkp b ↦ ?_
      have hp : Fintype.card {i : κ // i ≠ p} = m - 1 := by
        rw [Fintype.card_subtype_compl (· = p), Fintype.card_subtype_eq, hm]
      have he : m - 1 + 1 = m := by omega
      simpa only [he, B] using ih (m - 1) (by omega) (by omega) _ hp ⟨k, hkp⟩ b
    have hsub : S ⊆ ⋃ c ∈ C, {x ∈ S | (x c.1 : K) = c.2.2 * x c.2.1} := fun x hx ↦ by
      obtain ⟨c, hc, hr⟩ := hcov x hx.1 hx.2.1 hx.2.2
      exact Set.mem_biUnion hc ⟨hx, hr⟩
    calc S.encard ≤ ∑ c ∈ C, {x ∈ S | (x c.1 : K) = c.2.2 * x c.2.1}.encard :=
          (Set.encard_le_encard hsub).trans (C.set_encard_biUnion_le _)
      _ ≤ ∑ _c ∈ C, (B : ℕ∞) := sum_le_sum hcount
      _ = (C.card : ℕ∞) * B := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (↑(∏ j ∈ Ico 3 (m + 1), N j) : ℕ∞) := by
        rw [prod_Ico_succ_top (by omega), Nat.cast_mul, mul_comm]
        gcongr
        simpa only [hm] using hC

end TauCeti
