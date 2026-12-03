/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Ostrowski.Basic

/-!
# Existence and uniqueness of Ostrowski representations

Every natural number has a unique admissible digit string in the convergent denominators of
an irrational real number. Its value is evaluated by Mathlib's `Finsupp.weight`.

The bounded existence theorem constructs a representation of every `N < ξ.convDen k` by
successively dividing by the preceding denominator. Uniqueness follows by recovering the last
digit of a partial sum as its quotient by the corresponding denominator. Uniqueness and the
bounded existence theorem also hold for rational inputs; irrationality is needed only to
ensure that the denominators are unbounded.

## References

* J.-P. Allouche and J. Shallit, *Automatic Sequences*, Theorem 3.9.1, as quoted in
  M. Mittal and D. Sharma, *On the representation of an integer in Ostrowski and recurrence
  numeration systems*, arXiv:2409.06232, §1.
* H. Niederreiter, *Random Number Generation and Quasi-Monte Carlo Methods*, Theorem 3.3:
  the greedy decomposition in convergent denominators.
-/

public section

namespace TauCeti

open Finset

variable {ξ : ℝ} {b c : ℕ →₀ ℕ}

/-- The highest digit of a partial sum is its quotient by the highest place value. -/
theorem IsOstrowskiRep.sum_range_div (hb : IsOstrowskiRep ξ b) (k : ℕ) :
    (∑ j ∈ range (k + 1), b j * ξ.convDen j) / ξ.convDen k = b k := by
  rw [sum_range_succ, Nat.add_mul_div_right _ _ (ξ.convDen_pos k),
    Nat.div_eq_of_lt (hb.sum_range_lt k), zero_add]

/-- If all higher digits vanish, division of the value recovers the last digit. -/
theorem IsOstrowskiRep.apply_eq_weight_div (hb : IsOstrowskiRep ξ b) {k : ℕ}
    (hs : b.support ⊆ range (k + 1)) : b k = Finsupp.weight ξ.convDen b / ξ.convDen k := by
  rw [Finsupp.weight_apply, Finsupp.sum_of_support_subset b hs
    (fun j d ↦ d • ξ.convDen j) (by simp)]
  simpa only [smul_eq_mul] using (hb.sum_range_div k).symm

/-- Adjoin a highest digit provided the resulting value is below the next place value. -/
theorem IsOstrowskiRep.add_single (hb : IsOstrowskiRep ξ b) {k d : ℕ}
    (hlt : Finsupp.weight ξ.convDen b + d * ξ.convDen k < ξ.convDen (k + 1)) :
    IsOstrowskiRep ξ (b + Finsupp.single k d) := by
  have hs : b.support ⊆ range (k + 1) :=
    (hb.support_subset_range_iff (k + 1)).mpr (by omega)
  have hsupport : (b + Finsupp.single k d).support ⊆ range (k + 1) :=
    Finsupp.support_add.trans (union_subset hs
      (Finsupp.support_single_subset.trans (singleton_subset_iff.mpr (mem_range.mpr (by omega)))))
  rw [isOstrowskiRep_def]
  intro j
  by_cases hj : j < k
  · convert hb.sum_range_lt (j + 1) using 1
    apply sum_congr rfl
    intro i hi
    have hik : i ≠ k := by have := mem_range.mp hi; omega
    simp [hik]
  · have hkj : k + 1 ≤ j + 1 := by omega
    have hs' := hsupport.trans (range_mono hkj)
    have heq := Finsupp.sum_of_support_subset (b + Finsupp.single k d) hs'
      (fun i a ↦ a • ξ.convDen i) (by simp)
    have hmono : ξ.convDen (k + 1) ≤ ξ.convDen (j + 1) := by
      simpa only [Real.convDen_def] using Real.monotone_den_convergent ξ hkj
    rw [← Finsupp.weight_apply] at heq
    have hw : Finsupp.weight ξ.convDen (b + Finsupp.single k d) < ξ.convDen (j + 1) := by
      simpa only [map_add, Finsupp.weight_single, smul_eq_mul] using hlt.trans_le hmono
    simpa only [smul_eq_mul] using heq ▸ hw

/-- Every natural number below a convergent denominator has an admissible representation. -/
theorem exists_isOstrowskiRep_of_lt_convDen (ξ : ℝ) (k N : ℕ) (hN : N < ξ.convDen k) :
    ∃ b : ℕ →₀ ℕ, IsOstrowskiRep ξ b ∧ Finsupp.weight ξ.convDen b = N := by
  induction k generalizing N with
  | zero =>
    have : N = 0 := by simpa using hN
    subst N
    exact ⟨0, isOstrowskiRep_zero ξ, map_zero _⟩
  | succ k ih =>
    obtain ⟨b, hb, hvalue⟩ := ih (N % ξ.convDen k) (Nat.mod_lt _ (ξ.convDen_pos k))
    have hsplit : Finsupp.weight ξ.convDen b + (N / ξ.convDen k) * ξ.convDen k = N := by
      rw [hvalue, Nat.mul_comm, Nat.mod_add_div]
    refine ⟨b + Finsupp.single k (N / ξ.convDen k), hb.add_single (by omega), ?_⟩
    simpa only [map_add, Finsupp.weight_single, smul_eq_mul] using hsplit

private theorem eq_on_range_of_sum_eq (hb : IsOstrowskiRep ξ b) (hc : IsOstrowskiRep ξ c)
    (n : ℕ) (h : ∑ j ∈ range n, b j * ξ.convDen j = ∑ j ∈ range n, c j * ξ.convDen j) :
    ∀ j < n, b j = c j := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hn : b n = c n := by rw [← hb.sum_range_div n, ← hc.sum_range_div n, h]
    rw [sum_range_succ, sum_range_succ, hn] at h
    have hprev := ih (Nat.add_right_cancel h)
    intro j hj
    by_cases hjn : j < n
    · exact hprev j hjn
    · have : j = n := by omega
      simpa [this] using hn

/-- Admissible digit strings with the same value coincide, even for rational inputs. -/
theorem IsOstrowskiRep.eq_of_weight_eq (hb : IsOstrowskiRep ξ b)
    (hc : IsOstrowskiRep ξ c) (h : Finsupp.weight ξ.convDen b = Finsupp.weight ξ.convDen c) :
    b = c := by
  obtain ⟨n, hn⟩ := exists_nat_subset_range (b.support ∪ c.support)
  have hbsub := union_subset_iff.mp hn |>.1
  have hcsub := union_subset_iff.mp hn |>.2
  rw [Finsupp.weight_apply, Finsupp.sum_of_support_subset b hbsub
    (fun j d ↦ d • ξ.convDen j) (by simp), Finsupp.weight_apply,
    Finsupp.sum_of_support_subset c hcsub (fun j d ↦ d • ξ.convDen j) (by simp)] at h
  simp only [smul_eq_mul] at h
  ext j
  by_cases hj : j < n
  · exact eq_on_range_of_sum_eq hb hc n h j hj
  · rw [Finsupp.notMem_support_iff.mp (fun hmem ↦ hj (mem_range.mp (hbsub hmem))),
      Finsupp.notMem_support_iff.mp (fun hmem ↦ hj (mem_range.mp (hcsub hmem)))]

/-- Every natural number has exactly one Ostrowski representation for an irrational base. -/
theorem existsUnique_isOstrowskiRep {ξ : ℝ} (hξ : Irrational ξ) (N : ℕ) :
    ∃! b : ℕ →₀ ℕ, IsOstrowskiRep ξ b ∧ Finsupp.weight ξ.convDen b = N := by
  obtain ⟨k, hk⟩ := ((Real.tendsto_den_convergent hξ).eventually_gt_atTop N).exists
  obtain ⟨b, hb, hvalue⟩ := exists_isOstrowskiRep_of_lt_convDen ξ k N
    (by simpa only [Real.convDen_def] using hk)
  exact ⟨b, ⟨hb, hvalue⟩, fun c ⟨hc, hcvalue⟩ ↦ hc.eq_of_weight_eq hb (hcvalue.trans hvalue.symm)⟩

end TauCeti
