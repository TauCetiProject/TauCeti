/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.GoldenRatio
public import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Ostrowski
public import Mathlib.Data.Nat.Fib.Zeckendorf
public import Mathlib.Data.Finset.Sort

/-!
# Golden-ratio Ostrowski digits and Zeckendorf representations

The place values for the golden ratio are `fib (k + 1)`. Its admissible Ostrowski strings
have zero initial digit, digits at most one, and no adjacent nonzero digits. Thus shifting
the support by one gives precisely the Fibonacci indices in Mathlib's Zeckendorf
representation of the value. In particular, the digits can be recovered from that
representation, including at the repeated place values `q₀ = q₁ = 1`.

The identification uses Mathlib's `Nat.zeckendorf_sum_fib` to recognize the decreasing list
of shifted support indices, rather than reproving uniqueness of Fibonacci expansions.

## References

* M. Mittal and D. Sharma, *On the representation of an integer in Ostrowski and recurrence
  numeration systems*, arXiv:2409.06232, §1 (the golden-ratio specialization).
-/

public section

open Finset
open scoped goldenRatio

namespace TauCeti

variable {b : ℕ →₀ ℕ}

/-- Golden-ratio admissibility means zero initial digit, binary digits, and no adjacent ones. -/
theorem isOstrowskiRep_goldenRatio_iff :
    IsOstrowskiRep φ b ↔ b 0 = 0 ∧ (∀ k, b k ≤ 1) ∧ ∀ k, b (k + 1) = 1 → b k = 0 := by
  rw [isOstrowskiRep_iff Real.goldenRatio_irrational]
  simp only [Real.partQuot_goldenRatio]
  constructor
  · rintro ⟨hzero, hle, hmax⟩
    refine ⟨by omega, ?_, hmax⟩
    intro k
    cases k with
    | zero => omega
    | succ k => exact hle k
  · rintro ⟨hzero, hle, hmax⟩
    exact ⟨by omega, fun k ↦ hle (k + 1), hmax⟩

private theorem isZeckendorfRep_map_support (hb : IsOstrowskiRep φ b) :
    ((b.support.sort (· ≥ ·)).map (· + 1)).IsZeckendorfRep := by
  obtain ⟨hzero, hle, hmax⟩ := isOstrowskiRep_goldenRatio_iff.mp hb
  have hgap : (b.support.sort (· ≥ ·)).Pairwise (fun i j ↦ j + 2 ≤ i) := by
    apply (b.support.sortedGT_sort.pairwise).imp_of_mem
    intro i j hi hj hji
    have hbi : b i ≠ 0 := Finsupp.mem_support_iff.mp ((mem_sort (· ≥ ·)).mp hi)
    have hbj : b j ≠ 0 := Finsupp.mem_support_iff.mp ((mem_sort (· ≥ ·)).mp hj)
    have hnot : i ≠ j + 1 := by
      intro hij
      have : b i = 1 := by
        have := hle i
        omega
      exact hbj (hmax j (hij ▸ this))
    omega
  apply List.Pairwise.isChain
  rw [List.pairwise_append]
  refine ⟨?_, by simp, ?_⟩
  · rw [List.pairwise_map]
    exact hgap.imp (by omega)
  · intro i hi j hj
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hi
    have hk' : b k ≠ 0 := Finsupp.mem_support_iff.mp ((mem_sort (· ≥ ·)).mp hk)
    simp only [List.mem_singleton] at hj
    subst j
    have : k ≠ 0 := by rintro rfl; exact hk' hzero
    omega

/-- The Zeckendorf indices of an admissible golden-ratio string's value are its support
indices shifted by one, listed in decreasing order. -/
theorem IsOstrowskiRep.zeckendorf_weight_goldenRatio (hb : IsOstrowskiRep φ b) :
    (Finsupp.weight (Real.convDen φ) b).zeckendorf =
      (b.support.sort (· ≥ ·)).map (· + 1) := by
  have hsum : (((b.support.sort (· ≥ ·)).map (· + 1)).map Nat.fib).sum =
      Finsupp.weight (Real.convDen φ) b := by
    rw [List.map_map, ((b.support.sort_perm_toList (· ≥ ·)).map _).sum_eq,
      sum_map_toList, Finsupp.weight_apply]
    apply sum_congr rfl
    intro k hk
    have hle := (isOstrowskiRep_goldenRatio_iff.mp hb).2.1 k
    have hne := Finsupp.mem_support_iff.mp hk
    have hk1 : b k = 1 := by omega
    simp [Real.convDen_def, den_convergent_goldenRatio, hk1]
  rw [← hsum]
  exact Nat.zeckendorf_sum_fib (isZeckendorfRep_map_support hb)

/-- An admissible golden-ratio digit is one exactly at a Zeckendorf index shifted down by one,
and is zero elsewhere. -/
theorem IsOstrowskiRep.goldenRatio_apply (hb : IsOstrowskiRep φ b) (k : ℕ) :
    b k = if k + 1 ∈ Nat.zeckendorf (Finsupp.weight (Real.convDen φ) b) then 1 else 0 := by
  rw [hb.zeckendorf_weight_goldenRatio]
  have hmem : k + 1 ∈ (b.support.sort (· ≥ ·)).map (· + 1) ↔ k ∈ b.support := by
    simp
  simp only [hmem]
  split_ifs with hk
  · have := (isOstrowskiRep_goldenRatio_iff.mp hb).2.1 k
    have := Finsupp.mem_support_iff.mp hk
    omega
  · exact Finsupp.notMem_support_iff.mp hk

end TauCeti
