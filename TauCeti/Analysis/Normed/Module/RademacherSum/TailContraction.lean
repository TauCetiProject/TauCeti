/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Basic
public import TauCeti.Analysis.Normed.Module.RademacherSum.Levy
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Tail contraction on the sign cube

Multiplying the vectors in a Rademacher sum by numbers in `[0, 1]` increases each upper
tail probability by at most a factor two. Sorting the multipliers and applying Abel's
inequality reduces this assertion to Lévy's maximal inequality.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Theorem 6.6.1.
-/

public section

open Finset

namespace TauCeti

/-- The tail contraction principle on the finite sign cube for nonnegative coefficients.
The estimate is uniform over the number of vectors and over real seminormed spaces. -/
theorem ncard_lt_norm_sum_smul_le_two_mul {ι E : Type*} [Fintype ι]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (a : ι → ℝ) (x : ι → E)
    (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    {ε : ι → ℤˣ | t < ‖∑ i, ε i • (a i • x i)‖}.ncard ≤
      2 * {ε : ι → ℤˣ | t < ‖∑ i, ε i • x i‖}.ncard := by
  classical
  let e := (Fintype.equivFin ι).symm
  let σ := Tuple.sortDesc (a ∘ e)
  let q := σ.trans e
  have hanti : Antitone (a ∘ q) := Tuple.antitone_sortDesc (a ∘ e)
  rw [← ncard_lt_norm_sum_comp_equiv q (fun i => a i • x i),
    ← ncard_lt_norm_sum_comp_equiv q x]
  refine (Set.ncard_le_ncard (t := {ε : Fin (Fintype.card ι) → ℤˣ |
    ∃ k, t < ‖∑ j ∈ Iic k, ε j • x (q j)‖}) ?_).trans
      (ncard_exists_lt_norm_sum_Iic_le (x ∘ q) t)
  intro ε hε
  by_contra h
  simp only [Set.mem_ofPred_eq, not_exists, not_lt] at h
  let n := Fintype.card ι
  let w (i : ℕ) := if hi : i < n then a (q ⟨i, hi⟩) else 0
  let v (i : ℕ) := if hi : i < n then ε ⟨i, hi⟩ • x (q ⟨i, hi⟩) else 0
  have hpref (k : ℕ) (hk : k ≤ n) : ‖∑ j ∈ range k, v j‖ ≤ t := by
    rcases k with _ | k
    · simpa using ht
    · let ik : Fin n := ⟨k, by omega⟩
      have hmap : range (k + 1) = (Iic ik).map Fin.valEmbedding := by
        rw [Fin.map_valEmbedding_Iic]
        ext j
        simp [ik]
      rw [hmap, sum_map]
      simpa [v] using h ik
  have hantiw : AntitoneOn w (Set.Iio n) := by
    intro i hi j hj hij
    simp only [Set.mem_Iio] at hi hj
    simpa [w, hi, hj] using hanti (Fin.mk_le_mk.mpr hij)
  have hw0 : 0 ≤ w (n - 1) := by
    dsimp only [w]
    split <;> simp [ha0]
  have hbound := norm_sum_range_smul_le_of_antitoneOn hpref hantiw hw0
  have hw1 : w 0 ≤ 1 := by
    dsimp only [w]
    split <;> simp [ha1]
  have hsum : (∑ i ∈ range n, w i • v i) =
      ∑ i : Fin n, a (q i) • (ε i • x (q i)) := by
    rw [Finset.sum_fin_eq_sum_range]
    apply sum_congr rfl
    intro i hi
    simp [w, v, mem_range.mp hi]
  rw [hsum] at hbound
  have heq : (∑ i, ε i • (a (q i) • x (q i))) =
      ∑ i, a (q i) • (ε i • x (q i)) :=
    sum_congr rfl fun i _ => smul_comm (ε i) (a (q i)) (x (q i))
  have hh : t * w 0 ≤ t := by nlinarith
  simp only [Set.mem_ofPred_eq, heq] at hε
  exact (not_lt_of_ge (hbound.trans hh)) hε

end TauCeti
