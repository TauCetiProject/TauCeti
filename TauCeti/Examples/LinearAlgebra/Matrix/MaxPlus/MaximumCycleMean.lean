/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.LinearAlgebra.Matrix.MaxPlus.Cyclicity
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# The cycle means of a two-vertex matrix

The matrix `vanDerWoudeOlsder = [[0, 1], [1, ε]]` has a loop of weight `0` at the first vertex and
a two-cycle of weight `2`. A closed walk of finite weight never stays at the second vertex, and it
weighs twice the number of its visits there. So a closed walk of length `L` has mean `2 * m / L`,
where `m` is the number of these visits, and every `m` with `2 * m ≤ L` occurs.

* The cycle means are exactly the rational numbers between `0` and `1`
  (`cycleMeans_vanDerWoudeOlsder`): `Matrix.cycleMeans` allows repeated vertices, and the set of
  cycle means of a finite matrix can be infinite.
* The closed walks of length at most `4` have the means `0`, `1 / 2`, `2 / 3` and `1`
  (`ofPred_length_le_four_cycleWeight_vanDerWoudeOlsder_eq`).
* The cycles without repeated vertices have only the means `0` and `1`
  (`ofPred_injective_cycleWeight_vanDerWoudeOlsder_eq`). The greatest mean is the same, as
  `Matrix.exists_isGreatest_cycleMeans` predicts.

## References

* J. van der Woude and G. J. Olsder, On a proof of the general version of the spectral theorem in
  max-plus algebra, *Proceedings of the 44th IEEE Conference on Decision and Control*, 2005,
  Example 4.1, p. 7805, [doi:10.1109/CDC.2005.1583423](https://doi.org/10.1109/CDC.2005.1583423).
-/

public section

open Matrix Finset

namespace TauCeti.MaxPlus.Examples

/-- A closed walk in `vanDerWoudeOlsder` that never stays at the vertex `1` weighs twice the number
of its visits to `1`: each visit uses one arc into `1` and one arc out of it, both of weight `1`. -/
theorem cycleWeight_vanDerWoudeOlsder {k : ℕ} {c : Fin (k + 1) → Fin 2}
    (hc : ∀ t, ¬(c t = 1 ∧ c (t + 1) = 1)) :
    vanDerWoudeOlsder.cycleWeight c = ((2 * #{t | c t = 1} : ℕ) : ℝ) := by
  have hentry (t : Fin (k + 1)) : vanDerWoudeOlsder (c t) (c (t + 1)) =
      (((if c t = 1 then 1 else 0) + (if c (t + 1) = 1 then 1 else 0) : ℝ) : WithBot ℝ) := by
    have ht := hc t
    generalize c t = i at *
    generalize c (t + 1) = j at *
    fin_cases i <;> fin_cases j <;> simp_all [vanDerWoudeOlsder_def]
  have hshift : ∑ t, (if c (t + 1) = 1 then 1 else 0 : ℝ) = ∑ t, if c t = 1 then 1 else 0 :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin (k + 1))) fun t ↦ if c t = 1 then (1 : ℝ) else 0
  rw [cycleWeight_def, sum_congr rfl fun t _ ↦ hentry t, ← WithBot.coe_sum, sum_add_distrib,
    hshift, sum_boole, ← two_mul, Nat.cast_mul, Nat.cast_ofNat]

/-- A closed walk of finite weight in `vanDerWoudeOlsder` never stays at the vertex `1`. -/
private theorem not_eq_one_and_of_cycleWeight_vanDerWoudeOlsder_ne_bot {k : ℕ}
    {c : Fin (k + 1) → Fin 2} (hc : vanDerWoudeOlsder.cycleWeight c ≠ ⊥) (t : Fin (k + 1)) :
    ¬(c t = 1 ∧ c (t + 1) = 1) := fun ⟨h, h'⟩ ↦
  (cycleWeight_ne_bot_iff _ c).mp hc t (by simp [h, h', vanDerWoudeOlsder_def])

/-- The means of the closed walks of length `k + 1` in `vanDerWoudeOlsder` are the numbers
`2 * m / (k + 1)` with `2 * m ≤ k + 1`, where `m` counts the visits to the vertex `1`. -/
theorem exists_cycleWeight_vanDerWoudeOlsder_eq_nsmul_iff {k : ℕ} {μ : ℝ} :
    (∃ c : Fin (k + 1) → Fin 2, vanDerWoudeOlsder.cycleWeight c = ↑((k + 1) • μ)) ↔
      ∃ m : ℕ, 2 * m ≤ k + 1 ∧ μ = 2 * m / (k + 1) := by
  have hmean (m : ℕ) : ((2 * m : ℕ) : ℝ) = (k + 1) • μ ↔ μ = 2 * m / (k + 1) := by
    rw [eq_div_iff (by positivity), nsmul_eq_mul, mul_comm μ]
    push_cast
    exact eq_comm
  constructor
  · rintro ⟨c, hμ⟩
    have hc := not_eq_one_and_of_cycleWeight_vanDerWoudeOlsder_ne_bot (hμ ▸ WithBot.coe_ne_bot)
    rw [cycleWeight_vanDerWoudeOlsder hc, WithBot.coe_inj, hmean] at hμ
    refine ⟨_, ?_, hμ⟩
    -- The visits to `1` and their successors are disjoint sets of times of the same size.
    have hdisj : Disjoint ({t | c t = 1} : Finset (Fin (k + 1)))
        (({t | c t = 1} : Finset (Fin (k + 1))).map (Equiv.addRight 1).symm.toEmbedding) := by
      refine disjoint_left.mpr fun t ht ht' ↦ hc t ⟨by simpa using ht, ?_⟩
      simpa [mem_map_equiv] using ht'
    have hunion := card_le_univ (Finset.disjUnion _ _ hdisj)
    rwa [card_disjUnion, card_map, Fintype.card_fin, ← two_mul] at hunion
  · rintro ⟨m, hm, hμ⟩
    -- Visit `1` at the first `m` odd times.
    let c : Fin (k + 1) → Fin 2 := fun t ↦ if t.val % 2 = 1 ∧ t.val < 2 * m then 1 else 0
    have hc1 (t : Fin (k + 1)) : c t = 1 ↔ t.val % 2 = 1 ∧ t.val < 2 * m := by simp [c]
    have hcard : #{t | c t = 1} = m := by
      simp_rw [hc1]
      refine (card_bij (s := range m) (fun i hi ↦ ⟨2 * i + 1, by grind⟩) ?_ ?_ ?_).symm.trans
        (card_range m)
      · grind
      · grind
      · exact fun t ht ↦ ⟨t.val / 2, by grind, by ext; grind⟩
    refine ⟨c, ?_⟩
    rw [cycleWeight_vanDerWoudeOlsder (fun t ↦ ?_), hcard, WithBot.coe_inj, hmean]
    · exact hμ
    · rw [hc1, hc1, Fin.val_add_one]
      split_ifs <;> grind

/-- **The cycle means of `vanDerWoudeOlsder`** are the rational numbers between `0` and `1`. -/
theorem cycleMeans_vanDerWoudeOlsder :
    vanDerWoudeOlsder.cycleMeans = (fun q : ℚ ↦ (q : ℝ)) '' Set.Icc 0 1 := by
  ext μ
  simp only [mem_cycleMeans_iff, exists_cycleWeight_vanDerWoudeOlsder_eq_nsmul_iff, Set.mem_image,
    Set.mem_Icc]
  constructor
  · rintro ⟨k, m, hm, rfl⟩
    refine ⟨2 * m / (k + 1), ⟨by positivity, ?_⟩, by push_cast; rfl⟩
    rw [div_le_one (by positivity)]
    exact_mod_cast hm
  · rintro ⟨q, ⟨h0, h1⟩, rfl⟩
    -- A closed walk of length `2 * q.den` with `q.num` visits to `1`.
    lift q to ℚ≥0 using h0
    have hden := q.den_pos
    have hnum : q.num ≤ q.den := by
      rw [← NNRat.num_div_den q] at h1
      exact_mod_cast (div_le_one (by positivity)).mp h1
    refine ⟨2 * q.den - 1, q.num, by omega, ?_⟩
    rw [Nat.cast_sub (by omega)]
    push_cast
    rw [sub_add_cancel, mul_div_mul_left _ _ two_ne_zero]
    exact NNRat.cast_def q

/-- The closed walks of length at most `4` in `vanDerWoudeOlsder` have the means `0`, `1 / 2`,
`2 / 3` and `1`. -/
theorem ofPred_length_le_four_cycleWeight_vanDerWoudeOlsder_eq :
    {μ : ℝ | ∃ k, k + 1 ≤ 4 ∧ ∃ c : Fin (k + 1) → Fin 2,
      vanDerWoudeOlsder.cycleWeight c = ↑((k + 1) • μ)} = {0, 1 / 2, 2 / 3, 1} := by
  ext μ
  simp only [exists_cycleWeight_vanDerWoudeOlsder_eq_nsmul_iff, Set.mem_ofPred_eq,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, hk, m, hm, rfl⟩
    have hk3 : k ≤ 3 := by omega
    have hm2 : m ≤ 2 := by omega
    interval_cases k <;> interval_cases m <;> first | omega | norm_num
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by norm_num, 0, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, 1, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, 1, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, 1, by norm_num, by norm_num⟩

/-- The cycles without repeated vertices in `vanDerWoudeOlsder` have the means `0` and `1` only. -/
theorem ofPred_injective_cycleWeight_vanDerWoudeOlsder_eq :
    {μ : ℝ | ∃ k, ∃ c : Fin (k + 1) → Fin 2, Function.Injective c ∧
      vanDerWoudeOlsder.cycleWeight c = ↑((k + 1) • μ)} = {0, 1} := by
  ext μ
  constructor
  · rintro ⟨k, c, hinj, hc⟩
    have hk : k ≤ 1 := by simpa using Fintype.card_le_of_injective c hinj
    obtain ⟨m, hm, rfl⟩ := exists_cycleWeight_vanDerWoudeOlsder_eq_nsmul_iff.mp ⟨c, hc⟩
    have hm1 : m ≤ 1 := by omega
    interval_cases k <;> interval_cases m <;> first | omega | norm_num
  · rintro (rfl | rfl)
    · exact ⟨0, fun _ ↦ 0, fun s t _ ↦ Subsingleton.elim (α := Fin 1) s t, by
        simp [vanDerWoudeOlsder_def]⟩
    · exact ⟨1, id, Function.injective_id, by
        norm_num [cycleWeight_def, Fin.sum_univ_succ, vanDerWoudeOlsder_def]⟩

end TauCeti.MaxPlus.Examples
