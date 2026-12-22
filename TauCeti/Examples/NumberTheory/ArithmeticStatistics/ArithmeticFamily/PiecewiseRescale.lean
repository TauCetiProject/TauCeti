/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticStatistics.ArithmeticFamily.PiecewiseRescale

/-!
# Example of piecewise rescaling

Order `ℕ` by size, and reorder it by doubling the height of every odd number. The even and the
odd numbers each make up half of `ℕ` up to `X`, and for the new height the odd numbers count
with weight `2⁻¹`, so the even numbers have density `(1/2) / (1/2 + 1/4) = 2/3` for the new
height.
-/

public section

open Set Filter Topology TauCeti TauCeti.ArithmeticFamily

namespace TauCeti.Examples.PiecewiseRescale

/-- The natural numbers ordered by size. -/
private noncomputable abbrev natFamily : ArithmeticFamily ℕ :=
  @ofNat ℕ id ⟨fun b ↦ finite_Iic b⟩

/-- The height `n` on even and `2 * n` on odd natural numbers. -/
def doubleOdd (n : ℕ) : ℕ := if Even n then n else 2 * n

instance : Northcott doubleOdd :=
  ⟨fun b ↦ (finite_Iic b).subset fun n hn ↦ by
    simp only [doubleOdd, mem_ofPred_eq] at hn
    split_ifs at hn <;> simp only [mem_Iic] <;> omega⟩

/-- There are `⌊X⌋₊ + 1` natural numbers of size at most `X ≥ 0`. -/
private theorem count_natFamily_univ {X : ℝ} (hX : 0 ≤ X) :
    natFamily.count univ X = ⌊X⌋₊ + 1 := by
  rw [count_eq_ncard, ← Nat.card_Iic, ← Set.ncard_coe_finset, Finset.coe_Iic]
  congr 1
  ext n
  simp [Nat.le_floor_iff hX]

/-- The even numbers of size at most `X` are the doubles of the numbers of size at most `X / 2`. -/
private theorem count_natFamily_even (X : ℝ) :
    natFamily.count {n | Even n} X = natFamily.count univ (X / 2) := by
  rw [count_eq_ncard, count_eq_ncard, eq_comm,
    ← Set.ncard_image_of_injective _ (mul_right_injective₀ (two_ne_zero (α := ℕ)))]
  congr 1
  ext n
  simp only [mem_ofPred_eq, mem_image, mem_univ, true_and, height_ofNat, id_eq]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨even_two_mul k, by push_cast; linarith⟩
  · rintro ⟨⟨k, rfl⟩, hk⟩
    exact ⟨k, by push_cast at hk ⊢; linarith, by ring⟩

/-- The natural numbers of size at most `X` make up `X + O(1)`. -/
private theorem tendsto_count_natFamily_univ :
    Tendsto (fun X ↦ (natFamily.count univ X : ℝ) / X ^ (1 : ℝ)) atTop (𝓝 1) := by
  have h : Tendsto (fun X : ℝ ↦ (⌊X⌋₊ : ℝ) / X + 1 / X) atTop (𝓝 1) := by
    simpa using tendsto_nat_floor_div_atTop.add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with X hX
  rw [count_natFamily_univ hX, Real.rpow_one]
  push_cast
  ring

/-- Half of the natural numbers of size at most `X` are even. -/
private theorem tendsto_count_natFamily_even :
    Tendsto (fun X ↦ (natFamily.count {n | Even n} X : ℝ) / X ^ (1 : ℝ)) atTop (𝓝 (1 / 2)) := by
  refine ((tendsto_count_natFamily_univ.comp (tendsto_id.atTop_div_const two_pos)).div_const
    2).congr fun X ↦ ?_
  simp only [Function.comp_apply, id_eq, count_natFamily_even, Real.rpow_one]
  ring

/-- Half of the natural numbers of size at most `X` are odd. -/
private theorem tendsto_count_natFamily_odd :
    Tendsto (fun X ↦ (natFamily.count {n | Odd n} X : ℝ) / X ^ (1 : ℝ)) atTop (𝓝 (1 / 2)) := by
  have hodd : {n : ℕ | Odd n} = univ \ {n | Even n} := by
    ext n
    simp [Nat.not_even_iff_odd]
  have h := tendsto_count_natFamily_univ.sub tendsto_count_natFamily_even
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  refine h.congr fun X ↦ ?_
  rw [hodd, ← natFamily.count_inter_add_count_sdiff univ {n | Even n} X, univ_inter]
  push_cast
  ring

/-- Doubling the height of the odd numbers gives the even numbers density `2 / 3`. -/
theorem hasDensity_even_ofNat_doubleOdd :
    (ofNat doubleOdd).HasDensity {n | Even n} univ (2 / 3) := by
  have hdisj : Disjoint {n : ℕ | Even n} {n | Odd n} :=
    Set.disjoint_left.mpr fun n he ho ↦ Nat.not_even_iff_odd.mpr ho he
  have h := natFamily.hasDensity_iUnion_of_eqOn (ofNat doubleOdd)
    (T := ![{n | Even n}, {n | Odd n}]) (c := ![1, 2]) (a := ![1 / 2, 1 / 2]) (d := ![1, 0])
    (κ := 1) (A := {n | Even n}) ?_ ?_ ?_ ?_ ⟨0, by norm_num⟩ ?_
  · have hU : ⋃ j, ![{n : ℕ | Even n}, {n | Odd n}] j = univ := by
      ext n
      simp [Fin.exists_fin_two, Nat.even_or_odd]
    rw [hU] at h
    convert h using 1
    simp [Fin.sum_univ_two, Real.rpow_neg_one]
    norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Function.onFun, hdisj.symm]
  · intro j
    fin_cases j <;> norm_num
  · intro j n hn
    fin_cases j <;> simp_all [doubleOdd, Nat.not_even_iff_odd]
  · intro j
    fin_cases j
    · exact tendsto_count_natFamily_even
    · exact tendsto_count_natFamily_odd
  · intro j
    fin_cases j
    · exact hasDensity_self ⟨0, Even.zero⟩
    · rw [← hasDensity_inter_self_right_iff]
      simpa [hdisj.inter_eq] using hasDensity_empty _

end TauCeti.Examples.PiecewiseRescale
