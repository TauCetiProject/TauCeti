/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Combinatorics.SetFamily.LYM
import TauCeti.Data.Nat.Choose.Central

/-!
# The Erdős–Littlewood–Offord inequality

Let `v : ι → R` take values in a linearly ordered ring and have `n` coordinates, each of
absolute value at least `1`. For every `x`, at most `n.choose (n / 2)` of the `2 ^ n` sign
vectors `ε : ι → ℤˣ` put the signed sum `∑ i, εᵢ vᵢ` within distance less than `1` of `x`.
Erdős's proof records, for each sign vector, the coordinates where `εᵢ vᵢ` is positive.
Strictly enlarging this set increases the signed sum by at least `2`, so the recorded sets of
the sign vectors near `x` form an antichain, and Sperner's theorem bounds their number.

If only the coordinates in `J` are known to be large, fixing the other signs reduces to the
first case. At most `2 ^ (n - #J) * (#J).choose (#J / 2)` sign vectors then put the sum near `x`,
a proportion of at most `1 / √(#J + 1)`. This is the anti-concentration input of the
singularity and least-singular-value estimates for random sign matrices.

Signs are elements of `ℤˣ`, as in the Rademacher sums of
`TauCeti.Analysis.Normed.Module.RademacherSum.Basic`.

## Main declarations

* `TauCeti.card_filter_abs_sum_units_smul_sub_lt_one_le_choose`: Erdős's bound.
* `TauCeti.card_filter_abs_sum_units_smul_sub_lt_one_le_two_pow_mul_choose`: the bound when only
  the coordinates in `J` are large.
* `TauCeti.card_filter_abs_sum_units_smul_sub_lt_one_div_two_pow_le_one_div_sqrt`: the
  proportion of sign vectors putting the sum near `x` is at most `1 / √(#J + 1)`.

## References

* P. Erdős, *On a lemma of Littlewood and Offord*, Bull. Amer. Math. Soc. 51 (1945), 898–902.
* T. Tao, *Topics in Random Matrix Theory*, Graduate Studies in Mathematics 132, Amer. Math.
  Soc. (2012), §2.7.
-/

public section

open Finset

namespace TauCeti

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R] [LinearOrder R]
  [IsStrictOrderedRing R]

/-- **Erdős–Littlewood–Offord inequality.** If every coordinate of `v` has absolute value at
least `1`, then for every `x` at most `n.choose (n / 2)` sign vectors `ε : ι → ℤˣ` put
`∑ i, ε i • v i` within distance less than `1` of `x`, where `n` is the cardinality of `ι`. -/
theorem card_filter_abs_sum_units_smul_sub_lt_one_le_choose {v : ι → R} (hv : ∀ i, 1 ≤ |v i|)
    (x : R) :
    #{ε : ι → ℤˣ | |∑ i, ε i • v i - x| < 1} ≤ (Fintype.card ι).choose (Fintype.card ι / 2) := by
  let S (ε : ι → ℤˣ) : Finset ι := {i | ε i • v i = |v i|}
  have hv₀ (i : ι) : v i ≠ 0 := abs_pos.1 (one_pos.trans_le (hv i))
  have hsign (ε : ι → ℤˣ) (i : ι) : ε i • v i = if i ∈ S ε then |v i| else -|v i| := by
    split_ifs with h
    · exact (mem_filter.1 h).2
    · have h' : ε i • v i ≠ |v i| := fun h' ↦ h (mem_filter.2 ⟨mem_univ _, h'⟩)
      have habs : |ε i • v i| = |v i| := by
        rw [Units.smul_def, abs_zsmul, Int.isUnit_iff_abs_eq.1 (ε i).isUnit, one_smul]
      rcases abs_choice (ε i • v i) with h'' | h'' <;> rw [habs] at h''
      · exact absurd h''.symm h'
      · rw [h'', neg_neg]
  have hinj : Function.Injective S := fun ε δ h ↦ funext fun i ↦ by
    have hi : ε i • v i = δ i • v i := by rw [hsign, hsign, h]
    simp only [Units.smul_def, zsmul_eq_mul] at hi
    exact Units.val_injective (Int.cast_injective (α := R) (mul_right_cancel₀ (hv₀ i) hi))
  rw [← card_image_of_injective _ hinj]
  refine IsAntichain.sperner fun A hA B hB hne hsub ↦ ?_
  simp only [coe_image, Set.mem_image, coe_filter, Set.mem_ofPred_eq] at hA hB
  obtain ⟨ε, hε, rfl⟩ := hA
  obtain ⟨δ, hδ, rfl⟩ := hB
  obtain ⟨j, hjδ, hjε⟩ := exists_of_ssubset (ssubset_of_subset_of_ne hsub hne)
  have hgap : 2 ≤ ∑ i, δ i • v i - ∑ i, ε i • v i := by
    rw [← sum_sub_distrib]
    refine le_trans ?_ (single_le_sum (fun i _ ↦ ?_) (mem_univ j))
    · rw [hsign, hsign, ite_eq_left hjδ, ite_eq_right hjε, sub_neg_eq_add, ← one_add_one_eq_two]
      exact add_le_add (hv j) (hv j)
    · rw [hsign, hsign]
      split_ifs with h₁ h₂ h₂
      · simp
      · rw [sub_neg_eq_add]
        exact add_nonneg (abs_nonneg _) (abs_nonneg _)
      · exact absurd (hsub h₂) h₁
      · simp
  rw [abs_lt] at hε hδ
  have hlt := sub_lt_sub hδ.2.2 hε.2.1
  rw [sub_sub_sub_cancel_right, sub_neg_eq_add, one_add_one_eq_two] at hlt
  exact hgap.not_gt hlt

/-- **Erdős–Littlewood–Offord inequality for the coordinates in `J`.** If every coordinate of
`v` in `J` has absolute value at least `1`, then for every `x` at most
`2 ^ (n - #J) * (#J).choose (#J / 2)` sign vectors `ε : ι → ℤˣ` put `∑ i, ε i • v i` within
distance less than `1` of `x`, where `n` is the cardinality of `ι`. -/
theorem card_filter_abs_sum_units_smul_sub_lt_one_le_two_pow_mul_choose {v : ι → R}
    {J : Finset ι} (hv : ∀ i ∈ J, 1 ≤ |v i|) (x : R) :
    #{ε : ι → ℤˣ | |∑ i, ε i • v i - x| < 1} ≤
      2 ^ (Fintype.card ι - #J) * (#J).choose (#J / 2) := by
  have hcard : #(univ : Finset ({i // i ∉ J} → ℤˣ)) = 2 ^ (Fintype.card ι - #J) := by
    rw [card_univ, Fintype.card_fun, Fintype.card_units_int, Fintype.card_subtype_compl,
      Fintype.card_coe]
  rw [← hcard, mul_comm]
  refine card_le_mul_card_image_of_maps_to (f := fun ε (i : {i // i ∉ J}) ↦ ε i)
    (fun _ _ ↦ mem_univ _) _ fun ρ _ ↦ ?_
  let c := ∑ i : {i // i ∉ J}, ρ i • v i
  calc #{ε ∈ ({ε : ι → ℤˣ | |∑ i, ε i • v i - x| < 1} : Finset _) |
        (fun (i : {i // i ∉ J}) ↦ ε i) = ρ}
      ≤ #{σ : {i // i ∈ J} → ℤˣ | |∑ i, σ i • v i - (x - c)| < 1} := by
        refine card_le_card_of_injOn (fun ε (i : {i // i ∈ J}) ↦ ε i) (fun ε hε ↦ ?_)
          fun ε hε δ hδ h ↦ ?_
        · simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hε ⊢
          obtain ⟨hε, rfl⟩ := hε
          rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ J)] at hε
          rw [sub_sub_eq_add_sub]
          convert hε
        · simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hε hδ
          exact (Equiv.piEquivPiSubtypeProd (· ∈ J) fun _ ↦ ℤˣ).injective
            (Prod.ext h (hε.2.trans hδ.2.symm))
    _ ≤ (Fintype.card {i // i ∈ J}).choose (Fintype.card {i // i ∈ J} / 2) :=
        card_filter_abs_sum_units_smul_sub_lt_one_le_choose
          (fun (i : {i // i ∈ J}) ↦ hv i i.property) _
    _ = (#J).choose (#J / 2) := by rw [Fintype.card_coe]

/-- **Erdős–Littlewood–Offord inequality, proportion form.** If every coordinate of `v` in `J`
has absolute value at least `1`, then for every `x` the proportion of sign vectors
`ε : ι → ℤˣ` putting `∑ i, ε i • v i` within distance less than `1` of `x` is at most
`1 / √(#J + 1)`. -/
theorem card_filter_abs_sum_units_smul_sub_lt_one_div_two_pow_le_one_div_sqrt {v : ι → R}
    {J : Finset ι} (hv : ∀ i ∈ J, 1 ≤ |v i|) (x : R) :
    (#{ε : ι → ℤˣ | |∑ i, ε i • v i - x| < 1} : ℝ) / 2 ^ Fintype.card ι ≤
      1 / √(#J + 1) := by
  have hcount : (#{ε : ι → ℤˣ | |∑ i, ε i • v i - x| < 1} : ℝ) ≤
      2 ^ (Fintype.card ι - #J) * (#J).choose (#J / 2) := by
    exact_mod_cast card_filter_abs_sum_units_smul_sub_lt_one_le_two_pow_mul_choose hv x
  have hpow : (2 : ℝ) ^ Fintype.card ι = 2 ^ (Fintype.card ι - #J) * 2 ^ #J := by
    rw [← pow_add, Nat.sub_add_cancel (card_le_univ J)]
  calc _ ≤ (2 ^ (Fintype.card ι - #J) * (#J).choose (#J / 2) : ℝ) / 2 ^ Fintype.card ι := by
        gcongr
    _ = ((#J).choose (#J / 2) : ℝ) / 2 ^ #J := by
        rw [hpow, mul_div_mul_left _ _ (by positivity)]
    _ ≤ 1 / √(#J + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        exact Nat.choose_middle_mul_sqrt_le_two_pow _

end TauCeti
