/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.Order.NestedOrDisjoint
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Log
import TauCeti.Algebra.BigOperators.Finset.WeightedCauchySchwarz

/-!
# Laminar families whose weights halve

Give the elements of a finite set `U` nonnegative weights, and let `𝓛` be a laminar family of
subsets of `U`: any two members are nested or disjoint. Suppose that every member has weight at
least `a > 0`, and that a member properly contained in another has at most half of its weight.
Then `𝓛` has at most `2 * W / a` members, where `W` is the weight of `U`, and the sum of `√#D` over
the members `D` is at most `(2 + √2) * √(#U * W / a)`.

Such families arise when a finite set is split again and again into pieces of at most half the
weight, until every piece is light. If splitting a piece `S` costs at most `β * √#S + γ`, where
`β, γ ≥ 0`, the two counts bound the total cost by
`(2 + √2) * β * √(#U * W / a) + 2 * γ * W / a`. This is the form in which separator theorems for
graphs are iterated.

## Main results

* `Set.Pairwise.card_le_of_nestedOrDisjoint`: the bound on the number of members.
* `Set.Pairwise.sum_sqrt_card_le_of_nestedOrDisjoint`: the bound on the sum of the square roots
  of the sizes.
* `TauCeti.le_of_forall_exists_split`: the bound on the total cost of repeated splitting.
-/

public section

open Finset

namespace TauCeti

variable {α : Type*} {U : Finset α} {𝓛 : Finset (Finset α)} {μ : α → ℝ} {a : ℝ}

/-! ### The two counts -/

/-- The level of a set `D` of weight at least `a`: the natural number `n` for which the weight is at
least `2 ^ n * a` and less than `2 ^ (n + 1) * a`. -/
private noncomputable def level (μ : α → ℝ) (a : ℝ) (D : Finset α) : ℕ :=
  Nat.log 2 ⌊(∑ x ∈ D, μ x) / a⌋₊

private theorem two_pow_level_mul_le (ha : 0 < a) {D : Finset α} (hD : a ≤ ∑ x ∈ D, μ x) :
    2 ^ level μ a D * a ≤ ∑ x ∈ D, μ x := by
  have h1 : 1 ≤ (∑ x ∈ D, μ x) / a := (one_le_div ha).mpr hD
  have h := Nat.pow_log_le_self 2 (Nat.floor_pos.mpr h1).ne'
  rw [← le_div_iff₀ ha]
  exact (by exact_mod_cast h : (2 : ℝ) ^ level μ a D ≤ _).trans (Nat.floor_le (by linarith))

private theorem lt_two_pow_level_succ_mul (ha : 0 < a) (D : Finset α) :
    ∑ x ∈ D, μ x < 2 ^ (level μ a D + 1) * a := by
  have h := Nat.lt_pow_succ_log_self one_lt_two ⌊(∑ x ∈ D, μ x) / a⌋₊
  rw [← div_lt_iff₀ ha]
  exact (Nat.floor_lt' (by positivity)).mp h |>.trans_eq (by simp [level])

/-- The members of one level are pairwise disjoint. -/
private theorem pairwiseDisjoint_filter_level
    (h𝓛 : (𝓛 : Set (Finset α)).Pairwise NestedOrDisjoint) (ha : 0 < a)
    (hμa : ∀ D ∈ 𝓛, a ≤ ∑ x ∈ D, μ x)
    (hhalf : ∀ D ∈ 𝓛, ∀ D' ∈ 𝓛, D ⊂ D' → 2 * ∑ x ∈ D, μ x ≤ ∑ x ∈ D', μ x) (n : ℕ) :
    (({D ∈ 𝓛 | level μ a D = n} : Finset (Finset α)) : Set (Finset α)).PairwiseDisjoint id := by
  have key {D D' : Finset α} (hD : D ∈ 𝓛) (hD' : D' ∈ 𝓛) (h : level μ a D = level μ a D')
      (hne : D ≠ D') : ¬D ⊆ D' := fun hsub ↦ by
    have h1 := hhalf D hD D' hD' (hsub.ssubset_of_ne hne)
    have h2 := two_pow_level_mul_le ha (hμa D hD)
    have h3 := lt_two_pow_level_succ_mul (μ := μ) ha D'
    rw [← h, pow_succ] at h3
    linarith
  intro D hD D' hD' hne
  obtain ⟨hD, hDn⟩ := mem_filter.mp hD
  obtain ⟨hD', hDn'⟩ := mem_filter.mp hD'
  rcases nestedOrDisjoint_def.mp (h𝓛 hD hD' hne) with h | h | h
  · exact absurd h (key hD hD' (hDn.trans hDn'.symm) hne)
  · exact absurd h (key hD' hD (hDn'.trans hDn.symm) hne.symm)
  · exact h

/-- The number of members of level `n`. -/
private theorem card_filter_level_le (h𝓛 : (𝓛 : Set (Finset α)).Pairwise NestedOrDisjoint)
    (hU : ∀ D ∈ 𝓛, D ⊆ U) (hμ : ∀ x ∈ U, 0 ≤ μ x) (ha : 0 < a)
    (hμa : ∀ D ∈ 𝓛, a ≤ ∑ x ∈ D, μ x)
    (hhalf : ∀ D ∈ 𝓛, ∀ D' ∈ 𝓛, D ⊂ D' → 2 * ∑ x ∈ D, μ x ≤ ∑ x ∈ D', μ x) (n : ℕ) :
    (#{D ∈ 𝓛 | level μ a D = n} : ℝ) ≤ (∑ x ∈ U, μ x) / a * (1 / 2) ^ n := by
  classical
  have hdisj := pairwiseDisjoint_filter_level h𝓛 ha hμa hhalf n
  have h : (#{D ∈ 𝓛 | level μ a D = n} : ℝ) * (2 ^ n * a) ≤ ∑ x ∈ U, μ x := by
    rw [← nsmul_eq_mul]
    calc _ ≤ ∑ D ∈ 𝓛 with level μ a D = n, ∑ x ∈ D, μ x :=
          card_nsmul_le_sum _ _ _ fun D hD ↦ by
            obtain ⟨hD𝓛, rfl⟩ := mem_filter.mp hD
            exact two_pow_level_mul_le ha (hμa D hD𝓛)
      _ = ∑ x ∈ ({D ∈ 𝓛 | level μ a D = n}).biUnion id, μ x :=
          (sum_biUnion hdisj).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
          (biUnion_subset.mpr fun D hD ↦ hU D (mem_filter.mp hD).1) fun x hx _ ↦ hμ x hx
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity)]
  linarith

/-- **The number of members of a laminar family.** Let `𝓛` be a laminar family of subsets of a
finite set `U` with nonnegative weights. If every member has weight at least `a > 0`, and a member
properly contained in another has at most half of its weight, then the number of members is at most
twice the weight of `U` divided by `a`. -/
theorem _root_.Set.Pairwise.card_le_of_nestedOrDisjoint
    (h𝓛 : (𝓛 : Set (Finset α)).Pairwise NestedOrDisjoint)
    (hU : ∀ D ∈ 𝓛, D ⊆ U) (hμ : ∀ x ∈ U, 0 ≤ μ x) (ha : 0 < a)
    (hμa : ∀ D ∈ 𝓛, a ≤ ∑ x ∈ D, μ x)
    (hhalf : ∀ D ∈ 𝓛, ∀ D' ∈ 𝓛, D ⊂ D' → 2 * ∑ x ∈ D, μ x ≤ ∑ x ∈ D', μ x) :
    (#𝓛 : ℝ) ≤ 2 * (∑ x ∈ U, μ x) / a := by
  have hW : 0 ≤ (∑ x ∈ U, μ x) / a := div_nonneg (sum_nonneg hμ) ha.le
  calc (#𝓛 : ℝ) = ∑ n ∈ 𝓛.image (level μ a), (#{D ∈ 𝓛 | level μ a D = n} : ℝ) := by
        exact_mod_cast card_eq_sum_card_image (level μ a) 𝓛
    _ ≤ ∑ n ∈ 𝓛.image (level μ a), (∑ x ∈ U, μ x) / a * (1 / 2) ^ n :=
        sum_le_sum fun n _ ↦ card_filter_level_le h𝓛 hU hμ ha hμa hhalf n
    _ ≤ (∑ x ∈ U, μ x) / a * 2 := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left
          (sum_le_hasSum _ (fun _ _ ↦ by positivity) hasSum_geometric_two) hW
    _ = _ := by ring

/-- **The sizes of the members of a laminar family.** Let `𝓛` be a laminar family of subsets of a
finite set `U` with nonnegative weights. If every member has weight at least `a > 0`, and a member
properly contained in another has at most half of its weight, then the sum of the square roots of
the sizes of the members is at most `(2 + √2) * √(#U * W / a)`, where `W` is the weight of `U`. -/
theorem _root_.Set.Pairwise.sum_sqrt_card_le_of_nestedOrDisjoint
    (h𝓛 : (𝓛 : Set (Finset α)).Pairwise NestedOrDisjoint)
    (hU : ∀ D ∈ 𝓛, D ⊆ U) (hμ : ∀ x ∈ U, 0 ≤ μ x) (ha : 0 < a)
    (hμa : ∀ D ∈ 𝓛, a ≤ ∑ x ∈ D, μ x)
    (hhalf : ∀ D ∈ 𝓛, ∀ D' ∈ 𝓛, D ⊂ D' → 2 * ∑ x ∈ D, μ x ≤ ∑ x ∈ D', μ x) :
    ∑ D ∈ 𝓛, √(#D) ≤ (2 + √2) * √(#U * (∑ x ∈ U, μ x) / a) := by
  classical
  have hW : 0 ≤ (∑ x ∈ U, μ x) / a := div_nonneg (sum_nonneg hμ) ha.le
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hlt : 1 < √2 := by nlinarith [Real.sqrt_nonneg 2]
  have hr : √2 / 2 < 1 := by nlinarith
  have hlevel (n : ℕ) : ∑ D ∈ 𝓛 with level μ a D = n, √(#D) ≤
      √(#U * (∑ x ∈ U, μ x) / a) * (√2 / 2) ^ n := by
    have hsize : ∑ D ∈ 𝓛 with level μ a D = n, (#D : ℝ) ≤ #U := by
      have h := card_biUnion (t := id) (pairwiseDisjoint_filter_level h𝓛 ha hμa hhalf n)
      simp only [id] at h
      rw [← Nat.cast_sum, ← h]
      exact_mod_cast card_le_card (biUnion_subset.mpr fun D hD ↦ hU D (mem_filter.mp hD).1)
    have hpow : √((1 / 2 : ℝ) ^ n) = (√2 / 2) ^ n := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow]
      congr 1
      linarith
    calc _ ≤ √(#{D ∈ 𝓛 | level μ a D = n}) * √(∑ D ∈ 𝓛 with level μ a D = n, (#D : ℝ)) :=
          sum_sqrt_le_sqrt_card_mul_sqrt_sum _ fun _ _ ↦ by positivity
      _ ≤ √((∑ x ∈ U, μ x) / a * (1 / 2) ^ n) * √(#U) := by
          gcongr
          exact card_filter_level_le h𝓛 hU hμ ha hμa hhalf n
      _ = _ := by
          rw [Real.sqrt_mul hW, hpow, mul_div_assoc, Real.sqrt_mul (by positivity)]
          ring
  calc ∑ D ∈ 𝓛, √(#D) = ∑ n ∈ 𝓛.image (level μ a), ∑ D ∈ 𝓛 with level μ a D = n, √(#D) :=
        (sum_fiberwise_of_maps_to (fun D hD ↦ mem_image_of_mem _ hD) _).symm
    _ ≤ ∑ n ∈ 𝓛.image (level μ a), √(#U * (∑ x ∈ U, μ x) / a) * (√2 / 2) ^ n :=
        sum_le_sum fun n _ ↦ hlevel n
    _ ≤ √(#U * (∑ x ∈ U, μ x) / a) * (1 - √2 / 2)⁻¹ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_le_hasSum _ (fun _ _ ↦ by positivity)
          (hasSum_geometric_of_lt_one (by positivity) hr)) (Real.sqrt_nonneg _)
    _ = _ := by
        rw [mul_comm]
        congr 1
        rw [inv_eq_iff_eq_inv, ← one_div, eq_div_iff (by positivity)]
        linarith

/-! ### Repeated splitting -/

/-- The union of laminar families inside pairwise disjoint pieces is laminar. If all members have
weight at least `a > 0`, then halving of the weights and sums over the members pass to the union. -/
private theorem laminar_biUnion [DecidableEq α] {𝒟 : Finset (Finset α)}
    {F : Finset α → Finset (Finset α)} (ha : 0 < a)
    (hdisj : (𝒟 : Set (Finset α)).PairwiseDisjoint id)
    (hlam : ∀ D ∈ 𝒟, (F D : Set (Finset α)).Pairwise NestedOrDisjoint)
    (hF : ∀ D ∈ 𝒟, ∀ A ∈ F D, A ⊆ D ∧ a ≤ ∑ x ∈ A, μ x)
    (hhalf : ∀ D ∈ 𝒟, ∀ A ∈ F D, ∀ A' ∈ F D, A ⊂ A' → 2 * ∑ x ∈ A, μ x ≤ ∑ x ∈ A', μ x) :
    (𝒟.biUnion F : Set (Finset α)).Pairwise NestedOrDisjoint ∧
      (∀ A ∈ 𝒟.biUnion F, ∀ A' ∈ 𝒟.biUnion F, A ⊂ A' → 2 * ∑ x ∈ A, μ x ≤ ∑ x ∈ A', μ x) ∧
      ∀ f : Finset α → ℝ, ∑ A ∈ 𝒟.biUnion F, f A = ∑ D ∈ 𝒟, ∑ A ∈ F D, f A := by
  -- Members belonging to different pieces are disjoint and nonempty.
  have hcross {D D' A A' : Finset α} (hD : D ∈ 𝒟) (hD' : D' ∈ 𝒟) (hne : D ≠ D') (hA : A ∈ F D)
      (hA' : A' ∈ F D') : Disjoint A A' :=
    (hdisj hD hD' hne).mono (hF D hD A hA).1 (hF D' hD' A' hA').1
  have hne {D A : Finset α} (hD : D ∈ 𝒟) (hA : A ∈ F D) : A.Nonempty := by
    rw [← ne_empty_iff_nonempty]
    rintro rfl
    linarith [(hF D hD ∅ hA).2, sum_empty (f := μ)]
  refine ⟨?_, ?_, fun f ↦ sum_biUnion fun D hD D' hD' hDD' ↦ disjoint_left.mpr fun A hA hA' ↦
    (hne hD hA).ne_empty (disjoint_self.mp (hcross hD hD' hDD' hA hA'))⟩
  · intro A hA A' hA' hAA'
    obtain ⟨D, hD, hA⟩ := mem_biUnion.mp hA
    obtain ⟨D', hD', hA'⟩ := mem_biUnion.mp hA'
    obtain rfl | hDD' := eq_or_ne D D'
    · exact hlam D hD hA hA' hAA'
    · exact .of_disjoint (hcross hD hD' hDD' hA hA')
  · intro A hA A' hA' hAA'
    obtain ⟨D, hD, hA⟩ := mem_biUnion.mp hA
    obtain ⟨D', hD', hA'⟩ := mem_biUnion.mp hA'
    obtain rfl | hDD' := eq_or_ne D D'
    · exact hhalf D hD A hA A' hA' hAA'
    · exact absurd ((hcross hD hD' hDD' hA hA').mono_right hAA'.subset)
        (by simpa using (hne hD hA).ne_empty)

/-- If a cost function satisfies the splitting inequalities of `le_of_forall_exists_split`, then the
cost of `S` is bounded by the sum of `f` over a laminar family of subsets of `S` whose weights are
at least `a` and halve. -/
private theorem exists_laminar_of_forall_exists_split {c f : Finset α → ℝ}
    (hμ : ∀ x ∈ U, 0 ≤ μ x) (ha : 0 < a)
    (h : ∀ S ⊆ U, ∃ 𝒟 : Finset (Finset α), (𝒟 : Set (Finset α)).PairwiseDisjoint id ∧
      ((∀ D ∈ 𝒟, D ⊂ S) ∧ c S ≤ ∑ D ∈ 𝒟, c D ∨
        a ≤ ∑ x ∈ S, μ x ∧ (∀ D ∈ 𝒟, D ⊆ S ∧ 2 * ∑ x ∈ D, μ x ≤ ∑ x ∈ S, μ x) ∧
          c S ≤ f S + ∑ D ∈ 𝒟, c D)) :
    ∀ S ⊆ U, ∃ 𝓛 : Finset (Finset α), (𝓛 : Set (Finset α)).Pairwise NestedOrDisjoint ∧
      (∀ D ∈ 𝓛, D ⊆ S ∧ a ≤ ∑ x ∈ D, μ x) ∧
      (∀ D ∈ 𝓛, ∀ D' ∈ 𝓛, D ⊂ D' → 2 * ∑ x ∈ D, μ x ≤ ∑ x ∈ D', μ x) ∧
      c S ≤ ∑ D ∈ 𝓛, f D := by
  classical
  intro S
  induction S using Finset.strongInduction with | _ S ih =>
  intro hS
  obtain ⟨𝒟, hdisj, hsplit⟩ := h S hS
  -- In both cases the pieces are proper subsets of `S`.
  have hss : ∀ D ∈ 𝒟, D ⊂ S := by
    rcases hsplit with hsplit | ⟨haS, hsplit, -⟩
    · exact hsplit.1
    · refine fun D hD ↦ (hsplit D hD).1.ssubset_of_ne ?_
      rintro rfl
      linarith [(hsplit D hD).2]
  choose! F hlam hF hhalf hc using fun D hD ↦ ih D (hss D hD) ((hss D hD).subset.trans hS)
  obtain ⟨hlam', hhalf', hsum⟩ := laminar_biUnion ha hdisj hlam hF hhalf
  replace hsum : ∑ D ∈ 𝒟, c D ≤ ∑ A ∈ 𝒟.biUnion F, f A := (sum_le_sum hc).trans_eq (hsum f).symm
  have hF' : ∀ A ∈ 𝒟.biUnion F, ∃ D ∈ 𝒟, A ⊆ D ∧ a ≤ ∑ x ∈ A, μ x := fun A hA ↦ by
    obtain ⟨D, hD, hA⟩ := mem_biUnion.mp hA
    exact ⟨D, hD, hF D hD A hA⟩
  rcases hsplit with ⟨-, hcS⟩ | ⟨haS, hsplit, hcS⟩
  · refine ⟨𝒟.biUnion F, hlam', fun A hA ↦ ?_, hhalf', hcS.trans hsum⟩
    obtain ⟨D, hD, hAD, hA⟩ := hF' A hA
    exact ⟨hAD.trans (hss D hD).subset, hA⟩
  · have hlt : ∀ A ∈ 𝒟.biUnion F, A ⊂ S ∧ 2 * ∑ x ∈ A, μ x ≤ ∑ x ∈ S, μ x := fun A hA ↦ by
      obtain ⟨D, hD, hAD, -⟩ := hF' A hA
      have hAD' := sum_le_sum_of_subset_of_nonneg hAD fun x hx _ ↦
        hμ x (hS ((hss D hD).subset hx))
      exact ⟨hAD.trans_ssubset (hss D hD), by linarith [(hsplit D hD).2]⟩
    refine ⟨insert S (𝒟.biUnion F), ?_, ?_, ?_, ?_⟩
    · rw [coe_insert, Set.pairwise_insert_of_symm]
      exact ⟨hlam', fun A hA _ ↦ .of_ge (hlt A hA).1.subset⟩
    · rw [forall_mem_insert]
      exact ⟨⟨subset_rfl, haS⟩, fun A hA ↦
        ⟨(hlt A hA).1.subset, (hF' A hA).elim fun _ h ↦ h.2.2⟩⟩
    · simp only [forall_mem_insert]
      exact ⟨⟨fun h ↦ absurd h (ssubset_irrefl S), fun A hA h ↦
        absurd h.subset (hlt A hA).1.2⟩,
        fun A hA ↦ ⟨fun _ ↦ (hlt A hA).2, hhalf' A hA⟩⟩
    · rw [sum_insert fun h ↦ ssubset_irrefl S (hlt S h).1]
      linarith

/-- **The cost of repeated splitting.** Let `U` be a finite set with nonnegative weights of total
`W`, let `c` be a cost on its subsets, and let `β, γ ≥ 0`. Suppose that every subset `S` can be
split, into pairwise disjoint pieces, in one of two ways. Either the pieces are proper subsets of
`S`, and `c S` is at most the sum of their costs; this includes the case `c S ≤ 0`, with no pieces.
Or `S` has weight at least `a > 0`, every piece is a subset of `S` of at most half its weight, and
`c S` exceeds the sum of the costs of the pieces by at most `β * √#S + γ`. Then
`c U ≤ (2 + √2) * β * √(#U * W / a) + 2 * γ * W / a`. -/
theorem le_of_forall_exists_split {c : Finset α → ℝ} {β γ : ℝ} (hμ : ∀ x ∈ U, 0 ≤ μ x)
    (ha : 0 < a) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (h : ∀ S ⊆ U, ∃ 𝒟 : Finset (Finset α), (𝒟 : Set (Finset α)).PairwiseDisjoint id ∧
      ((∀ D ∈ 𝒟, D ⊂ S) ∧ c S ≤ ∑ D ∈ 𝒟, c D ∨
        a ≤ ∑ x ∈ S, μ x ∧ (∀ D ∈ 𝒟, D ⊆ S ∧ 2 * ∑ x ∈ D, μ x ≤ ∑ x ∈ S, μ x) ∧
          c S ≤ β * √(#S) + γ + ∑ D ∈ 𝒟, c D)) :
    c U ≤ (2 + √2) * β * √(#U * (∑ x ∈ U, μ x) / a) + 2 * γ * (∑ x ∈ U, μ x) / a := by
  obtain ⟨𝓛, h𝓛, hmem, hhalf, hc⟩ :=
    exists_laminar_of_forall_exists_split hμ ha h U subset_rfl
  have hU D hD := (hmem D hD).1
  have hμa D hD := (hmem D hD).2
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hc
  calc c U ≤ _ := hc
    _ ≤ β * ((2 + √2) * √(#U * (∑ x ∈ U, μ x) / a)) + 2 * (∑ x ∈ U, μ x) / a * γ := by
        gcongr
        · exact h𝓛.sum_sqrt_card_le_of_nestedOrDisjoint hU hμ ha hμa hhalf
        · exact h𝓛.card_le_of_nestedOrDisjoint hU hμ ha hμa hhalf
    _ = _ := by ring

end TauCeti
