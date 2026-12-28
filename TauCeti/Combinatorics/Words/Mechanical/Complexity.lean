/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Words.FactorComplexity
public import TauCeti.Combinatorics.Words.Mechanical.Basic
public import TauCeti.Dynamics.Rotation.ThreeGap.Basic
import TauCeti.Dynamics.Rotation.Orbit

/-!
# The factor complexity of mechanical words

A mechanical word of irrational slope has exactly `n + 1` distinct factors of length `n`, for every
`n` and every intercept.

The factor at position `i` of the lower mechanical word of slope `α` and intercept `ρ` consists of
the first `n` letters of the lower mechanical word with intercept the point `{i α + ρ}` of the
circle. The first `n` letters are a step function of the intercept `t ∈ [0, 1)`: the points
`{-k α}`, `0 ≤ k ≤ n`, cut the circle into arcs, two intercepts in the same arc give the same `n`
letters, and two intercepts in different arcs do not. So there is one such word for each point of
`TauCeti.Rotation.orbitFract (-α) (n + 1)`. This holds for every real slope. For irrational `α`
there are `n + 1` points, and the orbit `i ↦ {i α + ρ}` visits every arc.

## Main statements

* `TauCeti.map_range_lowerMechanical_eq_iff`: two intercepts in `[0, 1)` give the same first `n`
  letters exactly when no point `{-k α}`, `0 ≤ k ≤ n`, separates them.
* `TauCeti.injOn_map_range_lowerMechanical`: distinct points `{-k α}` give distinct words.
* `TauCeti.range_map_range_lowerMechanical`: the first `n` letters of the lower mechanical words of
  slope `α` are those with intercept one of the points `{-k α}`.
* `Irrational.range_factor_lowerMechanical`: for irrational `α` they are the factors of length `n`
  of each lower mechanical word of slope `α`.
* `Irrational.complexity_eq_add_one`: **the complexity of a mechanical word of irrational slope is
  `n + 1`**.

## References

* P. Alessandri and V. Berthé, *Three distance theorems and combinatorics on words*,
  Enseign. Math. 44 (1998), 103–132, §2.1.
-/

public section

open Finset Set TauCeti.Rotation

namespace TauCeti

variable {α s t : ℝ}

/-- For `t ∈ [0, 1)`, the integer part of `x + t` is `⌈x⌉` or `⌈x⌉ - 1`, according to whether `t`
has passed the point `{-x}` or not. -/
private theorem floor_add_eq_ite (x : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    ⌊x + t⌋ = ⌈x⌉ - if Int.fract (-x) ≤ t then 0 else 1 := by
  have h₀ := Int.fract_nonneg (-x)
  have h₁ := Int.fract_lt_one (-x)
  have h : Int.fract (-x) = ⌈x⌉ - x := by rw [Int.fract, Int.floor_neg]; push_cast; ring
  rw [Int.floor_eq_iff]
  split_ifs <;> push_cast <;> constructor <;> linarith [ht.1, ht.2]

/-- **The step lemma.** Two intercepts `s, t ∈ [0, 1)` give the same first `n` letters of the lower
mechanical word of slope `α` exactly when none of the points `{-k α}`, `0 ≤ k ≤ n`, separates
them. -/
theorem map_range_lowerMechanical_eq_iff {n : ℕ} (hs : s ∈ Set.Ico (0 : ℝ) 1)
    (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    (List.range n).map (lowerMechanical α s) = (List.range n).map (lowerMechanical α t) ↔
      ∀ c ∈ orbitFract (-α) (n + 1), c ≤ s ↔ c ≤ t := by
  have key (k : ℕ) : ⌊(k : ℝ) * α + s⌋ = ⌊(k : ℝ) * α + t⌋ ↔
      (Int.fract (k * -α) ≤ s ↔ Int.fract (k * -α) ≤ t) := by
    rw [floor_add_eq_ite _ hs, floor_add_eq_ite _ ht, mul_neg]
    split_ifs with h₁ h₂ h₂ <;> simp [h₁, h₂, eq_sub_iff_add_eq]
  have hsum (r : ℝ) (hr : r ∈ Set.Ico (0 : ℝ) 1) (k : ℕ) :
      ∑ j ∈ Finset.range k, lowerMechanical α r j = ⌊(k : ℝ) * α + r⌋ := by
    simpa [Int.floor_eq_zero_iff.2 hr] using sum_range_lowerMechanical α r 0 k
  simp only [List.map_inj_left, List.mem_range, mem_orbitFract, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, ← key]
  refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
  · rw [← hsum s hs, ← hsum t ht]
    exact sum_congr rfl fun j hj ↦ h j ((Finset.mem_range.1 hj).trans_le (Nat.lt_succ_iff.1 hk))
  · have h₁ := h (k + 1) (by omega)
    push_cast at h₁
    rw [lowerMechanical_def, lowerMechanical_def, h₁, h k (by omega)]

/-- Distinct points `{-k α}`, `0 ≤ k ≤ n`, are the intercepts of lower mechanical words of slope
`α` with distinct first `n` letters. -/
theorem injOn_map_range_lowerMechanical (α : ℝ) (n : ℕ) :
    Set.InjOn (fun t ↦ (List.range n).map (lowerMechanical α t)) (orbitFract (-α) (n + 1)) := by
  intro s hs t ht h
  have h := (map_range_lowerMechanical_eq_iff (coe_orbitFract_subset_Ico _ _ hs)
    (coe_orbitFract_subset_Ico _ _ ht)).1 h
  exact le_antisymm ((h s hs).1 le_rfl) ((h t ht).2 le_rfl)

/-- The first `n` letters of a lower mechanical word of slope `α`, of any intercept, are those of
the lower mechanical word with intercept one of the points `{-k α}`, `0 ≤ k ≤ n`. -/
theorem range_map_range_lowerMechanical (α : ℝ) (n : ℕ) :
    (Set.range fun t ↦ (List.range n).map (lowerMechanical α t)) =
      (fun t ↦ (List.range n).map (lowerMechanical α t)) '' orbitFract (-α) (n + 1) := by
  refine subset_antisymm ?_ (image_subset_range _ _)
  rintro _ ⟨t, rfl⟩
  -- The point is the largest one that is at most `{t}`.
  have ht : Int.fract t ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
  obtain ⟨c, hc, hmax⟩ := ((orbitFract (-α) (n + 1)).filter (· ≤ Int.fract t)).exists_max_image id
    ⟨0, Finset.mem_filter.2 ⟨zero_mem_orbitFract (-α) n.succ_pos, ht.1⟩⟩
  rw [Finset.mem_filter] at hc
  refine ⟨c, hc.1, ?_⟩
  simp only [← lowerMechanical_fract α t]
  exact (map_range_lowerMechanical_eq_iff (coe_orbitFract_subset_Ico _ _ hc.1) ht).2 fun d hd ↦
    ⟨fun h ↦ h.trans hc.2, fun h ↦ hmax d (Finset.mem_filter.2 ⟨hd, h⟩)⟩

end TauCeti

open TauCeti

namespace Irrational

variable {α : ℝ}

/-- For irrational `α`, the factors of length `n` of the lower mechanical word of slope `α` and any
intercept are the first `n` letters of the lower mechanical words of slope `α` with intercept one
of the points `{-k α}`, `0 ≤ k ≤ n`. -/
theorem range_factor_lowerMechanical (hα : Irrational α) (ρ : ℝ) (n : ℕ) :
    (Set.range fun i : ℕ ↦ (List.range n).map fun k ↦ lowerMechanical α ρ (i + k)) =
      (fun t ↦ (List.range n).map (lowerMechanical α t)) '' orbitFract (-α) (n + 1) := by
  simp only [lowerMechanical_add]
  refine subset_antisymm ?_ ?_
  · rw [← range_map_range_lowerMechanical]
    rintro _ ⟨i, rfl⟩
    exact ⟨ρ + i * α, rfl⟩
  rintro _ ⟨c, hc, rfl⟩
  have hc₁ := coe_orbitFract_subset_Ico _ _ hc
  -- No point lies in `(c, b)`, where `b` is the next point, or `1` if `c` is the largest one.
  obtain ⟨b, hcb, hb₁, hb⟩ : ∃ b, c < b ∧ b ≤ 1 ∧ ∀ d ∈ orbitFract (-α) (n + 1), c < d → b ≤ d := by
    refine ⟨(insert 1 ((orbitFract (-α) (n + 1)).filter (c < ·))).min' (insert_nonempty _ _), ?_,
      min'_le _ 1 (mem_insert_self _ _), fun d hd hcd ↦
        min'_le _ d (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hd, hcd⟩))⟩
    simp only [lt_min'_iff, Finset.mem_insert, Finset.mem_filter]
    rintro d (rfl | hd)
    exacts [hc₁.2, hd.2]
  obtain ⟨i, hi⟩ := hα.exists_fract_natCast_mul_add_mem_Ioo ρ hc₁.1 hcb hb₁
  have h := (map_range_lowerMechanical_eq_iff (α := α) (n := n)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ hc₁).2 fun d hd ↦
      ⟨fun h ↦ not_lt.1 fun hcd ↦ (hb d hd hcd).not_gt (h.trans_lt hi.2), fun h ↦ h.trans hi.1.le⟩
  exact ⟨i, by simpa only [lowerMechanical_fract, add_comm ρ] using h⟩

/-- The lower mechanical word of irrational slope has `n + 1` factors of length `n`. -/
theorem complexity_lowerMechanical (hα : Irrational α) (ρ : ℝ) (n : ℕ) :
    Function.complexity (lowerMechanical α ρ) n = n + 1 := by
  rw [Function.complexity_def, hα.range_factor_lowerMechanical,
    (injOn_map_range_lowerMechanical α n).ncard_image, Set.ncard_coe_finset,
    card_orbitFract_of_irrational hα.neg]

/-- The upper mechanical word of irrational slope has `n + 1` factors of length `n`. -/
theorem complexity_upperMechanical (hα : Irrational α) (ρ : ℝ) (n : ℕ) :
    Function.complexity (upperMechanical α ρ) n = n + 1 := by
  rw [upperMechanical_eq_neg_lowerMechanical]
  exact (congrFun (Function.complexity_comp neg_injective _) n).trans
    (hα.neg.complexity_lowerMechanical (-ρ) n)

/-- **Complexity `n + 1`.** A lower or upper mechanical word of irrational slope has exactly
`n + 1` distinct factors of length `n`, for every `n` and every intercept. -/
theorem complexity_eq_add_one (hα : Irrational α) {ρ : ℝ} {u : ℕ → ℤ}
    (hu : u = lowerMechanical α ρ ∨ u = upperMechanical α ρ) (n : ℕ) :
    Function.complexity u n = n + 1 := by
  rcases hu with rfl | rfl
  exacts [hα.complexity_lowerMechanical ρ n, hα.complexity_upperMechanical ρ n]

end Irrational
