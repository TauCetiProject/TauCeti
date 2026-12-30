/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Extreme

/-!
# An extreme point that is not exposed

The top right junction of the planar stadium is the rightmost point at maximal height.
A linear functional exposing it would have to increase along the top edge. But then
a short parabolic arc inside the right disc gives still larger values.
-/

public section

namespace TauCeti.Stadium

/-- The filled stadium, the convex hull of the unit discs centred at (±1, 0). -/
def region : Set (ℝ × ℝ) :=
  convexHull ℝ ({p | (p.1 + 1) ^ 2 + p.2 ^ 2 ≤ 1} ∪ {p | (p.1 - 1) ^ 2 + p.2 ^ 2 ≤ 1})

/-- The stadium as a convex hull of two discs. -/
theorem region_def : region =
    convexHull ℝ ({p | (p.1 + 1) ^ 2 + p.2 ^ 2 ≤ 1} ∪ {p | (p.1 - 1) ^ 2 + p.2 ^ 2 ≤ 1}) := (rfl)

/-- Membership in the stadium in terms of the generating discs. -/
theorem mem_region_iff {p : ℝ × ℝ} : p ∈ region ↔
    p ∈ convexHull ℝ ({p | (p.1 + 1) ^ 2 + p.2 ^ 2 ≤ 1} ∪ {p | (p.1 - 1) ^ 2 + p.2 ^ 2 ≤ 1}) :=
  Iff.rfl

/-- The filled stadium is convex. -/
theorem convex_region : Convex ℝ region := convex_convexHull ℝ _

private theorem disc_height : ∀ p : ℝ × ℝ,
    p ∈ ({p | (p.1 + 1) ^ 2 + p.2 ^ 2 ≤ 1} ∪ {p | (p.1 - 1) ^ 2 + p.2 ^ 2 ≤ 1}) →
      p.2 ≤ 1 := by
  rintro ⟨x, y⟩ (h | h) <;> simp only [Set.mem_ofPred_eq] at h ⊢ <;>
    nlinarith [sq_nonneg (x + 1), sq_nonneg (x - 1)]

/-- The stadium lies below its top supporting line. -/
theorem snd_le_one {p : ℝ × ℝ} (hp : p ∈ region) : p.2 ≤ 1 :=
  (LinearMap.snd ℝ ℝ ℝ).isLinear.le_of_mem_convexHull disc_height hp

/-- The top side ends on the right at the junction. -/
theorem fst_le_one_of_snd_eq_one {p : ℝ × ℝ} (hp : p ∈ region) (hy : p.2 = 1) : p.1 ≤ 1 := by
  have h := (LinearMap.snd ℝ ℝ ℝ).setOf_mem_convexHull_eq_of_le disc_height
  refine (LinearMap.fst ℝ ℝ ℝ).isLinear.le_of_mem_convexHull ?_
    ((Set.ext_iff.mp h p).mp ⟨hp, hy⟩)
  · rintro ⟨x, y⟩ ⟨h | h, he⟩ <;> simp only [Set.mem_ofPred_eq, LinearMap.snd_apply,
      LinearMap.fst_apply] at h he ⊢ <;> nlinarith

/-- The top right junction is extreme, since it is an endpoint of the top side. -/
theorem junction_mem_extremePoints : (1, 1) ∈ region.extremePoints ℝ := by
  refine convex_region.mem_extremePoints_iff_forall_add_sub.mpr
    ⟨subset_convexHull ℝ _ (Or.inr (by norm_num)), ?_⟩
  rintro ⟨x, y⟩ hp hm
  have hp₁ := snd_le_one hp
  have hm₁ := snd_le_one hm
  simp only [Prod.snd_add, Prod.snd_sub] at hp₁ hm₁
  have hp₂ := fst_le_one_of_snd_eq_one hp (by simp only [Prod.snd_add]; linarith)
  have hm₂ := fst_le_one_of_snd_eq_one hm (by simp only [Prod.snd_sub]; linarith)
  simp only [Prod.fst_add, Prod.fst_sub] at hp₂ hm₂
  exact Prod.ext (show x = 0 by linarith) (show y = 0 by linarith)

/-- No linear functional has a strict maximum at the top right junction. -/
theorem junction_notMem_exposedPoints : (1, 1) ∉ region.exposedPoints ℝ := by
  rintro ⟨_, f, hf⟩
  have left : (-1, 1) ∈ region := subset_convexHull ℝ _ (Or.inl (by norm_num))
  have ha : 0 < f (1, 0) := by
    by_contra! h
    have e : ((-1, 1) : ℝ × ℝ) = (1, 1) - (2 : ℝ) • (1, 0) := by ext <;> norm_num
    have he := (hf _ left).2 (by rw [e, map_sub, map_smul, smul_eq_mul]; linarith)
    norm_num at he
  let b := f (0, 1)
  obtain ⟨t, ht, h⟩ := exists_pos_mul_lt (lt_min ha zero_lt_one) (max b 1)
  rw [max_mul_of_nonneg _ _ ht.le, one_mul, max_lt_iff, lt_min_iff, lt_min_iff] at h
  obtain ⟨⟨ht', _⟩, _, ht₁⟩ := h
  have arc : (1 + t, 1 - t ^ 2) ∈ region := by
    refine subset_convexHull ℝ _ (Or.inr ?_)
    simp only [Set.mem_ofPred_eq]
    nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1 - t ^ 2 by nlinarith)]
  have e : ((1 + t, 1 - t ^ 2) : ℝ × ℝ) = (1, 1) + t • (1, 0) - t ^ 2 • (0, 1) := by
    ext <;> simp
  have hmax := (hf _ arc).1
  simp only [e, map_sub, map_add, map_smul, smul_eq_mul] at hmax
  unfold b at ht'
  linarith [mul_lt_mul_of_pos_left ht' ht]

end TauCeti.Stadium
