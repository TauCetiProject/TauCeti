/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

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

private theorem bounds : region ⊆ {p | p.2 ≤ 1 ∧ (p.2 = 1 → p.1 ≤ 1)} := by
  refine convexHull_min ?_ (convex_iff_forall_pos.mpr ?_)
  · rintro ⟨x, y⟩ (h | h) <;> simp only [Set.mem_ofPred_eq] at * <;>
      constructor <;> intros <;> nlinarith [sq_nonneg (x + 1), sq_nonneg (x - 1)]
  · rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ a b ha hb hab
    change a * x.2 + b * y.2 ≤ 1 ∧ (a * x.2 + b * y.2 = 1 → a * x.1 + b * y.1 ≤ 1)
    have h₁ := mul_le_mul_of_nonneg_left hx ha.le
    have h₂ := mul_le_mul_of_nonneg_left hy hb.le
    refine ⟨by linarith, fun h ↦ ?_⟩
    have ex : x.2 = 1 := by
      by_contra! hn
      linarith [mul_lt_mul_of_pos_left (lt_of_le_of_ne hx hn) ha]
    have ey : y.2 = 1 := by
      by_contra! hn
      linarith [mul_lt_mul_of_pos_left (lt_of_le_of_ne hy hn) hb]
    linarith [mul_le_mul_of_nonneg_left (hx' ex) ha.le,
      mul_le_mul_of_nonneg_left (hy' ey) hb.le]

/-- The top right junction is extreme, since it is an endpoint of the top side. -/
theorem junction_mem_extremePoints : (1, 1) ∈ region.extremePoints ℝ := by
  refine (convex_convexHull ℝ _).mem_extremePoints_iff_forall_add_sub.mpr
    ⟨subset_convexHull ℝ _ (Or.inr (by norm_num)), ?_⟩
  rintro ⟨x, y⟩ hp hm
  have h := bounds hp
  have k := bounds hm
  simp only [Set.mem_ofPred_eq, Prod.snd_add, Prod.snd_sub, Prod.fst_add, Prod.fst_sub] at h k
  obtain ⟨hp₁, hp₂⟩ := h
  obtain ⟨hm₁, hm₂⟩ := k
  exact Prod.ext (show x = 0 by linarith [hp₂ (by linarith), hm₂ (by linarith)])
    (show y = 0 by linarith)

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
  obtain ⟨t, ht, h⟩ := exists_between (lt_min (zero_lt_one' ℝ)
    (div_pos ha (show 0 < |b| + 1 by positivity)))
  obtain ⟨ht₁, ht₂⟩ := lt_min_iff.mp h
  have ht' : t * b < f (1, 0) :=
    (mul_le_mul_of_nonneg_left ((le_abs_self b).trans (by linarith)) ht.le).trans_lt
      ((lt_div_iff₀ (by positivity : 0 < |b| + 1)).mp ht₂)
  have arc : (1 + t, 1 - t ^ 2) ∈ region := by
    refine subset_convexHull ℝ _ (Or.inr ?_)
    change (1 + t - 1) ^ 2 + (1 - t ^ 2) ^ 2 ≤ 1
    nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1 - t ^ 2 by nlinarith)]
  have e : ((1 + t, 1 - t ^ 2) : ℝ × ℝ) = (1, 1) + t • (1, 0) - t ^ 2 • (0, 1) := by
    ext <;> simp
  have hmax := (hf _ arc).1
  rw [e, map_sub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hmax
  unfold b at ht'
  linarith [mul_lt_mul_of_pos_left ht' ht]

end TauCeti.Stadium
