/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.LastPassage.Basic

/-!
# Joint continuity of last passage values

The admissible switching times between `x ≤ y` are the affine images of the admissible switching
times between `0` and `1`. So the last passage value is a supremum over a compact set that does not
depend on the endpoints, and it is jointly continuous in the lines and in both endpoints. This
includes the endpoints `x = y`, where the value is zero, as it is by convention for `y < x`.

## Main results

* `TauCeti.LastPassage.jumpTimes_eq_image`: switching times as images of those between `0` and `1`.
* `TauCeti.LastPassage.continuous_value`: joint continuity of the last passage value.
-/

public section

open Set

namespace TauCeti.LastPassage

variable {n : ℕ} {x y : ℝ}

/-- For `x ≤ y` the admissible switching times between `x` and `y` are the images of those between
`0` and `1` under the affine map taking `0` to `x` and `1` to `y`. -/
theorem jumpTimes_eq_image (n : ℕ) (hxy : x ≤ y) :
    jumpTimes n x y = (fun s i ↦ x + s i * (y - x)) '' jumpTimes n 0 1 := by
  ext τ
  constructor
  · intro hτ
    obtain ⟨h0, h1, hm⟩ := mem_jumpTimes.mp hτ
    rcases hxy.eq_or_lt with rfl | hlt
    · obtain ⟨s, hs⟩ := (jumpTimes_nonempty_iff (n := n)).mpr zero_le_one
      refine ⟨s, hs, funext fun i ↦ ?_⟩
      have hi := mem_Icc_of_mem_jumpTimes hτ i
      simpa using hi.1.antisymm hi.2
    · have hd : 0 < y - x := sub_pos.mpr hlt
      refine ⟨fun i ↦ (τ i - x) / (y - x), mem_jumpTimes.mpr ⟨by simp [h0], by simp [h1, hd.ne'],
        fun i j hij ↦ ?_⟩, funext fun i ↦ by field_simp; ring⟩
      dsimp only
      gcongr
      exact hm hij
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨h0, h1, hm⟩ := mem_jumpTimes.mp hs
    refine mem_jumpTimes.mpr ⟨by simp [h0], by simp [h1], fun i j hij ↦ ?_⟩
    dsimp only
    gcongr
    exact hm hij

/-- **Joint continuity of last passage values.** Let finitely many lines depend on a parameter so
that each is jointly continuous in the parameter and the time, at the times between the endpoints,
and let the endpoints depend continuously on the parameter. Then the last passage value depends
continuously on the parameter. -/
theorem continuous_value {A : Type*} [TopologicalSpace A] {f : A → Fin (n + 1) → ℝ → ℝ}
    {u v : A → ℝ}
    (hf : ∀ i, ContinuousOn (fun p : A × ℝ ↦ f p.1 i p.2) {p | p.2 ∈ uIcc (u p.1) (v p.1)})
    (hu : Continuous u) (hv : Continuous v) : Continuous fun a ↦ value (f a) (u a) (v a) := by
  -- Rescaled to `[0, 1]`, the switching times range over a compact space `K` independent of `a`.
  let K := jumpTimes n 0 1
  let time (a : A) (s : K) (j : Fin (n + 2)) : ℝ := u a + s.val j * (max (u a) (v a) - u a)
  have h (a : A) : value (f a) (u a) (v a) =
      sSup ((fun s : K ↦ pathWeight (f a) (time a s)) '' univ) := by
    have hm : value (f a) (u a) (v a) = value (f a) (u a) (max (u a) (v a)) := by
      rcases le_or_gt (u a) (v a) with h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h.le, value_of_lt _ h, value_self]
    rw [hm, value_def, jumpTimes_eq_image n (le_max_left _ _), image_image, image_univ,
      image_eq_range]
  have hmem (a : A) (s : K) (j : Fin (n + 2)) : time a s j ∈ uIcc (u a) (v a) := by
    obtain ⟨h0, h1⟩ := mem_Icc_of_mem_jumpTimes s.property j
    rcases le_total (u a) (v a) with h | h
    · rw [uIcc_of_le h]
      simp only [time, max_eq_right h, mem_Icc]
      constructor <;> nlinarith
    · simp [time, max_eq_left h]
  have : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_jumpTimes n 0 1)
  simp only [h]
  refine isCompact_univ.continuous_sSup ?_
  simp only [Function.HasUncurry.uncurry, id, pathWeight_def]
  have hterm (i : Fin (n + 1)) (j : Fin (n + 2)) :
      Continuous fun p : A × K ↦ f p.1 i (time p.1 p.2 j) := by
    have hs : Continuous fun p : A × K ↦ p.2.val j :=
      (continuous_apply j).comp (continuous_subtypeVal.comp continuous_snd)
    have hu' : Continuous fun p : A × K ↦ u p.1 := hu.comp continuous_fst
    have hv' : Continuous fun p : A × K ↦ v p.1 := hv.comp continuous_fst
    exact (hf i).comp_continuous (f := fun p : A × K ↦ (p.1, time p.1 p.2 j))
      (continuous_fst.prodMk (hu'.add (hs.mul ((hu'.max hv').sub hu')))) fun p ↦ hmem p.1 p.2 j
  exact continuous_finsetSum _ fun i _ ↦ (hterm i _).sub (hterm i _)

end TauCeti.LastPassage
