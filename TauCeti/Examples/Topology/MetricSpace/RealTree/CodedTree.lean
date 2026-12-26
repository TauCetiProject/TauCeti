/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.RealTree.CodedTree
public import TauCeti.Topology.UnitInterval.Basic
import TauCeti.Topology.UnitInterval.Distance
import TauCeti.Topology.UnitInterval.Quarter

/-!
# Examples of real trees coded by functions

* The tent `s ↦ min (2 s) (2 - 2 s)` codes the segment `[0, 1]` rooted at `0`.
* Two tents of height `1 / 2`, on `[0, 1 / 2]` and `[1 / 2, 1]`, code a segment of length `1` rooted
  at its midpoint: the two ends are `p_g(1 / 4)` and `p_g(3 / 4)`, and their most recent common
  ancestor is the root.
* Both trees have diameter `1`: this is the largest value of the tent, and twice the largest value
  of the two tents.
-/

public section

open Set unitInterval

namespace TauCeti.Examples.CodedTree

/-! ### One tent -/

/-- The tent of height `1`, `s ↦ min (2 s) (2 - 2 s)`. -/
noncomputable def tent : C(I, ℝ) :=
  ⟨fun s ↦ iccTent s, continuous_subtypeVal.comp continuous_iccTent⟩

/-- The values of the tent. -/
theorem tent_apply (s : I) : tent s = min (2 * (s : ℝ)) (2 - 2 * s) :=
  coe_iccTent s

/-- The tent vanishes at `0`. -/
theorem tent_zero : tent 0 = 0 := by
  simp [tent_apply]

/-- The largest value of the tent is `1`, at the time `1 / 2`. -/
theorem iSup_tent : ⨆ s, tent s = 1 := by
  refine le_antisymm (ciSup_le fun s ↦ ?_)
    (le_ciSup_of_le (isCompact_range tent.continuous).bddAbove half ?_)
  · rw [tent_apply, ← coe_iccTent]
    exact le_one _
  · norm_num [tent_apply]

/-- Distances in the tree coded by the tent are differences of heights. -/
theorem codingDist_tent (s t : I) : codingDist tent s t = dist (iccTent s) (iccTent t) := by
  rw [Subtype.dist_eq, coe_iccTent, coe_iccTent, ← tent_apply, ← tent_apply, Real.dist_eq,
    codingDist_eq_abs_sub_iff]
  -- the tent is concave, so between `s` and `t` it is at least the smaller of its end values
  intro r hr
  simp only [tent_apply]
  rcases mem_uIcc.1 hr with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [← Subtype.coe_le_coe] at h₁ h₂ <;> grind

/-- The tree coded by the tent has diameter `1`, the largest value of the tent (`iSup_tent`). -/
theorem diam_codedTree_tent : Metric.diam (univ : Set (CodedTree tent)) = 1 :=
  (CodedTree.isometryEquiv tent iccTent codingDist_tent surjective_iccTent).diam_univ.trans
    unitInterval.diam_univ

/-- The tent codes the segment `[0, 1]` rooted at `0`, and `p_g(s)` is the point at height `g s`. -/
example : ∃ e : CodedTree tent ≃ᵢ I, e (CodedTree.root tent) = 0 ∧
    ∀ s, e (CodedTree.proj tent s) = iccTent s := by
  refine ⟨CodedTree.isometryEquiv tent iccTent codingDist_tent surjective_iccTent, ?_,
    fun s ↦ CodedTree.isometryEquiv_proj ..⟩
  rw [CodedTree.isometryEquiv_root, iccTent_zero]

/-! ### Two tents -/

/-- The position on the segment `[-1 / 2, 1 / 2]` of a walker that goes at speed `2` from `0` to
`-1 / 2`, then to `1 / 2`, and back to `0`. -/
noncomputable def walk (s : I) : ℝ :=
  |2 * (s : ℝ) - 1 / 2| - |2 * (s : ℝ) - 3 / 2| - (2 * s - 1)

/-- The defining formula of the walk. -/
theorem walk_apply (s : I) :
    walk s = |2 * (s : ℝ) - 1 / 2| - |2 * (s : ℝ) - 3 / 2| - (2 * s - 1) :=
  (rfl)

/-- The walk is continuous. -/
theorem continuous_walk : Continuous walk := by
  simp only [funext walk_apply]
  fun_prop

/-- Two tents of height `1 / 2`, on `[0, 1 / 2]` and on `[1 / 2, 1]`: the distance of the walker to
`0`. -/
noncomputable def twoTents : C(I, ℝ) :=
  ⟨fun s ↦ |walk s|, continuous_walk.abs⟩

/-- The two tents are the absolute value of the walk. -/
theorem twoTents_apply (s : I) : twoTents s = |walk s| :=
  (rfl)

/-- The two tents vanish at `0`. -/
theorem twoTents_zero : twoTents 0 = 0 := by
  norm_num [twoTents_apply, walk_apply]

/-- The two tents are smallest at `0`. -/
theorem twoTents_zero_le (s : I) : twoTents 0 ≤ twoTents s := by
  rw [twoTents_zero, twoTents_apply]
  exact abs_nonneg _

/-- Up to the time `1 / 2`, the walker is on the negative side. -/
theorem walk_of_le_half {s : I} (h : (s : ℝ) ≤ 1 / 2) : walk s = |2 * (s : ℝ) - 1 / 2| - 1 / 2 := by
  rw [walk_apply, abs_of_nonpos (by linarith : 2 * (s : ℝ) - 3 / 2 ≤ 0)]
  ring

/-- From the time `1 / 2` on, the walker is on the positive side. -/
theorem walk_of_half_le {s : I} (h : 1 / 2 ≤ (s : ℝ)) : walk s = 1 / 2 - |2 * (s : ℝ) - 3 / 2| := by
  rw [walk_apply, abs_of_nonneg (by linarith : 0 ≤ 2 * (s : ℝ) - 1 / 2)]
  ring

/-- The first tent. -/
theorem twoTents_of_le_half {s : I} (h : (s : ℝ) ≤ 1 / 2) :
    twoTents s = 1 / 2 - |2 * (s : ℝ) - 1 / 2| := by
  have hle : |2 * (s : ℝ) - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [nonneg s], by linarith⟩
  rw [twoTents_apply, walk_of_le_half h, abs_of_nonpos (by linarith), neg_sub]

/-- The second tent. -/
theorem twoTents_of_half_le {s : I} (h : 1 / 2 ≤ (s : ℝ)) :
    twoTents s = 1 / 2 - |2 * (s : ℝ) - 3 / 2| := by
  have hle : |2 * (s : ℝ) - 3 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith [le_one s]⟩
  rw [twoTents_apply, walk_of_half_le h, abs_of_nonneg (by linarith)]

/-- Between `s` and `t` the walker either stays on one side of `0`, where its distance to `0` is at
least the smaller of the distances at `s` and `t`, or it crosses `0`. -/
private theorem abs_walk_add_abs_walk_le {s r t : I} (hsr : s ≤ r) (hrt : r ≤ t) :
    |walk s| + |walk t| ≤ |walk s - walk t| + 2 * |walk r| := by
  rw [← Subtype.coe_le_coe] at hsr hrt
  simp only [← twoTents_apply]
  rcases le_total (t : ℝ) (1 / 2) with ht | ht
  · have hr := hrt.trans ht
    have hs := hsr.trans hr
    have := abs_le_max_abs_abs (by linarith : 2 * (s : ℝ) - 1 / 2 ≤ 2 * r - 1 / 2)
      (by linarith : 2 * (r : ℝ) - 1 / 2 ≤ 2 * t - 1 / 2)
    rw [twoTents_of_le_half hs, twoTents_of_le_half hr, twoTents_of_le_half ht,
      walk_of_le_half hs, walk_of_le_half ht]
    grind
  rcases le_total (s : ℝ) (1 / 2) with hs | hs
  · -- the walker is on both sides of `0`
    have h := neg_le_abs (walk s - walk t)
    have h0 : 0 ≤ |walk r| := abs_nonneg _
    rw [walk_of_le_half hs, walk_of_half_le ht] at h ⊢
    rw [twoTents_of_le_half hs, twoTents_of_half_le ht, twoTents_apply]
    linarith
  · have hr := hs.trans hsr
    have := abs_le_max_abs_abs (by linarith : 2 * (s : ℝ) - 3 / 2 ≤ 2 * r - 3 / 2)
      (by linarith : 2 * (r : ℝ) - 3 / 2 ≤ 2 * t - 3 / 2)
    rw [twoTents_of_half_le hs, twoTents_of_half_le hr, twoTents_of_half_le ht,
      walk_of_half_le hs, walk_of_half_le ht]
    grind

/-- Distances in the tree coded by the two tents are distances between positions of the walker. -/
theorem codingDist_twoTents (s t : I) : codingDist twoTents s t = |walk s - walk t| := by
  rw [← Real.dist_eq]
  refine isRealTree_real.codingDist_eq_dist_iff (ρ := 0) (P := walk) continuous_walk.continuousOn
    (fun r _ ↦ by rw [twoTents_apply, dist_zero_left, Real.norm_eq_abs]) |>.2 fun r hr ↦ ?_
  simp only [Metric.gromovProduct_eq, dist_zero_left, Real.norm_eq_abs, Real.dist_eq]
  rw [div_le_iff₀' two_pos, sub_le_iff_le_add']
  rcases mem_uIcc.1 hr with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact abs_walk_add_abs_walk_le h₁ h₂
  · rw [add_comm, abs_sub_comm (walk s)]
    exact abs_walk_add_abs_walk_le h₁ h₂

/-- The walker stays in `[-1 / 2, 1 / 2]`. -/
theorem walk_mem_Icc (s : I) : walk s ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := by
  have := nonneg s
  have := le_one s
  rw [walk_apply, mem_Icc]
  grind

/-- The two tents code the segment `[-1 / 2, 1 / 2]`, of length `1`, rooted at its midpoint `0`. -/
example : ∃ e : CodedTree twoTents ≃ᵢ Icc (-(1 / 2) : ℝ) (1 / 2),
    (e (CodedTree.root twoTents) : ℝ) = 0 ∧
      ∀ s, (e (CodedTree.proj twoTents s) : ℝ) = walk s := by
  have hsurj : Function.Surjective
      fun s ↦ (⟨walk s, walk_mem_Icc s⟩ : Icc (-(1 / 2) : ℝ) (1 / 2)) :=
    fun ⟨x, hx⟩ ↦ by
      rw [mem_Icc] at hx
      refine ⟨⟨(x + 1) / 2, by linarith, by linarith⟩, Subtype.ext ?_⟩
      simp only [walk_apply]
      grind
  refine ⟨CodedTree.isometryEquiv twoTents _
    (fun s t ↦ by rw [Subtype.dist_eq, Real.dist_eq, codingDist_twoTents]) hsurj, ?_,
    fun s ↦ by rw [CodedTree.isometryEquiv_proj]⟩
  rw [CodedTree.isometryEquiv_root]
  norm_num [walk_apply]

/-- The tops of the two tents, at the times `1 / 4` and `3 / 4`, are at distance `1`. -/
example : dist (CodedTree.proj twoTents quarter) (CodedTree.proj twoTents (σ quarter)) = 1 := by
  rw [CodedTree.dist_proj, codingDist_twoTents]
  norm_num [walk_apply]

/-- The largest value of the two tents is `1 / 2`. -/
theorem iSup_twoTents : ⨆ s, twoTents s = 1 / 2 := by
  refine le_antisymm (ciSup_le fun s ↦ ?_)
    (le_ciSup_of_le (isCompact_range twoTents.continuous).bddAbove quarter ?_)
  · rw [twoTents_apply]
    exact abs_le.2 (walk_mem_Icc s)
  · norm_num [twoTents_apply, walk_apply]

/-- The tree coded by the two tents has diameter `1`, twice the largest value of the two tents
(`iSup_twoTents`). -/
theorem diam_codedTree_twoTents : Metric.diam (univ : Set (CodedTree twoTents)) = 1 := by
  refine le_antisymm ?_ ?_
  · rw [CodedTree.diam_univ]
    refine ciSup_le fun p ↦ ?_
    rw [codingDist_twoTents, ← Real.dist_eq]
    exact (Real.dist_le_of_mem_Icc (walk_mem_Icc p.1) (walk_mem_Icc p.2)).trans_eq (by norm_num)
  · refine le_of_eq_of_le ?_ (CodedTree.codingDist_le_diam twoTents quarter (σ quarter))
    rw [codingDist_twoTents]
    norm_num [walk_apply]

/-- The most recent common ancestor of the tops of the two tents is the root. -/
example :
    treeSegment (CodedTree.root twoTents) (CodedTree.proj twoTents quarter) ∩
        treeSegment (CodedTree.root twoTents) (CodedTree.proj twoTents (σ quarter)) =
      {CodedTree.root twoTents} := by
  -- between the two tops, `twoTents` is smallest at the time `1 / 2`, which projects to the root
  have hr : half ∈ uIcc quarter (σ quarter) := by
    refine mem_uIcc_of_le ?_ ?_ <;> rw [← Subtype.coe_le_coe] <;> norm_num
  have hgr : twoTents half = 0 := by norm_num [twoTents_apply, walk_apply]
  have hmr : twoTents half = codingMin twoTents quarter (σ quarter) :=
    le_antisymm ((le_codingMin_iff _).2 fun s _ ↦ by
      rw [hgr, twoTents_apply]
      exact abs_nonneg _) (codingMin_le _ hr)
  have hroot : CodedTree.proj twoTents half = CodedTree.root twoTents := by
    rw [CodedTree.root_def, CodedTree.proj_eq_proj_iff, codingDist_twoTents]
    norm_num [walk_apply]
  rw [CodedTree.treeSegment_inter_treeSegment twoTents_zero_le hr hmr, hroot, treeSegment_self]

end TauCeti.Examples.CodedTree
