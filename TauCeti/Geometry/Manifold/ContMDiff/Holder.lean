/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Hölder differentiability in manifold charts

A map is `C^{k,α}` at a point when its preferred coordinate representative is `C^k` on a
relative ball in the domain model, and its `k`th derivative within that ball is `α`-Hölder.
The setwise and global predicates require this local condition at each point in the set or
manifold. They allow arbitrary exponents and impose no uniform bound over the manifold.
-/

public section

open Filter Set
open scoped ContDiff Manifold NNReal Topology

namespace TauCeti

variable {E E' H H' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]

/-- Hölder regularity at a point, tested in the preferred extended charts.
The derivative and the Hölder estimate are taken within the same relative ball. -/
def ContMDiffHolderAt (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    (k : ℕ) (α : ℝ≥0) (f : M → N) (x : M) : Prop :=
  ContinuousAt f x ∧ ∃ r > 0, ∃ C : ℝ≥0,
    let s := range I ∩ Metric.ball (extChartAt I x x) r
    s ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (f ⁻¹' (extChartAt J (f x)).source) ∧
    ContDiffOn ℝ k (writtenInExtChartAt I J x f) s ∧
    HolderOnWith C α (iteratedFDerivWithin ℝ k (writtenInExtChartAt I J x f) s) s

/-- Local Hölder regularity at every point of the set. At each point the chart test
takes place in a neighborhood in the manifold. -/
def ContMDiffHolderOn (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    (k : ℕ) (α : ℝ≥0) (f : M → N) (s : Set M) : Prop :=
  ∀ x ∈ s, ContMDiffHolderAt I J k α f x

/-- Local Hölder regularity at every point of the manifold. -/
def ContMDiffHolder (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    (k : ℕ) (α : ℝ≥0) (f : M → N) : Prop :=
  ∀ x, ContMDiffHolderAt I J k α f x

variable {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {k : ℕ} {α : ℝ≥0} {f g : M → N} {x : M} {s t : Set M}

/-- The Hölder condition includes continuity at the base point. -/
theorem ContMDiffHolderAt.continuousAt (hf : ContMDiffHolderAt I J k α f x) :
    ContinuousAt f x :=
  hf.1

/-- The chart Hölder condition includes differentiability of the indicated order. -/
theorem ContMDiffHolderAt.contMDiffAt (hf : ContMDiffHolderAt I J k α f x) :
    ContMDiffAt I J k f x := by
  obtain ⟨hcont, r, hr, C, -, hd, -⟩ := hf
  refine contMDiffAt_iff.2 ⟨hcont, ?_⟩
  have hx := extChartAt_target_subset_range x (mem_extChartAt_target (I := I) x)
  rw [← contDiffWithinAt_inter (Metric.ball_mem_nhds _ hr)]
  exact hd _ ⟨hx, Metric.mem_ball_self hr⟩

/-- A local Hölder map is differentiable of the indicated order. -/
theorem ContMDiffHolder.contMDiff (hf : ContMDiffHolder I J k α f) : ContMDiff I J k f :=
  fun x ↦ (hf x).contMDiffAt

/-- On a set where a map is locally Hölder, it is differentiable within the set. -/
theorem ContMDiffHolderOn.contMDiffOn (hf : ContMDiffHolderOn I J k α f s) :
    ContMDiffOn I J k f s :=
  fun x hx ↦ (hf x hx).contMDiffAt.contMDiffWithinAt

/-- A local Hölder condition on a set restricts to subsets. -/
theorem ContMDiffHolderOn.mono (hf : ContMDiffHolderOn I J k α f s) (ht : t ⊆ s) :
    ContMDiffHolderOn I J k α f t :=
  fun x hx ↦ hf x (ht hx)

/-- A globally locally Hölder map satisfies the local condition on any set. -/
theorem ContMDiffHolder.contMDiffHolderOn (hf : ContMDiffHolder I J k α f) :
    ContMDiffHolderOn I J k α f s :=
  fun x _ ↦ hf x

/-- Local Hölder regularity can be checked on a cover. -/
theorem contMDiffHolder_of_iUnion_eq_univ {ι : Type*} {U : ι → Set M}
    (hU : ⋃ i, U i = univ) (hf : ∀ i, ContMDiffHolderOn I J k α f (U i)) :
    ContMDiffHolder I J k α f := by
  intro x
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hU ▸ mem_univ x)
  exact hf i x hi

/-- Equality near a point preserves the chart Hölder condition at that point. -/
theorem ContMDiffHolderAt.congr_of_eventuallyEq (hf : ContMDiffHolderAt I J k α f x)
    (hfg : g =ᶠ[𝓝 x] f) : ContMDiffHolderAt I J k α g x := by
  let z := extChartAt I x x
  have h₀ : g x = f x := hfg.eq_of_nhds
  have hchart : ∀ᶠ y in 𝓝[range I] z,
      g ((extChartAt I x).symm y) = f ((extChartAt I x).symm y) := by
    have he : ∀ᶠ y in map (extChartAt I x).symm (𝓝[range I] z), g y = f y := by
      rw [map_extChartAt_symm_nhdsWithin_range]
      exact hfg
    exact Filter.eventually_map.1 he
  obtain ⟨r, hr, heq⟩ := Metric.mem_nhdsWithin_iff.1 hchart
  obtain ⟨hcont, R, hR, C, hdom, hd, hH⟩ := hf
  let s := range I ∩ Metric.ball z (min r R)
  let t := range I ∩ Metric.ball z R
  have hst : s ⊆ t := inter_subset_inter_right _ (Metric.ball_subset_ball (min_le_right _ _))
  have he (y : E) (hy : y ∈ s) :
      g ((extChartAt I x).symm y) = f ((extChartAt I x).symm y) :=
     heq ⟨Metric.ball_subset_ball (min_le_left _ _) hy.2, hy.1⟩
  have hrep : EqOn (writtenInExtChartAt I J x g) (writtenInExtChartAt I J x f) s := by
    intro y hy
    simp only [writtenInExtChartAt, Function.comp_apply, h₀, he y hy]
  refine ⟨hcont.congr_of_eventuallyEq hfg, min r R, lt_min hr hR, C, ?_,
    hd.congr_mono hrep hst, ?_⟩
  · intro y hy
    obtain ⟨hy₁, hy₂⟩ := hdom (hst hy)
    exact ⟨hy₁, by simpa only [mem_preimage, h₀, he y hy] using hy₂⟩
  · intro y hy w hw
    have hderiv {a} (ha : a ∈ s) :
        iteratedFDerivWithin ℝ k (writtenInExtChartAt I J x g) s a =
          iteratedFDerivWithin ℝ k (writtenInExtChartAt I J x f) t a :=
      (iteratedFDerivWithin_congr hrep ha _).trans (iteratedFDerivWithin_subset hst
        (I.uniqueDiffOn.inter Metric.isOpen_ball) (I.uniqueDiffOn.inter Metric.isOpen_ball) hd ha)
    rw [hderiv hy, hderiv hw]
    exact hH.edist_le (hst hy) (hst hw)

/-- The local Hölder condition depends only on the germ of the map. -/
theorem contMDiffHolderAt_congr (hfg : f =ᶠ[𝓝 x] g) :
    ContMDiffHolderAt I J k α f x ↔ ContMDiffHolderAt I J k α g x :=
  ⟨fun h ↦ h.congr_of_eventuallyEq hfg.symm, fun h ↦ h.congr_of_eventuallyEq hfg⟩

private theorem exists_contDiffOn_chartBall (hf : ContMDiffAt I J k f x) :
    ∃ R > 0,
      let s := range I ∩ Metric.ball (extChartAt I x x) R
      s ⊆ (extChartAt I x).target ∩
        (extChartAt I x).symm ⁻¹' (f ⁻¹' (extChartAt J (f x)).source) ∧
      ContDiffOn ℝ k (writtenInExtChartAt I J x f) s := by
  let z := extChartAt I x x
  have hz : z ∈ range I := extChartAt_target_subset_range x (mem_extChartAt_target x)
  obtain ⟨hc, hd⟩ := contMDiffAt_iff.1 hf
  obtain ⟨t, ht, htd⟩ := (contDiffWithinAt_iff_contDiffOn_nhds (by simp)).1 hd
  rw [insert_eq_of_mem hz] at ht
  have hpre : (extChartAt I x).symm ⁻¹' (f ⁻¹' (extChartAt J (f x)).source) ∈ 𝓝[range I] z := by
    rw [← Set.preimage_comp, ← Filter.mem_map, ← Filter.map_map,
      map_extChartAt_symm_nhdsWithin_range]
    exact hc (extChartAt_source_mem_nhds (f x))
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhdsWithin_iff.1
    (inter_mem (extChartAt_target_mem_nhdsWithin x) (inter_mem hpre ht))
  exact ⟨R, hR, (fun _ hy ↦
    let h := hsub ⟨hy.2, hy.1⟩
    ⟨h.1, h.2.1⟩), htd.mono fun _ hy ↦ (hsub ⟨hy.2, hy.1⟩).2.2⟩

/-- One additional continuous derivative gives a Lipschitz bound for the top derivative
in a neighborhood of the point. -/
theorem _root_.ContMDiffAt.contMDiffHolderAt_one (hf : ContMDiffAt I J (k + 1 : ℕ) f x) :
    ContMDiffHolderAt I J k 1 f x := by
  let z := extChartAt I x x
  let F := writtenInExtChartAt I J x f
  obtain ⟨R, hR, hdom, hs⟩ := exists_contDiffOn_chartBall hf
  have hc := hf.continuousAt
  have hz : z ∈ range I := extChartAt_target_subset_range x (mem_extChartAt_target x)
  let s := range I ∩ Metric.ball z R
  have hzs : z ∈ s := ⟨hz, Metric.mem_ball_self hR⟩
  have hd' : ContDiffWithinAt ℝ 1 (iteratedFDerivWithin ℝ k F s) s z :=
    (hs z hzs).iteratedFDerivWithin_right (I.uniqueDiffOn.inter Metric.isOpen_ball)
      (by simp [add_comm]) hzs
  obtain ⟨C, V, hV, hL⟩ := hd'.exists_lipschitzOnWith (I.convex_range.inter (convex_ball _ _))
  have hn : 𝓝[s] z = 𝓝[range I] z := by
    change 𝓝[range I ∩ Metric.ball z R] z = _
    exact (nhdsWithin_restrict' _ (Metric.ball_mem_nhds _ hR)).symm
  rw [hn] at hV
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhdsWithin_iff.1 hV
  let u := range I ∩ Metric.ball z (min r R)
  have hus : u ⊆ s := inter_subset_inter_right _ (Metric.ball_subset_ball (min_le_right _ _))
  have hsu : ContDiffOn ℝ k F s := hs.of_le (by exact_mod_cast Nat.le_succ k)
  refine ⟨hc, min r R, lt_min hr hR, C, hus.trans hdom, hsu.mono hus, ?_⟩
  intro y hy w hw
  have hderiv {a} (ha : a ∈ u) :=
    iteratedFDerivWithin_subset hus (I.uniqueDiffOn.inter Metric.isOpen_ball)
      (I.uniqueDiffOn.inter Metric.isOpen_ball) hsu ha
  rw [hderiv hy, hderiv hw]
  exact hL.holderOnWith.edist_le (hrV ⟨Metric.ball_subset_ball (min_le_left _ _) hy.2, hy.1⟩)
    (hrV ⟨Metric.ball_subset_ball (min_le_left _ _) hw.2, hw.1⟩)

/-- A map with one additional continuous derivative has locally Lipschitz top derivative
in the preferred manifold charts. -/
theorem _root_.ContMDiff.contMDiffHolder_one (hf : ContMDiff I J (k + 1 : ℕ) f) :
    ContMDiffHolder I J k 1 f :=
  fun x ↦ (hf x).contMDiffHolderAt_one

/-- At exponent zero the chart Hölder condition is ordinary differentiability of order `k`. -/
@[simp]
theorem contMDiffHolderAt_zero_iff :
    ContMDiffHolderAt I J k 0 f x ↔ ContMDiffAt I J k f x := by
  refine ⟨ContMDiffHolderAt.contMDiffAt, fun hf ↦ ?_⟩
  let z := extChartAt I x x
  let F := writtenInExtChartAt I J x f
  obtain ⟨R, hR, hdom, hs⟩ := exists_contDiffOn_chartBall hf
  let s := range I ∩ Metric.ball z R
  let D := iteratedFDerivWithin ℝ k F s
  have hz : z ∈ s :=
    ⟨extChartAt_target_subset_range x (mem_extChartAt_target x), Metric.mem_ball_self hR⟩
  have hD : ContinuousWithinAt D s z :=
    hs.continuousOn_iteratedFDerivWithin le_rfl (I.uniqueDiffOn.inter Metric.isOpen_ball) z hz
  have hnear : D ⁻¹' Metric.ball (D z) 1 ∈ 𝓝[range I] z := by
    rw [nhdsWithin_restrict' _ (Metric.ball_mem_nhds _ hR)]
    exact hD (Metric.ball_mem_nhds _ zero_lt_one)
  obtain ⟨r, hr, hrD⟩ := Metric.mem_nhdsWithin_iff.1 hnear
  let u := range I ∩ Metric.ball z (min r R)
  have hus : u ⊆ s := inter_subset_inter_right _ (Metric.ball_subset_ball (min_le_right _ _))
  obtain ⟨C, hC⟩ := Metric.isBounded_iff_nndist.1 (Metric.isBounded_ball (x := D z) (r := 1))
  refine ⟨hf.continuousAt, min r R, lt_min hr hR, C, hus.trans hdom, hs.mono hus, ?_⟩
  intro y hy w hw
  have hderiv {a} (ha : a ∈ u) : iteratedFDerivWithin ℝ k F u a = D a :=
    iteratedFDerivWithin_subset hus (I.uniqueDiffOn.inter Metric.isOpen_ball)
      (I.uniqueDiffOn.inter Metric.isOpen_ball) hs ha
  have hm (a : E) (ha : a ∈ u) : D a ∈ Metric.ball (D z) 1 :=
    hrD ⟨Metric.ball_subset_ball (min_le_left _ _) ha.2, ha.1⟩
  change edist (iteratedFDerivWithin ℝ k F u y) (iteratedFDerivWithin ℝ k F u w) ≤ _
  rw [hderiv hy, hderiv hw]
  simpa only [NNReal.coe_zero, ENNReal.rpow_zero, mul_one, edist_nndist, ENNReal.coe_le_coe]
    using hC (hm y hy) (hm w hw)

/-- At exponent zero the global local class agrees with ordinary manifold differentiability. -/
@[simp]
theorem contMDiffHolder_zero_iff :
    ContMDiffHolder I J k 0 f ↔ ContMDiff I J k f :=
  ⟨ContMDiffHolder.contMDiff, fun hf x ↦ contMDiffHolderAt_zero_iff.2 (hf x)⟩

/-- On a relative ball, a Hölder estimate also holds at any smaller exponent. -/
theorem ContMDiffHolderAt.of_exponent_le {β : ℝ≥0}
    (hf : ContMDiffHolderAt I J k α f x) (hβα : β ≤ α) :
    ContMDiffHolderAt I J k β f x := by
  obtain ⟨hc, r, hr, C, hdom, hd, hH⟩ := hf
  obtain ⟨D, hD⟩ := Metric.isBounded_iff_nndist.1
    (Metric.isBounded_ball (x := extChartAt I x x) (r := r))
  exact ⟨hc, r, hr, _, hdom, hd, HolderOnWith.of_le
    (fun y hy w hw ↦ by simpa only [edist_nndist, ENNReal.coe_le_coe] using hD hy.2 hw.2) hH hβα⟩

/-- Lowering the order and exponent preserves local Hölder regularity when the new exponent
is at most one and the combined order does not increase. -/
theorem ContMDiffHolderAt.of_le {j : ℕ} {β : ℝ≥0}
    (hf : ContMDiffHolderAt I J k α f x) (hj : j ≤ k) (hβ : β ≤ 1)
    (horder : (j : ℝ≥0) + β ≤ (k : ℝ≥0) + α) :
    ContMDiffHolderAt I J j β f x := by
  obtain hjk | rfl := lt_or_eq_of_le hj
  · have hd : ContMDiffAt I J (j + 1 : ℕ) f x :=
      hf.contMDiffAt.of_le (by exact_mod_cast Nat.succ_le_of_lt hjk)
    exact hd.contMDiffHolderAt_one.of_exponent_le hβ
  · exact hf.of_exponent_le ((add_le_add_iff_left _).1 horder)

/-- Lowering the order and exponent preserves the local Hölder class. -/
theorem ContMDiffHolder.of_le {j : ℕ} {β : ℝ≥0}
    (hf : ContMDiffHolder I J k α f) (hj : j ≤ k) (hβ : β ≤ 1)
    (horder : (j : ℝ≥0) + β ≤ (k : ℝ≥0) + α) :
    ContMDiffHolder I J j β f :=
  fun x ↦ (hf x).of_le hj hβ horder

/-- Smooth maps are locally Hölder in every finite order for exponents at most one. -/
theorem _root_.ContMDiff.contMDiffHolder_of_top (hf : ContMDiff I J ∞ f) (hα : α ≤ 1) :
    ContMDiffHolder I J k α f :=
  fun x ↦ ((hf x).of_le (show (k + 1 : ℕ) ≤ (∞ : ℕ∞ω) by simp))
    |>.contMDiffHolderAt_one.of_exponent_le hα

/-- The identity is locally Hölder in each finite order. -/
theorem contMDiffHolder_id (hα : α ≤ 1) : ContMDiffHolder I I k α (id : M → M) :=
  contMDiff_id.contMDiffHolder_of_top hα

/-- Constant maps are locally Hölder in each finite order. -/
theorem contMDiffHolder_const (c : N) (hα : α ≤ 1) :
    ContMDiffHolder I J k α (fun _ : M ↦ c) :=
  contMDiff_const.contMDiffHolder_of_top hα

/-- The first projection is locally Hölder in each finite order. -/
theorem contMDiffHolder_fst (hα : α ≤ 1) :
    ContMDiffHolder (I.prod J) I k α (@Prod.fst M N) :=
  contMDiff_fst.contMDiffHolder_of_top hα

/-- The second projection is locally Hölder in each finite order. -/
theorem contMDiffHolder_snd (hα : α ≤ 1) :
    ContMDiffHolder (I.prod J) J k α (@Prod.snd M N) :=
  contMDiff_snd.contMDiffHolder_of_top hα

/-- An extended chart has local Hölder regularity at every point of its source. -/
theorem contMDiffHolderOn_extChartAt [IsManifold I ∞ M] (x : M) (hα : α ≤ 1) :
    ContMDiffHolderOn I 𝓘(ℝ, E) k α (extChartAt I x) (extChartAt I x).source := by
  intro y hy
  have hd : ContMDiffAt I 𝓘(ℝ, E) (k + 1 : ℕ) (extChartAt I x) y :=
    ((contMDiffOn_extChartAt (n := ∞) (I := I) (x := x)).contMDiffAt
      (by simpa only [← extChartAt_source I] using extChartAt_source_mem_nhds' hy)).of_le (by simp)
  exact hd.contMDiffHolderAt_one.of_exponent_le hα

end TauCeti
