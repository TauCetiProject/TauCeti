/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.Topology.MetricSpace.Holder
import TauCeti.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.ExtChartAt.Prod
import TauCeti.Geometry.Manifold.ExtChartAt.WrittenInModelSpace
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import TauCeti.Topology.MetricSpace.Holder
import TauCeti.Analysis.Holder.CompLinear
import TauCeti.Analysis.Holder.Leibniz

/-!
# Hölder differentiability in manifold charts

A map is `C^{k,α}` at a point when its preferred coordinate representative is `C^k` on a relative
ball in the domain model, and its `k`th derivative within that ball is `α`-Hölder. The setwise and
global predicates require this local condition at each point in the set or manifold. They allow
arbitrary exponents and impose no uniform bound over the manifold. A continuous `α`-Hölder map
between normed spaces is `C^{0,α}` (`HolderWith.contMDiffHolder_zero`). For maps into a normed space
the class is closed under finite sums, differences, negation, constant multiples and continuous
linear maps of the values (`TauCeti.ContMDiffHolderAt.add`, `TauCeti.ContMDiffHolderAt.sum`,
`TauCeti.ContMDiffHolderAt.continuousLinearMap_comp` and their `On` and global versions). For
`α ≤ 1` it is also closed under continuous bilinear maps of the values
(`TauCeti.ContMDiffHolderAt.continuousLinearMap_comp₂`), so under products with real functions
(`TauCeti.ContMDiffHolderAt.smul`) and, for maps into a normed algebra, under products
(`TauCeti.ContMDiffHolderAt.mul`), and under congruence of fields of bilinear forms by fields of
linear maps (`TauCeti.ContMDiffHolderAt.bilinearComp`), each with `On` and global versions. The
bound on the relative chart ball is the Leibniz rule within a set,
`ContinuousLinearMap.exists_holderOnWith_iteratedFDerivWithin_comp₂_of_convex`.

The chart-based formulation is motivated by Kevin Buzzard's team, *100 definitions for Tau Ceti:
textbook versions* (22 October 2026), Definition 32.2(b) and Remark 32(3). That scalar definition
uses admissible compact charts. Here the local chart test applies to maps between manifolds
with corners.

The pair of two `C^{k,α}` maps is `C^{k,α}` into the product (`TauCeti.ContMDiffHolderAt.prodMk`).
-/

public section

open Filter Set
open scoped ContDiff ENNReal Manifold NNReal Topology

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

/-- The pointwise condition is equivalent to continuity and the indicated chart-ball test. -/
theorem contMDiffHolderAt_iff :
    ContMDiffHolderAt I J k α f x ↔
      ContinuousAt f x ∧ ∃ r > 0, ∃ C : ℝ≥0,
        let s := range I ∩ Metric.ball (extChartAt I x x) r
        s ⊆ (extChartAt I x).target ∩
          (extChartAt I x).symm ⁻¹' (f ⁻¹' (extChartAt J (f x)).source) ∧
        ContDiffOn ℝ k (writtenInExtChartAt I J x f) s ∧
        HolderOnWith C α (iteratedFDerivWithin ℝ k (writtenInExtChartAt I J x f) s) s :=
  Iff.rfl

/-- The setwise condition holds exactly when the pointwise condition holds at each member. -/
theorem contMDiffHolderOn_iff :
    ContMDiffHolderOn I J k α f s ↔ ∀ x ∈ s, ContMDiffHolderAt I J k α f x :=
  Iff.rfl

/-- The global condition holds exactly when the pointwise condition holds everywhere. -/
theorem contMDiffHolder_iff :
    ContMDiffHolder I J k α f ↔ ∀ x, ContMDiffHolderAt I J k α f x :=
  Iff.rfl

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

/-- Shrinking a relative chart ball keeps a Hölder bound for the top derivative: on the smaller
ball, the derivative within it agrees with the derivative within a larger ball on which the map
is `C^k`. -/
theorem holderOnWith_iteratedFDerivWithin_inter_ball_of_le {G : E → E'} {z : E} {r R : ℝ}
    {C : ℝ≥0} (hrR : r ≤ R) (hG : ContDiffOn ℝ k G (range I ∩ Metric.ball z R))
    (hH : HolderOnWith C α (iteratedFDerivWithin ℝ k G (range I ∩ Metric.ball z R))
      (range I ∩ Metric.ball z r)) :
    HolderOnWith C α (iteratedFDerivWithin ℝ k G (range I ∩ Metric.ball z r))
      (range I ∩ Metric.ball z r) :=
  hH.congr fun _ ha ↦ (iteratedFDerivWithin_subset
    (inter_subset_inter_right _ (Metric.ball_subset_ball hrR))
    (I.uniqueDiffOn.inter Metric.isOpen_ball) (I.uniqueDiffOn.inter Metric.isOpen_ball) hG ha).symm

/-- The relative chart ball of radius `min r₁ r₂` lies in the relative chart balls of radii `r₁`
and `r₂`, and has unique derivatives: the common chart domain of two maps. -/
private theorem inter_ball_min_subset (z : E) (r₁ r₂ : ℝ) :
    range I ∩ Metric.ball z (min r₁ r₂) ⊆ range I ∩ Metric.ball z r₁ ∧
      range I ∩ Metric.ball z (min r₁ r₂) ⊆ range I ∩ Metric.ball z r₂ ∧
      UniqueDiffOn ℝ (range I ∩ Metric.ball z (min r₁ r₂)) :=
  ⟨inter_subset_inter_right _ (Metric.ball_subset_ball (min_le_left _ _)),
    inter_subset_inter_right _ (Metric.ball_subset_ball (min_le_right _ _)),
    I.uniqueDiffOn.inter Metric.isOpen_ball⟩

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
  · exact (holderOnWith_iteratedFDerivWithin_inter_ball_of_le (min_le_right _ _) hd
      (hH.mono hst)).congr fun a ha ↦ (iteratedFDerivWithin_congr hrep ha _).symm

/-- The local Hölder condition depends only on the germ of the map. -/
theorem contMDiffHolderAt_congr (hfg : f =ᶠ[𝓝 x] g) :
    ContMDiffHolderAt I J k α f x ↔ ContMDiffHolderAt I J k α g x :=
  ⟨fun h ↦ h.congr_of_eventuallyEq hfg.symm, fun h ↦ h.congr_of_eventuallyEq hfg⟩

/-- A map continuous at `x` whose representative is `C^k` on a relative chart ball inside its chart
domain is `C^{k,α}` at `x` once the `k`th derivative within that ball is `α`-Hölder on some smaller
relative ball around the chart image of `x`. -/
theorem contMDiffHolderAt_of_holderOnWith_inter_ball {R ρ : ℝ} {L : ℝ≥0} (hc : ContinuousAt f x)
    (hR : 0 < R) (hρ : 0 < ρ)
    (hdom : range I ∩ Metric.ball (extChartAt I x x) R ⊆ (extChartAt I x).target ∩
      (extChartAt I x).symm ⁻¹' (f ⁻¹' (extChartAt J (f x)).source))
    (hd : ContDiffOn ℝ k (writtenInExtChartAt I J x f) (range I ∩ Metric.ball (extChartAt I x x) R))
    (hH : HolderOnWith L α (iteratedFDerivWithin ℝ k (writtenInExtChartAt I J x f)
      (range I ∩ Metric.ball (extChartAt I x x) R))
      (range I ∩ Metric.ball (extChartAt I x x) R ∩ Metric.ball (extChartAt I x x) ρ)) :
    ContMDiffHolderAt I J k α f x := by
  have hsub : range I ∩ Metric.ball (extChartAt I x x) (min R ρ) ⊆
      range I ∩ Metric.ball (extChartAt I x x) R :=
    inter_subset_inter_right _ (Metric.ball_subset_ball (min_le_left _ _))
  exact ⟨hc, min R ρ, lt_min hR hρ, L, hsub.trans hdom, hd.mono hsub,
    holderOnWith_iteratedFDerivWithin_inter_ball_of_le (min_le_left _ _) hd
      (hH.mono fun z hz ↦ ⟨hsub hz, Metric.ball_subset_ball (min_le_right _ _) hz.2⟩)⟩

/-- The chart test of a `C^{k,α}` map at `x` can be carried out on a relative chart ball whose image
under the inverse extended chart lies in any prescribed neighbourhood `U` of `x`. -/
theorem ContMDiffHolderAt.exists_chartBall_subset {U : Set M} (hf : ContMDiffHolderAt I J k α f x)
    (hU : U ∈ 𝓝 x) : ∃ r > 0, ∃ C : ℝ≥0,
      let s := range I ∩ Metric.ball (extChartAt I x x) r
      s ⊆ (extChartAt I x).target ∩
        (extChartAt I x).symm ⁻¹' (f ⁻¹' (extChartAt J (f x)).source ∩ U) ∧
      ContDiffOn ℝ k (writtenInExtChartAt I J x f) s ∧
      HolderOnWith C α (iteratedFDerivWithin ℝ k (writtenInExtChartAt I J x f) s) s := by
  obtain ⟨ε, hε, hεU⟩ := exists_ball_inter_range_subset_extChartAt (I := I) hU
  obtain ⟨-, r, hr, C, hdom, hd, hH⟩ := hf
  have hsub : range I ∩ Metric.ball (extChartAt I x x) (min r ε) ⊆
      range I ∩ Metric.ball (extChartAt I x x) r :=
    inter_subset_inter_right _ (Metric.ball_subset_ball (min_le_left _ _))
  refine ⟨min r ε, lt_min hr hε, C, fun z hz ↦ ?_, hd.mono hsub,
    holderOnWith_iteratedFDerivWithin_inter_ball_of_le (min_le_left _ _) hd (hH.mono hsub)⟩
  obtain ⟨hz₁, hz₂⟩ := hdom (hsub hz)
  exact ⟨hz₁, hz₂, (hεU ⟨Metric.ball_subset_ball (min_le_right _ _) hz.2, hz.1⟩).2⟩

/-- One additional continuous derivative gives a Lipschitz bound for the top derivative
in a neighborhood of the point. -/
theorem _root_.ContMDiffAt.contMDiffHolderAt_one (hf : ContMDiffAt I J (k + 1 : ℕ) f x) :
    ContMDiffHolderAt I J k 1 f x := by
  let z := extChartAt I x x
  let F := writtenInExtChartAt I J x f
  obtain ⟨R, hR, hdom, hs⟩ := hf.exists_contDiffOn_chartBall (by simp)
  have hc := hf.continuousAt
  have hz : z ∈ range I := extChartAt_target_subset_range x (mem_extChartAt_target x)
  let s := range I ∩ Metric.ball z R
  have hzs : z ∈ s := ⟨hz, Metric.mem_ball_self hR⟩
  have hd' : ContDiffWithinAt ℝ 1 (iteratedFDerivWithin ℝ k F s) s z :=
    (hs z hzs).iteratedFDerivWithin_right (I.uniqueDiffOn.inter Metric.isOpen_ball)
      (by simp [add_comm]) hzs
  obtain ⟨C, V, hV, hL⟩ := hd'.exists_lipschitzOnWith (I.convex_range.inter (convex_ball _ _))
  have hn : 𝓝[s] z = 𝓝[range I] z :=
    (nhdsWithin_restrict' _ (Metric.ball_mem_nhds _ hR)).symm
  rw [hn] at hV
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhdsWithin_iff.1 hV
  let u := range I ∩ Metric.ball z (min r R)
  have hus : u ⊆ s := inter_subset_inter_right _ (Metric.ball_subset_ball (min_le_right _ _))
  have hsu : ContDiffOn ℝ k F s := hs.of_le (by exact_mod_cast Nat.le_succ k)
  refine ⟨hc, min r R, lt_min hr hR, C, hus.trans hdom, hsu.mono hus,
    holderOnWith_iteratedFDerivWithin_inter_ball_of_le (min_le_right _ _) hsu
      (hL.holderOnWith.mono fun a ha ↦ hrV ⟨Metric.ball_subset_ball (min_le_left _ _) ha.2, ha.1⟩)⟩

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
  obtain ⟨R, hR, hdom, hs⟩ := hf.exists_contDiffOn_chartBall (by simp)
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
  obtain ⟨C, hC⟩ := Metric.isBounded_iff_nnDist.1 (Metric.isBounded_ball (x := D z) (r := 1))
  have hm (a : E) (ha : a ∈ u) : D a ∈ Metric.ball (D z) 1 :=
    hrD ⟨Metric.ball_subset_ball (min_le_left _ _) ha.2, ha.1⟩
  have hbound : HolderOnWith C 0 D u := fun y hy w hw ↦ by
    simpa only [NNReal.coe_zero, ENNReal.rpow_zero, mul_one, eDist_nnDist, ENNReal.coe_le_coe]
      using hC (hm y hy) (hm w hw)
  exact ⟨hf.continuousAt, min r R, lt_min hr hR, C, hus.trans hdom, hs.mono hus,
    holderOnWith_iteratedFDerivWithin_inter_ball_of_le (min_le_right _ _) hs hbound⟩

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
  obtain ⟨D, hD⟩ := Metric.isBounded_iff_nnDist.1
    (Metric.isBounded_ball (x := extChartAt I x x) (r := r))
  exact ⟨hc, r, hr, _, hdom, hd, HolderOnWith.of_le
    (fun y hy w hw ↦ by simpa only [eDist_nnDist, ENNReal.coe_le_coe] using hD hy.2 hw.2) hH hβα⟩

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

/-- Lowering the order and exponent preserves local Hölder regularity on a set. -/
theorem ContMDiffHolderOn.of_le {j : ℕ} {β : ℝ≥0}
    (hf : ContMDiffHolderOn I J k α f s) (hj : j ≤ k) (hβ : β ≤ 1)
    (horder : (j : ℝ≥0) + β ≤ (k : ℝ≥0) + α) :
    ContMDiffHolderOn I J j β f s :=
  fun x hx ↦ (hf x hx).of_le hj hβ horder

/-- Lowering the order and exponent preserves the local Hölder class. -/
theorem ContMDiffHolder.of_le {j : ℕ} {β : ℝ≥0}
    (hf : ContMDiffHolder I J k α f) (hj : j ≤ k) (hβ : β ≤ 1)
    (horder : (j : ℝ≥0) + β ≤ (k : ℝ≥0) + α) :
    ContMDiffHolder I J j β f :=
  fun x ↦ (hf x).of_le hj hβ horder

/-- The local Hölder class at exponent `α` is contained in the one at any smaller exponent. -/
theorem ContMDiffHolder.of_exponent_le {β : ℝ≥0}
    (hf : ContMDiffHolder I J k α f) (hβα : β ≤ α) :
    ContMDiffHolder I J k β f :=
  fun x ↦ (hf x).of_exponent_le hβα

/-- On an open set, a map with one additional continuous derivative is locally Hölder for every
exponent at most one. -/
theorem _root_.ContMDiffOn.contMDiffHolderOn (hf : ContMDiffOn I J (k + 1 : ℕ) f s)
    (hs : IsOpen s) (hα : α ≤ 1) : ContMDiffHolderOn I J k α f s :=
  fun _ hx ↦ (hf.contMDiffAt (hs.mem_nhds hx)).contMDiffHolderAt_one.of_exponent_le hα

/-- Smooth maps are locally Hölder in every finite order for exponents at most one. -/
theorem _root_.ContMDiff.contMDiffHolder_of_top (hf : ContMDiff I J ∞ f) (hα : α ≤ 1) :
    ContMDiffHolder I J k α f := by
  have horder : (k + 1 : ℕ) ≤ (∞ : ℕ∞ω) := by simp
  exact fun x ↦ ((hf x).of_le horder).contMDiffHolderAt_one.of_exponent_le hα

/-- The identity is locally Hölder in each finite order. -/
theorem contMDiffHolder_id (hα : α ≤ 1) : ContMDiffHolder I I k α (id : M → M) :=
  contMDiff_id.contMDiffHolder_of_top hα

/-- Constant maps are locally Hölder in each finite order. -/
theorem contMDiffHolder_const (c : N) :
    ContMDiffHolder I J k α (fun _ : M ↦ c) := by
  intro x
  have hc : ContMDiffAt I J k (fun _ : M ↦ c) x := contMDiffAt_const
  obtain ⟨r, hr, hdom, hd⟩ := hc.exists_contDiffOn_chartBall (by simp)
  refine ⟨continuousAt_const, r, hr, 0, hdom, hd, ?_⟩
  let s := range I ∩ Metric.ball (extChartAt I x x) r
  have hrep : writtenInExtChartAt I J x (fun _ : M ↦ c) =
      fun _ : E ↦ extChartAt J c c := rfl
  rw [hrep]
  by_cases hk : k = 0
  · subst k
    rw [holderOnWith_iteratedFDerivWithin_zero_iff]
    exact HolderWith.const.holderOnWith s
  · rw [iteratedFDerivWithin_const_of_ne hk]
    exact HolderWith.zero.holderOnWith s

/-- The first projection is locally Hölder in each finite order. -/
theorem contMDiffHolder_fst (hα : α ≤ 1) :
    ContMDiffHolder (I.prod J) I k α (@Prod.fst M N) :=
  contMDiff_fst.contMDiffHolder_of_top hα

/-- The second projection is locally Hölder in each finite order. -/
theorem contMDiffHolder_snd (hα : α ≤ 1) :
    ContMDiffHolder (I.prod J) J k α (@Prod.snd M N) :=
  contMDiff_snd.contMDiffHolder_of_top hα

section ProdMk

variable {E'' H'' N' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  [TopologicalSpace N'] [ChartedSpace H'' N'] {J' : ModelWithCorners ℝ E'' H''} {g' : M → N'}

/-- The pair of two maps that are `C^{k,α}` at `x` is `C^{k,α}` at `x` into the product. -/
theorem ContMDiffHolderAt.prodMk (hf : ContMDiffHolderAt I J k α f x)
    (hg : ContMDiffHolderAt I J' k α g' x) :
    ContMDiffHolderAt I (J.prod J') k α (fun y ↦ (f y, g' y)) x := by
  obtain ⟨hcf, r₁, hr₁, C₁, hdom₁, hd₁, hH₁⟩ := hf
  obtain ⟨hcg, r₂, hr₂, C₂, hdom₂, hd₂, hH₂⟩ := hg
  let z := extChartAt I x x
  let s := range I ∩ Metric.ball z (min r₁ r₂)
  obtain ⟨hs₁, hs₂, -⟩ := inter_ball_min_subset (I := I) z r₁ r₂
  have hU (r : ℝ) : UniqueDiffOn ℝ (range I ∩ Metric.ball z r) :=
    I.uniqueDiffOn.inter Metric.isOpen_ball
  refine ⟨hcf.prodMk hcg, min r₁ r₂, lt_min hr₁ hr₂, max C₁ C₂, fun y hy ↦ ?_, ?_, ?_⟩
  · refine ⟨(hdom₁ (hs₁ hy)).1, ?_⟩
    simp only [mem_preimage, extChartAt_prod, PartialEquiv.prod_source, mem_prod]
    exact ⟨(hdom₁ (hs₁ hy)).2, (hdom₂ (hs₂ hy)).2⟩
  · rw [writtenInExtChartAt_prodMk]
    exact (hd₁.mono hs₁).prodMk (hd₂.mono hs₂)
  · -- The pair of derivatives is Hölder, and `ContinuousMultilinearMap.prodL` is an isometry.
    have hpair := (hH₁.mono hs₁).prodMk (hH₂.mono hs₂)
    intro a ha b hb
    have hderiv {c} (hc : c ∈ s) :
        iteratedFDerivWithin ℝ k (writtenInExtChartAt I (J.prod J') x fun y ↦ (f y, g' y)) s c =
          ContinuousMultilinearMap.prodL ℝ (fun _ : Fin k ↦ E) E' E''
            (iteratedFDerivWithin ℝ k (writtenInExtChartAt I J x f) (range I ∩ Metric.ball z r₁) c,
              iteratedFDerivWithin ℝ k (writtenInExtChartAt I J' x g')
                (range I ∩ Metric.ball z r₂) c) := by
      rw [writtenInExtChartAt_prodMk,
        iteratedFDerivWithin_prodMk (hd₁.mono hs₁ c hc) (hd₂.mono hs₂ c hc) (hU _) hc le_rfl,
        iteratedFDerivWithin_subset hs₁ (hU _) (hU _) hd₁ hc,
        iteratedFDerivWithin_subset hs₂ (hU _) (hU _) hd₂ hc, ContinuousMultilinearMap.prodL_apply,
        Equiv.toFun_as_coe, ContinuousMultilinearMap.prodEquiv_apply]
    rw [hderiv ha, hderiv hb, LinearIsometryEquiv.edist_map]
    exact hpair a ha b hb

/-- The pair of two maps that are `C^{k,α}` on `s` is `C^{k,α}` on `s`. -/
theorem ContMDiffHolderOn.prodMk (hf : ContMDiffHolderOn I J k α f s)
    (hg : ContMDiffHolderOn I J' k α g' s) :
    ContMDiffHolderOn I (J.prod J') k α (fun y ↦ (f y, g' y)) s :=
  fun x hx ↦ (hf x hx).prodMk (hg x hx)

/-- The pair of two `C^{k,α}` maps is `C^{k,α}`. -/
theorem ContMDiffHolder.prodMk (hf : ContMDiffHolder I J k α f)
    (hg : ContMDiffHolder I J' k α g') :
    ContMDiffHolder I (J.prod J') k α (fun y ↦ (f y, g' y)) :=
  fun x ↦ (hf x).prodMk (hg x)

end ProdMk

/-- An extended chart has local Hölder regularity at every point of its source. -/
theorem contMDiffHolderOn_extChartAt [IsManifold I (k + 1 : ℕ) M] (x : M) (hα : α ≤ 1) :
    ContMDiffHolderOn I 𝓘(ℝ, E) k α (extChartAt I x) (extChartAt I x).source := by
  intro y hy
  have hd : ContMDiffAt I 𝓘(ℝ, E) (k + 1 : ℕ) (extChartAt I x) y :=
    contMDiffAt_extChartAt' (I := I) (x := x) (by simpa only [extChartAt_source] using hy)
  exact hd.contMDiffHolderAt_one.of_exponent_le hα

section NormedSpace

/-! ### Maps into a normed space

For maps into a normed space `F`, with the model `𝓘(ℝ, F)` on the target, the chart representative
is the map read in the source chart, so the class is a vector space and is preserved by continuous
linear maps of the values. -/

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {u v : M → F}

/-- In model vector spaces, local Hölder differentiability gives a Hölder estimate on the
ordinary iterated derivative throughout an open ball. -/
theorem ContMDiffHolderAt.exists_holderOnWith_iteratedFDeriv_ball {f : E → F} {x : E}
    (h : ContMDiffHolderAt 𝓘(ℝ, E) 𝓘(ℝ, F) k α f x) :
    ∃ r > 0, ∃ C : ℝ≥0, HolderOnWith C α (iteratedFDeriv ℝ k f) (Metric.ball x r) := by
  obtain ⟨-, r, hr, C, -, -, hC⟩ := contMDiffHolderAt_iff.1 h
  simp only [modelWithCornersSelf_coe, range_id, univ_inter, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, id_eq, writtenInExtChartAt_model_space] at hC
  exact ⟨r, hr, C, hC.congr fun y hy ↦
    iteratedFDerivWithin_of_isOpen k Metric.isOpen_ball hy⟩

/-- A continuous `α`-Hölder map between normed spaces is `C^{0,α}` in the model charts. -/
theorem _root_.HolderWith.contMDiffHolder_zero {C : ℝ≥0} {g : E → F} (hg : HolderWith C α g)
    (hc : Continuous g) : ContMDiffHolder 𝓘(ℝ, E) 𝓘(ℝ, F) 0 α g := by
  refine contMDiffHolder_iff.2 fun y ↦ contMDiffHolderAt_iff.2 ?_
  have hw : writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, F) y g = g := by simp
  refine ⟨hc.continuousAt, 1, one_pos, C, by simp, ?_, ?_⟩
  · simpa [hw] using hc.continuousOn
  · rw [hw, holderOnWith_iteratedFDerivWithin_zero_iff]
    exact hg.holderOnWith _

/-- The sum of two maps into a normed space that are `C^{k,α}` at `x` is `C^{k,α}` at `x`. -/
theorem ContMDiffHolderAt.add (hu : ContMDiffHolderAt I 𝓘(ℝ, F) k α u x)
    (hv : ContMDiffHolderAt I 𝓘(ℝ, F) k α v x) : ContMDiffHolderAt I 𝓘(ℝ, F) k α (u + v) x := by
  obtain ⟨hcu, r₁, hr₁, C₁, hdom₁, hd₁, hH₁⟩ := hu
  obtain ⟨hcv, r₂, hr₂, C₂, -, hd₂, hH₂⟩ := hv
  let z := extChartAt I x x
  obtain ⟨hs₁, hs₂, hU⟩ := inter_ball_min_subset (I := I) z r₁ r₂
  have hrep : writtenInExtChartAt I 𝓘(ℝ, F) x (u + v) =
      writtenInExtChartAt I 𝓘(ℝ, F) x u + writtenInExtChartAt I 𝓘(ℝ, F) x v := by
    simp only [writtenInExtChartAt_modelWithCornersSelf, Pi.add_comp]
  refine ⟨hcu.add hcv, min r₁ r₂, lt_min hr₁ hr₂, C₁ + C₂, fun y hy ↦ ?_, ?_, ?_⟩
  · exact ⟨(hdom₁ (hs₁ hy)).1, by simp⟩
  · rw [hrep]
    exact (hd₁.mono hs₁).add (hd₂.mono hs₂)
  · refine ((holderOnWith_iteratedFDerivWithin_inter_ball_of_le (min_le_left _ _) hd₁
      (hH₁.mono hs₁)).add (holderOnWith_iteratedFDerivWithin_inter_ball_of_le (min_le_right _ _)
      hd₂ (hH₂.mono hs₂))).congr fun a ha ↦ ?_
    rw [hrep, iteratedFDerivWithin_add_apply (hd₁.mono hs₁ a ha) (hd₂.mono hs₂ a ha) hU ha,
      Pi.add_apply]

/-- A finite sum of maps into a normed space that are `C^{k,α}` at `x` is `C^{k,α}` at `x`. -/
theorem ContMDiffHolderAt.sum {ι : Type*} {t : Finset ι} {w : ι → M → F}
    (hw : ∀ i ∈ t, ContMDiffHolderAt I 𝓘(ℝ, F) k α (w i) x) :
    ContMDiffHolderAt I 𝓘(ℝ, F) k α (fun y ↦ ∑ i ∈ t, w i y) x := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using contMDiffHolder_const (0 : F) x
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hw i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hw j (Finset.mem_insert_of_mem hj))

/-- Composing a map into a normed space that is `C^{k,α}` at `x` with a continuous linear map of
the values gives a map that is `C^{k,α}` at `x`. -/
theorem ContMDiffHolderAt.continuousLinearMap_comp (L : F →L[ℝ] G)
    (hu : ContMDiffHolderAt I 𝓘(ℝ, F) k α u x) : ContMDiffHolderAt I 𝓘(ℝ, G) k α (L ∘ u) x := by
  obtain ⟨hc, r, hr, C, hdom, hd, hH⟩ := hu
  have hU : UniqueDiffOn ℝ (range I ∩ Metric.ball (extChartAt I x x) r) :=
    I.uniqueDiffOn.inter Metric.isOpen_ball
  have hrep : writtenInExtChartAt I 𝓘(ℝ, G) x (L ∘ u) =
      L ∘ writtenInExtChartAt I 𝓘(ℝ, F) x u := by
    rw [writtenInExtChartAt_modelWithCornersSelf, writtenInExtChartAt_modelWithCornersSelf,
      Function.comp_assoc]
  refine ⟨L.continuous.continuousAt.comp hc, r, hr, ‖L‖₊ * C, fun y hy ↦ ?_, ?_, ?_⟩
  · exact ⟨(hdom hy).1, by simp⟩
  · rw [hrep]
    exact L.contDiff.comp_contDiffOn hd
  · rw [hrep]
    exact L.holderOnWith_iteratedFDerivWithin_comp_left hU hd hH

/-- The negation of a map into a normed space that is `C^{k,α}` at `x` is `C^{k,α}` at `x`. -/
theorem ContMDiffHolderAt.neg (hu : ContMDiffHolderAt I 𝓘(ℝ, F) k α u x) :
    ContMDiffHolderAt I 𝓘(ℝ, F) k α (-u) x := by
  simpa only [FunLike.coe_neg, ContinuousLinearMap.coe_id', Pi.neg_comp,
    Function.id_comp] using hu.continuousLinearMap_comp (-ContinuousLinearMap.id ℝ F)

/-- The difference of two maps into a normed space that are `C^{k,α}` at `x` is `C^{k,α}` at
`x`. -/
theorem ContMDiffHolderAt.sub (hu : ContMDiffHolderAt I 𝓘(ℝ, F) k α u x)
    (hv : ContMDiffHolderAt I 𝓘(ℝ, F) k α v x) : ContMDiffHolderAt I 𝓘(ℝ, F) k α (u - v) x := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

/-- A constant multiple of a map into a normed space that is `C^{k,α}` at `x` is `C^{k,α}` at
`x`. -/
theorem ContMDiffHolderAt.const_smul (c : ℝ) (hu : ContMDiffHolderAt I 𝓘(ℝ, F) k α u x) :
    ContMDiffHolderAt I 𝓘(ℝ, F) k α (c • u) x := by
  simpa only [FunLike.coe_smul, ContinuousLinearMap.coe_id', Pi.smul_comp,
    Function.id_comp] using hu.continuousLinearMap_comp (c • ContinuousLinearMap.id ℝ F)

/-- The sum of two maps into a normed space that are `C^{k,α}` on `s` is `C^{k,α}` on `s`. -/
theorem ContMDiffHolderOn.add (hu : ContMDiffHolderOn I 𝓘(ℝ, F) k α u s)
    (hv : ContMDiffHolderOn I 𝓘(ℝ, F) k α v s) : ContMDiffHolderOn I 𝓘(ℝ, F) k α (u + v) s :=
  fun x hx ↦ (hu x hx).add (hv x hx)

/-- A finite sum of maps into a normed space that are `C^{k,α}` on `s` is `C^{k,α}` on `s`. -/
theorem ContMDiffHolderOn.sum {ι : Type*} {t : Finset ι} {w : ι → M → F}
    (hw : ∀ i ∈ t, ContMDiffHolderOn I 𝓘(ℝ, F) k α (w i) s) :
    ContMDiffHolderOn I 𝓘(ℝ, F) k α (fun y ↦ ∑ i ∈ t, w i y) s :=
  fun x hx ↦ .sum fun i hi ↦ hw i hi x hx

/-- Composing a map into a normed space that is `C^{k,α}` on `s` with a continuous linear map of
the values gives a map that is `C^{k,α}` on `s`. -/
theorem ContMDiffHolderOn.continuousLinearMap_comp (L : F →L[ℝ] G)
    (hu : ContMDiffHolderOn I 𝓘(ℝ, F) k α u s) : ContMDiffHolderOn I 𝓘(ℝ, G) k α (L ∘ u) s :=
  fun x hx ↦ (hu x hx).continuousLinearMap_comp L

/-- The negation of a map into a normed space that is `C^{k,α}` on `s` is `C^{k,α}` on `s`. -/
theorem ContMDiffHolderOn.neg (hu : ContMDiffHolderOn I 𝓘(ℝ, F) k α u s) :
    ContMDiffHolderOn I 𝓘(ℝ, F) k α (-u) s :=
  fun x hx ↦ (hu x hx).neg

/-- The difference of two maps into a normed space that are `C^{k,α}` on `s` is `C^{k,α}` on
`s`. -/
theorem ContMDiffHolderOn.sub (hu : ContMDiffHolderOn I 𝓘(ℝ, F) k α u s)
    (hv : ContMDiffHolderOn I 𝓘(ℝ, F) k α v s) : ContMDiffHolderOn I 𝓘(ℝ, F) k α (u - v) s :=
  fun x hx ↦ (hu x hx).sub (hv x hx)

/-- A constant multiple of a map into a normed space that is `C^{k,α}` on `s` is `C^{k,α}` on
`s`. -/
theorem ContMDiffHolderOn.const_smul (c : ℝ) (hu : ContMDiffHolderOn I 𝓘(ℝ, F) k α u s) :
    ContMDiffHolderOn I 𝓘(ℝ, F) k α (c • u) s :=
  fun x hx ↦ (hu x hx).const_smul c

/-- The sum of two `C^{k,α}` maps into a normed space is `C^{k,α}`. -/
theorem ContMDiffHolder.add (hu : ContMDiffHolder I 𝓘(ℝ, F) k α u)
    (hv : ContMDiffHolder I 𝓘(ℝ, F) k α v) : ContMDiffHolder I 𝓘(ℝ, F) k α (u + v) :=
  fun x ↦ (hu x).add (hv x)

/-- A finite sum of `C^{k,α}` maps into a normed space is `C^{k,α}`. -/
theorem ContMDiffHolder.sum {ι : Type*} {t : Finset ι} {w : ι → M → F}
    (hw : ∀ i ∈ t, ContMDiffHolder I 𝓘(ℝ, F) k α (w i)) :
    ContMDiffHolder I 𝓘(ℝ, F) k α (fun y ↦ ∑ i ∈ t, w i y) :=
  fun x ↦ .sum fun i hi ↦ hw i hi x

/-- Composing a `C^{k,α}` map into a normed space with a continuous linear map of the values
gives a `C^{k,α}` map. -/
theorem ContMDiffHolder.continuousLinearMap_comp (L : F →L[ℝ] G)
    (hu : ContMDiffHolder I 𝓘(ℝ, F) k α u) : ContMDiffHolder I 𝓘(ℝ, G) k α (L ∘ u) :=
  fun x ↦ (hu x).continuousLinearMap_comp L

/-- The negation of a `C^{k,α}` map into a normed space is `C^{k,α}`. -/
theorem ContMDiffHolder.neg (hu : ContMDiffHolder I 𝓘(ℝ, F) k α u) :
    ContMDiffHolder I 𝓘(ℝ, F) k α (-u) :=
  fun x ↦ (hu x).neg

/-- The difference of two `C^{k,α}` maps into a normed space is `C^{k,α}`. -/
theorem ContMDiffHolder.sub (hu : ContMDiffHolder I 𝓘(ℝ, F) k α u)
    (hv : ContMDiffHolder I 𝓘(ℝ, F) k α v) : ContMDiffHolder I 𝓘(ℝ, F) k α (u - v) :=
  fun x ↦ (hu x).sub (hv x)

/-- A constant multiple of a `C^{k,α}` map into a normed space is `C^{k,α}`. -/
theorem ContMDiffHolder.const_smul (c : ℝ) (hu : ContMDiffHolder I 𝓘(ℝ, F) k α u) :
    ContMDiffHolder I 𝓘(ℝ, F) k α (c • u) :=
  fun x ↦ (hu x).const_smul c

section Bilinear

variable {K A : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedRing A] [NormedAlgebra ℝ A]
  {w : M → G}

/-- The bilinear product `y ↦ B (u y) (w y)` of two maps into normed spaces that are `C^{k,α}` at
`x` is `C^{k,α}` at `x`, for `α ≤ 1`. -/
theorem ContMDiffHolderAt.continuousLinearMap_comp₂ (B : F →L[ℝ] G →L[ℝ] K) (hα : α ≤ 1)
    (hu : ContMDiffHolderAt I 𝓘(ℝ, F) k α u x) (hw : ContMDiffHolderAt I 𝓘(ℝ, G) k α w x) :
    ContMDiffHolderAt I 𝓘(ℝ, K) k α (fun y ↦ B (u y) (w y)) x := by
  obtain ⟨hcu, r₁, hr₁, C₁, hdom₁, hd₁, hH₁⟩ := hu
  obtain ⟨hcw, r₂, hr₂, C₂, -, hd₂, hH₂⟩ := hw
  let z := extChartAt I x x
  let s := range I ∩ Metric.ball z (min r₁ r₂)
  obtain ⟨hs₁, hs₂, hU⟩ := inter_ball_min_subset (I := I) z r₁ r₂
  have hconv : Convex ℝ s := I.convex_range.inter (convex_ball _ _)
  have hbdd : Bornology.IsBounded s := Metric.isBounded_ball.subset inter_subset_right
  have hrep : writtenInExtChartAt I 𝓘(ℝ, K) x (fun y ↦ B (u y) (w y)) =
      fun e ↦ B (writtenInExtChartAt I 𝓘(ℝ, F) x u e) (writtenInExtChartAt I 𝓘(ℝ, G) x w e) := by
    simp only [writtenInExtChartAt_modelWithCornersSelf, Function.comp_def]
  have hu' := hd₁.mono hs₁
  have hw' := hd₂.mono hs₂
  obtain ⟨C, hC⟩ := B.exists_holderOnWith_iteratedFDerivWithin_comp₂_of_convex hu' hw' hU hconv
    hbdd hα (holderOnWith_iteratedFDerivWithin_inter_ball_of_le (min_le_left _ _) hd₁
      (hH₁.mono hs₁))
    (holderOnWith_iteratedFDerivWithin_inter_ball_of_le (min_le_right _ _) hd₂ (hH₂.mono hs₂))
  refine ⟨(B.continuous.continuousAt.comp hcu).clm_apply hcw, min r₁ r₂, lt_min hr₁ hr₂, C,
    fun y hy ↦ ⟨(hdom₁ (hs₁ hy)).1, by simp⟩, ?_, ?_⟩
  · rw [hrep]
    exact B.isBoundedBilinearMap.contDiff.comp₂_contDiffOn hu' hw'
  · rw [hrep]
    exact hC

/-- **Congruence of Hölder fields of bilinear forms.** If `B` is a field of continuous bilinear
forms and `A₁`, `A₂` are fields of continuous linear maps, all `C^{k,α}` at `x` with `α ≤ 1`, then
the field `y ↦ B y (A₁ y ·) (A₂ y ·)` is `C^{k,α}` at `x`. -/
theorem ContMDiffHolderAt.bilinearComp {E₁ E₂ F₁ F₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₁]
    [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {B : M → F₁ →L[ℝ] F₂ →L[ℝ] F} {A₁ : M → E₁ →L[ℝ] F₁} {A₂ : M → E₂ →L[ℝ] F₂} (hα : α ≤ 1)
    (hB : ContMDiffHolderAt I 𝓘(ℝ, F₁ →L[ℝ] F₂ →L[ℝ] F) k α B x)
    (hA₁ : ContMDiffHolderAt I 𝓘(ℝ, E₁ →L[ℝ] F₁) k α A₁ x)
    (hA₂ : ContMDiffHolderAt I 𝓘(ℝ, E₂ →L[ℝ] F₂) k α A₂ x) :
    ContMDiffHolderAt I 𝓘(ℝ, E₁ →L[ℝ] E₂ →L[ℝ] F) k α
      (fun y ↦ (B y).bilinearComp (A₁ y) (A₂ y)) x := by
  -- `B (A₁ ·) (A₂ ·)` is `(· ∘ A₂) ∘ B ∘ A₁`, a composite of two bilinear operations.
  have h₁ := hB.continuousLinearMap_comp₂ (G := E₁ →L[ℝ] F₁) (K := E₁ →L[ℝ] F₂ →L[ℝ] F)
    (ContinuousLinearMap.compL ℝ E₁ F₁ (F₂ →L[ℝ] F)) hα hA₁
  have h₂ := hA₂.continuousLinearMap_comp (G := (F₂ →L[ℝ] F) →L[ℝ] E₂ →L[ℝ] F)
    (ContinuousLinearMap.compL ℝ E₂ F₂ F).flip
  refine (h₂.continuousLinearMap_comp₂ (G := E₁ →L[ℝ] F₂ →L[ℝ] F) (K := E₁ →L[ℝ] E₂ →L[ℝ] F)
    (ContinuousLinearMap.compL ℝ E₁ (F₂ →L[ℝ] F) (E₂ →L[ℝ] F)) hα h₁).congr_of_eventuallyEq
      (.of_forall fun y ↦ ?_)
  ext v w
  simp only [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, Function.comp_apply]

/-- The congruence of a field of continuous bilinear forms by fields of continuous linear maps, all
`C^{k,α}` on `s` with `α ≤ 1`, is `C^{k,α}` on `s`. -/
theorem ContMDiffHolderOn.bilinearComp {E₁ E₂ F₁ F₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₁]
    [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {B : M → F₁ →L[ℝ] F₂ →L[ℝ] F} {A₁ : M → E₁ →L[ℝ] F₁} {A₂ : M → E₂ →L[ℝ] F₂} (hα : α ≤ 1)
    (hB : ContMDiffHolderOn I 𝓘(ℝ, F₁ →L[ℝ] F₂ →L[ℝ] F) k α B s)
    (hA₁ : ContMDiffHolderOn I 𝓘(ℝ, E₁ →L[ℝ] F₁) k α A₁ s)
    (hA₂ : ContMDiffHolderOn I 𝓘(ℝ, E₂ →L[ℝ] F₂) k α A₂ s) :
    ContMDiffHolderOn I 𝓘(ℝ, E₁ →L[ℝ] E₂ →L[ℝ] F) k α
      (fun y ↦ (B y).bilinearComp (A₁ y) (A₂ y)) s :=
  fun x hx ↦ (hB x hx).bilinearComp hα (hA₁ x hx) (hA₂ x hx)

/-- The congruence of a `C^{k,α}` field of continuous bilinear forms by `C^{k,α}` fields of
continuous linear maps is `C^{k,α}`, for `α ≤ 1`. -/
theorem ContMDiffHolder.bilinearComp {E₁ E₂ F₁ F₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₁]
    [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {B : M → F₁ →L[ℝ] F₂ →L[ℝ] F} {A₁ : M → E₁ →L[ℝ] F₁} {A₂ : M → E₂ →L[ℝ] F₂} (hα : α ≤ 1)
    (hB : ContMDiffHolder I 𝓘(ℝ, F₁ →L[ℝ] F₂ →L[ℝ] F) k α B)
    (hA₁ : ContMDiffHolder I 𝓘(ℝ, E₁ →L[ℝ] F₁) k α A₁)
    (hA₂ : ContMDiffHolder I 𝓘(ℝ, E₂ →L[ℝ] F₂) k α A₂) :
    ContMDiffHolder I 𝓘(ℝ, E₁ →L[ℝ] E₂ →L[ℝ] F) k α
      (fun y ↦ (B y).bilinearComp (A₁ y) (A₂ y)) :=
  fun x ↦ (hB x).bilinearComp hα (hA₁ x) (hA₂ x)

/-- The bilinear product of two maps into normed spaces that are `C^{k,α}` on `s` is `C^{k,α}` on
`s`, for `α ≤ 1`. -/
theorem ContMDiffHolderOn.continuousLinearMap_comp₂ (B : F →L[ℝ] G →L[ℝ] K) (hα : α ≤ 1)
    (hu : ContMDiffHolderOn I 𝓘(ℝ, F) k α u s) (hw : ContMDiffHolderOn I 𝓘(ℝ, G) k α w s) :
    ContMDiffHolderOn I 𝓘(ℝ, K) k α (fun y ↦ B (u y) (w y)) s :=
  fun x hx ↦ (hu x hx).continuousLinearMap_comp₂ B hα (hw x hx)

/-- The bilinear product of two `C^{k,α}` maps into normed spaces is `C^{k,α}`, for `α ≤ 1`. -/
theorem ContMDiffHolder.continuousLinearMap_comp₂ (B : F →L[ℝ] G →L[ℝ] K) (hα : α ≤ 1)
    (hu : ContMDiffHolder I 𝓘(ℝ, F) k α u) (hw : ContMDiffHolder I 𝓘(ℝ, G) k α w) :
    ContMDiffHolder I 𝓘(ℝ, K) k α (fun y ↦ B (u y) (w y)) :=
  fun x ↦ (hu x).continuousLinearMap_comp₂ B hα (hw x)

/-- The product of a real function and a map into a normed space, both `C^{k,α}` at `x`, is
`C^{k,α}` at `x`, for `α ≤ 1`. -/
theorem ContMDiffHolderAt.smul {c : M → ℝ} (hα : α ≤ 1)
    (hc : ContMDiffHolderAt I 𝓘(ℝ, ℝ) k α c x) (hu : ContMDiffHolderAt I 𝓘(ℝ, F) k α u x) :
    ContMDiffHolderAt I 𝓘(ℝ, F) k α (fun y ↦ c y • u y) x :=
  hc.continuousLinearMap_comp₂ (ContinuousLinearMap.lsmul ℝ ℝ) hα hu

/-- The product of a real function and a map into a normed space, both `C^{k,α}` on `s`, is
`C^{k,α}` on `s`, for `α ≤ 1`. -/
theorem ContMDiffHolderOn.smul {c : M → ℝ} (hα : α ≤ 1)
    (hc : ContMDiffHolderOn I 𝓘(ℝ, ℝ) k α c s) (hu : ContMDiffHolderOn I 𝓘(ℝ, F) k α u s) :
    ContMDiffHolderOn I 𝓘(ℝ, F) k α (fun y ↦ c y • u y) s :=
  fun x hx ↦ (hc x hx).smul hα (hu x hx)

/-- The product of a `C^{k,α}` real function and a `C^{k,α}` map into a normed space is
`C^{k,α}`, for `α ≤ 1`. -/
theorem ContMDiffHolder.smul {c : M → ℝ} (hα : α ≤ 1) (hc : ContMDiffHolder I 𝓘(ℝ, ℝ) k α c)
    (hu : ContMDiffHolder I 𝓘(ℝ, F) k α u) : ContMDiffHolder I 𝓘(ℝ, F) k α (fun y ↦ c y • u y) :=
  fun x ↦ (hc x).smul hα (hu x)

/-- The product of two maps into a normed algebra that are `C^{k,α}` at `x` is `C^{k,α}` at `x`,
for `α ≤ 1`. -/
theorem ContMDiffHolderAt.mul {a b : M → A} (hα : α ≤ 1)
    (ha : ContMDiffHolderAt I 𝓘(ℝ, A) k α a x) (hb : ContMDiffHolderAt I 𝓘(ℝ, A) k α b x) :
    ContMDiffHolderAt I 𝓘(ℝ, A) k α (a * b) x :=
  ha.continuousLinearMap_comp₂ (ContinuousLinearMap.mul ℝ A) hα hb

/-- The product of two maps into a normed algebra that are `C^{k,α}` on `s` is `C^{k,α}` on `s`,
for `α ≤ 1`. -/
theorem ContMDiffHolderOn.mul {a b : M → A} (hα : α ≤ 1)
    (ha : ContMDiffHolderOn I 𝓘(ℝ, A) k α a s) (hb : ContMDiffHolderOn I 𝓘(ℝ, A) k α b s) :
    ContMDiffHolderOn I 𝓘(ℝ, A) k α (a * b) s :=
  fun x hx ↦ (ha x hx).mul hα (hb x hx)

/-- The product of two `C^{k,α}` maps into a normed algebra is `C^{k,α}`, for `α ≤ 1`. -/
theorem ContMDiffHolder.mul {a b : M → A} (hα : α ≤ 1) (ha : ContMDiffHolder I 𝓘(ℝ, A) k α a)
    (hb : ContMDiffHolder I 𝓘(ℝ, A) k α b) : ContMDiffHolder I 𝓘(ℝ, A) k α (a * b) :=
  fun x ↦ (ha x).mul hα (hb x)

end Bilinear

end NormedSpace

end TauCeti
