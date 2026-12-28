/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import TauCeti.Analysis.Complex.RiemannSurface.LocalMultiplicity
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Power
import TauCeti.Topology.Algebra.Polynomial.Basic

/-!
# Branches of a multisection over a Riemann surface

Let `M` be a Riemann surface and `π : E → M` a continuous map. A multisection of `π` is a family
`R y` of finite multisets of points of `E`, with `R y` over `y`. Its *multigraph* is the set of all
points occurring in it. For example the roots of a monic polynomial whose coefficients are functions
on `M` form a multisection of `M × ℂ`.

The structure `MultisectionBranches R x` normalizes the multigraph over a disc about `x`: in a
holomorphic chart about `x`, with `s` the chart coordinate minus its value at `x`, the multisection
is the sum, over finitely many branches `a`, of `Nₐ` times the values of a continuous disc `uₐ` at
the `kₐ`-th roots of `s`, and the discs are injective and disjoint from each other off their
centres. This is what a Puiseux expansion provides.

This file derives the topology of the multigraph near a branch. The normalization of the whole
multigraph is constructed in
`TauCeti.Analysis.Complex.RiemannSurface.Multisection.Normalization`.

## Main definitions

* `TauCeti.RiemannSurface.multigraph R`: the set of points of the multisection `R`.
* `TauCeti.RiemannSurface.MultisectionBranches R x`: branches of `R` over a disc about `x`.

## Main results

* `TauCeti.RiemannSurface.MultisectionBranches.map_disc_nhds`: off its centre, a branch is open onto
  the multigraph.
* `TauCeti.RiemannSurface.MultisectionBranches.map_proj_nhdsWithin`: the projection maps
  the neighbourhoods of a point in the multigraph onto the neighbourhoods of its base point.
* `TauCeti.RiemannSurface.MultisectionBranches.exists_contMDiffAt_inverse`: off the centres of the
  branches, the multigraph is locally parametrized by a holomorphic function of the base point.
* `TauCeti.RiemannSurface.MultisectionBranches.localMultiplicity_base_zero`: at its centre, the base
  coordinate of a branch has the number of sheets as local multiplicity.
* `TauCeti.RiemannSurface.MultisectionBranches.count_disc`: off the centre of a branch, its points
  occur with the multiplicity of the branch.
* `TauCeti.RiemannSurface.isCompact_multigraph`: over a compact surface, the multigraph is compact.

## References

* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, §8.
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
-/

public section

noncomputable section

open Filter Metric Polynomial Set Topology
open scoped ContDiff Manifold

namespace TauCeti

namespace RiemannSurface

variable {M E : Type*}

/-- The **multigraph of a multisection** `R`: the set of the points which occur in some `R y`. -/
def multigraph (R : M → Multiset E) : Set E := {e | ∃ y, e ∈ R y}

@[simp]
theorem mem_multigraph {R : M → Multiset E} {e : E} : e ∈ multigraph R ↔ ∃ y, e ∈ R y :=
  Iff.rfl

/-- A point of the multigraph occurs in the multisection over its projection. -/
theorem mem_of_mem_multigraph {R : M → Multiset E} {π : E → M} (hR : ∀ y, ∀ e ∈ R y, π e = y)
    {e : E} (he : e ∈ multigraph R) : e ∈ R (π e) := by
  obtain ⟨y, hy⟩ := he
  rwa [hR y e hy]

variable [TopologicalSpace M] [ChartedSpace ℂ M] [TopologicalSpace E]

/-- **Branches of a multisection** `R` over a disc about `x`: finitely many continuous discs `uₐ`,
with numbers of sheets `kₐ` and multiplicities `Nₐ`, such that, in a holomorphic chart about
`x`, with `s` the chart coordinate minus its value at `x`, the multisection is
`∑ₐ Nₐ • {uₐ t | t ^ kₐ = s}`. Off their centres the discs are injective and pairwise disjoint. -/
structure MultisectionBranches (R : M → Multiset E) (x : M) where
  /-- The index type of the branches at `x`. -/
  Branch : Type
  /-- There are finitely many branches. -/
  [fintypeBranch : Fintype Branch]
  /-- The number of sheets of a branch over the base. -/
  sheets : Branch → ℕ
  /-- The multiplicity with which `R` takes the values of a branch. -/
  mult : Branch → ℕ
  /-- Every branch has a sheet. -/
  sheets_pos : ∀ a, 0 < sheets a
  /-- Every branch has positive multiplicity. -/
  mult_pos : ∀ a, 0 < mult a
  /-- The holomorphic chart about `x` in which the branches are ramified as power maps. -/
  chart : OpenPartialHomeomorph M ℂ
  /-- The chart is holomorphic. -/
  chart_mem_maximalAtlas : chart ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω M
  /-- The chart is defined at `x`. -/
  mem_chart_source : x ∈ chart.source
  /-- The radius of the disc about `x`, in that chart, over which the branches live. -/
  radius : ℝ
  /-- The radius is positive. -/
  radius_pos : 0 < radius
  /-- The disc about `x` lies in the chart. -/
  ball_subset_target : ball (chart x) radius ⊆ chart.target
  /-- The parametrized branches. -/
  disc : Branch → ℂ → E
  /-- The branches are continuous. -/
  continuousOn_disc : ∀ a, ContinuousOn (disc a) {t | ‖t ^ sheets a‖ < radius}
  /-- The multisection over the disc is the sum of the values of the branches at the roots of the
  coordinate, with multiplicities. -/
  eq_sum : ∀ s ∈ ball (0 : ℂ) radius, R (chart.symm (chart x + s)) =
    ∑ a, mult a • (nthRoots (sheets a) s).map (disc a)
  /-- The branches are injective and pairwise disjoint off their centres. -/
  eq_and_eq_of_disc_eq : ∀ a a' t t', ‖t ^ sheets a‖ < radius → ‖t' ^ sheets a'‖ < radius → t ≠ 0 →
    disc a t = disc a' t' → a = a' ∧ t = t'

namespace MultisectionBranches

attribute [instance] fintypeBranch

variable {R : M → Multiset E} {π : E → M} {x : M} (B : MultisectionBranches R x)

/-- The parameter disc of the branch `a`: the points `t` with `t ^ kₐ` in the disc of radius
`B.radius`. -/
def domain (a : B.Branch) : Set ℂ := {t | ‖t ^ B.sheets a‖ < B.radius}

/-- The point of the base under the point of parameter `t` of the branch `a`. -/
def base (a : B.Branch) (t : ℂ) : M :=
  B.chart.symm (B.chart x + t ^ B.sheets a)

variable {B} {a : B.Branch} {t : ℂ}

@[simp]
theorem mem_domain : t ∈ B.domain a ↔ ‖t ^ B.sheets a‖ < B.radius := Iff.rfl

/-- The base point of a branch, in the chart. -/
theorem base_apply (a : B.Branch) (t : ℂ) :
    B.base a t = B.chart.symm (B.chart x + t ^ B.sheets a) :=
  (rfl)

/-- The parameter domain of a branch is open. -/
theorem isOpen_domain (a : B.Branch) : IsOpen (B.domain a) :=
  isOpen_lt (by fun_prop) continuous_const

theorem zero_mem_domain (a : B.Branch) : 0 ∈ B.domain a := by
  simpa [mem_domain, (B.sheets_pos a).ne'] using B.radius_pos

/-- The branches are centred over `x`. -/
@[simp]
theorem base_zero (a : B.Branch) : B.base a 0 = x := by
  simp [base, (B.sheets_pos a).ne', B.chart.left_inv B.mem_chart_source]

theorem mem_chart_target (B : MultisectionBranches R x) : B.chart x ∈ B.chart.target :=
  B.chart.map_source B.mem_chart_source

theorem add_mem_target {s : ℂ} (hs : ‖s‖ < B.radius) :
    B.chart x + s ∈ B.chart.target :=
  B.ball_subset_target (by simpa [mem_ball, dist_eq_norm] using hs)

theorem base_mem_source (ht : t ∈ B.domain a) : B.base a t ∈ B.chart.source :=
  B.chart.map_target (add_mem_target ht)

/-- In the chart, a branch covers the base by the power map. -/
theorem chart_base (ht : t ∈ B.domain a) :
    B.chart (B.base a t) = B.chart x + t ^ B.sheets a :=
  B.chart.right_inv (add_mem_target ht)

/-- Off its centre, a branch does not pass over `x`. -/
theorem base_ne (ht : t ∈ B.domain a) (h0 : t ≠ 0) : B.base a t ≠ x := fun h ↦ by
  have := chart_base ht
  rw [h, left_eq_add] at this
  exact pow_ne_zero _ h0 this

/-- The points of a branch occur in the multisection. -/
theorem disc_mem (ht : t ∈ B.domain a) : B.disc a t ∈ R (B.base a t) := by
  rw [base, B.eq_sum _ (mem_ball_zero_iff.2 ht)]
  exact Multiset.mem_sum.2 ⟨a, Finset.mem_univ a, Multiset.mem_nsmul.2 ⟨(B.mult_pos a).ne',
    Multiset.mem_map_of_mem _ ((mem_nthRoots (B.sheets_pos a)).2 rfl)⟩⟩

theorem disc_mem_multigraph (ht : t ∈ B.domain a) : B.disc a t ∈ multigraph R := ⟨_, disc_mem ht⟩

/-- A branch lies over its base point. -/
theorem proj_disc (hR : ∀ y, ∀ e ∈ R y, π e = y) (ht : t ∈ B.domain a) :
    π (B.disc a t) = B.base a t := hR _ _ (disc_mem ht)

/-- Every point of the multigraph over the disc of radius `B.radius` lies on a branch. -/
theorem exists_disc_eq {y : M} (hy : y ∈ B.chart.source)
    (hyr : ‖B.chart y - B.chart x‖ < B.radius) {e : E} (he : e ∈ R y) :
    ∃ a t, t ^ B.sheets a = B.chart y - B.chart x ∧ B.disc a t = e := by
  have h := B.eq_sum _ (mem_ball_zero_iff.2 hyr)
  rw [add_sub_cancel, B.chart.left_inv hy] at h
  obtain ⟨a, -, ha⟩ := Multiset.mem_sum.1 (h ▸ he)
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_nsmul.1 ha).2
  exact ⟨a, t, (mem_nthRoots (B.sheets_pos a)).1 ht, rfl⟩

/-! ### Topology -/

/-- The closed subdiscs of the parameter domains are compact. -/
theorem isCompact_setOf_norm_pow_le (a : B.Branch) (r : ℝ) :
    IsCompact {t : ℂ | ‖t ^ B.sheets a‖ ≤ r} := by
  simpa only [preimage, mem_closedBall_zero_iff] using
    (isProperMap_pow (R := ℂ) (B.sheets_pos a).ne').isCompact_preimage (isCompact_closedBall 0 r)

theorem setOf_norm_pow_le_subset_domain (a : B.Branch) {r : ℝ} (hr : r < B.radius) :
    {t : ℂ | ‖t ^ B.sheets a‖ ≤ r} ⊆ B.domain a := fun _ ht ↦ lt_of_le_of_lt ht hr

/-- A branch is continuous on its domain. -/
theorem continuousAt_disc (ht : t ∈ B.domain a) : ContinuousAt (B.disc a) t :=
  (B.continuousOn_disc a).continuousAt ((isOpen_domain a).mem_nhds ht)

/-- Off its centre, a branch maps the neighbourhoods of `t` onto the neighbourhoods of its value in
the multigraph. -/
theorem map_disc_nhds [T2Space E] (hπ : Continuous π) (hR : ∀ y, ∀ e ∈ R y, π e = y)
    (ht : t ∈ B.domain a) (h0 : t ≠ 0) :
    map (B.disc a) (𝓝 t) = 𝓝[multigraph R] (B.disc a t) := by
  refine le_antisymm (tendsto_nhdsWithin_iff.2 ⟨continuousAt_disc ht,
    ((isOpen_domain a).eventually_mem ht).mono fun _ h ↦ disc_mem_multigraph h⟩) fun S hS ↦ ?_
  obtain ⟨U, hUS, hU, htU⟩ := _root_.mem_nhds_iff.1 (mem_map.1 hS)
  obtain ⟨r, htr, hr⟩ := exists_between (mem_domain.1 ht)
  -- the part of the closed branches of radius `r` outside `U` has a compact image, which does not
  -- contain the point
  let K : B.Branch → Set ℂ := fun a' ↦ {t' | ‖t' ^ B.sheets a'‖ ≤ r} \ {t' | a' = a ∧ t' ∈ U}
  have hK (a' : B.Branch) : IsCompact (K a') := by
    refine (isCompact_setOf_norm_pow_le a' r).diff ?_
    by_cases h : a' = a <;> simp [h, hU]
  have hC : IsClosed (⋃ a', B.disc a' '' K a') :=
    (isCompact_iUnion fun a' ↦ (hK a').image_of_continuousOn ((B.continuousOn_disc a').mono
      (sdiff_subset.trans (setOf_norm_pow_le_subset_domain a' hr)))).isClosed
  have htC : B.disc a t ∉ ⋃ a', B.disc a' '' K a' := by
    simp only [mem_iUnion, not_exists]
    rintro a' ⟨t', ht', h⟩
    obtain ⟨rfl, rfl⟩ := B.eq_and_eq_of_disc_eq a a' t t' ht (lt_of_le_of_lt ht'.1 hr) h0 h.symm
    exact ht'.2 ⟨rfl, htU⟩
  have hV : π ⁻¹' (B.chart.source ∩ B.chart ⁻¹' ball (B.chart x) r) ∈
      𝓝 (B.disc a t) := by
    refine hπ.continuousAt.preimage_mem_nhds
      ((B.chart.isOpen_inter_preimage isOpen_ball).mem_nhds ?_)
    rw [proj_disc hR ht]
    exact ⟨base_mem_source ht, by simpa [chart_base ht, dist_eq_norm] using htr⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hC.isOpen_compl.mem_nhds htC),
    mem_nhdsWithin_of_mem_nhds hV, self_mem_nhdsWithin] with e heC heV heR
  have her : ‖B.chart (π e) - B.chart x‖ < r := mem_ball_iff_norm.1 heV.2
  obtain ⟨a', t', ht', rfl⟩ := exists_disc_eq heV.1 (her.trans hr) (mem_of_mem_multigraph hR heR)
  by_contra heS
  refine heC (mem_iUnion.2 ⟨a', t', ⟨(congrArg norm ht').trans_le her.le, ?_⟩, rfl⟩)
  rintro ⟨rfl, h⟩
  exact heS (hUS h)

/-! ### Inverses of the branches -/

section Inverse

/-- The base coordinate of a branch is holomorphic. -/
theorem contMDiffAt_base (ht : t ∈ B.domain a) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (B.base a) t :=
  ((contMDiffOn_symm_of_mem_maximalAtlas B.chart_mem_maximalAtlas).contMDiffAt
    (B.chart.open_target.mem_nhds (add_mem_target ht))).comp t
      (contDiff_const.add (contDiff_id.pow _)).contMDiff.contMDiffAt

/-- Off its centre, a branch has a holomorphic local inverse. -/
theorem exists_contMDiffAt_leftInverse_base (ht : t ∈ B.domain a) (h0 : t ≠ 0) :
    ∃ ψ : M → ℂ, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω ψ (B.base a t) ∧ ∀ᶠ t' in 𝓝 t, ψ (B.base a t') = t' := by
  have hd := isLocalDiffeomorphAt_pow (n := ω) le_top (B.sheets_pos a).ne' h0
  refine ⟨fun y ↦ hd.localInverse (B.chart y - B.chart x), ?_, ?_⟩
  · have h1 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun y ↦ B.chart y - B.chart x) (B.base a t) :=
      (contDiff_id.sub contDiff_const).contMDiff.contMDiffAt.comp _
        (contMDiffAt_of_mem_maximalAtlas (B.chart_mem_maximalAtlas)
          (base_mem_source ht))
    refine ContMDiffAt.comp (g := hd.localInverse) _ ?_ h1
    rw [chart_base ht, add_sub_cancel_left]
    exact hd.contMDiffAt_localInverse
  · filter_upwards [hd.localInverse_eventuallyEq_left, (isOpen_domain a).mem_nhds ht]
      with t' ht' hdom
    rw [chart_base hdom, add_sub_cancel_left]
    exact ht'

/-- The base coordinate of a branch maps the neighbourhoods of `t` onto the neighbourhoods of its
base point. Off the centre it is also injective near `t`, by
`exists_contMDiffAt_leftInverse_base`. -/
theorem map_base_nhds (ht : t ∈ B.domain a) : map (B.base a) (𝓝 t) = 𝓝 (B.base a t) := by
  have : NeZero (B.sheets a) := ⟨(B.sheets_pos a).ne'⟩
  have h1 : map (fun t ↦ t ^ B.sheets a) (𝓝 t) = 𝓝 (t ^ B.sheets a) :=
    (Complex.isOpenQuotientMap_pow (B.sheets a)).map_nhds_eq t
  have h2 : B.base a = B.chart.symm ∘ (B.chart x + ·) ∘ (fun t ↦ t ^ B.sheets a) := rfl
  rw [h2, ← Filter.map_map, ← Filter.map_map, h1, map_add_left_nhds]
  exact B.chart.symm.map_nhds_eq (add_mem_target ht)

/-- Off its centre, a branch is inverted near each of its points, on the whole multigraph, by a
holomorphic function of the base point. -/
theorem exists_contMDiffAt_inverse [T2Space E] (hπ : Continuous π)
    (hR : ∀ y, ∀ e ∈ R y, π e = y) (ht : t ∈ B.domain a) (h0 : t ≠ 0) :
    ∃ ψ : M → ℂ, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω ψ (B.base a t) ∧ ψ (B.base a t) = t ∧
      ∀ᶠ e in 𝓝[multigraph R] (B.disc a t), B.disc a (ψ (π e)) = e := by
  obtain ⟨ψ, hψ, hinv⟩ := exists_contMDiffAt_leftInverse_base ht h0
  refine ⟨ψ, hψ, hinv.self_of_nhds, ?_⟩
  rw [← map_disc_nhds hπ hR ht h0, eventually_map]
  filter_upwards [hinv, (isOpen_domain a).mem_nhds ht] with t' ht' hdom
  rw [proj_disc hR hdom, ht']

/-- The projection maps the neighbourhoods of a point of a branch in the multigraph onto the
neighbourhoods of its base point. Off the centres of the branches it is also injective on the
multigraph near the point, by `exists_contMDiffAt_inverse`. -/
theorem map_proj_nhdsWithin (hπ : Continuous π) (hR : ∀ y, ∀ e ∈ R y, π e = y)
    (ht : t ∈ B.domain a) :
    map π (𝓝[multigraph R] (B.disc a t)) = 𝓝 (B.base a t) := by
  have hdom := (isOpen_domain a).eventually_mem ht
  refine le_antisymm (proj_disc hR ht ▸ hπ.continuousAt.mono_left nhdsWithin_le_nhds) ?_
  rw [← map_base_nhds ht, ← map_congr (hdom.mono fun _ h ↦ proj_disc hR h),
    ← Function.comp_def, ← Filter.map_map]
  exact map_mono (tendsto_nhdsWithin_iff.2
    ⟨continuousAt_disc ht, hdom.mono fun _ h ↦ disc_mem_multigraph h⟩)

end Inverse

/-! ### Multiplicities -/

/-- The base coordinate of a branch has the number of sheets as local multiplicity at `0`. -/
@[simp]
theorem localMultiplicity_base_zero [IsManifold 𝓘(ℂ) 1 M] (a : B.Branch) :
    localMultiplicity (B.base a) 0 = B.sheets a := by
  have hpow : localMultiplicity (fun t : ℂ ↦ B.chart x + t ^ B.sheets a) 0 = B.sheets a := by
    refine Eq.trans ?_ (localMultiplicity_pow_zero (B.sheets a))
    simp only [localMultiplicity_eq_analyticOrderNatAt_sub, add_sub_add_left_eq_sub]
  have h0 : B.chart x + 0 ^ B.sheets a = B.chart x := by
    rw [zero_pow (B.sheets_pos a).ne', add_zero]
  have hsymm : ∀ᶠ z in 𝓝 (B.chart x), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) B.chart.symm z := by
    filter_upwards [B.chart.open_target.mem_nhds B.mem_chart_target] with z hz
    exact ((contMDiffOn_symm_of_mem_maximalAtlas B.chart_mem_maximalAtlas).contMDiffAt
      (B.chart.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
  have hbase : B.base a = B.chart.symm ∘ fun t ↦ B.chart x + t ^ B.sheets a :=
    funext (base_apply a)
  rw [hbase, localMultiplicity_comp_of_eventually_mdifferentiableAt (by rwa [h0])
    (.of_forall fun t ↦ DifferentiableAt.mdifferentiableAt (by fun_prop)), hpow, h0,
    (localMultiplicity_eq_one_iff hsymm).2 ⟨B.chart.target,
      B.chart.open_target.mem_nhds B.mem_chart_target, B.chart.symm.injOn⟩, one_mul]

/-- The value of the multisection at the centre of its branches. -/
theorem apply_eq_sum_replicate (B : MultisectionBranches R x) :
    R x = ∑ a, B.mult a • Multiset.replicate (B.sheets a) (B.disc a 0) := by
  have h := B.eq_sum 0 (mem_ball_self B.radius_pos)
  rw [add_zero, B.chart.left_inv (B.mem_chart_source)] at h
  rw [h]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [nthRoots_zero_right, Multiset.map_replicate]

/-- Off the centre of a branch, its points occur in the multisection with its multiplicity. -/
theorem count_disc [DecidableEq E] (ht : t ∈ B.domain a) (h0 : t ≠ 0) :
    (R (B.base a t)).count (B.disc a t) = B.mult a := by
  classical
  rw [base, B.eq_sum _ (mem_ball_zero_iff.2 ht), Multiset.count_sum',
    Finset.sum_eq_single a]
  · have hnd : (nthRoots (B.sheets a) (t ^ B.sheets a)).Nodup :=
      (Complex.isPrimitiveRoot_exp _ (B.sheets_pos a).ne').nthRoots_nodup (pow_ne_zero _ h0)
    have hmem : t ∈ nthRoots (B.sheets a) (t ^ B.sheets a) := (mem_nthRoots (B.sheets_pos a)).2 rfl
    have h1 : ((nthRoots (B.sheets a) (t ^ B.sheets a)).map (B.disc a)).Nodup :=
      hnd.map_on fun t₁ h₁ t₂ h₂ h ↦ by
        rw [mem_nthRoots (B.sheets_pos a)] at h₁ h₂
        have h₁0 : t₁ ≠ 0 := by
          rintro rfl
          exact pow_ne_zero _ h0 (h₁ ▸ zero_pow (B.sheets_pos a).ne')
        exact (B.eq_and_eq_of_disc_eq a a t₁ t₂ (h₁ ▸ ht) (h₂ ▸ ht) h₁0 h).2
    rw [Multiset.count_nsmul, Multiset.count_eq_one_of_mem h1 (Multiset.mem_map_of_mem _ hmem),
      mul_one]
  · intro a' _ ha'
    rw [Multiset.count_nsmul, Multiset.count_eq_zero_of_notMem, mul_zero]
    intro hmem
    obtain ⟨t', ht', h⟩ := Multiset.mem_map.1 hmem
    rw [mem_nthRoots (B.sheets_pos a')] at ht'
    exact ha' (B.eq_and_eq_of_disc_eq a a' t t' ht (ht' ▸ ht) h0 h.symm).1.symm
  · simp

end MultisectionBranches

open MultisectionBranches

/-- The graph of a multisection of a compact surface with branches at every point is compact. -/
theorem isCompact_multigraph [CompactSpace M] {R : M → Multiset E} {π : E → M}
    (hR : ∀ y, ∀ e ∈ R y, π e = y) (B : ∀ x, MultisectionBranches R x) :
    IsCompact (multigraph R) := by
  let U (x : M) : Set M :=
    (B x).chart.source ∩ (B x).chart ⁻¹' ball ((B x).chart x) ((B x).radius / 2)
  have hU (x : M) : U x ∈ 𝓝 x := ((B x).chart.isOpen_inter_preimage isOpen_ball).mem_nhds
    ⟨(B x).mem_chart_source, mem_ball_self (half_pos (B x).radius_pos)⟩
  obtain ⟨T, -, hT⟩ := isCompact_univ.elim_nhds_subcover U fun x _ ↦ hU x
  have hK (x : M) : IsCompact (⋃ a, (B x).disc a ''
      {t | ‖t ^ (B x).sheets a‖ ≤ (B x).radius / 2}) :=
    isCompact_iUnion fun a ↦ (isCompact_setOf_norm_pow_le a _).image_of_continuousOn
      (((B x).continuousOn_disc a).mono
        (setOf_norm_pow_le_subset_domain a (half_lt_self (B x).radius_pos)))
  convert T.isCompact_biUnion fun x _ ↦ hK x using 1
  refine Subset.antisymm (fun e he ↦ ?_) (iUnion₂_subset fun x _ ↦ iUnion_subset fun a ↦ ?_)
  · obtain ⟨x, hxT, hx⟩ := mem_iUnion₂.1 (hT (mem_univ (π e)))
    have hxr := mem_ball_iff_norm.1 hx.2
    obtain ⟨a, t, ht, rfl⟩ := exists_disc_eq hx.1 (hxr.trans (half_lt_self (B x).radius_pos))
      (mem_of_mem_multigraph hR he)
    exact mem_iUnion₂.2 ⟨x, hxT, mem_iUnion.2 ⟨a, t, (congrArg norm ht).trans_le hxr.le, rfl⟩⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact disc_mem_multigraph (setOf_norm_pow_le_subset_domain a (half_lt_self (B x).radius_pos) ht)

end RiemannSurface

end TauCeti
