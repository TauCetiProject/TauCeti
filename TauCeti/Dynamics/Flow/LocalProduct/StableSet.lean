/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.LocalProduct
public import TauCeti.Dynamics.Flow.StrongStable

/-!
# Global stable sets of a flow as unions of local ones

The local strong stable set `W^s_δ(x)` of a flow `g` (`Flow.localStrongStableSet`) consists of the
points of the strong stable set `W^s(x)` whose forward orbit stays `δ`-close to that of `x`. So, for
every `δ > 0` and without any hyperbolicity, `W^s(x)` is the increasing union over the times `t` of
the sets `g t ⁻¹' W^s_δ(g t x)`, and the weak stable set `W^cs(x)` is the union of the images of
these sets under the flow. If the sets `W^s_δ(g s x)` contract at the exponential rate `κ` for
arbitrarily large times `s`, as they do for a flow with hyperbolic local product structure, then for
every `y` in `W^s(x)` the distance `dist (g t y) (g t x)` has an exponential growth rate at most
`-κ`.

## Main results

* `Flow.strongStableSet_eq_iUnion`, `Flow.strongStableSet_eq_iUnion_nat`: the strong stable set as
  an increasing union, over the real times and over the natural numbers;
  `Flow.strongUnstableSet_eq_iUnion` is the unstable version.
* `Flow.weakStableSet_eq_iUnion_localWeakStableSet`: the weak stable set as a union of preimages of
  local weak stable sets.
* `Flow.strongStableSetRateLT_eq_of_contraction`: with contraction at the rate `κ` at points
  `g s x` with `s` arbitrarily large, `W^s_{<c}(x) = W^s(x)` for `-κ < c ≤ 0`.
* `TauCeti.HasFlowHyperbolicLocalProductStructure.exists_strongStableSetRateLT_eq`: for a flow with
  hyperbolic local product structure, the strong stable and unstable sets are the exponential ones.
-/

public section

open Filter Set
open scoped Topology

namespace Flow

variable {X : Type*} [PseudoMetricSpace X] {g : Flow ℝ X} {x y : X} {δ : ℝ}

/-- The local strong stable set of `x` consists of the points of the strong stable set of `x` whose
forward orbit stays `δ`-close to that of `x`. -/
theorem mem_localStrongStableSet_iff_mem_strongStableSet :
    y ∈ g.localStrongStableSet x δ ↔
      y ∈ g.strongStableSet x ∧ ∀ t : ℝ, 0 ≤ t → dist (g t x) (g t y) ≤ δ := by
  simp only [mem_localStrongStableSet_iff, mem_strongStableSet_iff, dist_comm (g _ y), and_comm]

theorem localStrongStableSet_subset_strongStableSet (g : Flow ℝ X) (x : X) (δ : ℝ) :
    g.localStrongStableSet x δ ⊆ g.strongStableSet x :=
  fun _ hy ↦ (mem_localStrongStableSet_iff_mem_strongStableSet.1 hy).1

theorem localStrongUnstableSet_subset_strongUnstableSet (g : Flow ℝ X) (x : X) (δ : ℝ) :
    g.localStrongUnstableSet x δ ⊆ g.strongUnstableSet x := by
  simpa only [localStrongStableSet_reverse, strongStableSet_reverse] using
    g.reverse.localStrongStableSet_subset_strongStableSet x δ

theorem localWeakStableSet_subset_weakStableSet (g : Flow ℝ X) (x : X) (δ : ℝ) :
    g.localWeakStableSet x δ ⊆ g.weakStableSet x := fun y hy ↦ by
  obtain ⟨v, -, hv⟩ := mem_localWeakStableSet_iff.1 hy
  exact (apply_mem_weakStableSet_iff (-v)).1 (g.strongStableSet_subset_weakStableSet x
    (g.localStrongStableSet_subset_strongStableSet x δ hv))

/-- The sets `g t ⁻¹' W^s_δ(g t x)` increase with the time `t`. -/
theorem monotone_preimage_localStrongStableSet (g : Flow ℝ X) (x : X) (δ : ℝ) :
    Monotone fun t : ℝ ↦ g t ⁻¹' g.localStrongStableSet (g t x) δ := by
  intro s t hst y hy
  rw [mem_preimage, apply_mem_localStrongStableSet_iff] at hy ⊢
  exact ⟨fun u hu ↦ hy.1 u (hst.trans hu), hy.2⟩

/-- The sets `g (-t) ⁻¹' W^u_δ(g (-t) x)` increase with the time `t`. -/
theorem monotone_preimage_localStrongUnstableSet (g : Flow ℝ X) (x : X) (δ : ℝ) :
    Monotone fun t : ℝ ↦ g (-t) ⁻¹' g.localStrongUnstableSet (g (-t) x) δ := by
  simpa only [coe_reverse_apply, localStrongStableSet_reverse] using
    g.reverse.monotone_preimage_localStrongStableSet x δ

/-- If `y` lies in the strong stable set of `x`, then for all large times `t` the point `g t y` lies
in the local strong stable set of radius `δ > 0` of `g t x`. -/
theorem eventually_apply_mem_localStrongStableSet (hδ : 0 < δ) (hy : y ∈ g.strongStableSet x) :
    ∀ᶠ t in atTop, g t y ∈ g.localStrongStableSet (g t x) δ := by
  have hlim : Tendsto (fun t : ℝ ↦ dist (g t x) (g t y)) atTop (𝓝 0) :=
    mem_strongStableSet_iff.1 (mem_strongStableSet_comm.1 hy)
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim.eventually_le_const hδ)
  filter_upwards [eventually_ge_atTop T] with t ht
  exact (apply_mem_localStrongStableSet_iff t).2 ⟨fun s hs ↦ hT s (ht.trans hs), hlim⟩

/-- If `y` lies in the strong unstable set of `x`, then for all large times `t` the point `g (-t) y`
lies in the local strong unstable set of radius `δ > 0` of `g (-t) x`. -/
theorem eventually_apply_neg_mem_localStrongUnstableSet (hδ : 0 < δ)
    (hy : y ∈ g.strongUnstableSet x) :
    ∀ᶠ t in atTop, g (-t) y ∈ g.localStrongUnstableSet (g (-t) x) δ := by
  rw [← strongStableSet_reverse] at hy
  simpa only [coe_reverse_apply, localStrongStableSet_reverse] using
    eventually_apply_mem_localStrongStableSet hδ hy

/-- For every `δ > 0`, the strong stable set of `x` is the increasing union, over the times `t`, of
the sets of points `y` with `g t y` in the local strong stable set `W^s_δ(g t x)`. No hyperbolicity
is needed. -/
theorem strongStableSet_eq_iUnion (g : Flow ℝ X) (hδ : 0 < δ) (x : X) :
    g.strongStableSet x = ⋃ t : ℝ, g t ⁻¹' g.localStrongStableSet (g t x) δ := by
  refine Subset.antisymm (fun y hy ↦ mem_iUnion.2
    (eventually_apply_mem_localStrongStableSet hδ hy).exists) (iUnion_subset fun t y hy ↦ ?_)
  exact (apply_mem_strongStableSet_iff t).1 (g.localStrongStableSet_subset_strongStableSet _ δ hy)

/-- For every `δ > 0`, the strong stable set of `x` is the increasing union, over the natural
numbers `n`, of the sets of points `y` with `g n y` in the local strong stable set
`W^s_δ(g n x)`. -/
theorem strongStableSet_eq_iUnion_nat (g : Flow ℝ X) (hδ : 0 < δ) (x : X) :
    g.strongStableSet x = ⋃ n : ℕ, g n ⁻¹' g.localStrongStableSet (g n x) δ := by
  rw [g.strongStableSet_eq_iUnion hδ]
  exact ((g.monotone_preimage_localStrongStableSet x δ).iUnion_comp_tendsto_atTop
    tendsto_natCast_atTop_atTop).symm

/-- For every `δ > 0`, the strong unstable set of `x` is the increasing union, over the times `t`,
of the sets of points `y` with `g (-t) y` in the local strong unstable set `W^u_δ(g (-t) x)`. -/
theorem strongUnstableSet_eq_iUnion (g : Flow ℝ X) (hδ : 0 < δ) (x : X) :
    g.strongUnstableSet x = ⋃ t : ℝ, g (-t) ⁻¹' g.localStrongUnstableSet (g (-t) x) δ := by
  simpa only [coe_reverse_apply, localStrongStableSet_reverse, strongStableSet_reverse] using
    g.reverse.strongStableSet_eq_iUnion hδ x

/-- For every `δ > 0`, the strong unstable set of `x` is the increasing union, over the natural
numbers `n`, of the sets of points `y` with `g (-n) y` in the local strong unstable set
`W^u_δ(g (-n) x)`. -/
theorem strongUnstableSet_eq_iUnion_nat (g : Flow ℝ X) (hδ : 0 < δ) (x : X) :
    g.strongUnstableSet x =
      ⋃ n : ℕ, g (-(n : ℝ)) ⁻¹' g.localStrongUnstableSet (g (-(n : ℝ)) x) δ := by
  simpa only [coe_reverse_apply, localStrongStableSet_reverse, strongStableSet_reverse] using
    g.reverse.strongStableSet_eq_iUnion_nat hδ x

/-- For every `δ > 0`, the weak stable set of `x` consists of the points `y` that some time map
carries into the local weak stable set `W^cs_δ` of some point `g t x`. The two times are in general
different: the local weak stable set only allows time shifts up to `δ`. -/
theorem weakStableSet_eq_iUnion_localWeakStableSet (g : Flow ℝ X) (hδ : 0 < δ) (x : X) :
    g.weakStableSet x = ⋃ (s : ℝ) (t : ℝ), g s ⁻¹' g.localWeakStableSet (g t x) δ := by
  refine Subset.antisymm (fun y hy ↦ ?_) (iUnion₂_subset fun s t y hy ↦ ?_)
  · obtain ⟨v, hv⟩ := mem_weakStableSet_iff.1 hy
    obtain ⟨t, ht⟩ := (eventually_apply_mem_localStrongStableSet hδ hv).exists
    refine mem_iUnion₂.2 ⟨t, t + v, ?_⟩
    rw [mem_preimage, g.map_add]
    exact localStrongStableSet_subset_localWeakStableSet hδ.le ht
  · have := g.localWeakStableSet_subset_weakStableSet _ δ hy
    rwa [weakStableSet_apply, apply_mem_weakStableSet_iff] at this

/-- If, for arbitrarily large times `s`, the local strong stable set of radius `δ > 0` of `g s x`
contracts at the exponential rate `κ`, with a constant that may depend on `s`, then
`W^s(x) ⊆ W^s_{<c}(x)` for every `c > -κ`: for `y` in the strong stable set of `x`, the distance
`dist (g t y) (g t x)` has an exponential growth rate below `c`. -/
theorem strongStableSet_subset_strongStableSetRateLT_of_contraction {κ c : ℝ} (hδ : 0 < δ)
    (hc : -κ < c) (hcon : ∃ᶠ s in atTop, ∃ C : ℝ, ∀ ⦃y : X⦄,
      y ∈ g.localStrongStableSet (g s x) δ → ∀ t : ℝ, 0 ≤ t →
        dist (g t (g s x)) (g t y) ≤ C * Real.exp (-(κ * t)) * dist (g s x) y) :
    g.strongStableSet x ⊆ g.strongStableSetRateLT c x := by
  intro y hy
  obtain ⟨T, ⟨C, hcon⟩, hT⟩ :=
    (hcon.and_eventually (eventually_apply_mem_localStrongStableSet hδ hy)).exists
  refine (apply_mem_strongStableSetRateLT_iff T).1 (mem_strongStableSetRateLT_iff_eventually.2
    ⟨-κ, hc, C * dist (g T x) (g T y), (eventually_ge_atTop 0).mono fun t ht ↦ ?_⟩)
  rw [dist_comm]
  refine (hcon hT t ht).trans_eq ?_
  rw [← neg_mul]
  ring

/-- If, for arbitrarily large times `s`, the local strong stable set of radius `δ > 0` of `g s x`
contracts at the exponential rate `κ`, with a constant that may depend on `s`, then
`W^s_{<c}(x) = W^s(x)` for `-κ < c ≤ 0`: the points `y` for which `dist (g t y) (g t x)` has an
exponential growth rate below `c` are exactly the points of the strong stable set of `x`. -/
theorem strongStableSetRateLT_eq_of_contraction {κ c : ℝ} (hδ : 0 < δ) (hκc : -κ < c)
    (hc : c ≤ 0) (hcon : ∃ᶠ s in atTop, ∃ C : ℝ, ∀ ⦃y : X⦄,
      y ∈ g.localStrongStableSet (g s x) δ → ∀ t : ℝ, 0 ≤ t →
        dist (g t (g s x)) (g t y) ≤ C * Real.exp (-(κ * t)) * dist (g s x) y) :
    g.strongStableSetRateLT c x = g.strongStableSet x :=
  (strongStableSetRateLT_subset_strongStableSet hc).antisymm
    (strongStableSet_subset_strongStableSetRateLT_of_contraction hδ hκc hcon)

end Flow

namespace TauCeti.HasFlowHyperbolicLocalProductStructure

variable {X : Type*} [PseudoMetricSpace X] {g : Flow ℝ X}

/-- For a flow with hyperbolic local product structure there is a rate `κ > 0` such that, for every
`c` with `-κ < c ≤ 0`, the points `y` for which `dist (g t y) (g t x)` has an exponential growth
rate below `c` are exactly the points of the strong stable set of `x`, and similarly in backward
time for the strong unstable set. For `c = 0`, these sets are the exponential strong stable and
unstable sets. That they are increasing unions of preimages of local ones holds for every flow, by
`Flow.strongStableSet_eq_iUnion` and `Flow.strongUnstableSet_eq_iUnion`. -/
theorem exists_strongStableSetRateLT_eq (h : HasFlowHyperbolicLocalProductStructure g) :
    ∃ κ > (0 : ℝ), ∀ c ∈ Ioc (-κ) 0, ∀ x,
      g.strongStableSetRateLT c x = g.strongStableSet x ∧
        g.reverse.strongStableSetRateLT c x = g.strongUnstableSet x := by
  obtain ⟨δ, hδ, κ, hκ, C, -, hs, hu⟩ := h.contraction
  refine ⟨κ, hκ, fun c hc x ↦
    ⟨Flow.strongStableSetRateLT_eq_of_contraction hδ hc.1 hc.2
      (.of_forall fun _ ↦ ⟨C, fun _ hy ↦ hs hy⟩), ?_⟩⟩
  rw [← Flow.strongStableSet_reverse]
  refine Flow.strongStableSetRateLT_eq_of_contraction hδ hc.1 hc.2
    (.of_forall fun s ↦ ⟨C, fun y hy ↦ ?_⟩)
  rw [Flow.localStrongStableSet_reverse] at hy
  simpa only [Flow.reverse_apply] using hu hy

end TauCeti.HasFlowHyperbolicLocalProductStructure
