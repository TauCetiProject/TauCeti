/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Topology.DiscreteSubset
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Complex.PrescribedZeros
import TauCeti.Analysis.Meromorphic.Identity
import TauCeti.Analysis.Meromorphic.IsolatedZeros
import TauCeti.Analysis.Normed.Module.BoundaryAccumulation
import TauCeti.Topology.ConnectedComponents

/-!
# Holomorphic functions with no meromorphic continuation across the boundary

Every open set `Ω ⊆ ℂ` carries a holomorphic function that cannot be continued meromorphically
across any part of its boundary, not even across a single local branch of `Ω` at a boundary point.
This file defines the property `TauCeti.HasNaturalBoundary f Ω`: for every point `ξ ∉ Ω`, open
`U ∋ ξ` and connected component `C` of `U ∩ Ω` with `ξ` in its closure, no function meromorphic at
`ξ` agrees with `f` on `C` off a subset of `C` closed and discrete in `C`. It then proves that some
function holomorphic on `Ω` has this property (`TauCeti.exists_differentiableOn_hasNaturalBoundary`
and the disk form `TauCeti.exists_holomorphic_no_meromorphic_boundary_germ`).

The function vanishes, to order one, exactly on a set `S ⊆ Ω` that is closed and discrete in `Ω`
and comes closer to each `x ∈ Ω` than every point outside `Ω` does
(`IsOpen.exists_compl_mem_codiscreteWithin_forall_exists_dist_lt`); such a function exists by the
Weierstrass theorem `TauCeti.exists_holomorphic_with_zero_orders`. The points of `S` accumulate at
`ξ` inside every local branch `C`
(`TauCeti.frequently_mem_inter_connectedComponentIn_of_forall_exists_dist_lt`). A function `F`
meromorphic at `ξ` agreeing with `f` on `C` would have zeros of order one at these points, whereas
near `ξ` every point other than `ξ` has meromorphic order `0` or `⊤` for `F`
(`MeromorphicAt.eventually_meromorphicOrderAt_eq_zero_or_eq_top`). This is
`TauCeti.HasNaturalBoundary.of_forall_exists_dist_lt`, which applies to any function with a zero or
pole of finite nonzero order at every point of such a set `S`.

Two consequences hold for an arbitrary open preconnected `D`, such as a disk, that is not contained
in `Ω`. No function meromorphic on `D` agrees with `f` on any component of `D ∩ Ω`, since the
closure of each such component meets `D \ Ω`
(`TauCeti.HasNaturalBoundary.not_eventuallyEq_of_isPreconnected`). If moreover `f` is meromorphic
on `Ω`, then no function meromorphic on `D` agrees with `f` on a punctured neighbourhood of a point
of `D ∩ Ω`: the identity principle on the component of `D ∩ Ω` containing that point would extend
the agreement to the whole component (`TauCeti.HasNaturalBoundary.subset_of_eventuallyEq`). In
particular, for such `f`, a disk centred in `Ω` on which a meromorphic germ of `f` continues lies in
`Ω`, and, if `Ω` is nonempty, `f` extends meromorphically to no connected open set strictly larger
than `Ω`.

## Main results

* `TauCeti.HasNaturalBoundary`: no meromorphic continuation across any local boundary branch.
* `TauCeti.HasNaturalBoundary.not_eventuallyEq`: the defining property, as an eliminator.
* `TauCeti.HasNaturalBoundary.of_forall_exists_dist_lt`: a function with zeros or poles of finite
  nonzero order on a set coming closer to each point of `Ω` than `Ωᶜ` does has a natural boundary.
* `TauCeti.exists_differentiableOn_hasNaturalBoundary`: on every open `Ω ⊆ ℂ`, some function
  holomorphic on `Ω` has a natural boundary.
* `TauCeti.exists_holomorphic_no_meromorphic_boundary_germ`: the same, stated for disks centred at
  boundary points.

## References

* A. Rainer, *Advanced Complex Analysis*, Theorem 15.5, strengthened from holomorphic to
  meromorphic continuation and to every local boundary branch.
-/

public section

open Filter Metric Set Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A function `f` has a *natural boundary* along the boundary of `Ω`, in the strong branchwise
and meromorphic sense, if it admits no meromorphic continuation across any local branch of `Ω` at
a point outside `Ω`: for every `ξ ∉ Ω`, open set `U ∋ ξ` and connected component `C` of `U ∩ Ω`
with `ξ ∈ closure C`, no function meromorphic at `ξ` agrees with `f` on `C` off a subset of `C`
closed and discrete in `C`. -/
def HasNaturalBoundary (f : ℂ → E) (Ω : Set ℂ) : Prop :=
  ∀ ξ ∉ Ω, ∀ U : Set ℂ, IsOpen U → ξ ∈ U → ∀ z : ℂ,
    ξ ∈ closure (connectedComponentIn (U ∩ Ω) z) → ∀ F : ℂ → E, MeromorphicAt F ξ →
      ¬ F =ᶠ[codiscreteWithin (connectedComponentIn (U ∩ Ω) z)] f

/-- The defining property of `HasNaturalBoundary f Ω`. -/
theorem hasNaturalBoundary_iff {f : ℂ → E} {Ω : Set ℂ} :
    HasNaturalBoundary f Ω ↔ ∀ ξ ∉ Ω, ∀ U : Set ℂ, IsOpen U → ξ ∈ U → ∀ z : ℂ,
      ξ ∈ closure (connectedComponentIn (U ∩ Ω) z) → ∀ F : ℂ → E, MeromorphicAt F ξ →
        ¬ F =ᶠ[codiscreteWithin (connectedComponentIn (U ∩ Ω) z)] f :=
  Iff.rfl

/-- Every function has a natural boundary along the boundary of the whole plane, which is empty. -/
@[simp] theorem hasNaturalBoundary_univ (f : ℂ → E) : HasNaturalBoundary f univ :=
  fun _ hξ ↦ (hξ (mem_univ _)).elim

/-- Every function has a natural boundary along the boundary of the empty set: the empty set has
no local branches. -/
@[simp] theorem hasNaturalBoundary_empty (f : ℂ → E) : HasNaturalBoundary f ∅ :=
  fun _ _ _ _ _ z hz ↦ by
    rw [inter_empty, connectedComponentIn_eq_empty (notMem_empty z), closure_empty] at hz
    exact hz.elim

/-- A function with a natural boundary along the boundary of `Ω` agrees on no local branch `C` of
`Ω` at a point `ξ ∉ Ω`, off a subset of `C` closed and discrete in `C`, with a function
meromorphic at `ξ`. -/
theorem HasNaturalBoundary.not_eventuallyEq {f F : ℂ → E} {Ω U : Set ℂ}
    (h : HasNaturalBoundary f Ω) {ξ z : ℂ} (hξ : ξ ∉ Ω) (hU : IsOpen U) (hξU : ξ ∈ U)
    (hz : ξ ∈ closure (connectedComponentIn (U ∩ Ω) z)) (hF : MeromorphicAt F ξ) :
    ¬ F =ᶠ[codiscreteWithin (connectedComponentIn (U ∩ Ω) z)] f :=
  h ξ hξ U hU hξU z hz F hF

/-- A function with a natural boundary along the boundary of `Ω` agrees on no local branch `C` of
`Ω` at a point `ξ ∉ Ω` with a function meromorphic at `ξ`. -/
theorem HasNaturalBoundary.not_eqOn {f F : ℂ → E} {Ω U : Set ℂ} (h : HasNaturalBoundary f Ω)
    {ξ z : ℂ} (hξ : ξ ∉ Ω) (hU : IsOpen U) (hξU : ξ ∈ U)
    (hz : ξ ∈ closure (connectedComponentIn (U ∩ Ω) z)) (hF : MeromorphicAt F ξ) :
    ¬ EqOn F f (connectedComponentIn (U ∩ Ω) z) := fun hFf ↦
  h.not_eventuallyEq hξ hU hξU hz hF <| eventually_of_mem (self_mem_codiscreteWithin _) hFf

/-- **Natural boundaries from boundary-accumulating zeros.** Let `S` come closer to each point of
the open set `Ω` than every point outside `Ω` does, and let `f` have a zero or pole of finite
nonzero order at every point of `S`. Then `f` has a natural boundary along the boundary of `Ω`:
the points of `S` accumulate at each `ξ ∉ Ω` inside every local branch of `Ω` at `ξ`, while the
zeros and poles of a function meromorphic at `ξ` do not. -/
theorem HasNaturalBoundary.of_forall_exists_dist_lt [CompleteSpace E] {f : ℂ → E} {Ω S : Set ℂ}
    (hΩ : IsOpen Ω) (hS : ∀ x ∈ Ω, ∃ y ∈ S, ∀ ξ ∉ Ω, dist x y < dist x ξ)
    (hfS₀ : ∀ y ∈ S, meromorphicOrderAt f y ≠ 0) (hfS : ∀ y ∈ S, meromorphicOrderAt f y ≠ ⊤) :
    HasNaturalBoundary f Ω := by
  intro ξ hξ U hU hξU z hz F hF hFf
  obtain ⟨y, ⟨hyS, hyC⟩, hy⟩ :=
    ((frequently_mem_inter_connectedComponentIn_of_forall_exists_dist_lt hS hξ
      (hU.mem_nhds hξU) hz).and_eventually
        hF.eventually_meromorphicOrderAt_eq_zero_or_eq_top).exists
  -- The local branch is open, so `F` and `f` have the same punctured germ at `y`.
  have hC : IsOpen (connectedComponentIn (U ∩ Ω) z) := (hU.inter hΩ).connectedComponentIn
  have hFfy : F =ᶠ[𝓝[≠] y] f := by
    filter_upwards [eventuallyEq_codiscreteWithin_iff_forall_eventually_nhdsNE.mp hFf y hyC,
      nhdsWithin_le_nhds (hC.mem_nhds hyC)] with w hw hwC using hw hwC
  rw [meromorphicOrderAt_congr hFfy] at hy
  exact hy.elim (hfS₀ y hyS) (hfS y hyS)

/-- **Holomorphic functions with a natural boundary.** On every open set `Ω ⊆ ℂ`, some function
holomorphic on `Ω` admits no meromorphic continuation across any local branch of `Ω` at any point
outside `Ω`. -/
theorem exists_differentiableOn_hasNaturalBoundary {Ω : Set ℂ} (hΩ : IsOpen Ω) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f Ω ∧ HasNaturalBoundary f Ω := by
  obtain ⟨S, hSΩ, hScod, hS⟩ := hΩ.exists_compl_mem_codiscreteWithin_forall_exists_dist_lt
  -- The multiplicity function `1` on `S` and `0` elsewhere.
  let m : Function.locallyFinsuppWithin Ω ℕ :=
    { toFun := S.indicator 1
      supportWithinDomain' := support_indicator_subset.trans hSΩ
      supportLocallyFiniteWithinDomain' := (supportDiscreteWithin_iff_locallyFiniteWithin
        (support_indicator_subset.trans hSΩ)).mp <| by
          filter_upwards [hScod] with z hz using indicator_of_notMem hz _ }
  obtain ⟨f, hf, hord⟩ := exists_holomorphic_with_zero_orders hΩ m
  have hord₁ (y : ℂ) (hy : y ∈ S) : meromorphicOrderAt f y = 1 := by
    have hfy : AnalyticAt ℂ f y := hf.analyticAt (hΩ.mem_nhds (hSΩ hy))
    have hm : m y = 1 := by
      simp [m, Function.locallyFinsuppWithin.coe_mk, indicator_of_mem hy]
    simp [hfy.meromorphicOrderAt_eq, hord y (hSΩ hy), hm]
  exact ⟨f, hf, .of_forall_exists_dist_lt hΩ hS (fun y hy ↦ by simp [hord₁ y hy])
    (fun y hy ↦ by simp [hord₁ y hy])⟩

/-- **No meromorphic continuation through any boundary germ.** On every open set `Ω ⊆ ℂ`, some
function `f` holomorphic on `Ω` has the following property. For every boundary point `ξ`, every
disk `D` centred at `ξ` and every connected component `C` of `D ∩ Ω` with `ξ ∈ closure C`, no
function meromorphic on `D` agrees with `f` on `C`. -/
theorem exists_holomorphic_no_meromorphic_boundary_germ {Ω : Set ℂ} (hΩ : IsOpen Ω) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f Ω ∧
      ∀ ξ ∈ frontier Ω, ∀ r : ℝ, 0 < r →
        ∀ z ∈ ball ξ r ∩ Ω,
          ξ ∈ closure (connectedComponentIn (ball ξ r ∩ Ω) z) →
          ¬ ∃ F : ℂ → ℂ, MeromorphicOn F (ball ξ r) ∧
            EqOn F f (connectedComponentIn (ball ξ r ∩ Ω) z) := by
  obtain ⟨f, hf, hfΩ⟩ := exists_differentiableOn_hasNaturalBoundary hΩ
  refine ⟨f, hf, fun ξ hξ r hr z _ hz ⟨F, hF, hFf⟩ ↦ ?_⟩
  have hξΩ : ξ ∉ Ω := (hΩ.frontier_eq ▸ hξ).2
  exact hfΩ.not_eqOn hξΩ isOpen_ball (mem_ball_self hr) hz (hF ξ (mem_ball_self hr)) hFf

/-- **No meromorphic continuation to a larger domain, branchwise.** Let `f` have a natural
boundary along the boundary of the open set `Ω`, and let `D` be an open preconnected set, such as a
disk, that is not contained in `Ω`. Then no function meromorphic on `D` agrees with `f`, off a
subset closed and discrete in it, on any connected component of `D ∩ Ω`. -/
theorem HasNaturalBoundary.not_eventuallyEq_of_isPreconnected {f F : ℂ → E} {Ω D : Set ℂ}
    (h : HasNaturalBoundary f Ω) (hΩ : IsOpen Ω) (hD : IsOpen D) (hDc : IsPreconnected D)
    (hDΩ : ¬ D ⊆ Ω) {z : ℂ} (hz : z ∈ D ∩ Ω) (hF : MeromorphicOn F D) :
    ¬ F =ᶠ[codiscreteWithin (connectedComponentIn (D ∩ Ω) z)] f := by
  obtain ⟨w, hwD, hwΩ⟩ := not_subset.mp hDΩ
  -- The closure of the component of `z` in `D ∩ Ω = D \ Ωᶜ` meets `D \ Ω`.
  obtain ⟨ξ, ⟨hξΩ, hξD⟩, hξ⟩ := hDc.exists_mem_inter_closure_connectedComponentIn_sdiff
    (S := Ωᶜ) (by rw [sdiff_compl]; exact hD.inter hΩ) (by rwa [sdiff_compl]) hwD
    (fun hw ↦ (connectedComponentIn_subset _ _ hw).2 hwΩ)
  rw [sdiff_compl] at hξ
  exact h.not_eventuallyEq hξΩ hD hξD hξ (hF ξ hξD)

/-- **Meromorphic germs of a function with a natural boundary continue only inside `Ω`.** Let `f`
be meromorphic on the open set `Ω` and have a natural boundary along its boundary. If a function
meromorphic on an open preconnected set `D` agrees with `f` on a punctured neighbourhood of a point
of `D ∩ Ω`, then `D ⊆ Ω`. The agreement propagates, by the identity principle, through the
connected component of `D ∩ Ω` containing that point. -/
theorem HasNaturalBoundary.subset_of_eventuallyEq {f F : ℂ → E} {Ω D : Set ℂ}
    (h : HasNaturalBoundary f Ω) (hΩ : IsOpen Ω) (hf : MeromorphicOn f Ω) (hD : IsOpen D)
    (hDc : IsPreconnected D) {z : ℂ} (hz : z ∈ D ∩ Ω) (hF : MeromorphicOn F D)
    (hFf : F =ᶠ[𝓝[≠] z] f) : D ⊆ Ω := by
  by_contra hDΩ
  refine h.not_eventuallyEq_of_isPreconnected hΩ hD hDc hDΩ hz hF ?_
  have hzC := mem_connectedComponentIn hz
  refine eventuallyEq_codiscreteWithin_iff_forall_eventually_nhdsNE.mpr fun y hy ↦ ?_
  filter_upwards [(hF.mono_set (connectedComponentIn_subset _ _ |>.trans inter_subset_left)
    ).eventuallyEq_of_isPreconnected (hf.mono_set (connectedComponentIn_subset _ _ |>.trans
      inter_subset_right)) isPreconnected_connectedComponentIn hzC hy hFf] with w hw _ using hw

end TauCeti
