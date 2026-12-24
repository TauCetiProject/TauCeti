/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Liouville.Graph.Basic
public import TauCeti.Geometry.Symplectic.Liouville.Skeleton
import TauCeti.Geometry.Symplectic.Liouville.CylindricalEnd

/-!
# The complement of the skeleton as the symplectization of the boundary

Let `M` be a completion of the Liouville domain `W ⊆ M` (`TauCeti.IsLiouvilleCompletion`), with
Liouville field `Z`, Liouville flow `ψ` and skeleton `𝔠 = TauCeti.liouvilleSkeleton Z`, the
compact set of points whose forward trajectory stays in a compact set. The cylindrical end
`M \ W` is the flow-out of the boundary `∂W` at positive times
(`TauCeti.IsLiouvilleCompletion.bijOn_flowOf_Ioi_prod_frontier`). This file runs the flow at all
times: every trajectory off the skeleton crosses `∂W` exactly once, so `∂W` is a section of the
Liouville flow on `M \ 𝔠`, and the flow map `(t, y) ↦ ψₜ(y)` is a bijection from `ℝ × ∂W` onto
`M \ 𝔠` (`TauCeti.IsLiouvilleCompletion.bijOn_flowOf_prod_frontier`).

The time coordinate of this bijection is the **boundary time** `τ = TauCeti.liouvilleBoundaryTime
Z W`: the time `τ(x)` at which the trajectory through `x` crosses `∂W`, so that `ψ_{-τ(x)}(x)` is
a boundary point (`TauCeti.IsLiouvilleCompletion.liouvilleBoundaryTime_eq_iff`). It is negative on
the interior of `W` off the skeleton, zero on `∂W` and positive outside `W`
(`TauCeti.IsLiouvilleCompletion.liouvilleBoundaryTime_neg_iff`,
`TauCeti.IsLiouvilleCompletion.liouvilleBoundaryTime_eq_zero_iff`,
`TauCeti.IsLiouvilleCompletion.liouvilleBoundaryTime_pos_iff`), and outside `W` it is the
logarithm of the radial coordinate
(`TauCeti.IsLiouvilleCompletion.liouvilleBoundaryTime_eq_log_liouvilleRadialCoordinate`). The
Liouville flow translates it, `τ(ψ_s x) = τ(x) + s`
(`TauCeti.IsLiouvilleCompletion.liouvilleBoundaryTime_flowOf`), and it is smooth on `M \ 𝔠`
(`TauCeti.IsLiouvilleCompletion.contMDiffAt_liouvilleBoundaryTime`): near a point `x`, it is
`log r ∘ ψ_s - s` for a time `s` large enough that `ψ_s x` lies in the cylindrical end, where the
radial coordinate `r` is smooth. So the inverse `x ↦ (τ(x), ψ_{-τ(x)}(x))` of the flow map is smooth
too (`TauCeti.IsLiouvilleCompletion.contMDiffAt_flowOf_neg_liouvilleBoundaryTime`).

When the boundary is parametrized by a smooth injective immersion `ι : S → M` onto `∂W`, from a
boundaryless manifold of one dimension less, the flow-out `(t, s) ↦ ψₜ(ι s)` is a diffeomorphism
from the whole symplectization `ℝ × S` onto `M \ 𝔠`
(`TauCeti.IsLiouvilleCompletion.symplectizationPartialDiffeomorph`), whose inverse reads off the
boundary time. Together with `TauCeti.mpullback_globalFlow_comp_eq_symplectization`, which shows
that the flow-out pulls the primitive `α` back to `eᵗ ι^* α`, this identifies `M \ 𝔠` with the
symplectization of the contact manifold `(S, ι^* α)`.

Every other Liouville domain `W'` with the same completion (for the same form and primitive) is
bounded by a Liouville graph over `∂W`: its boundary is the image of
`s ↦ ψ_{log f(s)}(ι s)` (`TauCeti.liouvilleGraph`) for the smooth positive function
`f(s) = e^{-τ'(ι s)}`, where `τ'` is the boundary time of `W'`
(`TauCeti.IsLiouvilleCompletion.frontier_eq_range_liouvilleGraph`).

## Main definitions

* `TauCeti.liouvilleBoundaryTime Z W`: the time at which the Liouville trajectory through a point
  crosses the boundary of `W`.
* `TauCeti.IsLiouvilleCompletion.symplectizationPartialDiffeomorph`: the flow-out of a
  parametrized boundary, as a diffeomorphism from `ℝ × S` onto the complement of the skeleton.

## Main results

* `TauCeti.IsLiouvilleDomain.liouvilleBoundaryTime_flowOf_of_mem_frontier`: the point reached from
  a boundary point by flowing for the time `t` has boundary time `t`.
* `TauCeti.IsLiouvilleCompletion.flowOf_neg_mem_iff`: off the skeleton, `ψ_{-t}(x) ∈ W` exactly
  when `τ(x) ≤ t`.
* `TauCeti.IsLiouvilleCompletion.liouvilleBoundaryTime_eq_iff`,
  `TauCeti.IsLiouvilleCompletion.existsUnique_flowOf_mem_frontier`: every Liouville trajectory off
  the skeleton crosses the boundary exactly once, at the boundary time.
* `TauCeti.IsLiouvilleCompletion.liouvilleBoundaryTime_flowOf`: `τ(ψ_s x) = τ(x) + s`.
* `TauCeti.IsLiouvilleCompletion.contMDiffAt_liouvilleBoundaryTime`: the boundary time is smooth
  off the skeleton.
* `TauCeti.IsLiouvilleCompletion.bijOn_flowOf_prod_frontier`: the flow map is a bijection from
  `ℝ × ∂W` onto the complement of the skeleton.
* `TauCeti.IsLiouvilleCompletion.range_flowOf_comp`: the flow-out of a parametrization of the
  boundary covers exactly the complement of the skeleton.
* `TauCeti.IsLiouvilleCompletion.frontier_eq_range_liouvilleGraph`,
  `TauCeti.IsLiouvilleCompletion.exists_frontier_eq_range_liouvilleGraph`: a second Liouville
  domain with the same completion is bounded by a Liouville graph over the first.

## References

* S. Ganatra, J. Pardon, V. Shende, *Covariantly functorial wrapped Floer theory on Liouville
  sectors*, Publ. Math. IHÉS 131 (2020), Section 2.2.
* J. Hedicke, E. Shelukhin, *Non-orderability and the contact Hofer norm*, Duke Math. J. 175
  (2026), Section 2.3.
* K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*, AMS Colloquium Publications 59,
  2012, Section 11.1.
-/

public section

open Filter Function Module Set
open scoped Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {Z : (x : M) → TangentSpace I x} {W : Set M} {x y : M} {t : ℝ}

variable (Z W) in
/-- The **boundary time** of a point `x` for a Liouville domain `W` with Liouville field `Z`: the
least time `t` for which the backward flow `ψ_{-t}` of `Z` carries `x` into `W`. On a completion of
`W`, off the skeleton, it is the time at which the trajectory through `x` crosses the boundary of
`W`, so that `x = ψ_t(y)` with `y ∈ ∂W` exactly for `t = τ(x)`
(`TauCeti.IsLiouvilleCompletion.liouvilleBoundaryTime_eq_iff`). On the skeleton every backward time
works, and the value is the junk value `0`
(`TauCeti.IsLiouvilleCompletion.liouvilleBoundaryTime_of_mem_liouvilleSkeleton`). -/
noncomputable def liouvilleBoundaryTime (x : M) : ℝ :=
  sInf {t : ℝ | flowOf Z (-t) x ∈ W}

/-- The boundary time is the least time at which the backward flow carries the point into `W`. -/
theorem liouvilleBoundaryTime_def (x : M) :
    liouvilleBoundaryTime Z W x = sInf {t : ℝ | flowOf Z (-t) x ∈ W} :=
  (rfl)

/-- **The boundary time of a point reached from the boundary.** If the Liouville field `Z` of a
Liouville domain `W` is complete, with flow `ψ`, then the boundary time of the point `ψ_t(y)`
reached from a boundary point `y` is `t`. The manifold need not be a completion of `W`. -/
theorem IsLiouvilleDomain.liouvilleBoundaryTime_flowOf_of_mem_frontier [IsManifold I (⊤ : ℕ∞) M]
    [T2Space M] [BoundarylessManifold I M] {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1}
    (h : IsLiouvilleDomain ω α W) (hZ : RoughForm.interior Z ω.val = α.val)
    (hc : IsCompleteVectorField Z) (hy : y ∈ frontier W) (t : ℝ) :
    liouvilleBoundaryTime Z W (flowOf Z t y) = t := by
  have : {s : ℝ | flowOf Z (-s) (flowOf Z t y) ∈ W} = Ici t := by
    ext s
    rw [mem_ofPred_eq, (flowOf_add ((h.contMDiff_of_interior_eq hZ).of_le (by simp))
      (hc.mem_flowDomain t y) (hc.mem_flowDomain (-s) _)).2,
      h.flowOf_mem_iff_of_mem_frontier hZ hc hy, mem_Ici, add_neg_nonpos_iff]
  rw [liouvilleBoundaryTime_def, this, csInf_Ici]

namespace IsLiouvilleCompletion

variable [IsManifold I (⊤ : ℕ∞) M] [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1}

/-! ### The boundary time -/

section BoundaryTime

variable (h : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.val = α.val)
include h hZ

/-- **Off the skeleton, the backward Liouville flow carries a point into the Liouville domain
exactly from its boundary time on.** For `x` off the skeleton of a completion of `W`,
`ψ_{-t}(x) ∈ W` exactly when `τ(x) ≤ t`. -/
theorem flowOf_neg_mem_iff (hx : x ∉ liouvilleSkeleton Z) :
    flowOf Z (-t) x ∈ W ↔ liouvilleBoundaryTime Z W x ≤ t := by
  set A := {t : ℝ | flowOf Z (-t) x ∈ W}
  -- Some forward time `t₀` takes `x` out of `W`, so `-t₀` bounds `A` below, since `A` is closed
  -- upwards.
  obtain ⟨t₀, -, ht₀⟩ := not_forall₂.1 fun H ↦ hx ((h.mem_liouvilleSkeleton_iff hZ).2 H)
  have hbdd : BddBelow A := ⟨-t₀, fun a ha ↦ le_of_not_ge fun hat ↦
    ht₀ (by simpa only [neg_neg] using h.flowOf_neg_mem_of_le hZ ha hat)⟩
  have hne : A.Nonempty := by
    obtain ⟨t₁, ht₁⟩ := h.exists_flowOf_mem hZ x
    exact ⟨-t₁, by simpa only [A, mem_ofPred_eq, neg_neg] using ht₁⟩
  exact ⟨fun ht ↦ csInf_le hbdd ht, fun ht ↦ h.flowOf_neg_mem_of_le hZ
    ((h.isClosed_setOf_flowOf_neg_mem hZ x).csInf_mem hne hbdd) ht⟩

/-- Off the skeleton, the backward Liouville flow for the boundary time carries a point into the
Liouville domain. -/
theorem flowOf_neg_liouvilleBoundaryTime_mem (hx : x ∉ liouvilleSkeleton Z) :
    flowOf Z (-liouvilleBoundaryTime Z W x) x ∈ W :=
  (h.flowOf_neg_mem_iff hZ hx).2 le_rfl

/-- **Every Liouville trajectory off the skeleton crosses the boundary exactly at the boundary
time.** For `x` off the skeleton of a completion of `W`, `ψ_{-t}(x)` lies on the boundary of `W`
exactly when `t` is the boundary time of `x`. -/
theorem liouvilleBoundaryTime_eq_iff (hx : x ∉ liouvilleSkeleton Z) :
    liouvilleBoundaryTime Z W x = t ↔ flowOf Z (-t) x ∈ frontier W := by
  rw [h.isClosed.frontier_eq]
  refine ⟨?_, fun ⟨hW, hint⟩ ↦ ?_⟩
  · rintro rfl
    refine ⟨h.flowOf_neg_liouvilleBoundaryTime_mem hZ hx, fun hint ↦ ?_⟩
    -- Otherwise the backward flow for slightly smaller times would still land in `W`.
    obtain ⟨ψ, hψ⟩ := h.exists_flow_eq hZ
    have hcont : Continuous fun s : ℝ ↦ flowOf Z (-s) x := by
      simp only [hψ]
      exact ψ.continuous continuous_neg continuous_const
    obtain ⟨s, hs, hsW⟩ :=
      (hcont.continuousAt.eventually_mem (isOpen_interior.mem_nhds hint)).exists_lt
    exact hs.not_ge ((h.flowOf_neg_mem_iff hZ hx).1 (interior_subset hsW))
  · -- A later boundary point would be flowed into the interior of `W`.
    refine ((h.flowOf_neg_mem_iff hZ hx).1 hW).antisymm (le_of_not_gt fun hlt ↦ hint ?_)
    have := h.flowOf_neg_mem_interior hZ (h.isCompleteVectorField hZ)
      (h.flowOf_neg_liouvilleBoundaryTime_mem hZ hx) (sub_pos.2 hlt)
    rwa [h.flowOf_flowOf hZ, show -(t - liouvilleBoundaryTime Z W x) +
      -liouvilleBoundaryTime Z W x = -t by ring] at this

/-- Off the skeleton, the backward Liouville flow for the boundary time carries a point to the
boundary of the Liouville domain. -/
theorem flowOf_neg_liouvilleBoundaryTime_mem_frontier (hx : x ∉ liouvilleSkeleton Z) :
    flowOf Z (-liouvilleBoundaryTime Z W x) x ∈ frontier W :=
  (h.liouvilleBoundaryTime_eq_iff hZ hx).1 rfl

/-- **The boundary of the Liouville domain is a section of the Liouville flow off the skeleton**:
the trajectory through a point off the skeleton of a completion meets the boundary at exactly one
time. -/
theorem existsUnique_flowOf_mem_frontier (hx : x ∉ liouvilleSkeleton Z) :
    ∃! t : ℝ, flowOf Z t x ∈ frontier W := by
  refine ⟨-liouvilleBoundaryTime Z W x, h.flowOf_neg_liouvilleBoundaryTime_mem_frontier hZ hx,
    fun t ht ↦ ?_⟩
  rw [← neg_neg t] at ht
  rw [(h.liouvilleBoundaryTime_eq_iff hZ hx).2 ht, neg_neg]

/-- **The Liouville flow translates the boundary time**: `τ(ψ_s x) = τ(x) + s` off the
skeleton. -/
theorem liouvilleBoundaryTime_flowOf (hx : x ∉ liouvilleSkeleton Z) (s : ℝ) :
    liouvilleBoundaryTime Z W (flowOf Z s x) = liouvilleBoundaryTime Z W x + s := by
  have hsx := (flowOf_mem_liouvilleSkeleton_iff ((h.contMDiff_of_interior_eq hZ).of_le (by simp))
    (h.isCompleteVectorField hZ) s).not.2 hx
  rw [h.liouvilleBoundaryTime_eq_iff hZ hsx, h.flowOf_flowOf hZ, neg_add, neg_add_cancel_right]
  exact h.flowOf_neg_liouvilleBoundaryTime_mem_frontier hZ hx

/-- The boundary time of a boundary point is `0`. -/
theorem liouvilleBoundaryTime_of_mem_frontier (hy : y ∈ frontier W) :
    liouvilleBoundaryTime Z W y = 0 := by
  rw [h.liouvilleBoundaryTime_eq_iff hZ (h.notMem_liouvilleSkeleton_of_mem_frontier hZ hy),
    neg_zero, flowOf_zero Z]
  exact hy

/-- **On the cylindrical end the boundary time is the logarithm of the radial coordinate.** -/
theorem liouvilleBoundaryTime_eq_log_liouvilleRadialCoordinate (hx : x ∉ interior W) :
    liouvilleBoundaryTime Z W x = Real.log (liouvilleRadialCoordinate Z W x) :=
  (h.liouvilleBoundaryTime_eq_iff hZ (h.notMem_liouvilleSkeleton_of_notMem_interior hZ hx)).2
    (h.flowOf_neg_log_liouvilleRadialCoordinate_mem_frontier hZ hx)

/-- On the skeleton, the boundary time takes the junk value `0`: the backward flow keeps every
point of the skeleton in the Liouville domain at all times. -/
theorem liouvilleBoundaryTime_of_mem_liouvilleSkeleton (hx : x ∈ liouvilleSkeleton Z) :
    liouvilleBoundaryTime Z W x = 0 := by
  rw [liouvilleBoundaryTime_def, ← Real.sInf_univ]
  congr 1
  refine eq_univ_of_forall fun t ↦ ?_
  rw [mem_ofPred_eq]
  refine interior_subset (h.liouvilleSkeleton_subset_interior hZ ?_)
  exact (flowOf_mem_liouvilleSkeleton_iff ((h.contMDiff_of_interior_eq hZ).of_le (by simp))
    (h.isCompleteVectorField hZ) _).2 hx

/-- A point lies in the Liouville domain exactly when its boundary time is nonpositive. -/
theorem liouvilleBoundaryTime_nonpos_iff : liouvilleBoundaryTime Z W x ≤ 0 ↔ x ∈ W := by
  by_cases hx : x ∈ liouvilleSkeleton Z
  · rw [h.liouvilleBoundaryTime_of_mem_liouvilleSkeleton hZ hx]
    exact iff_of_true le_rfl (interior_subset (h.liouvilleSkeleton_subset_interior hZ hx))
  · rw [← h.flowOf_neg_mem_iff hZ hx, neg_zero, flowOf_zero Z]

/-- A point lies outside the Liouville domain exactly when its boundary time is positive. -/
theorem liouvilleBoundaryTime_pos_iff : 0 < liouvilleBoundaryTime Z W x ↔ x ∉ W := by
  rw [← not_le, h.liouvilleBoundaryTime_nonpos_iff hZ]

/-- The boundary time vanishes exactly on the boundary of the Liouville domain and on the
skeleton. -/
theorem liouvilleBoundaryTime_eq_zero_iff :
    liouvilleBoundaryTime Z W x = 0 ↔ x ∈ frontier W ∨ x ∈ liouvilleSkeleton Z := by
  by_cases hx : x ∈ liouvilleSkeleton Z
  · exact iff_of_true (h.liouvilleBoundaryTime_of_mem_liouvilleSkeleton hZ hx) (Or.inr hx)
  · rw [h.liouvilleBoundaryTime_eq_iff hZ hx, neg_zero, flowOf_zero Z, or_iff_left hx]

/-- A point lies in the interior of the Liouville domain and off the skeleton exactly when its
boundary time is negative. -/
theorem liouvilleBoundaryTime_neg_iff :
    liouvilleBoundaryTime Z W x < 0 ↔ x ∈ interior W ∧ x ∉ liouvilleSkeleton Z := by
  rw [lt_iff_le_and_ne, h.liouvilleBoundaryTime_nonpos_iff hZ, Ne,
    h.liouvilleBoundaryTime_eq_zero_iff hZ, not_or, h.isClosed.frontier_eq, Set.mem_sdiff,
    ← and_assoc]
  exact and_congr_left' ⟨fun ⟨hW, hn⟩ ↦ by_contra fun hi ↦ hn ⟨hW, hi⟩,
    fun hi ↦ ⟨interior_subset hi, fun hn ↦ hn.2 hi⟩⟩

/-- **The boundary time is smooth off the skeleton.** -/
theorem contMDiffAt_liouvilleBoundaryTime (hx : x ∉ liouvilleSkeleton Z) :
    ContMDiffAt I 𝓘(ℝ) (⊤ : ℕ∞) (liouvilleBoundaryTime Z W) x := by
  -- Flow for a time `s` after which `x` lies in the cylindrical end; there `τ = log r`.
  set s := |liouvilleBoundaryTime Z W x| + 1
  have hsx : flowOf Z s x ∉ W := by
    rw [← h.liouvilleBoundaryTime_pos_iff hZ, h.liouvilleBoundaryTime_flowOf hZ hx]
    linarith [neg_abs_le (liouvilleBoundaryTime Z W x)]
  set ψs := globalFlowDiffeomorph (h.isCompleteVectorField hZ) le_top
    (h.contMDiff_of_interior_eq hZ) s
  have hψs : flowOf Z s = ψs := h.flowOf_eq_globalFlowDiffeomorph hZ s
  rw [hψs] at hsx
  -- Near `x`, `τ = log r ∘ ψ_s - s`.
  have heq : (fun x' ↦ Real.log (liouvilleRadialCoordinate Z W (ψs x')) - s) =ᶠ[𝓝 x]
      liouvilleBoundaryTime Z W := by
    filter_upwards [(h.isCompact_liouvilleSkeleton hZ).isClosed.isOpen_compl.mem_nhds hx,
      ψs.continuous.continuousAt.preimage_mem_nhds (h.isClosed.isOpen_compl.mem_nhds hsx)]
      with x' hx' hsx'
    rw [← h.liouvilleBoundaryTime_eq_log_liouvilleRadialCoordinate hZ
      (fun hi ↦ hsx' (interior_subset hi)), ← hψs, h.liouvilleBoundaryTime_flowOf hZ hx',
      add_sub_cancel_right]
  exact (((h.contMDiffAt_log_liouvilleRadialCoordinate hZ hsx).comp x
    ψs.contMDiff.contMDiffAt).sub contMDiffAt_const).congr_of_eventuallyEq heq.symm

/-- The boundary time is continuous off the skeleton. -/
theorem continuousOn_liouvilleBoundaryTime :
    ContinuousOn (liouvilleBoundaryTime Z W) (liouvilleSkeleton Z)ᶜ :=
  fun _ hx ↦ (h.contMDiffAt_liouvilleBoundaryTime hZ hx).continuousAt.continuousWithinAt

/-- **The projection to the boundary is smooth off the skeleton**: the map
`x ↦ ψ_{-τ(x)}(x)`, which sends a point off the skeleton to the boundary point of its Liouville
trajectory, is smooth there. -/
theorem contMDiffAt_flowOf_neg_liouvilleBoundaryTime (hx : x ∉ liouvilleSkeleton Z) :
    ContMDiffAt I I (⊤ : ℕ∞) (fun x' ↦ flowOf Z (-liouvilleBoundaryTime Z W x') x') x :=
  contMDiffAt_flowOf_comp le_top (h.contMDiff_of_interior_eq hZ)
    (h.contMDiffAt_liouvilleBoundaryTime hZ hx).neg contMDiffAt_id
    ((h.isCompleteVectorField hZ).mem_flowDomain _ _)

/-! ### The flow map from `ℝ × ∂W` -/

/-- **The complement of the skeleton is the flow-out of the boundary.** Let `M` be a completion of
the Liouville domain `W`, with Liouville flow `ψ`. The map `(t, y) ↦ ψₜ(y)` is a bijection from
`ℝ × ∂W` onto the complement of the skeleton. Its inverse is `x ↦ (τ(x), ψ_{-τ(x)}(x))`, smooth
off the skeleton (`TauCeti.IsLiouvilleCompletion.contMDiffAt_liouvilleBoundaryTime`,
`TauCeti.IsLiouvilleCompletion.contMDiffAt_flowOf_neg_liouvilleBoundaryTime`). -/
theorem bijOn_flowOf_prod_frontier :
    BijOn (fun p : ℝ × M ↦ flowOf Z p.1 p.2) (univ ×ˢ frontier W) (liouvilleSkeleton Z)ᶜ := by
  refine ⟨fun p hp ↦ (flowOf_mem_liouvilleSkeleton_iff
    ((h.contMDiff_of_interior_eq hZ).of_le (by simp)) (h.isCompleteVectorField hZ) p.1).not.2
    (h.notMem_liouvilleSkeleton_of_mem_frontier hZ hp.2),
    h.injOn_flowOf_prod_frontier hZ, fun x hx ↦ ?_⟩
  refine ⟨(liouvilleBoundaryTime Z W x, flowOf Z (-liouvilleBoundaryTime Z W x) x),
    ⟨mem_univ _, h.flowOf_neg_liouvilleBoundaryTime_mem_frontier hZ hx⟩, ?_⟩
  dsimp only
  rw [h.flowOf_flowOf hZ, add_neg_cancel, flowOf_zero Z]

end BoundaryTime

/-! ### The flow-out of a parametrized boundary -/

section Parametrization

variable {E' H' S : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {ι : S → M}
  (h : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.val = α.val)

include h hZ in
/-- **The flow-out of a parametrized boundary covers the complement of the skeleton.** Let `M` be
a completion of the Liouville domain `W`, with Liouville flow `ψ`, and let `ι : S → M` be a map
onto the boundary of `W`. Then the points `ψₜ(ι s)`, `t ∈ ℝ`, are exactly the points off the
skeleton. -/
theorem range_flowOf_comp (hιW : range ι = frontier W) :
    range (fun p : ℝ × S ↦ flowOf Z p.1 (ι p.2)) = (liouvilleSkeleton Z)ᶜ := by
  ext x
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨p, rfl⟩
    exact (h.bijOn_flowOf_prod_frontier hZ).mapsTo (x := (p.1, ι p.2))
      ⟨mem_univ _, hιW ▸ mem_range_self p.2⟩
  · obtain ⟨⟨t, y⟩, ⟨-, hy⟩, rfl⟩ := (h.bijOn_flowOf_prod_frontier hZ).surjOn hx
    rw [← hιW] at hy
    obtain ⟨s, rfl⟩ := hy
    exact ⟨(t, s), rfl⟩

variable [TopologicalSpace S] [ChartedSpace H' S] [IsManifold J (⊤ : ℕ∞) S]
  [BoundarylessManifold J S] [Nonempty S] (hι : ContMDiff J I (⊤ : ℕ∞) ι)
  (himm : ∀ s, Injective (mfderiv J I ι s)) (hιinj : Injective ι) (hιW : range ι = frontier W)
  (hdim : finrank ℝ E = finrank ℝ E' + 1)

/-- **The complement of the skeleton is the symplectization of the boundary.** Let `M` be a
completion of the Liouville domain `W`, on a finite-dimensional boundaryless manifold, with
Liouville flow `ψ`, and let `ι : S → M` be a smooth injective immersion onto the boundary of `W`,
from a boundaryless manifold of one dimension less. Then `(t, s) ↦ ψₜ(ι s)` is a diffeomorphism
from `ℝ × S` onto the complement of the skeleton. It pulls the primitive back to `eᵗ ι^* α`
(`TauCeti.mpullback_globalFlow_comp_eq_symplectization`). It is the all-times version of
`TauCeti.IsLiouvilleCompletion.cylindricalEndPartialDiffeomorph` (`(0, ∞) × S ≅ M \ W`), and
follows its construction. -/
noncomputable def symplectizationPartialDiffeomorph :
    PartialDiffeomorph (𝓘(ℝ).prod J) I (ℝ × S) M (⊤ : ℕ∞) :=
  ((h.isLocalDiffeomorph_flowOf_comp hZ (h.isCompleteVectorField hZ) hι himm
    (fun s ↦ hιW ▸ mem_range_self s) hdim).isLocalDiffeomorphOn _).partialDiffeomorphOfInjOn
    isOpen_univ (h.injective_flowOf_comp hZ (h.isCompleteVectorField hZ) hιinj
      (fun s ↦ hιW ▸ mem_range_self s)).injOn

/-- The diffeomorphism `symplectizationPartialDiffeomorph` is the Liouville flow-out of the
boundary. -/
@[simp]
theorem coe_symplectizationPartialDiffeomorph :
    ⇑(h.symplectizationPartialDiffeomorph hZ hι himm hιinj hιW hdim) =
      fun p : ℝ × S ↦ flowOf Z p.1 (ι p.2) :=
  IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn ..

/-- The source of `symplectizationPartialDiffeomorph` is the whole symplectization `ℝ × S`. -/
@[simp]
theorem symplectizationPartialDiffeomorph_source :
    (h.symplectizationPartialDiffeomorph hZ hι himm hιinj hιW hdim).source = univ :=
  IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source ..

/-- The target of `symplectizationPartialDiffeomorph` is the complement of the skeleton. -/
@[simp]
theorem symplectizationPartialDiffeomorph_target :
    (h.symplectizationPartialDiffeomorph hZ hι himm hιinj hιW hdim).target =
      (liouvilleSkeleton Z)ᶜ := by
  rw [symplectizationPartialDiffeomorph,
    IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_target, image_univ, h.range_flowOf_comp hZ hιW]

/-- **The time coordinate of the symplectization is the boundary time.** The inverse of
`symplectizationPartialDiffeomorph` sends a point `x` off the skeleton to `(τ(x), s)`, where `τ`
is the boundary time. -/
theorem symplectizationPartialDiffeomorph_symm_apply_fst {x : M}
    (hx : x ∉ liouvilleSkeleton Z) :
    ((h.symplectizationPartialDiffeomorph hZ hι himm hιinj hιW hdim).symm x).1 =
      liouvilleBoundaryTime Z W x := by
  have hx' := (h.symplectizationPartialDiffeomorph hZ hι himm hιinj hιW hdim).apply_symm_apply
    (y := x) (by rwa [symplectizationPartialDiffeomorph_target])
  simp only [coe_symplectizationPartialDiffeomorph] at hx'
  conv_rhs => rw [← hx']
  rw [h.liouvilleBoundaryTime_flowOf_of_mem_frontier hZ (h.isCompleteVectorField hZ)
    (hιW ▸ mem_range_self _)]

/-- **The boundary coordinate of the symplectization.** The inverse of
`symplectizationPartialDiffeomorph` sends a point `x` off the skeleton to `(τ(x), s)`, where `ι s`
is the boundary point `ψ_{-τ(x)}(x)` of the Liouville trajectory through `x`. -/
theorem apply_symplectizationPartialDiffeomorph_symm_snd {x : M}
    (hx : x ∉ liouvilleSkeleton Z) :
    ι ((h.symplectizationPartialDiffeomorph hZ hι himm hιinj hιW hdim).symm x).2 =
      flowOf Z (-liouvilleBoundaryTime Z W x) x := by
  have hx' := (h.symplectizationPartialDiffeomorph hZ hι himm hιinj hιW hdim).apply_symm_apply
    (y := x) (by rwa [symplectizationPartialDiffeomorph_target])
  simp only [coe_symplectizationPartialDiffeomorph] at hx'
  rw [← h.symplectizationPartialDiffeomorph_symm_apply_fst hZ hι himm hιinj hιW hdim hx]
  set p := (h.symplectizationPartialDiffeomorph hZ hι himm hιinj hιW hdim).symm x
  rw [← hx', h.flowOf_flowOf hZ, neg_add_cancel, flowOf_zero Z]

end Parametrization

/-! ### Liouville domains with the same completion -/

section Graph

variable {E' H' S : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {ι : S → M} {W' : Set M}
  (h : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.val = α.val)
  (h' : IsLiouvilleCompletion ω α W')
include h hZ h'

/-- **A Liouville domain with the same completion is bounded by a Liouville graph.** Let `W` and
`W'` be Liouville domains, for the same form and primitive, with the same completion `M`, and let
`ι : S → M` be a map onto the boundary of `W`. Then the boundary of `W'` is the Liouville graph
`s ↦ ψ_{log f(s)}(ι s)` of `f(s) = e^{-τ'(ι s)}`, where `τ'` is the boundary time of `W'`: each
Liouville trajectory through `∂W` crosses `∂W'` exactly at the time `-τ'(ι s)`. -/
theorem frontier_eq_range_liouvilleGraph (hιW : range ι = frontier W) :
    frontier W' =
      range (liouvilleGraph Z ι fun s ↦ Real.exp (-liouvilleBoundaryTime Z W' (ι s))) := by
  have hι : ∀ s, ι s ∉ liouvilleSkeleton Z := fun s ↦
    h.notMem_liouvilleSkeleton_of_mem_frontier hZ (hιW ▸ mem_range_self s)
  ext z
  simp only [mem_range, liouvilleGraph_apply, Real.log_exp]
  refine ⟨fun hz ↦ ?_, ?_⟩
  · -- Write `z = ψₜ(ι s)`; then `0 = τ'(z) = τ'(ι s) + t`.
    have hz' : z ∈ (liouvilleSkeleton Z)ᶜ := h'.notMem_liouvilleSkeleton_of_mem_frontier hZ hz
    rw [← h.range_flowOf_comp hZ hιW] at hz'
    obtain ⟨⟨t, s⟩, rfl⟩ := hz'
    have := h'.liouvilleBoundaryTime_of_mem_frontier hZ hz
    rw [h'.liouvilleBoundaryTime_flowOf hZ (hι s)] at this
    exact ⟨s, by rw [show -liouvilleBoundaryTime Z W' (ι s) = t by linarith]⟩
  · rintro ⟨s, rfl⟩
    exact h'.flowOf_neg_liouvilleBoundaryTime_mem_frontier hZ (hι s)

/-- **Every Liouville domain with the same completion is bounded by the Liouville graph of a smooth
positive function.** Let `W` and `W'` be Liouville domains, for the same form and primitive, with
the same completion `M`, and let `ι : S → M` be a smooth map onto the boundary of `W`. Then the
boundary of `W'` is the Liouville graph over `ι` of a smooth positive function on `S`. -/
theorem exists_frontier_eq_range_liouvilleGraph [TopologicalSpace S] [ChartedSpace H' S]
    (hι : ContMDiff J I (⊤ : ℕ∞) ι) (hιW : range ι = frontier W) :
    ∃ f : S → ℝ, ContMDiff J 𝓘(ℝ) (⊤ : ℕ∞) f ∧ (∀ s, 0 < f s) ∧
      frontier W' = range (liouvilleGraph Z ι f) := by
  refine ⟨_, fun s ↦ ?_, fun s ↦ Real.exp_pos _, h.frontier_eq_range_liouvilleGraph hZ h' hιW⟩
  have hs : ι s ∉ liouvilleSkeleton Z :=
    h.notMem_liouvilleSkeleton_of_mem_frontier hZ (hιW ▸ mem_range_self s)
  exact Real.contDiff_exp.contMDiff.contMDiffAt.comp s
    (((h'.contMDiffAt_liouvilleBoundaryTime hZ hs).comp s (hι s)).neg)

end Graph

end IsLiouvilleCompletion

end TauCeti
