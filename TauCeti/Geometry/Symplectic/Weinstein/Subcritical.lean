/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Weinstein.Basic
import Mathlib.Geometry.Manifold.Metrizable
import TauCeti.Dynamics.Flow.Breaking
import TauCeti.Geometry.Manifold.Exhaustion
import TauCeti.Geometry.Manifold.Flow.RestPoint
import TauCeti.Geometry.Symplectic.Liouville.VectorField.MorseIndex
import TauCeti.Topology.Maps.Proper.Basic
import TauCeti.Topology.Maps.Proper.LocallyCompact

/-!
# The subcritical part of the skeleton of a Weinstein manifold

The skeleton of a Weinstein manifold `M` of dimension `2n` is the union of the stable sets of the
zeros of its Liouville field `Z` (`TauCeti.IsWeinstein.liouvilleSkeleton_eq_biUnion`). Every zero
has Morse index at most `n` (`TauCeti.IsWeinstein.two_mul_manifoldMorseIndex_le_finrank`), and the
zeros of index less than `n` are called subcritical. The unstable set of a zero of index `n` is its
**cocore**. This file proves that the union of the stable sets of the subcritical zeros is closed
when the cocores are closed, for instance when they are properly embedded
(`TauCeti.IsWeinstein.isClosed_subcritical`). Without a condition on the cocores this can fail: a
trajectory from a zero of index `n` to another zero can make the stable set of a subcritical zero
accumulate on the stable set of the first.

The index enters only through the choice of the zeros. If the unstable set of a zero `q` is closed,
the closure of the stable set of any other point `p` does not meet the stable set of `q`
(`TauCeti.IsWeinstein.disjoint_closure_setOf_tendsto`). Otherwise trajectories converging to `p`
pass close to `q` and leave a small ball around it, at points accumulating at some `z ≠ q` of the
unstable set of `q`. The trajectory of `z` converges forward to a zero, which lies in the unstable
set of `q` because this set is closed and invariant, and so is `q`. But no trajectory runs from `q`
back to `q`, since `φ` strictly increases along it.

As in `TauCeti.Geometry.Symplectic.Weinstein.Basic`, the Riemannian metric need not be continuous,
so the zeros of `Z` need not be hyperbolic.

## Main results

* `TauCeti.IsWeinstein.two_mul_manifoldMorseIndex_le_finrank`: the zeros of the Liouville field have
  Morse index at most half the dimension.
* `TauCeti.IsWeinstein.eq_of_tendsto_flowOf_atTop_of_tendsto_flowOf_atBot`: no nonconstant
  trajectory converges to the same point in both directions of time.
* `TauCeti.IsWeinstein.exists_mem_closure_tendsto_atBot_of_mem_closure_of_tendsto_atTop`: if the
  closure of the stable set of `p` meets the stable set of `q ≠ p`, it meets the unstable set of `q`
  at a point other than `q`.
* `TauCeti.IsWeinstein.disjoint_closure_setOf_tendsto`: the closure of the stable set of `p` is
  disjoint from the stable set of a point `q ≠ p` whose unstable set is closed.
* `TauCeti.IsWeinstein.isClosed_biUnion_setOf_tendsto`: the union of the stable sets of the points
  of `P` is closed if every zero outside `P` has a closed unstable set.
* `TauCeti.IsWeinstein.isClosed_subcritical`: the union of the stable sets of the subcritical zeros
  is closed if the cocores are closed.

## References

* S. Ganatra, J. Pardon, V. Shende, *Sectorial descent for wrapped Fukaya categories*, J. Amer.
  Math. Soc. 37 (2024), arXiv:1809.03427, §1.3 (cocores and the subcritical part of the skeleton).
* K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*, AMS Colloquium Publications 59,
  2012, Chapter 11 (the index of the zeros of a Liouville field).
-/

public section

open Bundle Filter Metric Module Set Topology
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [T2Space M]

namespace IsWeinstein

variable {σ : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {Z : (x : M) → TangentSpace I x}
  {φ : M → ℝ} {p q x : M}

section BoundarylessManifold

variable [BoundarylessManifold I M]

/-- **A Weinstein manifold has no homoclinic trajectories.** If the trajectory of `x` under the
Liouville field converges to the same point `q` forward and backward in time, then `x = q`. -/
theorem eq_of_tendsto_flowOf_atTop_of_tendsto_flowOf_atBot (h : IsWeinstein σ α Z φ)
    (htop : Tendsto (fun t ↦ flowOf Z t x) atTop (𝓝 q))
    (hbot : Tendsto (fun t ↦ flowOf Z t x) atBot (𝓝 q)) : x = q := by
  have hφ := h.isProperMap.continuous.tendsto q
  have hx : Z x = 0 := by
    by_contra hx
    have hmono := h.strictMono_apply_flowOf hx
    exact (hmono zero_lt_one).not_ge ((hmono.monotone.ge_of_tendsto (hφ.comp htop) 1).trans
      (hmono.monotone.le_of_tendsto (hφ.comp hbot) 0))
  simpa only [(h.contMDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞) x).flowOf_eq_self_of_eq_zero hx,
    tendsto_const_nhds_iff] using htop

/-- **Limits of trajectories break at a zero.** For a Weinstein manifold, if a limit `y` of points
of the stable set of `p` lies in the stable set of a point `q ≠ p`, then some limit `z ≠ q` of
points of the stable set of `p` lies in the unstable set of `q`. -/
theorem exists_mem_closure_tendsto_atBot_of_mem_closure_of_tendsto_atTop (h : IsWeinstein σ α Z φ)
    {y : M} (hpq : p ≠ q) (hyp : y ∈ closure {x : M | Tendsto (fun t ↦ flowOf Z t x) atTop (𝓝 p)})
    (hyq : Tendsto (fun t ↦ flowOf Z t y) atTop (𝓝 q)) :
    ∃ z ∈ closure {x : M | Tendsto (fun t ↦ flowOf Z t x) atTop (𝓝 p)},
      z ≠ q ∧ Tendsto (fun t ↦ flowOf Z t z) atBot (𝓝 q) := by
  have : Nonempty M := ⟨p⟩
  have := h.isProperMap.weaklyLocallyCompactSpace
  have := CompleteSpace.of_locallyCompact_manifold M I
  have := h.isProperMap.finiteDimensional_of_manifold I
  have := h.isProperMap.sigmaCompactSpace
  have := Manifold.metrizableSpace I M
  let _ : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  have hZ : ContMDiff I I.tangent 1 (T% Z) := h.contMDiff.of_le (by simp)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Flow ℝ M, flowOf Z = ψ :=
    ⟨_, flowOf_eq_globalFlow hZ h.isCompleteVectorField⟩
  have hs (a : M) : ψ.stableSet a = {x : M | Tendsto (fun t ↦ flowOf Z t x) atTop (𝓝 a)} := by
    simp only [hψ, Set.ext_iff, Flow.mem_stableSet, mem_ofPred_eq, implies_true]
  have hu (a : M) : ψ.unstableSet a = {x : M | Tendsto (fun t ↦ flowOf Z t x) atBot (𝓝 a)} := by
    simp only [hψ, Set.ext_iff, Flow.mem_unstableSet, mem_ofPred_eq, implies_true]
  -- A closed ball around `q` that is compact and contains no other zero of `Z`.
  obtain ⟨r, hr, hball, hiso⟩ : ∃ r > 0, IsCompact (closedBall q r) ∧
      ∀ z ∈ closedBall q r, Z z = 0 → z = q := by
    have hfin : ({z | Z z = 0} \ {q}).Finite :=
      (h.setOf_eq_zero_eq_criticalPoints ▸ h.finite_criticalPoints).sdiff
    obtain ⟨r₁, hr₁, hc⟩ := Metric.exists_isCompact_closedBall q
    obtain ⟨r₂, hr₂, hs⟩ := nhds_basis_closedBall.mem_iff.1
      (hfin.isClosed.isOpen_compl.mem_nhds (by simp : q ∈ ({z | Z z = 0} \ {q})ᶜ))
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, hc.of_isClosed_subset isClosed_closedBall
      (closedBall_subset_closedBall (min_le_left _ _)), fun z hz hz0 ↦ by_contra fun hne ↦ ?_⟩
    exact hs (closedBall_subset_closedBall (min_le_right _ _) hz) ⟨hz0, hne⟩
  have hfwd (w : M) (hw : ∀ t, 0 ≤ t → ψ t w ∈ closedBall q r) : w ∈ ψ.stableSet q := by
    obtain ⟨z, hzr, hz0, hz⟩ := h.exists_tendsto_flowOf_atTop hball
      ((eventually_ge_atTop 0).mono fun t ht ↦ hψ ▸ hw t ht)
    rw [hs, ← hiso z hzr hz0]
    exact hz
  have hbwd (w : M) (hw : ∀ t, t ≤ 0 → ψ t w ∈ closedBall q r) : w ∈ ψ.unstableSet q := by
    obtain ⟨z, hz0, -, hz⟩ := h.exists_tendsto_flowOf_atBot w
    rw [hu, ← hiso z (isClosed_closedBall.mem_of_tendsto hz
      ((eventually_le_atBot 0).mono fun t ht ↦ hψ ▸ hw t ht)) hz0]
    exact hz
  obtain ⟨z, ⟨hzp, hzq⟩, hzr⟩ :=
    ψ.exists_mem_closure_inter_unstableSet_of_mem_closure_inter_stableSet hr
      (hball.of_isClosed_subset isClosed_sphere sphere_subset_closedBall) hfwd hbwd
      (ψ.isInvariant_stableSet p) (Flow.disjoint_stableSet hpq) (y := y)
      (by rw [hs, hs]; exact ⟨hyp, hyq⟩)
  rw [hs] at hzp
  rw [hu] at hzq
  exact ⟨z, hzp, dist_pos.1 (hzr ▸ hr), hzq⟩

/-- **The stable set of a zero with closed unstable set is not approached by other stable sets.**
For a Weinstein manifold, if the unstable set of `q` is closed, then the closure of the stable set
of any point `p ≠ q` is disjoint from the stable set of `q`. -/
theorem disjoint_closure_setOf_tendsto (h : IsWeinstein σ α Z φ) (hpq : p ≠ q)
    (hq : IsClosed {x : M | Tendsto (fun t ↦ flowOf Z t x) atBot (𝓝 q)}) :
    Disjoint (closure {x : M | Tendsto (fun t ↦ flowOf Z t x) atTop (𝓝 p)})
      {x : M | Tendsto (fun t ↦ flowOf Z t x) atTop (𝓝 q)} := by
  refine disjoint_left.2 fun y hyp hyq ↦ ?_
  obtain ⟨z, hzp, hzq, hz⟩ :=
    h.exists_mem_closure_tendsto_atBot_of_mem_closure_of_tendsto_atTop hpq hyp hyq
  -- `z` flows forward to a zero `q'`, which lies in the closed unstable set of `q`, so `q' = q`.
  obtain ⟨q', ⟨hq'0, -⟩, hzq'⟩ := mem_iUnion₂.1 (h.closure_setOf_tendsto_subset p hzp)
  have hZ : ContMDiff I I.tangent 1 (T% Z) := h.contMDiff.of_le (by simp)
  have hq'q : Tendsto (fun t ↦ flowOf Z t q') atBot (𝓝 q) := by
    refine hq.mem_of_tendsto hzq' (.of_forall fun t ↦ ?_)
    refine (hz.comp (tendsto_atBot_add_const_left _ t tendsto_id)).congr fun s ↦ ?_
    exact (flowOf_add hZ (h.isCompleteVectorField.mem_flowDomain t z)
      (h.isCompleteVectorField.mem_flowDomain s _)).2.symm
  simp only [(hZ q').flowOf_eq_self_of_eq_zero hq'0, tendsto_const_nhds_iff] at hq'q
  exact hzq (h.eq_of_tendsto_flowOf_atTop_of_tendsto_flowOf_atBot (hq'q ▸ hzq') hz)

/-- **Unions of stable sets are closed when the other unstable sets are.** For a Weinstein manifold
and a set `P` of points, if every zero of the Liouville field outside `P` has a closed unstable set,
then the union of the stable sets of the points of `P` is closed. The points of `P` need not be
zeros: the others have empty stable sets. -/
theorem isClosed_biUnion_setOf_tendsto (h : IsWeinstein σ α Z φ) {P : Set M}
    (hP : ∀ q ∉ P, Z q = 0 → IsClosed {x : M | Tendsto (fun t ↦ flowOf Z t x) atBot (𝓝 q)}) :
    IsClosed (⋃ p ∈ P, {x : M | Tendsto (fun t ↦ flowOf Z t x) atTop (𝓝 p)}) := by
  -- Only the zeros in `P`, which are finitely many, have a nonempty stable set.
  have hzero {p x : M} (hx : Tendsto (fun t ↦ flowOf Z t x) atTop (𝓝 p)) : Z p = 0 := by
    obtain ⟨q, ⟨hq, -⟩, hxq⟩ := mem_iUnion₂.1 (h.closure_setOf_tendsto_subset p (subset_closure hx))
    exact tendsto_nhds_unique hxq hx ▸ hq
  have hfin : (P ∩ {p | Z p = 0}).Finite :=
    (h.setOf_eq_zero_eq_criticalPoints ▸ h.finite_criticalPoints).inter_of_right P
  have heq : ⋃ p ∈ P, {x : M | Tendsto (fun t ↦ flowOf Z t x) atTop (𝓝 p)} =
      ⋃ p ∈ P ∩ {p | Z p = 0}, {x : M | Tendsto (fun t ↦ flowOf Z t x) atTop (𝓝 p)} :=
    (biUnion_mono inter_subset_left fun _ _ ↦ subset_rfl).antisymm' <|
      iUnion₂_subset fun p hp x hx ↦ mem_biUnion ⟨hp, hzero hx⟩ hx
  rw [heq, ← closure_subset_iff_isClosed, hfin.closure_biUnion]
  refine iUnion₂_subset fun p hp x hx ↦ ?_
  obtain ⟨q, ⟨hq, -⟩, hxq⟩ := mem_iUnion₂.1 (h.closure_setOf_tendsto_subset p hx)
  refine mem_biUnion ⟨by_contra fun hqP ↦ ?_, hq⟩ hxq
  exact disjoint_left.1
    (h.disjoint_closure_setOf_tendsto (ne_of_mem_of_not_mem hp.1 hqP) (hP q hqP hq)) hx hxq

end BoundarylessManifold

variable [I.Boundaryless]

/-- **The zeros of the Liouville field of a Weinstein manifold have index at most half the
dimension.** The Riemannian metric need not be continuous. -/
theorem two_mul_manifoldMorseIndex_le_finrank (h : IsWeinstein σ α Z φ) (hp : Z p = 0) :
    2 * manifoldMorseIndex I φ p ≤ finrank ℝ E := by
  obtain ⟨W, hW⟩ := h.exists_isLiouvilleCompletion
  exact (hW.isLiouvilleVectorField h.interior_eq).two_mul_manifoldMorseIndex_le_finrank
    (hW.isNondegenerate.nondegenerate_bilinFormAt p) (h.contMDiff.of_le (by simp)) hp
    (h.isMorse.contMDiff.of_le (by simp) p) (h.eq_zero_iff.1 hp) (.of_forall fun x ↦ by
      by_cases hx : Z x = 0
      · rw [hx, map_zero]
      · exact (h.mvfderiv_apply_pos hx).le)

/-- **The subcritical part of the skeleton is closed when the cocores are closed.** Let the unstable
set of every zero of the Liouville field whose Morse index is half the dimension be closed, for
instance the image of a proper embedding. Then the union of the stable sets of the zeros of index
less than half the dimension, those of index less than `n` in dimension `2n`, is closed. The
Riemannian metric need not be continuous. -/
theorem isClosed_subcritical (h : IsWeinstein σ α Z φ)
    (hcocore : ∀ q, Z q = 0 → 2 * manifoldMorseIndex I φ q = finrank ℝ E →
      IsClosed {x : M | Tendsto (fun t ↦ flowOf Z t x) atBot (𝓝 q)}) :
    IsClosed (⋃ p ∈ {p : M | Z p = 0 ∧ 2 * manifoldMorseIndex I φ p < finrank ℝ E},
      {x : M | Tendsto (fun t ↦ flowOf Z t x) atTop (𝓝 p)}) :=
  h.isClosed_biUnion_setOf_tendsto fun q hq hq0 ↦ hcocore q hq0 <|
    (h.two_mul_manifoldMorseIndex_le_finrank hq0).antisymm (not_lt.1 fun hlt ↦ hq ⟨hq0, hlt⟩)

end IsWeinstein

end TauCeti
