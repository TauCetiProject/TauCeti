/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.DefiningFunction.Basic
public import TauCeti.Geometry.Manifold.IntegralCurve.Interval
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import TauCeti.Geometry.Manifold.Boundary.InwardFlow
import TauCeti.Geometry.Manifold.IntegralCurve.Monotone
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Worldlines in a spacetime with initial boundary

The time function and time vector field of a Ricci flow spacetime suffice to define
worldlines, independently of the spatial metric. We bundle these data in
`TauCeti.SpacetimeClock`, allowing arbitrary spatial dimension and an empty initial slice.

A point survives to an absolute time if an integral curve reaches that time.
`SpacetimeClock.worldline` chooses the endpoint of such a curve separately at each
survival time. When the spacetime is Hausdorff (`[T2Space M]`), these values form
the unique maximal worldline parametrized by absolute time. Its interval is
relatively open in the nonnegative half-line and may include zero. In particular
`maximalIntegralCurveInterval`, which uses open intervals in the real line, would
miss worldlines starting on the initial boundary.

The construction uses `IsMIntegralCurveOn.eqOn_of_isPreconnected` for uniqueness up
to endpoints and `TauCeti.exists_contMDiffOn_localFlow_of_isOutwardPointing_neg`
for existence at time zero.

A bad worldline misses some positive time before its base time. In a Hausdorff spacetime,
worldlines identify any one slice of a product domain times its interval bijectively with the
domain. The common survival interval of a prescribed slice determines the greatest
such domain in a given time window (`SpacetimeClock.isGreatest_productDomain`).

## References

* B. Kleiner and J. Lott, *Singular Ricci flows I*, Definitions 1.2, 1.11 and 1.12.
* R. H. Bamler and B. Kleiner, *Ricci flow and diffeomorphism groups of 3-manifolds*,
  Definitions 2.7 and 2.8. Their product domains need not lie in the time slab of the interval;
  `SpacetimeClock.IsProductDomain` also requires this.
-/

public noncomputable section

open Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti

/-- The temporal data of a spacetime of spatial dimension `n`. Time is nonnegative,
vanishes precisely on the boundary, and advances at unit speed along the time field. -/
@[ext]
structure SpacetimeClock (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M] where
  /-- Absolute time. -/
  time : M → ℝ
  /-- The vector field denoted by `∂ₜ`. -/
  timeVector : (x : M) → TangentSpace (𝓡∂ (n + 1)) x
  /-- Time is smooth up to the initial slice. -/
  contMDiff_time : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ time
  /-- The time vector field is smooth up to the initial slice. -/
  contMDiff_timeVector : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞ (T% timeVector)
  /-- There are no points of negative time. -/
  time_nonneg (x : M) : 0 ≤ time x
  /-- The initial slice is exactly the boundary. -/
  time_eq_zero_iff (x : M) : time x = 0 ↔ x ∈ (𝓡∂ (n + 1)).boundary M
  /-- Time advances at unit speed. -/
  mvfderiv_time_timeVector (x : M) : mvfderiv (𝓡∂ (n + 1)) time x (timeVector x) = 1

namespace SpacetimeClock

attribute [simp] mvfderiv_time_timeVector

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] (C : SpacetimeClock n M)
  {x : M} {s t : ℝ} {J : Set ℝ} {γ : ℝ → M}

/-- Time has no critical points, including on the initial slice. -/
theorem mvfderiv_time_ne_zero (x : M) : mvfderiv (𝓡∂ (n + 1)) C.time x ≠ 0 := by
  intro h
  have hunit := C.mvfderiv_time_timeVector x
  simp [h] at hunit

/-- **The spatial splitting of the tangent space.** At every point `x` of a spacetime, including on
the initial slice, the tangent space is the direct sum of the spatial tangent space `ker dt` and the
line spanned by the time vector `∂ₜ`. -/
theorem isCompl_ker_mvfderiv_time_span_timeVector (x : M) :
    IsCompl (mvfderiv (𝓡∂ (n + 1)) C.time x).ker (Submodule.span ℝ {C.timeVector x}) :=
  isCompl_ker_mvfderiv_span_singleton (by simp)

/-- The spatial component `v - dt(v) ∂ₜ` of a tangent vector, its projection to `ker dt` along
`∂ₜ`, lies in `ker dt`. -/
theorem mvfderiv_time_sub_smul_timeVector (v : TangentSpace (𝓡∂ (n + 1)) x) :
    mvfderiv (𝓡∂ (n + 1)) C.time x (v - mvfderiv (𝓡∂ (n + 1)) C.time x v • C.timeVector x) =
      0 := by
  simp

/-- The time vector field is differentiable. -/
theorem mdifferentiableAt_timeVector (x : M) : MDiffAt (T% C.timeVector) x :=
  C.contMDiff_timeVector.contMDiffAt.mdifferentiableAt (by simp)

/-- **The time component of a Lie bracket with `∂ₜ`.** Since `dt (∂ₜ) = 1` is constant, the time
component of `[∂ₜ, Y]` is the derivative along `∂ₜ` of the time component of `Y`; this is
`L_{∂ₜ} dt = 0`. -/
theorem mvfderiv_time_mlieBracket_timeVector {Y : Π x : M, TangentSpace (𝓡∂ (n + 1)) x}
    (hY : MDiffAt (T% Y) x) :
    mvfderiv (𝓡∂ (n + 1)) C.time x (VectorField.mlieBracket (𝓡∂ (n + 1)) C.timeVector Y x) =
      mvfderiv (𝓡∂ (n + 1)) (fun y ↦ mvfderiv (𝓡∂ (n + 1)) C.time y (Y y)) x
        (C.timeVector x) := by
  have : IsManifold (𝓡∂ (n + 1)) (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  rw [mvfderiv_mlieBracket C.contMDiff_time.contMDiffAt (by simp)
    (C.mdifferentiableAt_timeVector x) hY]
  simp [mvfderiv_const]

/-- Time defines the initial boundary globally. -/
theorem isBoundaryDefiningFunctionOn_time : IsBoundaryDefiningFunctionOn n C.time univ where
  isOpen := isOpen_univ
  contMDiffOn := C.contMDiff_time.contMDiffOn
  pos x _ hx := (C.time_nonneg x).lt_of_ne fun h ↦
    (𝓡∂ (n + 1)).disjoint_interior_boundary.le_bot ⟨hx, (C.time_eq_zero_iff x).mp h.symm⟩
  eq_zero x _ := (C.time_eq_zero_iff x).mpr
  mvfderiv_ne_zero x _ _ := C.mvfderiv_time_ne_zero x

/-- The time vector points strictly inward along the initial boundary. -/
theorem isOutwardPointing_neg_timeVector (hx : x ∈ (𝓡∂ (n + 1)).boundary M) :
    IsOutwardPointing x (-C.timeVector x) := by
  rw [C.isBoundaryDefiningFunctionOn_time.isOutwardPointing_neg_iff_mvfderiv_pos
    (mem_univ x) hx, C.mvfderiv_time_timeVector]
  exact one_pos

/-- The set of absolute times to which `x` survives. Closed segments allow the initial
endpoint to be on the boundary and treat forward and backward survival uniformly. -/
def worldlineInterval (x : M) : Set ℝ :=
  {t | ∃ γ : ℝ → M, γ (C.time x) = x ∧ IsMIntegralCurveOn γ C.timeVector (uIcc (C.time x) t)}

/-- Survival amounts to the existence of an integral curve on the intervening segment. -/
theorem mem_worldlineInterval_iff :
    t ∈ C.worldlineInterval x ↔
      ∃ γ : ℝ → M, γ (C.time x) = x ∧ IsMIntegralCurveOn γ C.timeVector (uIcc (C.time x) t) :=
  Iff.rfl

/-- Every interval supporting a solution through `x` lies in its survival interval. -/
theorem subset_worldlineInterval (hJ : J.OrdConnected) (hx : C.time x ∈ J)
    (hγ : IsMIntegralCurveOn γ C.timeVector J) (hbase : γ (C.time x) = x) :
    J ⊆ C.worldlineInterval x :=
  fun _ ht ↦ ⟨γ, hbase, hγ.mono (hJ.uIcc_subset hx ht)⟩

/-- Local existence in absolute time, one-sided at the boundary. -/
private theorem exists_local_solution (x : M) :
    ∃ J ∈ 𝓝[Ici 0] (C.time x), J.OrdConnected ∧
      ∃ γ : ℝ → M, γ (C.time x) = x ∧ IsMIntegralCurveOn γ C.timeVector J := by
  rcases (𝓡∂ (n + 1)).isInteriorPoint_or_isBoundaryPoint x with hi | hb
  · obtain ⟨γ, hγ, h⟩ := exists_isMIntegralCurveAt_of_contMDiffAt (C.time x)
      (v := C.timeVector) (C.contMDiff_timeVector.of_le (by simp : 1 ≤ ∞) x) hi
    obtain ⟨ε, hε, hc⟩ := isMIntegralCurveAt_iff'.mp h
    exact ⟨_, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hε),
      (convex_ball _ _).ordConnected, γ, hγ, hc⟩
  · obtain ⟨U, hU, ε, hε, Φ, _, hΦ⟩ :=
      exists_contMDiffOn_localFlow_of_isOutwardPointing_neg C.timeVector
        C.contMDiff_timeVector.contMDiffOn univ_mem (C.isOutwardPointing_neg_timeVector hb)
    obtain ⟨h₀, hcurve, _⟩ := hΦ x (mem_of_mem_nhds hU)
    rw [(C.time_eq_zero_iff x).mpr hb]
    exact ⟨Ico 0 ε, Ico_mem_nhdsGE hε, ordConnected_Ico, Φ x, h₀, hcurve⟩

/-- Every point survives on a relative neighbourhood of its time. -/
theorem worldlineInterval_mem_nhdsWithin (x : M) :
    C.worldlineInterval x ∈ 𝓝[Ici 0] (C.time x) := by
  obtain ⟨J, hJ, hc, γ, hbase, hγ⟩ := C.exists_local_solution x
  exact mem_of_superset hJ (C.subset_worldlineInterval hc
    (mem_of_mem_nhdsWithin (C.time_nonneg x) hJ) hγ hbase)

/-- A point survives to its own time. -/
@[simp]
theorem time_mem_worldlineInterval (x : M) : C.time x ∈ C.worldlineInterval x :=
  mem_of_mem_nhdsWithin (C.time_nonneg x) (C.worldlineInterval_mem_nhdsWithin x)

/-- At each survival time `t`, choose the value at `t` of an integral curve through `x`
on the segment from `C.time x` to `t`. With `[T2Space M]`, these pointwise choices form
the unique maximal worldline through `x`. Outside the survival interval, return `x`. -/
def worldline (x : M) (t : ℝ) : M := by
  classical
  exact if h : t ∈ C.worldlineInterval x then (C.mem_worldlineInterval_iff.mp h).choose t else x

/-- The default value outside the survival interval. -/
@[simp]
theorem worldline_of_notMem (ht : t ∉ C.worldlineInterval x) : C.worldline x t = x := by
  simp [worldline, ht]

/-- At a survival time, the chosen value is reached by an integral curve through `x`
on the intervening closed segment, even without a Hausdorff assumption. -/
theorem exists_isMIntegralCurveOn_worldline_eq (ht : t ∈ C.worldlineInterval x) :
    ∃ γ : ℝ → M, γ (C.time x) = x ∧ IsMIntegralCurveOn γ C.timeVector (uIcc (C.time x) t) ∧
      C.worldline x t = γ t := by
  rw [worldline, dite_eq_left ht]
  obtain ⟨hbase, hγ⟩ := (C.mem_worldlineInterval_iff.mp ht).choose_spec
  exact ⟨_, hbase, hγ, rfl⟩

/-- At the time of its base point a worldline passes through that point. -/
@[simp]
theorem worldline_time (x : M) : C.worldline x (C.time x) = x := by
  obtain ⟨_, hbase, _, heq⟩ := C.exists_isMIntegralCurveOn_worldline_eq
    (C.time_mem_worldlineInterval x)
  exact heq.trans hbase

/-- The survival set is an interval, even if it includes the initial time. -/
theorem ordConnected_worldlineInterval (x : M) : (C.worldlineInterval x).OrdConnected := by
  apply ordConnected_of_uIcc_subset_left (x := C.time x)
  intro r hr
  obtain ⟨γ, hbase, hγ⟩ := C.mem_worldlineInterval_iff.mp hr
  exact C.subset_worldlineInterval ordConnected_uIcc left_mem_uIcc hγ hbase

/-- On the entire survival interval the time function recovers the parameter. -/
@[simp]
theorem time_worldline (ht : t ∈ C.worldlineInterval x) : C.time (C.worldline x t) = t := by
  obtain ⟨_, hbase, hγ, heq⟩ := C.exists_isMIntegralCurveOn_worldline_eq ht
  rw [heq, hγ.apply_eq_add_smul_of_mvfderiv_apply_eq isPreconnected_uIcc
    (fun _ _ ↦ C.contMDiff_time.mdifferentiable (by simp) _)
    (fun _ _ ↦ C.mvfderiv_time_timeVector _) left_mem_uIcc right_mem_uIcc, hbase]
  simp

/-- A worldline cannot reach negative times. -/
theorem worldlineInterval_subset_Ici (x : M) : C.worldlineInterval x ⊆ Ici 0 := by
  intro t ht
  simpa only [mem_Ici, C.time_worldline ht] using C.time_nonneg (C.worldline x t)

section Uniqueness

variable [T2Space M]

/-- Uniqueness on an interval through the base time, including at either endpoint. -/
theorem eqOn_worldline (hJ : J.OrdConnected) (hx : C.time x ∈ J)
    (hγ : IsMIntegralCurveOn γ C.timeVector J) (hbase : γ (C.time x) = x) :
    EqOn γ (C.worldline x) J := by
  intro t ht
  have hmem := C.subset_worldlineInterval hJ hx hγ hbase ht
  obtain ⟨_, hbase', hγ', heq⟩ := C.exists_isMIntegralCurveOn_worldline_eq hmem
  rw [heq]
  exact (hγ.mono (hJ.uIcc_subset hx ht)).eqOn_of_isPreconnected hγ'
    isPreconnected_uIcc left_mem_uIcc
    (fun _ _ ↦ C.contMDiff_timeVector.of_le (by simp) _) (hbase.trans hbase'.symm)
    right_mem_uIcc

/-- The worldline solves the time field equation between any two survival times. -/
private theorem solution_segment (hs : s ∈ C.worldlineInterval x)
    (ht : t ∈ C.worldlineInterval x) :
    IsMIntegralCurveOn (C.worldline x) C.timeVector (uIcc s t) := by
  have seg {r : ℝ} (hr : r ∈ C.worldlineInterval x) :
      IsMIntegralCurveOn (C.worldline x) C.timeVector (uIcc (C.time x) r) := by
    obtain ⟨γ, hbase, hγ⟩ := C.mem_worldlineInterval_iff.mp hr
    exact hγ.congr (C.eqOn_worldline ordConnected_uIcc left_mem_uIcc hγ hbase).symm
  have hleft := seg hs
  rw [uIcc_comm] at hleft
  exact (hleft.union_of_isClosed (seg ht) isClosed_uIcc isClosed_uIcc).mono
    uIcc_subset_uIcc_union_uIcc

private theorem worldlineInterval_subset_worldline (hs : s ∈ C.worldlineInterval x) :
    C.worldlineInterval x ⊆ C.worldlineInterval (C.worldline x s) := by
  intro t ht
  rw [mem_worldlineInterval_iff, C.time_worldline hs]
  exact ⟨_, rfl, C.solution_segment hs ht⟩

/-- Rebasing a worldline leaves its values at survival times unchanged. This also holds
for a base time outside the interval because the default value is the original point. -/
@[simp]
theorem worldline_worldline (ht : t ∈ C.worldlineInterval x) :
    C.worldline (C.worldline x s) t = C.worldline x t := by
  by_cases hs : s ∈ C.worldlineInterval x
  case neg => rw [C.worldline_of_notMem hs]
  have heq := C.eqOn_worldline (x := C.worldline x s) ordConnected_uIcc
    (by rw [C.time_worldline hs]; exact left_mem_uIcc)
    (C.solution_segment hs ht) (by rw [C.time_worldline hs])
  exact (heq right_mem_uIcc).symm

/-- The survival interval is independent of the chosen point along a worldline. -/
@[simp]
theorem worldlineInterval_worldline (x : M) (s : ℝ) :
    C.worldlineInterval (C.worldline x s) = C.worldlineInterval x := by
  by_cases hs : s ∈ C.worldlineInterval x
  case neg => rw [C.worldline_of_notMem hs]
  have h := C.worldlineInterval_subset_worldline hs
  have h' := C.worldlineInterval_subset_worldline (h (C.time_mem_worldlineInterval x))
  rw [C.worldline_worldline (C.time_mem_worldlineInterval x), C.worldline_time] at h'
  exact Subset.antisymm h' h

/-- Every survival time has a relative neighbourhood of survival times. -/
theorem worldlineInterval_mem_nhdsWithin_of_mem (ht : t ∈ C.worldlineInterval x) :
    C.worldlineInterval x ∈ 𝓝[Ici 0] t := by
  simpa only [C.worldlineInterval_worldline, C.time_worldline ht] using
    C.worldlineInterval_mem_nhdsWithin (C.worldline x t)

/-- The maximal worldline is an integral curve on its whole domain, with a one-sided
derivative at time zero if it survives there. -/
theorem isMIntegralCurveOn_worldline (x : M) :
    IsMIntegralCurveOn (C.worldline x) C.timeVector (C.worldlineInterval x) := by
  intro t ht
  obtain ⟨J, hJ, hc, γ, hbase, hγ⟩ := C.exists_local_solution (C.worldline x t)
  have hy := mem_of_mem_nhdsWithin (C.time_nonneg _) hJ
  have hsub := C.subset_worldlineInterval hc hy hγ hbase
  have heq := C.eqOn_worldline hc hy hγ hbase
  rw [C.worldlineInterval_worldline] at hsub
  rw [C.time_worldline ht] at hy hJ
  have hsol : IsMIntegralCurveOn (C.worldline x) C.timeVector J :=
    hγ.congr fun _ hr ↦ (C.worldline_worldline (hsub hr)).symm.trans (heq hr).symm
  exact (hsol t hy).mono_of_mem_nhdsWithin (nhdsWithin_mono _ (C.worldlineInterval_subset_Ici x) hJ)

/-- Survival has no last time. -/
theorem exists_gt_mem_worldlineInterval (ht : t ∈ C.worldlineInterval x) :
    ∃ u ∈ C.worldlineInterval x, t < u := by
  have h : C.worldlineInterval x ∈ 𝓝[>] t :=
    nhdsWithin_mono t (Ioi_subset_Ici_self.trans
      (Ici_subset_Ici.mpr (C.worldlineInterval_subset_Ici x ht)))
      (C.worldlineInterval_mem_nhdsWithin_of_mem ht)
  exact Filter.nonempty_of_mem (inter_mem h self_mem_nhdsWithin)

/-- Each positive survival time is preceded by an earlier survival time. -/
theorem exists_lt_mem_worldlineInterval (ht : t ∈ C.worldlineInterval x) (ht₀ : 0 < t) :
    ∃ u ∈ C.worldlineInterval x, u < t := by
  have h := C.worldlineInterval_mem_nhdsWithin_of_mem ht
  rw [nhdsWithin_eq_nhds.mpr (Ici_mem_nhds ht₀)] at h
  exact Filter.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds h) (self_mem_nhdsWithin
    (s := Iio t) (a := t)))

end Uniqueness

/-! ## Bad worldlines -/

/-- A worldline is bad if its birth time is strictly positive. Merely failing to
survive to time zero does not suffice. -/
def IsBadWorldline (x : M) : Prop := 0 < sInf (C.worldlineInterval x)

/-- Badness in terms of the lower endpoint of the survival interval. -/
theorem isBadWorldline_iff : C.IsBadWorldline x ↔ 0 < sInf (C.worldlineInterval x) :=
  Iff.rfl

/-- A worldline is bad exactly when it misses some positive time up to its base time. -/
theorem isBadWorldline_iff_exists_notMem :
    C.IsBadWorldline x ↔ ∃ t ∈ Ioc 0 (C.time x), t ∉ C.worldlineInterval x := by
  have hne : (C.worldlineInterval x).Nonempty := ⟨_, C.time_mem_worldlineInterval x⟩
  have hb := bddBelow_Ici.mono (C.worldlineInterval_subset_Ici x)
  rw [isBadWorldline_iff]
  constructor
  · intro h
    obtain ⟨t, ht₀, ht⟩ := exists_between h
    exact ⟨t, ⟨ht₀, ht.le.trans (csInf_le hb (C.time_mem_worldlineInterval x))⟩,
      notMem_of_lt_csInf ht hb⟩
  · rintro ⟨t, ⟨ht₀, ht⟩, hmiss⟩
    refine ht₀.trans_le (le_csInf hne fun u hu ↦ le_of_not_gt fun hut ↦ hmiss ?_)
    exact (C.ordConnected_worldlineInterval x).out hu (C.time_mem_worldlineInterval x)
      ⟨hut.le, ht⟩

variable {C}

/-- A bad worldline does not contain its birth time. -/
theorem IsBadWorldline.sInf_notMem [T2Space M] (h : C.IsBadWorldline x) :
    sInf (C.worldlineInterval x) ∉ C.worldlineInterval x := by
  intro hmem
  obtain ⟨u, hu, hlt⟩ := C.exists_lt_mem_worldlineInterval hmem h
  exact hlt.not_ge (csInf_le (bddBelow_Ici.mono (C.worldlineInterval_subset_Ici x)) hu)

variable (C)

/-- Badness is a property of the whole worldline. -/
@[simp]
theorem isBadWorldline_worldline [T2Space M] (x : M) (s : ℝ) :
    C.IsBadWorldline (C.worldline x s) ↔ C.IsBadWorldline x := by
  simp only [isBadWorldline_iff, worldlineInterval_worldline]

/-! ## Product domains -/

variable {S X : Set M}

/-- The points reached from `S` at times in `J`, following each worldline only as long
as it survives. Taking `S` to be a spatial ball gives the set used for a parabolic
neighbourhood. -/
def worldlineImage (S : Set M) (J : Set ℝ) : Set M :=
  {y | ∃ x ∈ S, ∃ t ∈ J ∩ C.worldlineInterval x, C.worldline x t = y}

/-- Membership in the worldline image is witnessed by a surviving starting point. -/
theorem mem_worldlineImage_iff :
    x ∈ C.worldlineImage S J ↔
      ∃ y ∈ S, ∃ t ∈ J ∩ C.worldlineInterval y, C.worldline y t = x :=
  Iff.rfl

/-- Enlarging the starting set or time window enlarges the worldline image. -/
theorem worldlineImage_mono {K : Set ℝ} (hS : S ⊆ X) (hJ : J ⊆ K) :
    C.worldlineImage S J ⊆ C.worldlineImage X K := by
  rintro _ ⟨x, hx, t, ⟨ht, hu⟩, rfl⟩
  exact ⟨x, hS hx, t, ⟨hJ ht, hu⟩, rfl⟩

/-- The worldline image is contained in the specified time slab. -/
theorem mapsTo_time_worldlineImage (S : Set M) (J : Set ℝ) :
    MapsTo C.time (C.worldlineImage S J) J := by
  rintro _ ⟨x, _, t, ⟨ht, hs⟩, rfl⟩
  rwa [C.time_worldline hs]

/-- Every starting point whose time lies in the window belongs to the image. -/
theorem subset_worldlineImage (h : MapsTo C.time S J) : S ⊆ C.worldlineImage S J :=
  fun x hx ↦ ⟨x, hx, C.time x, ⟨h hx, C.time_mem_worldlineInterval x⟩, C.worldline_time x⟩

/-- A product domain over an interval `J` consists of whole worldline segments over `J`.
Each point survives to every time in the interval and remains in the domain, and every point of the
domain has its time in `J`. The last condition is not part of Definition 2.8 of Bamler and Kleiner,
whose product domains over `J` may contain points at other times. -/
structure IsProductDomain (X : Set M) (J : Set ℝ) : Prop where
  /-- The time window is an interval. -/
  ordConnected : J.OrdConnected
  /-- The domain lies in the time slab. -/
  mapsTo_time : MapsTo C.time X J
  /-- Each point survives throughout the interval. -/
  survives : ∀ ⦃x⦄, x ∈ X → J ⊆ C.worldlineInterval x
  /-- Each worldline remains in the domain throughout the interval. -/
  worldline_mem : ∀ ⦃x⦄, x ∈ X → ∀ ⦃t⦄, t ∈ J → C.worldline x t ∈ X

variable {C}

/-- A product domain contains the worldline image of each of its subsets. -/
theorem IsProductDomain.worldlineImage_subset (h : C.IsProductDomain X J) (hS : S ⊆ X) :
    C.worldlineImage S J ⊆ X := by
  rintro _ ⟨_, hx, _, ⟨ht, _⟩, rfl⟩
  exact h.worldline_mem (hS hx) ht

variable (C)

/-- A set in one time slice can be recovered from its worldline image by intersecting
with that slice. This holds even if some starting points die inside the time window. -/
theorem worldlineImage_inter_time (hS : ∀ x ∈ S, C.time x = s) (hs : s ∈ J) :
    C.worldlineImage S J ∩ C.time ⁻¹' {s} = S := by
  apply Subset.antisymm
  · rintro _ ⟨⟨x, hx, t, ⟨_, ht⟩, rfl⟩, he⟩
    rw [mem_preimage, mem_singleton_iff, C.time_worldline ht, ← hS x hx] at he
    rwa [he, C.worldline_time]
  · intro x hx
    exact ⟨C.subset_worldlineImage (fun y hy ↦ (hS y hy).symm ▸ hs) hx, hS x hx⟩

variable [T2Space M]

/-- If all starting points survive throughout the interval then their worldline image
is a product domain. In particular this applies to an unscathed parabolic neighbourhood. -/
theorem isProductDomain_worldlineImage (hJ : J.OrdConnected)
    (hs : ∀ x ∈ S, J ⊆ C.worldlineInterval x) : C.IsProductDomain (C.worldlineImage S J) J where
  ordConnected := hJ
  mapsTo_time := C.mapsTo_time_worldlineImage S J
  survives := by
    rintro _ ⟨x, hx, s, _, rfl⟩
    rw [C.worldlineInterval_worldline]
    exact hs x hx
  worldline_mem := by
    rintro _ ⟨x, hx, s, _, rfl⟩ t ht
    exact ⟨x, hx, t, ⟨ht, hs x hx ht⟩, (C.worldline_worldline (hs x hx ht)).symm⟩

/-- For starting points in the slab, survival throughout the interval is necessary
and sufficient for the worldline image to be a product domain over it. -/
theorem isProductDomain_worldlineImage_iff (hS : MapsTo C.time S J) :
    C.IsProductDomain (C.worldlineImage S J) J ↔
      J.OrdConnected ∧ ∀ x ∈ S, J ⊆ C.worldlineInterval x :=
  ⟨fun h ↦ ⟨h.ordConnected, fun _ hx ↦ h.survives (C.subset_worldlineImage hS hx)⟩,
    fun h ↦ C.isProductDomain_worldlineImage h.1 h.2⟩

variable {C}

/-- A product domain is the worldline image of any one of its slices. -/
theorem IsProductDomain.worldlineImage_inter_time_eq (h : C.IsProductDomain X J) (hs : s ∈ J) :
    C.worldlineImage (X ∩ C.time ⁻¹' {s}) J = X := by
  refine Subset.antisymm (h.worldlineImage_subset inter_subset_left) fun x hx ↦ ?_
  refine ⟨C.worldline x s, ⟨h.worldline_mem hx hs, C.time_worldline (h.survives hx hs)⟩,
    C.time x, ⟨h.mapsTo_time hx, ?_⟩, ?_⟩ <;> simp

/-- The worldline parametrization is a bijection from any slice times the interval
onto the product domain. Its inverse records the point at time `s` and the absolute time. -/
theorem IsProductDomain.bijOn_worldline (h : C.IsProductDomain X J) (hs : s ∈ J) :
    BijOn (fun p : M × ℝ ↦ C.worldline p.1 p.2) ((X ∩ C.time ⁻¹' {s}) ×ˢ J) X := by
  apply InvOn.bijOn (f' := fun x ↦ (C.worldline x s, C.time x))
  · constructor
    · rintro ⟨x, t⟩ ⟨⟨hx, he⟩, ht⟩
      simp only [mem_preimage, mem_singleton_iff] at he
      simp only [← he, C.worldline_worldline (C.time_mem_worldlineInterval x),
        C.worldline_time, C.time_worldline (h.survives hx ht)]
    · intro x _
      simp
  · exact fun _ hp ↦ h.worldline_mem hp.1.1 hp.2
  · exact fun _ hx ↦ ⟨⟨h.worldline_mem hx hs, C.time_worldline (h.survives hx hs)⟩,
      h.mapsTo_time hx⟩

variable (C)

/-- **Maximal product domain with a prescribed slice.** Inside a time window `K` containing
`s`, the largest product domain with slice `S` at time `s` is obtained by following every
point of `S` over the common survival interval in `K`. Taking `K = Ici s` gives the forward
domain with initial slice `S`. This is maximality as a set, without any metric hypotheses. -/
theorem isGreatest_productDomain {K : Set ℝ} (hK : K.OrdConnected) (hs : s ∈ K)
    (hS : ∀ x ∈ S, C.time x = s) :
    IsGreatest {X | ∃ J ⊆ K, s ∈ J ∧ C.IsProductDomain X J ∧ X ∩ C.time ⁻¹' {s} = S}
      (C.worldlineImage S (K ∩ ⋂ x ∈ S, C.worldlineInterval x)) := by
  let L := K ∩ ⋂ x ∈ S, C.worldlineInterval x
  have hsL : s ∈ L := by
    refine ⟨hs, mem_iInter₂.mpr fun x hx ↦ ?_⟩
    rw [← hS x hx]
    exact C.time_mem_worldlineInterval x
  constructor
  · refine ⟨L, inter_subset_left, hsL, C.isProductDomain_worldlineImage ?_ ?_,
      C.worldlineImage_inter_time hS hsL⟩
    · exact hK.inter (ordConnected_biInter fun x _ ↦ C.ordConnected_worldlineInterval x)
    · exact fun x hx _ ht ↦ mem_iInter₂.mp ht.2 x hx
  · rintro X ⟨J, hJK, hsJ, hX, hslice⟩
    have hJL : J ⊆ L := by
      intro t ht
      refine ⟨hJK ht, mem_iInter₂.mpr fun x hx ↦ hX.survives ?_ ht⟩
      rw [← hslice] at hx
      exact hx.1
    have he := hX.worldlineImage_inter_time_eq hsJ
    rw [hslice] at he
    exact he ▸ C.worldlineImage_mono (Subset.refl S) hJL

end SpacetimeClock

end TauCeti
