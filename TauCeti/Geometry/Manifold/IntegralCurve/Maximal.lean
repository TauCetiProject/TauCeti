/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.IntegralCurve.Extension
public import TauCeti.Geometry.Manifold.ContMDiff.Holder
import TauCeti.Topology.Order.Interval.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.Interval

/-!
# The maximal integral curve of a vector field

Mathlib's integral-curve API produces a local integral curve through a point and shows that two
integral curves on a common open interval agree, and
`TauCeti/Geometry/Manifold/IntegralCurve/Extension.lean` extends an integral curve past a finite
endpoint at which it accumulates. What is still missing is the object those results describe: the
*maximal* integral curve of a `C^1` vector field `v` through a point `x`, defined on the largest
open interval around `0` on which any integral curve through `x` exists.

This file builds it. `maximalIntegralCurveInterval v x` is the union of the open intervals around
`0` carrying an integral curve of `v` taking the value `x` at time `0`, and
`maximalIntegralCurve v x` is the curve obtained by reading off, at each time of that set, the
value of one such witness, chosen arbitrarily. On a Hausdorff `C^1` manifold, possibly with
boundary, uniqueness makes that choice immaterial if `v` is `C^1`. In fact, to compare the maximal
curve with a prescribed solution on an open interval through zero, it suffices that `v` be `C^1` at
the points of that solution.

The interval is open and `Set.OrdConnected`, hence an interval in the order sense, and it contains
`0` as soon as `v` is `C^1` at `x` on a boundaryless manifold modelled on a complete space.
For a `C^1` field on such a Hausdorff manifold, the extension criterion of `Extension.lean` rules
out cluster points at a finite endpoint. In particular the maximal curve leaves every compact
set there. Consequently a maximal curve confined to a compact set is defined for all time, and
every `C^1` vector field on a compact Hausdorff boundaryless manifold is complete.

Only the initial time `0` is used, matching the intended geodesic application: for the geodesic
spray on the tangent bundle, `maximalIntegralCurveInterval` is the maximal interval `J(p, v)` of
the geodesic with initial data `(p, v)`. Since the fields considered here are autonomous, an
arbitrary initial time is recovered by translating the parameter with
`IsMIntegralCurveOn.comp_add`.

## Main definitions

* `maximalIntegralCurveInterval v x`: the maximal interval of existence of an integral curve of
  `v` through `x` at time `0`.
* `maximalIntegralCurve v x`: the maximal integral curve of `v` through `x`, junk-valued outside
  `maximalIntegralCurveInterval v x`.

## Main results

* `isOpen_maximalIntegralCurveInterval`, `ordConnected_maximalIntegralCurveInterval` and
  `isPreconnected_maximalIntegralCurveInterval`: the maximal interval of existence is an open
  interval, and `zero_mem_maximalIntegralCurveInterval` puts `0` in it, uniformly in the initial
  point in `TauCeti.eventually_mem_maximalIntegralCurveInterval`.
* `TauCeti.isMIntegralCurveOn_maximalIntegralCurve_of_contMDiffHolder` and
  `isMIntegralCurveOn_maximalIntegralCurve`: the maximal curve of a locally Lipschitz, for instance
  a `C^1`, field is an integral curve of `v` on the maximal interval, with
  `maximalIntegralCurve_zero` giving its value at `0`. For a `C^1` field it is a global integral
  curve when that interval is all of `ℝ`
  (`TauCeti.isMIntegralCurve_maximalIntegralCurve_of_eq_univ`).
* `ContMDiffAt.maximalIntegralCurve_eq_const_of_eq_zero`: the maximal curve through a zero of the
  field is constant if the field is C¹ there, even without separation or boundary assumptions.
* `IsMIntegralCurve.maximalIntegralCurve_eq`: a global integral curve is the maximal integral
  curve through its initial point if the field is C¹ at each point of the given curve.
* `IsMIntegralCurveOn.eqOn_maximalIntegralCurve_of_contMDiffHolderAt` compares a solution on a
  preconnected set through zero with the maximal curve on their common domain. On a Hausdorff
  C¹ manifold, possibly with boundary, the field need only be locally Lipschitz at the points of
  the given solution in that overlap; `IsMIntegralCurveOn.eqOn_maximalIntegralCurve_of_contMDiffAt`
  is the case of a field that is C¹ there.
* `IsMIntegralCurveOn.maximalIntegralCurve_sub_eq` compares values at elapsed time `t - s`,
  requiring regularity only between clock times `s` and `t`, in either order.
* `IsMIntegralCurveOn.eqOn_maximalIntegralCurve` and
  `IsMIntegralCurveOn.subset_maximalIntegralCurveInterval`: every integral curve through `x` on an
  open interval around `0` is a restriction of the maximal one. Their `Ioi` forms apply on
  open forward rays containing `0`, with regularity needed only along the prescribed curve.
* `TauCeti.maximalIntegralCurveInterval_subset_of_comp`: if a map carries the integral curves of
  `v` through `x` to integral curves of `w`, the maximal interval of `v` at `x` is contained in that
  of `w` at the image of `x`. No regularity or uniqueness is needed.
* `IsMIntegralCurveOn.Ioi_sub_subset_maximalIntegralCurveInterval` and
  `IsMIntegralCurveOn.eqOn_maximalIntegralCurve_Ioi_sub` restart a solution on an open
  forward ray at any time in that ray. No solution at the excluded endpoint is needed.
* `IsMIntegralCurveOn.eqOn_maximalIntegralCurve_Ici_zero` compares the two curves after
  restart, requiring C¹ regularity along the prescribed curve only from the restart time on.
  `IsMIntegralCurveOn.mapsTo_maximalIntegralCurve_Ici_zero` transfers forward trapping sets, and
  `IsMIntegralCurveOn.tendsto_maximalIntegralCurve_iff` transfers limits at positive infinity.
* `exists_Ioo_subset_maximalIntegralCurveInterval_of_isLUB` and its `IsGLB` counterpart: a finite
  endpoint of the maximal interval is reached by an open subinterval straddling `0`.

For the escape and compactness results assume that the manifold is Hausdorff and boundaryless
with complete model space, and that the field is `C^1`.

* `not_mapClusterPt_nhdsLT_maximalIntegralCurve` and
  `not_mapClusterPt_nhdsGT_maximalIntegralCurve`: at a finite endpoint of the maximal interval the
  maximal curve has no cluster point in the manifold, with
  `eventually_notMem_nhdsLT_maximalIntegralCurve` and
  `eventually_notMem_nhdsGT_maximalIntegralCurve` the compact-set forms.
* `maximalIntegralCurveInterval_eq_univ_of_not_bddAbove_not_bddBelow`: an interval of existence
  unbounded on both sides is all of `ℝ`.
* `mem_maximalIntegralCurveInterval_of_isCompact_of_mapsTo_Ico` and its `Ioc` counterpart: the
  escape criterion, a maximal curve confined to a compact set on `[0, c)` (or `(c, 0]`) is defined
  at time `c`.
* `Ici_subset_maximalIntegralCurveInterval_of_isCompact_of_mapsTo` and its `Iic` counterpart: a
  maximal curve whose forward (or backward) part is confined to a compact set is defined for all
  positive (or negative) time.
* `maximalIntegralCurveInterval_eq_univ_of_isCompact_of_mapsTo`: a maximal curve confined to a
  compact set is defined for all time, and `isMIntegralCurve_maximalIntegralCurve` specializes
  this to a compact Hausdorff manifold without boundary, where **every `C^1` field is complete**
  (stated as `TauCeti.isCompleteVectorField_of_compactSpace`).
* `maximalIntegralCurveInterval_eq_univ_of_forall_isCompact_mapsTo`: a maximal curve confined, over
  each bounded time interval, to a compact set depending on that interval is defined for all time.
* `maximalIntegralCurveInterval_eq_univ_iff`: the maximal interval is all of `ℝ` exactly when some
  global integral curve passes through `x` at time `0`.

## References

* [Lee, J. M. (2012). _Introduction to Smooth Manifolds_. Springer New York.][lee2012],
  Chapter 9, Theorems 9.12 and 9.16.
* [michaellee94, mathlib4#26413: _Existence of maximal solutions for ODEs meeting
  Picard--Lindelöf conditions_](https://github.com/leanprover-community/mathlib4/pull/26413),
  for the maximal-solution and maximal-domain API direction.
* [Winston Yin, mathlib4#26394: _Existence of local flows on
  manifolds_](https://github.com/leanprover-community/mathlib4/pull/26394), for the manifold
  local-flow formulation and uniform local existence near an initial point.
-/

public section

open Filter Function Manifold Set
open scoped ContDiff Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {v : (x : M) → TangentSpace I x} {γ : ℝ → M} {a b t : ℝ} {x : M}

/-- **The maximal interval of existence** of an integral curve of `v` through `x`: the set of times
lying in some open interval around `0` on which an integral curve of `v` taking the value `x` at
time `0` is defined.

It is open and order-connected (`isOpen_maximalIntegralCurveInterval`,
`ordConnected_maximalIntegralCurveInterval`). Under the local-existence hypotheses of
`zero_mem_maximalIntegralCurveInterval`, it contains `0`, and `maximalIntegralCurve v x` is an
integral curve of `v` on it. -/
def maximalIntegralCurveInterval (v : (x : M) → TangentSpace I x) (x : M) : Set ℝ :=
  {t | ∃ γ : ℝ → M, ∃ a b : ℝ,
    IsMIntegralCurveOn γ v (Ioo a b) ∧ γ 0 = x ∧ 0 ∈ Ioo a b ∧ t ∈ Ioo a b}

/-- An integral curve of `v` through `x` on an open interval around `0` is defined on a subset of
the maximal interval of existence. -/
theorem IsMIntegralCurveOn.subset_maximalIntegralCurveInterval
    (hγ : IsMIntegralCurveOn γ v (Ioo a b)) (h0 : (0 : ℝ) ∈ Ioo a b) (hx : γ 0 = x) :
    Ioo a b ⊆ maximalIntegralCurveInterval v x :=
  fun _ ht ↦ ⟨γ, a, b, hγ, hx, h0, ht⟩

namespace TauCeti

/-- If `f` carries every integral curve of `v` through `x` on an open interval around `0` to an
integral curve of `w`, the maximal interval of existence of `v` at `x` is contained in that of `w`
at `f x`. Nothing is assumed about `f`, `v` or `w` away from these curves. -/
theorem maximalIntegralCurveInterval_subset_of_comp
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    {f : M → N} {w : (y : N) → TangentSpace J y}
    (h : ∀ (γ : ℝ → M) (a b : ℝ), IsMIntegralCurveOn γ v (Ioo a b) → γ 0 = x →
      0 ∈ Ioo a b → IsMIntegralCurveOn (f ∘ γ) w (Ioo a b)) :
    maximalIntegralCurveInterval v x ⊆ maximalIntegralCurveInterval w (f x) := by
  rintro t ⟨γ, a, b, hγ, hx, h0, ht⟩
  exact (h γ a b hγ hx h0).subset_maximalIntegralCurveInterval h0 (congrArg f hx) ht

end TauCeti

/-- Restart a solution at time `t`. If its domain contains a neighbourhood of the segment
between `t` and `u`, the maximal interval through `γ t` contains the elapsed time `u - t`.
This applies in either time direction and does not require uniqueness. -/
theorem IsMIntegralCurveOn.sub_mem_maximalIntegralCurveInterval {s : Set ℝ} {u : ℝ}
    (hγ : IsMIntegralCurveOn γ v s) (h : uIcc t u ⊆ interior s) :
    u - t ∈ maximalIntegralCurveInterval v (γ t) := by
  obtain ⟨a, b, hseg, hab⟩ := isOpen_interior.exists_Ioo_subset_of_uIcc_subset h
  have ht := hseg left_mem_uIcc
  have hu := hseg right_mem_uIcc
  have hshift : IsMIntegralCurveOn (γ ∘ (· + t)) v (Ioo (a - t) (b - t)) := by
    rw [← preimage_add_const_Ioo]
    exact (hγ.mono (hab.trans interior_subset)).comp_add t
  exact hshift.subset_maximalIntegralCurveInterval
    ⟨sub_neg.mpr ht.1, sub_pos.mpr ht.2⟩ (by simp)
    ⟨sub_lt_sub_right hu.1 _, sub_lt_sub_right hu.2 _⟩

/-- A curve on an open forward ray containing zero supplies existence on that whole ray. -/
theorem IsMIntegralCurveOn.Ioi_subset_maximalIntegralCurveInterval
    (hγ : IsMIntegralCurveOn γ v (Ioi a)) (ha : a < 0) (hx : γ 0 = x) :
    Ioi a ⊆ maximalIntegralCurveInterval v x := by
  intro t ht
  have hcurve : IsMIntegralCurveOn γ v (Ioo a (max t 0 + 1)) := hγ.mono fun _ h ↦ h.1
  exact hcurve.subset_maximalIntegralCurveInterval
    ⟨ha, by linarith [le_max_right t 0]⟩ hx ⟨ht, by linarith [le_max_left t 0]⟩

/-- Restarting a solution on an open ray at time `b` supplies existence on the translated ray. -/
theorem IsMIntegralCurveOn.Ioi_sub_subset_maximalIntegralCurveInterval
    (hγ : IsMIntegralCurveOn γ v (Ioi a)) (hb : a < b) :
    Ioi (a - b) ⊆ maximalIntegralCurveInterval v (γ b) :=
  (hγ.comp_add_Ioi_sub b).Ioi_subset_maximalIntegralCurveInterval (sub_neg.mpr hb) (by simp)

/-- The maximal interval of existence is open. -/
theorem isOpen_maximalIntegralCurveInterval : IsOpen (maximalIntegralCurveInterval v x) := by
  rw [isOpen_iff_forall_mem_open]
  rintro t ⟨γ, a, b, hγ, hx, h0, ht⟩
  exact ⟨Ioo a b, hγ.subset_maximalIntegralCurveInterval h0 hx, isOpen_Ioo, ht⟩

/-- The maximal interval of existence is order-connected: it is an interval. Every witness interval
straddles `0`, so a time between two of its elements lies in the witness interval of whichever of
them is on the same side of `0`. -/
theorem ordConnected_maximalIntegralCurveInterval :
    (maximalIntegralCurveInterval v x).OrdConnected := by
  refine ⟨fun p hp q hq u hu ↦ ?_⟩
  rcases le_or_gt 0 u with h | h
  · obtain ⟨γ, a, b, hγ, hx, h0, hq'⟩ := hq
    exact hγ.subset_maximalIntegralCurveInterval h0 hx
      ⟨h0.1.trans_le h, hu.2.trans_lt hq'.2⟩
  · obtain ⟨γ, a, b, hγ, hx, h0, hp'⟩ := hp
    exact hγ.subset_maximalIntegralCurveInterval h0 hx
      ⟨hp'.1.trans_le hu.1, h.trans h0.2⟩

/-- The maximal interval of existence is preconnected. This is the hypothesis under which a
constant-speed statement for the curves defined on it can be read. -/
theorem isPreconnected_maximalIntegralCurveInterval :
    IsPreconnected (maximalIntegralCurveInterval v x) :=
  ordConnected_maximalIntegralCurveInterval.isPreconnected

namespace TauCeti

/-- The maximal interval of existence is nonempty exactly when it contains the initial time: every
witness interval straddles `0`. -/
theorem zero_mem_maximalIntegralCurveInterval_of_nonempty
    (h : (maximalIntegralCurveInterval v x).Nonempty) :
    (0 : ℝ) ∈ maximalIntegralCurveInterval v x := by
  obtain ⟨_, γ, a, b, hγ, hx, h0, -⟩ := h
  exact ⟨γ, a, b, hγ, hx, h0, h0⟩

end TauCeti

/-- The maximal interval of existence contains an open interval with the same right endpoint and a
negative left endpoint. In particular a finite least upper bound of the interval is positive. -/
theorem exists_Ioo_subset_maximalIntegralCurveInterval_of_isLUB
    (hb : IsLUB (maximalIntegralCurveInterval v x) b) :
    ∃ a < (0 : ℝ), 0 < b ∧ Ioo a b ⊆ maximalIntegralCurveInterval v x :=
  isOpen_maximalIntegralCurveInterval.exists_Ioo_subset_of_isLUB
    ordConnected_maximalIntegralCurveInterval
    (TauCeti.zero_mem_maximalIntegralCurveInterval_of_nonempty hb.nonempty) hb

/-- The maximal interval of existence contains an open interval with the same left endpoint and a
positive right endpoint. In particular a finite greatest lower bound of the interval is
negative. -/
theorem exists_Ioo_subset_maximalIntegralCurveInterval_of_isGLB
    (ha : IsGLB (maximalIntegralCurveInterval v x) a) :
    ∃ b > (0 : ℝ), a < 0 ∧ Ioo a b ⊆ maximalIntegralCurveInterval v x :=
  isOpen_maximalIntegralCurveInterval.exists_Ioo_subset_of_isGLB
    ordConnected_maximalIntegralCurveInterval
    (TauCeti.zero_mem_maximalIntegralCurveInterval_of_nonempty ha.nonempty) ha

/-- Local existence puts the initial time in the maximal interval of existence. -/
theorem zero_mem_maximalIntegralCurveInterval [CompleteSpace E] [IsManifold I 1 M]
    [BoundarylessManifold I M]
    (hv : CMDiffAt 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)) x) :
    (0 : ℝ) ∈ maximalIntegralCurveInterval v x := by
  obtain ⟨γ, hγ0, hγ⟩ := exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless (0 : ℝ) hv
  obtain ⟨ε, hε, hγε⟩ := isMIntegralCurveAt_iff'.mp hγ
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hγε
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, by linarith⟩
  exact hγε.subset_maximalIntegralCurveInterval h0 hγ0 h0

namespace TauCeti

/-- **The domain of the maximal flow contains a neighbourhood of `(x, 0)`.** For a vector field
which is `C^1` at `x`, every initial point near `x` has a maximal integral curve defined at every
time near `0`. This is the uniform-in-the-initial-point form of
`zero_mem_maximalIntegralCurveInterval`. -/
theorem eventually_mem_maximalIntegralCurveInterval [CompleteSpace E] [IsManifold I 1 M]
    [BoundarylessManifold I M]
    (hv : CMDiffAt 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)) x) :
    ∀ᶠ p in 𝓝 ((x, 0) : M × ℝ), p.2 ∈ maximalIntegralCurveInterval v p.1 := by
  obtain ⟨w, hw, ε, hε, hγ⟩ := exists_mem_nhds_forall_exists_isMIntegralCurveOn_Ioo hv
  have h0 : (0 : ℝ) ∈ Ioo (0 - ε) (0 + ε) := by simpa using hε
  filter_upwards [prod_mem_nhds hw (Ioo_mem_nhds h0.1 h0.2)] with p hp
  obtain ⟨γ, hγ0, hγ⟩ := hγ 0 p.1 hp.1
  exact hγ.subset_maximalIntegralCurveInterval h0 hγ0 hp.2

end TauCeti

/-- **The maximal integral curve** of `v` through `x`: at a time of `maximalIntegralCurveInterval
v x` it is the value there of one integral curve of `v` through `x` defined at that time, chosen
arbitrarily, and outside that set it is junk-valued at `x`.

On a Hausdorff C¹ manifold, possibly with boundary,
`IsMIntegralCurveOn.eqOn_maximalIntegralCurve` gives agreement with any witness along which the
field is C¹. On a preconnected set through zero,
`IsMIntegralCurveOn.eqOn_maximalIntegralCurve_of_contMDiffAt` requires this regularity only on
the overlap with the maximal interval. -/
noncomputable def maximalIntegralCurve (v : (x : M) → TangentSpace I x) (x : M) (t : ℝ) : M :=
  letI := Classical.dec (t ∈ maximalIntegralCurveInterval v x)
  if h : t ∈ maximalIntegralCurveInterval v x then
    h.choose t
  else x

/-- Outside the maximal interval of existence, the junk value of the maximal integral curve is its
initial point. -/
@[simp]
theorem maximalIntegralCurve_eq_of_not_mem (h : t ∉ maximalIntegralCurveInterval v x) :
    maximalIntegralCurve v x t = x := by
  simp [maximalIntegralCurve, h]

/-- At a time of the maximal interval of existence, the maximal integral curve takes the value of
some integral curve of `v` through `x`. -/
theorem exists_isMIntegralCurveOn_maximalIntegralCurve_eq
    (h : t ∈ maximalIntegralCurveInterval v x) :
    ∃ γ : ℝ → M, ∃ a b : ℝ, IsMIntegralCurveOn γ v (Ioo a b) ∧ γ 0 = x ∧ (0 : ℝ) ∈ Ioo a b ∧
      t ∈ Ioo a b ∧ maximalIntegralCurve v x t = γ t := by
  obtain ⟨a, b, hγ⟩ := h.choose_spec
  exact ⟨_, a, b, hγ.1, hγ.2.1, hγ.2.2.1, hγ.2.2.2, dite_eq_left h⟩

/-- Time zero belongs to the maximal interval of existence as soon as some time does. -/
theorem zero_mem_maximalIntegralCurveInterval_of_mem
    (h : t ∈ maximalIntegralCurveInterval v x) : (0 : ℝ) ∈ maximalIntegralCurveInterval v x := by
  obtain ⟨γ, a, b, hγ, hγx, hγ0, -, -⟩ := exists_isMIntegralCurveOn_maximalIntegralCurve_eq h
  exact hγ.subset_maximalIntegralCurveInterval hγ0 hγx hγ0

/-- At the initial time, the maximal integral curve takes its prescribed initial value. -/
@[simp]
theorem maximalIntegralCurve_zero : maximalIntegralCurve v x 0 = x := by
  by_cases h : (0 : ℝ) ∈ maximalIntegralCurveInterval v x
  · obtain ⟨γ, _, _, _, hx, _, _, heq⟩ := exists_isMIntegralCurveOn_maximalIntegralCurve_eq h
    rw [heq, hx]
  · exact maximalIntegralCurve_eq_of_not_mem h

/-- A global integral curve of `v` through `x` at time `0` makes the maximal interval of existence
all of `ℝ`. No regularity of `v` or hypothesis on `M` is needed. -/
theorem _root_.IsMIntegralCurve.maximalIntegralCurveInterval_eq_univ (hγ : IsMIntegralCurve γ v)
    (hx : γ 0 = x) : maximalIntegralCurveInterval v x = univ :=
  eq_univ_of_forall fun t ↦ by
    have habs := abs_nonneg t
    exact (hγ.isMIntegralCurveOn (Ioo (-(|t| + 1)) (|t| + 1))).subset_maximalIntegralCurveInterval
      ⟨by linarith, by linarith⟩ hx ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩

/-- The maximal integral curve through a zero of the field is constant if the field is C¹
at that point. -/
theorem ContMDiffAt.maximalIntegralCurve_eq_const_of_eq_zero [IsManifold I 1 M]
    (hv : CMDiffAt 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)) x) (hx : v x = 0) :
    maximalIntegralCurve v x = fun _ ↦ x := by
  funext t
  -- Use the witness at this time, without assuming the choices agree on overlaps.
  have ht : t ∈ maximalIntegralCurveInterval v x :=
    (isMIntegralCurve_const hx).maximalIntegralCurveInterval_eq_univ rfl ▸ mem_univ t
  obtain ⟨γ, a, b, hγ, hγ₀, h₀, ht', heq⟩ :=
    exists_isMIntegralCurveOn_maximalIntegralCurve_eq ht
  subst x
  exact heq.trans (hγ.apply_eq_of_eq_zero isPreconnected_Ioo h₀ hv hx ht')

variable [T2Space M] [IsManifold I 1 M]

/-- On a Hausdorff C¹ manifold, a solution on a preconnected set through zero agrees with
the maximal curve wherever both are defined, provided the vector field is locally Lipschitz at the
points of the solution in that common domain. Endpoints outside the maximal interval need no
regularity. -/
theorem IsMIntegralCurveOn.eqOn_maximalIntegralCurve_of_contMDiffHolderAt {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ v s) (hs : IsPreconnected s)
    (hv : ∀ t ∈ s ∩ maximalIntegralCurveInterval v x,
      TauCeti.ContMDiffHolderAt I I.tangent 0 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)) (γ t))
    (h0 : (0 : ℝ) ∈ s) (hx : γ 0 = x) :
    EqOn (maximalIntegralCurve v x) γ (s ∩ maximalIntegralCurveInterval v x) := by
  rintro t ⟨ht, hdom⟩
  obtain ⟨δ, c, d, hδ, hδx, hc, ht', heq⟩ :=
    exists_isMIntegralCurveOn_maximalIntegralCurve_eq hdom
  exact heq.trans ((hγ.mono inter_subset_left).eqOn_of_isPreconnected_of_contMDiffHolderAt
    (hδ.mono inter_subset_right)
    (hs.ordConnected.inter (ordConnected_Ioo (a := c) (b := d))).isPreconnected
    ⟨h0, hc⟩ (fun u hu ↦ hv u ⟨hu.1, hδ.subset_maximalIntegralCurveInterval hc hδx hu.2⟩)
    (hx.trans hδx.symm) ⟨ht, ht'⟩).symm

/-- On a Hausdorff C¹ manifold, a solution on a preconnected set through zero agrees with
the maximal curve wherever both are defined, provided the vector field is C¹ in the ambient
manifold at the points of the solution in that common domain. Endpoints outside the maximal
interval need no regularity. -/
theorem IsMIntegralCurveOn.eqOn_maximalIntegralCurve_of_contMDiffAt {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ v s) (hs : IsPreconnected s)
    (hv : ∀ t ∈ s ∩ maximalIntegralCurveInterval v x,
      CMDiffAt 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)) (γ t))
    (h0 : (0 : ℝ) ∈ s) (hx : γ 0 = x) :
    EqOn (maximalIntegralCurve v x) γ (s ∩ maximalIntegralCurveInterval v x) :=
  hγ.eqOn_maximalIntegralCurve_of_contMDiffHolderAt hs
    (fun t ht ↦ ContMDiffAt.contMDiffHolderAt_one (k := 0) (by simpa using hv t ht)) h0 hx

/-- On an open interval containing zero, a prescribed integral curve agrees with the maximal
curve through its initial value if the field is C¹ at every point of the prescribed curve. -/
theorem IsMIntegralCurveOn.eqOn_maximalIntegralCurve
    (hγ : IsMIntegralCurveOn γ v (Ioo a b))
    (hv : ∀ u ∈ Ioo a b, CMDiffAt 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)) (γ u))
    (h0 : (0 : ℝ) ∈ Ioo a b) (hx : γ 0 = x) :
    EqOn (maximalIntegralCurve v x) γ (Ioo a b) :=
  fun _ ht ↦ hγ.eqOn_maximalIntegralCurve_of_contMDiffAt isPreconnected_Ioo
    (fun _ hu ↦ hv _ hu.1) h0 hx ⟨ht, hγ.subset_maximalIntegralCurveInterval h0 hx ht⟩

/-- For a solution parametrized by elapsed time since `s`, comparison with the maximal curve
at `t - s` needs regularity only along the solution between clock times `s` and `t`. -/
theorem IsMIntegralCurveOn.maximalIntegralCurve_sub_eq {s : ℝ}
    (hγ : IsMIntegralCurveOn γ v (Ioo (a - s) (b - s)))
    (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) (hx : γ 0 = x)
    (hv : ∀ r, s + r ∈ uIcc s t →
      CMDiffAt 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)) (γ r)) :
    maximalIntegralCurve v x (t - s) = γ (t - s) := by
  have h0 : (0 : ℝ) ∈ Ioo (a - s) (b - s) := ⟨sub_neg.mpr hs.1, sub_pos.mpr hs.2⟩
  have hts : t - s ∈ Ioo (a - s) (b - s) :=
    ⟨sub_lt_sub_right ht.1 s, sub_lt_sub_right ht.2 s⟩
  have hseg := hγ.mono (ordConnected_Ioo.uIcc_subset h0 hts)
  refine hseg.eqOn_maximalIntegralCurve_of_contMDiffAt isPreconnected_uIcc ?_ left_mem_uIcc hx
    ⟨right_mem_uIcc, hγ.subset_maximalIntegralCurveInterval h0 hx hts⟩
  intro r hr
  have hu := mem_image_of_mem (s + ·) hr.1
  rw [image_const_add_uIcc, add_zero, add_sub_cancel] at hu
  exact hv r hu

/-- On an open forward ray containing zero, a prescribed integral curve agrees with the maximal
curve with the same initial value when the field is C¹ along the prescribed curve. -/
theorem IsMIntegralCurveOn.eqOn_maximalIntegralCurve_Ioi
    (hγ : IsMIntegralCurveOn γ v (Ioi a))
    (hv : ∀ u ∈ Ioi a, CMDiffAt 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)) (γ u))
    (ha : a < 0) (hx : γ 0 = x) :
    EqOn (maximalIntegralCurve v x) γ (Ioi a) :=
  fun _ ht ↦ hγ.eqOn_maximalIntegralCurve_of_contMDiffAt isPreconnected_Ioi
    (fun _ hu ↦ hv _ hu.1) ha hx ⟨ht, hγ.Ioi_subset_maximalIntegralCurveInterval ha hx ht⟩

/-- A solution on an open forward ray agrees with the maximal curve through its value at
time `b` on the whole translated ray if the field is C¹ along the solution. -/
theorem IsMIntegralCurveOn.eqOn_maximalIntegralCurve_Ioi_sub
    (hγ : IsMIntegralCurveOn γ v (Ioi a))
    (hv : ∀ u ∈ Ioi a, CMDiffAt 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)) (γ u))
    (hb : a < b) :
    EqOn (maximalIntegralCurve v (γ b)) (γ ∘ (· + b)) (Ioi (a - b)) :=
  (hγ.comp_add_Ioi_sub b).eqOn_maximalIntegralCurve_Ioi
    (fun _ hu ↦ hv _ (sub_lt_iff_lt_add.mp hu)) (sub_neg.mpr hb) (by simp)

/-- For agreement at nonnegative times after restarting a solution at `b`, the field need
only be C¹ along the prescribed solution from `b` onwards. -/
theorem IsMIntegralCurveOn.eqOn_maximalIntegralCurve_Ici_zero
    (hγ : IsMIntegralCurveOn γ v (Ioi a))
    (hv : ∀ u ∈ Ici b, CMDiffAt 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)) (γ u))
    (hb : a < b) :
    EqOn (maximalIntegralCurve v (γ b)) (γ ∘ (· + b)) (Ici 0) := by
  have hsub : Ici 0 ⊆ Ioi (a - b) := Ici_subset_Ioi.mpr (sub_neg.mpr hb)
  intro t ht
  exact ((hγ.comp_add_Ioi_sub b).mono hsub).eqOn_maximalIntegralCurve_of_contMDiffAt
    isPreconnected_Ici (fun _ hu ↦ hv _ (le_add_of_nonneg_left hu.1)) le_rfl (by simp)
    ⟨ht, hγ.Ioi_sub_subset_maximalIntegralCurveInterval hb (hsub ht)⟩

/-- A set containing a solution on an open forward ray from time `b` onwards also contains
the forward maximal curve through `γ b` if the field is C¹ along that tail. -/
theorem IsMIntegralCurveOn.mapsTo_maximalIntegralCurve_Ici_zero
    (hγ : IsMIntegralCurveOn γ v (Ioi a))
    (hv : ∀ u ∈ Ici b, CMDiffAt 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)) (γ u))
    (hb : a < b)
    {S : Set M} (hmem : MapsTo γ (Ici b) S) :
    MapsTo (maximalIntegralCurve v (γ b)) (Ici 0) S := by
  apply MapsTo.congr _ (hγ.eqOn_maximalIntegralCurve_Ici_zero hv hb).symm
  exact fun _ ht ↦ hmem (le_add_of_nonneg_left ht)

/-- A solution on an open forward ray has the same limit at positive infinity as the maximal
curve through `γ b` if the field is C¹ along the solution from `b` onwards. -/
theorem IsMIntegralCurveOn.tendsto_maximalIntegralCurve_iff
    (hγ : IsMIntegralCurveOn γ v (Ioi a))
    (hv : ∀ u ∈ Ici b, CMDiffAt 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)) (γ u))
    (hb : a < b) {p : M} :
    Tendsto (maximalIntegralCurve v (γ b)) atTop (𝓝 p) ↔ Tendsto γ atTop (𝓝 p) := by
  have heq := hγ.eqOn_maximalIntegralCurve_Ici_zero hv hb
  rw [tendsto_congr' (heq.eventuallyEq_of_mem (Ici_mem_atTop 0)), ← tendsto_map'_iff,
    map_add_atTop_eq]

namespace TauCeti

/-- **The maximal integral curve of a locally Lipschitz vector field is an integral curve** of
the field on the maximal interval of existence. -/
theorem isMIntegralCurveOn_maximalIntegralCurve_of_contMDiffHolder
    (hv : ContMDiffHolder I I.tangent 0 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) :
    IsMIntegralCurveOn (maximalIntegralCurve v x) v (maximalIntegralCurveInterval v x) := by
  apply IsMIntegralCurveAt.isMIntegralCurveOn
  rintro t ⟨γ, a, b, hγ, hx, h0, ht⟩
  refine (hγ.congr fun u hu ↦ ?_).isMIntegralCurveAt (Ioo_mem_nhds ht.1 ht.2)
  exact hγ.eqOn_maximalIntegralCurve_of_contMDiffHolderAt isPreconnected_Ioo
    (fun _ _ ↦ contMDiffHolder_iff.mp hv _) h0 hx
    ⟨hu, hγ.subset_maximalIntegralCurveInterval h0 hx hu⟩

end TauCeti

/-- **The maximal integral curve is an integral curve** of `v` on the maximal interval of
existence. -/
theorem isMIntegralCurveOn_maximalIntegralCurve
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) :
    IsMIntegralCurveOn (maximalIntegralCurve v x) v (maximalIntegralCurveInterval v x) :=
  TauCeti.isMIntegralCurveOn_maximalIntegralCurve_of_contMDiffHolder
    (ContMDiff.contMDiffHolder_one (k := 0) (by simpa using hv))

namespace TauCeti

/-- If the maximal interval of existence is all of `ℝ`, the maximal integral curve is a global
integral curve of `v`. -/
theorem isMIntegralCurve_maximalIntegralCurve_of_eq_univ
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    (h : maximalIntegralCurveInterval v x = univ) :
    IsMIntegralCurve (maximalIntegralCurve v x) v := by
  rw [isMIntegralCurve_iff_isMIntegralCurveOn, ← h]
  exact isMIntegralCurveOn_maximalIntegralCurve hv

end TauCeti

/-- A global integral curve is the maximal curve through its initial value if the field is C¹
at each point of the given curve. -/
theorem IsMIntegralCurve.maximalIntegralCurve_eq (hγ : IsMIntegralCurve γ v)
    (hv : ∀ u, CMDiffAt 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)) (γ u))
    (t : ℝ) : maximalIntegralCurve v (γ 0) t = γ t :=
  (hγ.isMIntegralCurveOn univ).eqOn_maximalIntegralCurve_of_contMDiffAt
    isPreconnected_univ (fun u _ ↦ hv u) (mem_univ _) rfl
    ⟨mem_univ t, by rw [hγ.maximalIntegralCurveInterval_eq_univ rfl]; exact mem_univ _⟩

variable [BoundarylessManifold I M]

/-- **A maximal integral curve has no cluster point at a finite right endpoint.** If the maximal
interval of existence is bounded above, with least upper bound `b`, then `maximalIntegralCurve v x`
does not accumulate at any point of `M` as `t → b⁻`.

The finite-endpoint extension criterion would otherwise extend the curve past `b`, and the extension
would put times beyond `b` in the maximal interval. This is the form in which metric completeness
is turned into completeness of the field: a limit of the curve at a finite endpoint is exactly what
the criterion forbids. -/
theorem not_mapClusterPt_nhdsLT_maximalIntegralCurve [CompleteSpace E]
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    (hb : IsLUB (maximalIntegralCurveInterval v x) b) (y : M) :
    ¬ MapClusterPt y (𝓝[<] b) (maximalIntegralCurve v x) := by
  obtain ⟨a, ha, hb0, hsub⟩ := exists_Ioo_subset_maximalIntegralCurveInterval_of_isLUB hb
  intro hy
  obtain ⟨c, hc, δ, hδ, hδeq⟩ :=
    ((isMIntegralCurveOn_maximalIntegralCurve hv).mono hsub).exists_gt_isMIntegralCurveOn_Ioo
      (ha.trans hb0) hv hy
  have hδ0 : δ 0 = x := by rw [hδeq ⟨ha, hb0⟩, maximalIntegralCurve_zero]
  obtain ⟨s, hs⟩ := exists_between hc
  exact absurd (hb.1 (hδ.subset_maximalIntegralCurveInterval ⟨ha, hb0.trans hc⟩ hδ0
    ⟨ha.trans (hb0.trans hs.1), hs.2⟩)) (not_le.mpr hs.1)

/-- **The escape lemma for the maximal integral curve at a finite right endpoint.** If the maximal
interval of existence is bounded above, with least upper bound `b`, the maximal integral curve
leaves every compact set as `t → b⁻`. -/
theorem eventually_notMem_nhdsLT_maximalIntegralCurve [CompleteSpace E]
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    (hb : IsLUB (maximalIntegralCurveInterval v x) b) {K : Set M} (hK : IsCompact K) :
    ∀ᶠ t in 𝓝[<] b, maximalIntegralCurve v x t ∉ K := by
  by_contra h
  rw [not_eventually] at h
  simp only [not_not] at h
  obtain ⟨z, -, hz⟩ := hK.exists_mapClusterPt_of_frequently h
  exact not_mapClusterPt_nhdsLT_maximalIntegralCurve hv hb z hz

/-- **A maximal integral curve has no cluster point at a finite left endpoint.** If the maximal
interval of existence is bounded below, with greatest lower bound `a`, then
`maximalIntegralCurve v x` does not accumulate at any point of `M` as `t → a⁺`. -/
theorem not_mapClusterPt_nhdsGT_maximalIntegralCurve [CompleteSpace E]
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    (ha : IsGLB (maximalIntegralCurveInterval v x) a) (y : M) :
    ¬ MapClusterPt y (𝓝[>] a) (maximalIntegralCurve v x) := by
  obtain ⟨b, hb, ha0, hsub⟩ := exists_Ioo_subset_maximalIntegralCurveInterval_of_isGLB ha
  intro hy
  obtain ⟨c, hc, δ, hδ, hδeq⟩ :=
    ((isMIntegralCurveOn_maximalIntegralCurve hv).mono hsub).exists_lt_isMIntegralCurveOn_Ioo
      (ha0.trans hb) hv hy
  have hδ0 : δ 0 = x := by rw [hδeq ⟨ha0, hb⟩, maximalIntegralCurve_zero]
  obtain ⟨s, hs⟩ := exists_between hc
  exact absurd (ha.1 (hδ.subset_maximalIntegralCurveInterval ⟨hc.trans ha0, hb⟩ hδ0
    ⟨hs.1, hs.2.trans (ha0.trans hb)⟩)) (not_le.mpr hs.2)

/-- **The escape lemma for the maximal integral curve at a finite left endpoint.** If the maximal
interval of existence is bounded below, with greatest lower bound `a`, the maximal integral curve
leaves every compact set as `t → a⁺`. -/
theorem eventually_notMem_nhdsGT_maximalIntegralCurve [CompleteSpace E]
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    (ha : IsGLB (maximalIntegralCurveInterval v x) a) {K : Set M} (hK : IsCompact K) :
    ∀ᶠ t in 𝓝[>] a, maximalIntegralCurve v x t ∉ K := by
  by_contra h
  rw [not_eventually] at h
  simp only [not_not] at h
  obtain ⟨z, -, hz⟩ := hK.exists_mapClusterPt_of_frequently h
  exact not_mapClusterPt_nhdsGT_maximalIntegralCurve hv ha z hz

omit [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M] in
/-- **The maximal interval of existence is all of `ℝ` once it is unbounded on both sides.** It is
an interval containing `0`, so unboundedness in both directions leaves no time out. -/
theorem maximalIntegralCurveInterval_eq_univ_of_not_bddAbove_not_bddBelow
    (hup : ¬ BddAbove (maximalIntegralCurveInterval v x))
    (hlow : ¬ BddBelow (maximalIntegralCurveInterval v x)) :
    maximalIntegralCurveInterval v x = univ := by
  exact isPreconnected_maximalIntegralCurveInterval.eq_univ_of_unbounded hlow hup

/-- **The escape criterion for a maximal integral curve, forwards in time.** If the maximal integral
curve lies in a fixed compact set at every time of `[0, c)` at which it is defined, then it is
defined at time `c`: a finite right endpoint at or before `c` is impossible, since the escape lemma
would force the curve out of the compact set just before it. -/
theorem mem_maximalIntegralCurveInterval_of_isCompact_of_mapsTo_Ico [CompleteSpace E]
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    {K : Set M} (hK : IsCompact K) {c : ℝ} (hc : 0 ≤ c)
    (hmem : MapsTo (maximalIntegralCurve v x) (maximalIntegralCurveInterval v x ∩ Ico 0 c) K) :
    c ∈ maximalIntegralCurveInterval v x := by
  have h0 := zero_mem_maximalIntegralCurveInterval (v := v) (x := x) hv.contMDiffAt
  by_contra hcI
  -- The maximal interval contains `0` but not `c ≥ 0`, so `c` bounds it above.
  have hub : c ∈ upperBounds (maximalIntegralCurveInterval v x) := fun t ht ↦ by
    by_contra hlt
    exact hcI (ordConnected_maximalIntegralCurveInterval.out h0 ht ⟨hc, (not_le.1 hlt).le⟩)
  have hlub := isLUB_csSup ⟨0, h0⟩ ⟨c, hub⟩
  obtain ⟨a, ha, hb0, hsub⟩ := exists_Ioo_subset_maximalIntegralCurveInterval_of_isLUB hlub
  obtain ⟨t, ht, htK⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT hb0)
    (eventually_notMem_nhdsLT_maximalIntegralCurve hv hlub hK)).exists
  exact htK (hmem ⟨hsub ⟨ha.trans ht.1, ht.2⟩, ht.1.le, ht.2.trans_le (csSup_le ⟨0, h0⟩ hub)⟩)

/-- **The escape criterion for a maximal integral curve, backwards in time.** If the maximal
integral curve lies in a fixed compact set at every time of `(c, 0]` at which it is defined, then it
is defined at time `c`. -/
theorem mem_maximalIntegralCurveInterval_of_isCompact_of_mapsTo_Ioc [CompleteSpace E]
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    {K : Set M} (hK : IsCompact K) {c : ℝ} (hc : c ≤ 0)
    (hmem : MapsTo (maximalIntegralCurve v x) (maximalIntegralCurveInterval v x ∩ Ioc c 0) K) :
    c ∈ maximalIntegralCurveInterval v x := by
  have h0 := zero_mem_maximalIntegralCurveInterval (v := v) (x := x) hv.contMDiffAt
  by_contra hcI
  -- The maximal interval contains `0` but not `c ≤ 0`, so `c` bounds it below.
  have hlb : c ∈ lowerBounds (maximalIntegralCurveInterval v x) := fun t ht ↦ by
    by_contra hlt
    exact hcI (ordConnected_maximalIntegralCurveInterval.out ht h0 ⟨(not_le.1 hlt).le, hc⟩)
  have hglb := isGLB_csInf ⟨0, h0⟩ ⟨c, hlb⟩
  obtain ⟨b, hb, ha0, hsub⟩ := exists_Ioo_subset_maximalIntegralCurveInterval_of_isGLB hglb
  obtain ⟨t, ht, htK⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT ha0)
    (eventually_notMem_nhdsGT_maximalIntegralCurve hv hglb hK)).exists
  exact htK (hmem ⟨hsub ⟨ht.1, ht.2.trans hb⟩, (le_csInf ⟨0, h0⟩ hlb).trans_lt ht.1, ht.2.le⟩)

/-- **A maximal integral curve whose forward part is confined to a compact set is defined for all
positive time.** This is the forward escape criterion at every time `t ≥ 0`. -/
theorem Ici_subset_maximalIntegralCurveInterval_of_isCompact_of_mapsTo [CompleteSpace E]
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    {K : Set M} (hK : IsCompact K)
    (hmem : MapsTo (maximalIntegralCurve v x) (maximalIntegralCurveInterval v x ∩ Ici 0) K) :
    Ici 0 ⊆ maximalIntegralCurveInterval v x := fun _ ht ↦
  mem_maximalIntegralCurveInterval_of_isCompact_of_mapsTo_Ico hv hK ht
    (hmem.mono_left (inter_subset_inter_right _ Ico_subset_Ici_self))

/-- **A maximal integral curve whose backward part is confined to a compact set is defined for all
negative time.** This is the backward escape criterion at every time `t ≤ 0`. -/
theorem Iic_subset_maximalIntegralCurveInterval_of_isCompact_of_mapsTo [CompleteSpace E]
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    {K : Set M} (hK : IsCompact K)
    (hmem : MapsTo (maximalIntegralCurve v x) (maximalIntegralCurveInterval v x ∩ Iic 0) K) :
    Iic 0 ⊆ maximalIntegralCurveInterval v x := fun _ ht ↦
  mem_maximalIntegralCurveInterval_of_isCompact_of_mapsTo_Ioc hv hK ht
    (hmem.mono_left (inter_subset_inter_right _ Ioc_subset_Iic_self))

namespace TauCeti

omit [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M] in
/-- **A maximal integral curve that converges to a zero of the field is defined for all positive
time.** If the maximal integral curve of `v` through `x` converges to a point `p` with `v p = 0` as
`t → ∞`, then the maximal interval of existence contains every `t ≥ 0`. -/
theorem Ici_subset_maximalIntegralCurveInterval_of_tendsto {p : M} (hvp : v p = 0)
    (hconv : Tendsto (maximalIntegralCurve v x) atTop (𝓝 p)) :
    Ici 0 ⊆ maximalIntegralCurveInterval v x := by
  have : T1Space M := I.t1Space M
  by_contra hsub
  obtain ⟨t, ht, htn⟩ := not_subset.1 hsub
  -- If the maximal interval is bounded above, the maximal integral curve is constantly `x` after
  -- that time, so its limit `p` is `x`.
  have hxp : x = p := by
    refine tendsto_const_nhds_iff.mp (hconv.congr' ?_)
    filter_upwards [eventually_ge_atTop t] with s hs
    exact maximalIntegralCurve_eq_of_not_mem fun hsm ↦
      htn (ordConnected_maximalIntegralCurveInterval.out
        (zero_mem_maximalIntegralCurveInterval_of_mem hsm) hsm ⟨ht, hs⟩)
  subst hxp
  -- The constant curve at the zero `x` of `v` is a global integral curve, so the maximal interval
  -- is all of `ℝ`, a contradiction.
  exact htn ((isMIntegralCurve_const hvp).maximalIntegralCurveInterval_eq_univ rfl ▸ mem_univ t)

end TauCeti

/-- **A maximal integral curve confined to a compact set over every bounded time interval is
defined for all time.** The compact set may grow with the length of the time interval, as for a
curve whose speed is bounded but whose position is not. Each time `t` is reached by the escape
criterion in its direction, applied to the compact set attached to the times in `[-|t|, |t|]`. -/
theorem maximalIntegralCurveInterval_eq_univ_of_forall_isCompact_mapsTo [CompleteSpace E]
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    (hK : ∀ T : ℝ, ∃ K : Set M, IsCompact K ∧
      MapsTo (maximalIntegralCurve v x) (maximalIntegralCurveInterval v x ∩ Icc (-T) T) K) :
    maximalIntegralCurveInterval v x = univ := by
  refine eq_univ_of_forall fun t ↦ ?_
  obtain ⟨K, hKc, hmem⟩ := hK |t|
  rcases le_total 0 t with ht | ht
  · exact mem_maximalIntegralCurveInterval_of_isCompact_of_mapsTo_Ico hv hKc ht
      (hmem.mono_left (inter_subset_inter_right _ fun s hs ↦
        ⟨by linarith [hs.1, abs_nonneg t], hs.2.le.trans (le_abs_self t)⟩))
  · exact mem_maximalIntegralCurveInterval_of_isCompact_of_mapsTo_Ioc hv hKc ht
      (hmem.mono_left (inter_subset_inter_right _ fun s hs ↦
        ⟨by linarith [hs.1, neg_abs_le t], by linarith [hs.2, abs_nonneg t]⟩))

/-- **A maximal integral curve confined to a compact set is defined for all time.** This is the
case of `maximalIntegralCurveInterval_eq_univ_of_forall_isCompact_mapsTo` with a constant compact
set. -/
theorem maximalIntegralCurveInterval_eq_univ_of_isCompact_of_mapsTo [CompleteSpace E]
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    {K : Set M} (hK : IsCompact K)
    (hmem : MapsTo (maximalIntegralCurve v x) (maximalIntegralCurveInterval v x) K) :
    maximalIntegralCurveInterval v x = univ :=
  maximalIntegralCurveInterval_eq_univ_of_forall_isCompact_mapsTo hv fun _ ↦
    ⟨K, hK, hmem.mono_left inter_subset_left⟩

/-- **A `C^1` vector field on a compact boundaryless manifold is complete**: its maximal integral
curve through any point is defined for all time. -/
theorem isMIntegralCurve_maximalIntegralCurve [CompactSpace M]
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) :
    IsMIntegralCurve (maximalIntegralCurve v x) v := by
  have : Nonempty M := ⟨x⟩
  have : FiniteDimensional ℝ E := FiniteDimensional.of_locallyCompact_manifold M I
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  exact TauCeti.isMIntegralCurve_maximalIntegralCurve_of_eq_univ hv
    (maximalIntegralCurveInterval_eq_univ_of_isCompact_of_mapsTo hv isCompact_univ
      (fun _ _ ↦ mem_univ _))

omit [BoundarylessManifold I M] in
/-- The maximal interval of existence is all of `ℝ` exactly when a global integral curve of `v`
passes through `x` at time `0`. This is the form in which completeness of the field at a point is
stated. -/
theorem maximalIntegralCurveInterval_eq_univ_iff
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) :
    maximalIntegralCurveInterval v x = univ ↔ ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v := by
  refine ⟨fun h ↦ ⟨maximalIntegralCurve v x, maximalIntegralCurve_zero,
    TauCeti.isMIntegralCurve_maximalIntegralCurve_of_eq_univ hv h⟩,
    fun ⟨γ, hx, hγ⟩ ↦ hγ.maximalIntegralCurveInterval_eq_univ hx⟩
