/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Topology.Maps.Proper.Basic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
public import TauCeti.Geometry.Manifold.Morse.Index
public import TauCeti.Geometry.Manifold.RegularValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Analysis.Calculus.Deriv.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Sum
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.RegularValue.Open
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Dual
import TauCeti.Topology.Maps.Proper.LocallyCompact
import TauCeti.Topology.Order.OrderClosed

/-!
# The critical set of a real function on a manifold

The critical set `TauCeti.criticalPoints I f` of a function `f : M → ℝ` is the zero locus of its
vector-valued manifold derivative `mvfderiv I f`, equivalently of `mfderiv I 𝓘(ℝ) f`. On a
boundaryless manifold it is also the set of points `x` at which the coordinate expression of `f`
in the preferred extended chart at `x` has zero Fréchet derivative. That is the criticality test
built into `TauCeti.IsMorseOn`, so a Morse function is exactly a smooth function all of whose
critical points are nondegenerate.

Interior local extrema are critical points, and a function has zero derivative where it is not
differentiable, so every function on a nonempty compact boundaryless manifold has a critical point,
and so does each nonempty compact sublevel of a continuous function. At a boundary point a local
minimum need not be critical, but there is one tangent vector on which the differential at every
regular local minimum is positive, so a nonnegative combination of functions with a regular local
minimum there is regular there too. The critical set of a `C¹`
function is closed, and a nondegenerate critical point is isolated in it, so a Morse function has
finitely many critical points in every compact set; for a proper function bounded below, this
applies to every sublevel set.

Restricting `f` to an open subset `U` keeps exactly the critical points lying in `U`, and the
critical points of a function on a disjoint union `M ⊕ M'` are those of its restrictions to `M` and
`M'`. In dimension zero every point is critical, and every point is a critical point of a constant
function; on a nonempty manifold a constant function is Morse exactly in dimension zero. Replacing
a Morse function `f` by `-f` preserves the critical set and exchanges indices `j` and `dim M - j`.

For critical points in compact bands and critical-band cuts see
`TauCeti.Geometry.Manifold.Morse.CriticalPoints.Band`; for counting critical points in total and by
Morse index see `TauCeti.Geometry.Manifold.Morse.CriticalPoints.Count`.

## Main declarations

* `TauCeti.criticalPoints`: the critical set, with `TauCeti.mem_criticalPoints_iff_mfderiv_eq_zero`,
  on boundaryless manifolds `TauCeti.mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero`,
  on a normed space `TauCeti.mem_criticalPoints_iff_fderiv_eq_zero`, and on the real line
  `TauCeti.mem_criticalPoints_iff_deriv_eq_zero`.
* `TauCeti.criticalPointsIn I f W`: the critical points of `f` in a set `W`, as a set of critical
  points of `f`.
* `TauCeti.mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero_of_mem_source` and
  `TauCeti.criticalPoints_inter_extChartAt_source_inter_preimage`: on a boundaryless `C¹`
  manifold, critical points anywhere in the source of a chart are read in that chart.
* `TauCeti.mfderiv_ne_zero_of_apply_eq`: on levels none of which is a critical value, no point is
  critical.
* `TauCeti.criticalPoints_const`: every point is a critical point of a constant function.
* `TauCeti.isMorse_const_iff`: on a nonempty manifold a constant function is Morse exactly in
  dimension zero.
* `TauCeti.criticalPoints_pow`: the only critical point of `y ↦ yᵐ` on the real line, `m ≥ 2`,
  is `0`.
* `TauCeti.isMorseOn_iff_criticalPoints`: Morse functions in terms of the critical set. At
  interior points this needs no boundaryless hypothesis
  (`TauCeti.mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero_of_isInteriorPoint`,
  `TauCeti.isMorseOn_iff_criticalPoints_of_subset_interior`).
* `TauCeti.criticalPoints_comp_subtypeVal`: the critical points of the restriction of `f` to an
  open submanifold `U` are those of `f` in `U`.
* `TauCeti.criticalPoints_sumElim`: on a disjoint union `M ⊕ M'` the critical points are those of
  the two summands together.
* `TauCeti.mfderiv_eq_zero_of_nonneg_of_eq_zero`: the differential of a nonnegative function
  vanishes at its interior zeros.
* `IsLocalExtr.mem_criticalPoints`, `TauCeti.IsRegularPoint.not_isLocalExtr`,
  `TauCeti.IsRegularPoint.not_isLocalMax`, `TauCeti.IsRegularPoint.not_isLocalMin`,
  `TauCeti.criticalPoints_nonempty` and `TauCeti.exists_mem_criticalPoints_of_isCompact_sublevel`:
  Fermat's theorem on a manifold, exclusion of interior local extrema at regular points, and the
  existence of critical points on compact manifolds and in compact sublevels.
* `TauCeti.exists_forall_isLocalMin_mvfderiv_pos`: at every point there is a tangent vector on
  which the differential at every regular local minimum is positive.
* `TauCeti.notMem_criticalPoints_smul_add_smul_of_isLocalMin`: a nonnegative combination of two
  functions with a regular local minimum at `x` has no critical point at `x`.
* `IsMinOn.eq_of_le_of_two_criticalPoints` and `IsMaxOn.eq_of_le_of_two_criticalPoints`: when a
  function has only two critical points with distinct values, its minimum and maximum are unique.
* `TauCeti.finiteDimensional_of_isCompact_sublevel`: a nonempty compact sublevel of a regular
  value forces the model space to be finite dimensional.
* `TauCeti.isClosed_criticalPoints` and
  `TauCeti.IsManifoldNondegenerateCriticalPoint.eventually_notMem_criticalPoints`: the critical
  set of a `C¹` function is closed, and nondegenerate critical points are isolated in it.
* `TauCeti.IsManifoldNondegenerateCriticalPoint.exists_isCompact_criticalPoints_inter_subset`: on a
  locally compact manifold, a nondegenerate critical point has a compact neighbourhood containing no
  other critical point.
* `TauCeti.eventually_isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints`: near a
  regular point or a nondegenerate critical point of a function which is `C¹` there, every
  critical point is nondegenerate.
* `TauCeti.IsMorseOn.exists_isOpen_superset`: on a boundaryless manifold, a function which is
  smooth near a set and Morse on it is Morse on an open neighbourhood of it.
* `TauCeti.IsMorse.eventually_eq_of_mem_criticalPoints`: the critical points of a Morse function
  are isolated.
* `TauCeti.finite_criticalPoints_inter_of_forall_isManifoldNondegenerateCriticalPoint`: a `C¹`
  function has finitely many critical points in a compact set where they are all nondegenerate.
* `TauCeti.IsMorse.finite_criticalPoints_inter` and
  `TauCeti.IsMorse.finite_criticalPoints_inter_preimage_Iic`: finiteness on compact sets and on
  sublevel sets of proper functions bounded below.
* `TauCeti.IsMorseOn.finite_criticalPoints_of_subset`: on a compact manifold, a `C¹` function
  which is Morse on a set containing all its critical points has finitely many of them.
* `TauCeti.IsMorse.finite_setOf_mfderiv_eq_zero`: on a compact manifold, the zeros of the
  manifold derivative of a Morse function are finite.
* `TauCeti.IsMorse.exists_countable_dense_forall_apply_notMem`: on a compact manifold, a Morse
  function has a countable dense set of levels containing no critical point.
* `TauCeti.IsMorse.exists_lt_lt_forall_mem_Ioo`: on a compact manifold, for `a < b` there are
  levels `a < c₂ < c₁ < b` such that every critical value strictly between `a` and `b` lies
  strictly between `c₂` and `c₁`.
* `TauCeti.IsMorse.exists_lt_forall_mem_Ioo_of_Ioo_subset_closure_range`: the same with the two
  levels taken from a family of levels dense in `(a, b)`.
* `TauCeti.IsMorse.exists_lt_forall_lt` and `TauCeti.IsMorse.exists_gt_forall_gt`: on a compact
  manifold, below (respectively above) any value there is a level separating it from the critical
  values below (respectively above) it.
* `TauCeti.IsMorse.exists_mem_preimage_Iio_forall_lt_of_subset_closure_range` and
  `TauCeti.IsMorse.exists_mem_preimage_Ioi_forall_gt_of_subset_closure_range`: the same with the
  level taken from a family of levels dense below (respectively above) the value.
* `TauCeti.IsMorse.exists_mem_preimage_neg_Iio_forall_gt_of_subset_closure_range`: the level
  above the value, indexed by the levels of the negated family below the negated value.
* `TauCeti.forall_manifoldMorseIndex_ne_add_one_of_even`: if every critical point has even index,
  no two critical points have indices differing by one.
* `TauCeti.IsMorse.natCast_manifoldMorseIndex_neg_eq_neg_add_finrank`: the Morse index of `-f` is
  the dimension minus the Morse index of `f`.
* `TauCeti.IsMorse.criticalPointsIndexNegEquiv`: the critical points of `-f` of index `j` are those
  of `f` of index `dim M - j`.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963, §2.
-/

public section

open Function Set Filter Topology
open TopologicalSpace (Opens)
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {f : M → ℝ} {s : Set M} {x : M}

variable (I) in
/-- The **critical set** of a real-valued function on a manifold: the points where its manifold
derivative vanishes. No regularity is assumed; at a point where `f` is not differentiable the
manifold derivative is zero by convention, so such a point is critical. -/
def criticalPoints (f : M → ℝ) : Set M := {x | mvfderiv I f x = 0}

/-- A point is critical when the vector-valued manifold derivative vanishes there. -/
@[simp]
theorem mem_criticalPoints : x ∈ criticalPoints I f ↔ mvfderiv I f x = 0 := Iff.rfl

variable (I) in
/-- The critical points of `f` lying in a set `W`, as a set of critical points of `f`. -/
abbrev criticalPointsIn (f : M → ℝ) (W : Set M) : Set (criticalPoints I f) :=
  {x | (x : M) ∈ W}

/-- A critical point of `f` belongs to `criticalPointsIn I f W` exactly when it lies in `W`. -/
@[simp]
theorem mem_criticalPointsIn {W : Set M} {x : criticalPoints I f} :
    x ∈ criticalPointsIn I f W ↔ (x : M) ∈ W := Iff.rfl

/-- Whether `x` is a critical point of `f` depends only on the germ of `f` at `x`. -/
theorem _root_.Filter.EventuallyEq.mem_criticalPoints_iff {f₁ f₂ : M → ℝ}
    (h : f₁ =ᶠ[𝓝 x] f₂) : x ∈ criticalPoints I f₁ ↔ x ∈ criticalPoints I f₂ := by
  rw [mem_criticalPoints, mem_criticalPoints, h.mvfderiv_eq]

/-- A point is critical exactly when the manifold derivative `mfderiv I 𝓘(ℝ) f` vanishes there. -/
theorem mem_criticalPoints_iff_mfderiv_eq_zero :
    x ∈ criticalPoints I f ↔ mfderiv I 𝓘(ℝ) f x = 0 := mvfderiv_eq_zero_iff

/-- On levels `c i` none of which is a critical value, no point is critical: the regularity
hypothesis of `IsAdaptedPseudoGradient.IsMorseSmale.closure_morseTrajectoryRecords`. -/
theorem mfderiv_ne_zero_of_apply_eq {ι : Type*} {c : ι → ℝ}
    (hc : ∀ i (q : criticalPoints I f), c i ≠ f q) : ∀ i y, f y = c i → mfderiv I 𝓘(ℝ) f y ≠ 0 :=
  fun i y hy hyc ↦ hc i ⟨y, mem_criticalPoints_iff_mfderiv_eq_zero.2 hyc⟩ hy.symm

/-- On a normed space with its trivial model, a point is critical exactly when the Fréchet
derivative vanishes there. -/
theorem mem_criticalPoints_iff_fderiv_eq_zero {f : E → ℝ} {x : E} :
    x ∈ criticalPoints 𝓘(ℝ, E) f ↔ fderiv ℝ f x = 0 := by
  rw [mem_criticalPoints, mvfderiv_eq_fderiv]
  -- `NormedSpace.fromTangentSpace x` is the identity of `E`, read on the tangent space.
  exact Iff.rfl

/-- On the real line, a point is critical exactly when the derivative vanishes there. -/
theorem mem_criticalPoints_iff_deriv_eq_zero {f : ℝ → ℝ} {x : ℝ} :
    x ∈ criticalPoints 𝓘(ℝ, ℝ) f ↔ deriv f x = 0 := by
  rw [mem_criticalPoints_iff_fderiv_eq_zero, fderiv_eq_zero_iff_deriv_eq_zero]

/-- On the real line, the only critical point of `y ↦ y ^ m` with `m ≥ 2` is `0`. -/
theorem criticalPoints_pow {m : ℕ} (hm : 2 ≤ m) :
    criticalPoints 𝓘(ℝ, ℝ) (fun y : ℝ ↦ y ^ m) = {0} := by
  ext y
  rw [mem_criticalPoints_iff_deriv_eq_zero, deriv_pow_field, mem_singleton_iff]
  simp [show m ≠ 0 by omega, show m - 1 ≠ 0 by omega]

/-- The critical set is the zero locus of the manifold derivative `mfderiv I 𝓘(ℝ) f`. -/
theorem criticalPoints_eq_setOf_mfderiv_eq_zero :
    criticalPoints I f = {x | mfderiv I 𝓘(ℝ) f x = 0} :=
  Set.ext fun _ ↦ mem_criticalPoints_iff_mfderiv_eq_zero

/-- A point is regular for a real-valued function exactly when it is not critical. -/
theorem isRegularPoint_iff_notMem_criticalPoints :
    IsRegularPoint I 𝓘(ℝ) f x ↔ x ∉ criticalPoints I f := by
  rw [isRegularPoint_iff_mvfderiv_ne_zero, mem_criticalPoints]

/-- A scalar value is regular exactly when it is not the value of a critical point. -/
theorem isRegularValue_iff_notMem_image_criticalPoints {c : ℝ} :
    IsRegularValue I 𝓘(ℝ) f c ↔ c ∉ f '' criticalPoints I f := by
  simp only [isRegularValue_iff, isRegularPoint_iff_notMem_criticalPoints, mem_image,
    not_exists, not_and]
  tauto

/-- Every point is a critical point of a constant function. -/
@[simp]
theorem criticalPoints_const (c : ℝ) : criticalPoints I (fun _ : M ↦ c) = univ :=
  eq_univ_of_forall fun _ ↦ mem_criticalPoints.2 (mvfderiv_const c)

/-- On a manifold modelled on a zero-dimensional space every point is critical. -/
@[simp]
theorem criticalPoints_eq_univ_of_subsingleton [Subsingleton E] : criticalPoints I f = univ :=
  -- The derivative at `x` is a linear form on the tangent space, which is the zero space.
  eq_univ_of_forall fun _ ↦ Subsingleton.elim _ _

/-- **A constant function is Morse only in dimension zero.** On a nonempty manifold every point is
a critical point of a constant function, and its Hessian vanishes, which is invertible only on the
zero space. So the constant function is Morse exactly when the model space is zero-dimensional,
although on a locally connected boundaryless manifold it is Morse–Bott
(`TauCeti.isMorseBottFamily_ofOpens_const`). -/
theorem isMorse_const_iff [Nonempty M] (c : ℝ) : IsMorse I (fun _ : M ↦ c) ↔ Subsingleton E := by
  refine ⟨fun h ↦ ?_, fun _ ↦ isMorse_of_subsingleton⟩
  obtain ⟨x⟩ := ‹Nonempty M›
  -- In the chart at `x` the function is still constant, so its second derivative is `0`.
  have hc : (fun _ : M ↦ c) ∘ (extChartAt I x).symm = fun _ ↦ c := rfl
  have hx := (isMorse_iff.1 h).2 x (by rw [hc, fderiv_const_apply])
  rw [isManifoldNondegenerateCriticalPoint_iff, hc] at hx
  -- The second derivative is `0`, which is invertible only between zero spaces.
  exact (ContinuousLinearMap.isInvertible_zero_iff (R := ℝ).1 (by simpa using hx.isInvertible)).1

/-- A function and its negation have the same critical points. -/
@[simp]
theorem criticalPoints_neg : criticalPoints I (-f) = criticalPoints I f := by
  ext x
  rw [mem_criticalPoints, mem_criticalPoints, mvfderiv_neg, neg_eq_zero]

/-- The functions `c - f` and `f` have the same critical points. -/
@[simp]
theorem criticalPoints_const_sub (c : ℝ) (f : M → ℝ) :
    criticalPoints I (fun x ↦ c - f x) = criticalPoints I f := by
  ext x
  simp only [mem_criticalPoints, sub_eq_add_neg, TauCeti.mvfderiv_const_add,
    mvfderiv_fun_neg, neg_eq_zero]

/-! ### Composition with a local diffeomorphism -/

section LocalDiffeomorph

variable {F G M' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [TopologicalSpace M'] [ChartedSpace G M'] {n : WithTop ℕ∞}
  {π : M → M'}

/-- **Criticality under a local diffeomorphism.** If `π` is a `C^n` local diffeomorphism at `x`
with `1 ≤ n`, then `x` is a critical point of `f ∘ π` exactly when `π x` is a critical point of
`f`. -/
theorem _root_.IsLocalDiffeomorphAt.mem_criticalPoints_comp_iff
    (hπ : IsLocalDiffeomorphAt I J n π x) (hn : 1 ≤ n) {f : M' → ℝ} :
    x ∈ criticalPoints I (f ∘ π) ↔ π x ∈ criticalPoints J f := by
  have hn0 : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  simp only [mem_criticalPoints_iff_mfderiv_eq_zero]
  by_cases hf : MDifferentiableAt J 𝓘(ℝ) f (π x)
  · -- The differential of `π` at `x` is invertible, so it can be cancelled in the chain rule.
    rw [mfderiv_comp x hf (hπ.mdifferentiableAt hn0)]
    refine ⟨fun h ↦ ContinuousLinearMap.ext fun v ↦ ?_,
      fun h ↦ by rw [h, ContinuousLinearMap.zero_comp]⟩
    have := congr($h ((hπ.mfderivToContinuousLinearEquiv hn0).symm v))
    rwa [ContinuousLinearMap.comp_apply, ← hπ.mfderivToContinuousLinearEquiv_coe hn0,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] at this
  -- Near `π x`, `f` is `f ∘ π` after a local inverse of `π`, so `f ∘ π` is not differentiable at
  -- `x` either, and both derivatives vanish by convention.
  have hfπ : ¬MDifferentiableAt I 𝓘(ℝ) (f ∘ π) x := (hπ.mdifferentiableAt_comp_iff hn0).not.mpr hf
  simp only [mfderiv_zero_of_not_mdifferentiableAt hf, mfderiv_zero_of_not_mdifferentiableAt hfπ]

end LocalDiffeomorph

/-! ### Restriction to an open submanifold -/

/-- A point of an open submanifold `U` is a critical point of the restriction of `f` to `U` exactly
when it is a critical point of `f`. -/
theorem mem_criticalPoints_comp_subtypeVal {U : Opens M} {x : U} :
    x ∈ criticalPoints I (f ∘ Subtype.val : U → ℝ) ↔ (x : M) ∈ criticalPoints I f :=
  (isLocalDiffeomorph_subtype_val (I := I) (n := 1) x).mem_criticalPoints_comp_iff le_rfl

/-- The critical points of the restriction of `f` to an open submanifold `U` are the critical
points of `f` lying in `U`. -/
@[simp]
theorem criticalPoints_comp_subtypeVal {U : Opens M} :
    criticalPoints I (f ∘ Subtype.val : U → ℝ) = Subtype.val ⁻¹' criticalPoints I f :=
  Set.ext fun _ ↦ mem_criticalPoints_comp_subtypeVal

/-! ### Disjoint unions -/

section Sum

variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] {g : M' → ℝ}

/-- The critical points of a function on a disjoint union `M ⊕ M'` are the critical points of its
restrictions to the two summands. -/
@[simp]
theorem criticalPoints_sumElim :
    criticalPoints I (Sum.elim f g) =
      Sum.inl '' criticalPoints I f ∪ Sum.inr '' criticalPoints I g := by
  ext (x | x)
  · rw [← (isLocalDiffeomorph_sumInl (I := I) (n := 1) (M' := M') x).mem_criticalPoints_comp_iff
      le_rfl, Sum.elim_comp_inl]
    simp
  · rw [← (isLocalDiffeomorph_sumInr (I := I) (n := 1) (M := M) x).mem_criticalPoints_comp_iff
      le_rfl, Sum.elim_comp_inr]
    simp

end Sum

/-! ### Critical points read in the preferred chart -/

section Chart

variable [IsManifold I 1 M]

/-- In the source of the preferred extended chart at `x`, critical points of `f` are the points
whose chart images are critical points of the coordinate expression of `f`, wherever that
coordinate expression is differentiable. -/
private theorem mem_criticalPoints_iff_of_mem_extChartAt_source {y : M}
    (hy : y ∈ (extChartAt I x).source)
    (hg : DifferentiableAt ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x y)) :
    y ∈ criticalPoints I f ↔ fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x y) = 0 :=
  mem_criticalPoints_iff_mfderiv_eq_zero.trans
    (mfderiv_eq_zero_iff_fderiv_comp_extChartAt_symm_eq_zero hy hg)

/-- **A nondegenerate critical point is isolated** among the critical points of `f`. -/
theorem IsManifoldNondegenerateCriticalPoint.eventually_notMem_criticalPoints
    (h : IsManifoldNondegenerateCriticalPoint I f x) : ∀ᶠ y in 𝓝[≠] x, y ∉ criticalPoints I f := by
  set ψ := extChartAt I x
  have h' := (isManifoldNondegenerateCriticalPoint_iff I).1 h
  -- The chart is injective near `x`, so it sends punctured neighbourhoods of `x` into punctured
  -- neighbourhoods of `ψ x`, where the coordinate expression has nonzero derivative.
  have hsource : ψ.source ∈ 𝓝[≠] x := nhdsWithin_le_nhds (extChartAt_source_mem_nhds x)
  have htend : Tendsto ψ (𝓝[≠] x) (𝓝[≠] (ψ x)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuousAt_extChartAt x).tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [hsource, self_mem_nhdsWithin] with y hy hyx
    exact mem_compl_singleton_iff.2 fun hψ ↦ hyx (ψ.injOn hy (mem_extChartAt_source x) hψ)
  have hdiff : ∀ᶠ v in 𝓝[≠] (ψ x), DifferentiableAt ℝ (f ∘ ψ.symm) v :=
    nhdsWithin_le_nhds ((h'.contDiffAt.eventually (by simp)).mono fun v hv ↦
      hv.differentiableAt (by simp))
  filter_upwards [htend.eventually h'.eventually_fderiv_ne_zero, htend.eventually hdiff,
    hsource] with y hy0 hyd hy
  rwa [mem_criticalPoints_iff_of_mem_extChartAt_source hy hyd]

/-- On a locally compact manifold, a nondegenerate critical point has a compact neighbourhood
containing no other critical point. -/
theorem IsManifoldNondegenerateCriticalPoint.exists_isCompact_criticalPoints_inter_subset
    [LocallyCompactSpace M] (h : IsManifoldNondegenerateCriticalPoint I f x) :
    ∃ N ∈ 𝓝 x, IsCompact N ∧ criticalPoints I f ∩ N ⊆ {x} := by
  obtain ⟨N, hN, hNs, hNc⟩ :=
    local_compact_nhds (eventually_nhdsWithin_iff.1 h.eventually_notMem_criticalPoints)
  exact ⟨N, hN, hNc, fun y hy ↦ by_contra fun hne ↦ hNs hy.2 hne hy.1⟩

end Chart

/-- Where the coordinate expression of `f` in the preferred extended chart at `x` is differentiable,
`x` is a critical point exactly when that expression has zero Fréchet derivative. No boundary
hypothesis is needed: `range I` is uniquely differentiable, so the derivative within it is the
Fréchet derivative. -/
theorem mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero_of_differentiableAt
    (hg : DifferentiableAt ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x)) :
    x ∈ criticalPoints I f ↔ fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x) = 0 := by
  have hf : MDifferentiableAt I 𝓘(ℝ) f x := by
    rw [mdifferentiableAt_iff]
    refine ⟨(hg.continuousAt.comp (continuousAt_extChartAt x)).congr
      (comp_extChartAt_symm_comp_extChartAt_eventuallyEq f x), ?_⟩
    simpa only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.id_comp] using hg.differentiableWithinAt
  have hu : UniqueDiffWithinAt ℝ (range I) (extChartAt I x x) :=
    I.uniqueDiffOn _ (extChartAt_target_subset_range x (mem_extChartAt_target x))
  rw [mem_criticalPoints, hf.mvfderiv]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.id_comp]
  rw [hg.fderivWithin hu]
  -- The two sides differ only in reading the zero map on the tangent space or on `E`.
  exact Iff.rfl

/-- At an interior point `x`, `x` is a critical point of `f` exactly when the coordinate expression
of `f` in the preferred extended chart at `x` has zero Fréchet derivative there. No regularity of
`f` is needed: `range I` is a neighbourhood of the chart image of `x`, so where that expression is
not differentiable, `f` is not differentiable at `x` either. -/
theorem mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero_of_isInteriorPoint
    (hx : I.IsInteriorPoint x) :
    x ∈ criticalPoints I f ↔ fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x) = 0 := by
  by_cases hg : DifferentiableAt ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x)
  · exact mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero_of_differentiableAt hg
  refine iff_of_true (mem_criticalPoints_iff_mfderiv_eq_zero.2
    (mfderiv_zero_of_not_mdifferentiableAt fun hf ↦ hg ?_)) (fderiv_zero_of_not_differentiableAt hg)
  -- At an interior point the derivative within the model range is the Fréchet derivative.
  have hd := ((mdifferentiableAt_iff f x).mp hf).2
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.id_comp] at hd
  exact hd.differentiableAt (range_mem_nhds_isInteriorPoint hx)

/-- At a critical point, the coordinate expression of `f` in the preferred extended chart has zero
Fréchet derivative. No boundary hypothesis is needed: where the expression is not differentiable
the Fréchet derivative is zero by convention. -/
theorem fderiv_comp_extChartAt_symm_eq_zero_of_mem_criticalPoints (hx : x ∈ criticalPoints I f) :
    fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x) = 0 := by
  by_cases hg : DifferentiableAt ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x)
  · exact (mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero_of_differentiableAt hg).1 hx
  · exact fderiv_zero_of_not_differentiableAt hg

/-- **Fermat's theorem on a manifold.** An interior local extremum is a critical point.
No differentiability or atlas regularity assumption is required. -/
theorem _root_.IsLocalExtr.mem_criticalPoints (h : IsLocalExtr f x) (hx : I.IsInteriorPoint x) :
    x ∈ criticalPoints I f :=
  (mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero_of_isInteriorPoint hx).2
    (h.comp_extChartAt_symm (I := I)).fderiv_eq_zero

/-- An interior local minimum is a critical point. -/
theorem _root_.IsLocalMin.mem_criticalPoints (h : IsLocalMin f x) (hx : I.IsInteriorPoint x) :
    x ∈ criticalPoints I f := IsLocalExtr.mem_criticalPoints (IsMinFilter.isExtrFilter h) hx

/-- An interior local maximum is a critical point. -/
theorem _root_.IsLocalMax.mem_criticalPoints (h : IsLocalMax f x) (hx : I.IsInteriorPoint x) :
    x ∈ criticalPoints I f := IsLocalExtr.mem_criticalPoints (IsMaxFilter.isExtrFilter h) hx

/-- An interior regular point of `f : M → ℝ` is not a local extremum of `f`. -/
theorem IsRegularPoint.not_isLocalExtr (hx : IsRegularPoint I 𝓘(ℝ) f x)
    (hxI : I.IsInteriorPoint x) : ¬ IsLocalExtr f x :=
  fun hex ↦ isRegularPoint_iff_notMem_criticalPoints.1 hx (hex.mem_criticalPoints hxI)

/-- An interior regular point of `f : M → ℝ` is not a local maximum of `f`. -/
theorem IsRegularPoint.not_isLocalMax (hx : IsRegularPoint I 𝓘(ℝ) f x)
    (hxI : I.IsInteriorPoint x) : ¬ IsLocalMax f x :=
  fun hmax ↦ hx.not_isLocalExtr hxI (.inr hmax)

/-- An interior regular point of `f : M → ℝ` is not a local minimum of `f`. -/
theorem IsRegularPoint.not_isLocalMin (hx : IsRegularPoint I 𝓘(ℝ) f x)
    (hxI : I.IsInteriorPoint x) : ¬ IsLocalMin f x :=
  fun hmin ↦ hx.not_isLocalExtr hxI (.inl hmin)

/-- At an interior zero of a nonnegative function, the differential vanishes: the zero is a
minimum. -/
theorem mfderiv_eq_zero_of_nonneg_of_eq_zero (hf : ∀ y, 0 ≤ f y) (hfx : f x = 0)
    (hx : I.IsInteriorPoint x) : mfderiv I 𝓘(ℝ) f x = 0 :=
  mem_criticalPoints_iff_mfderiv_eq_zero.1 <|
    IsLocalMin.mem_criticalPoints (Filter.Eventually.of_forall fun y ↦ hfx ▸ hf y) hx

/-- A nondegenerate critical point is a critical point. -/
theorem IsManifoldNondegenerateCriticalPoint.mem_criticalPoints
    (h : IsManifoldNondegenerateCriticalPoint I f x) : x ∈ criticalPoints I f :=
  let h' := (isManifoldNondegenerateCriticalPoint_iff I).1 h
  (mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero_of_differentiableAt
    (h'.contDiffAt.differentiableAt (by simp))).2 h'.fderiv_eq_zero

/-- Every critical point in `s` of a function which is Morse on `s` is nondegenerate. -/
theorem IsMorseOn.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
    (h : IsMorseOn I f s) (hs : x ∈ s) (hx : x ∈ criticalPoints I f) :
    IsManifoldNondegenerateCriticalPoint I f x :=
  (isMorseOn_iff.1 h).2 x hs (fderiv_comp_extChartAt_symm_eq_zero_of_mem_criticalPoints hx)

/-- On a set `s` of interior points, a function is Morse exactly when it is smooth on `s` and each
of its critical points in `s` is nondegenerate. -/
theorem isMorseOn_iff_criticalPoints_of_subset_interior (hs : s ⊆ I.interior M) :
    IsMorseOn I f s ↔
      ContMDiffOn I 𝓘(ℝ) ∞ f s ∧
        ∀ x ∈ s, x ∈ criticalPoints I f → IsManifoldNondegenerateCriticalPoint I f x := by
  rw [isMorseOn_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun x hx ↦ ?_
  rw [mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero_of_isInteriorPoint (hs hx)]

/-- Every critical point of a Morse function is nondegenerate. -/
theorem IsMorse.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints (h : IsMorse I f)
    (hx : x ∈ criticalPoints I f) : IsManifoldNondegenerateCriticalPoint I f x :=
  (isMorseOn_univ.2 h).isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints (mem_univ x) hx

/-- An extremum of `f` on a neighbourhood of an interior point `x` is a critical point. -/
theorem _root_.IsExtrOn.mem_criticalPoints {s : Set M} (h : IsExtrOn f s x)
    (hx : I.IsInteriorPoint x) (hs : s ∈ 𝓝 x := by simp) : x ∈ criticalPoints I f :=
  (h.isLocalExtr hs).mem_criticalPoints hx

/-- A minimum of `f` on a neighbourhood of an interior point `x` is a critical point. -/
theorem _root_.IsMinOn.mem_criticalPoints {s : Set M} (h : IsMinOn f s x)
    (hx : I.IsInteriorPoint x) (hs : s ∈ 𝓝 x := by simp) : x ∈ criticalPoints I f :=
  h.isExtrOn.mem_criticalPoints hx hs

/-- A maximum of `f` on a neighbourhood of an interior point `x` is a critical point. -/
theorem _root_.IsMaxOn.mem_criticalPoints {s : Set M} (h : IsMaxOn f s x)
    (hx : I.IsInteriorPoint x) (hs : s ∈ 𝓝 x := by simp) : x ∈ criticalPoints I f :=
  h.isExtrOn.mem_criticalPoints hx hs

/-! ### Local minima at boundary points -/

/-- **A common inward vector at local minima.** At every point `x` there is a tangent vector `v`
on which the differential of every function with a local minimum at `x` and no critical point
there is positive. At an interior point the statement is vacuous, a local minimum there being a
critical point; it has content at boundary points. The model range need only be convex with
nonempty interior, as it is for every real model with corners; for the half-space model,
`TauCeti.exists_pos_mvfderiv_eq_smul_chartAt_of_isLocalMin` identifies the differential itself up
to a positive factor. -/
theorem exists_forall_isLocalMin_mvfderiv_pos (x : M) :
    ∃ v : TangentSpace I x, ∀ f : M → ℝ, IsLocalMin f x → x ∉ criticalPoints I f →
      0 < mvfderiv I f x v := by
  obtain ⟨z, hz⟩ := I.nonempty_interior
  set y := extChartAt I x x
  have hy : y ∈ range I := extChartAt_target_subset_range x (mem_extChartAt_target x)
  refine ⟨z - y, fun f hmin hcrit ↦ ?_⟩
  have hf : MDifferentiableAt I 𝓘(ℝ) f x := by
    by_contra h
    exact hcrit (mem_criticalPoints_iff_mfderiv_eq_zero.2 (mfderiv_zero_of_not_mdifferentiableAt h))
  -- In the chart, the differential is the derivative within the model range.
  set L : E →L[ℝ] ℝ := fderivWithin ℝ (f ∘ (extChartAt I x).symm) (range I) y
  have hL : mvfderiv I f x = L := mvfderiv_eq_fderivWithin_range hf
  -- The zero map on the tangent space at `x` is the zero map on `E`.
  have hL0 : L ≠ 0 := fun h ↦ hcrit (mem_criticalPoints.2 (hL.trans h))
  -- The model range is convex, so a local minimum makes `L` nonnegative on its directions.
  have hnonneg : ∀ w ∈ range I, 0 ≤ L (w - y) := fun w hw ↦
    (hmin.comp_extChartAt_symm (I := I)).isLocalMinOn (range I) |>.fderivWithin_nonneg <|
      mem_posTangentConeAt_of_segment_subset <| by
        rw [add_sub_cancel]
        exact I.convex_range.segment_subset hy hw
  -- If `L` vanished on `z - y`, it would have a local minimum at the interior point `z`.
  have hpos : 0 < L (z - y) := by
    by_contra! hle
    have hzmin : IsLocalMin (L : E → ℝ) z := by
      filter_upwards [isOpen_interior.mem_nhds hz] with w hw
      have := hnonneg w (interior_subset hw)
      rw [L.map_sub] at this hle
      linarith
    exact hL0 (hzmin.hasFDerivAt_eq_zero L.hasFDerivAt)
  rw [hL]
  exact hpos

/-- A nonnegative combination `a f + b g`, not both coefficients zero, of two functions with a
local minimum at `x` and no critical point there has no critical point at `x`. -/
theorem notMem_criticalPoints_smul_add_smul_of_isLocalMin {g : M → ℝ} {a b : ℝ}
    (hf : IsLocalMin f x) (hg : IsLocalMin g x) (hfx : x ∉ criticalPoints I f)
    (hgx : x ∉ criticalPoints I g) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
    x ∉ criticalPoints I (a • f + b • g) := by
  obtain ⟨v, hv⟩ := exists_forall_isLocalMin_mvfderiv_pos (I := I) x
  have hfv := hv f hf hfx
  have hgv := hv g hg hgx
  rw [mem_criticalPoints,
    mvfderiv_add ((mdifferentiableAt_of_mvfderiv_apply_ne_zero hfv.ne').const_smul a)
      ((mdifferentiableAt_of_mvfderiv_apply_ne_zero hgv.ne').const_smul b),
    mvfderiv_const_smul_field, mvfderiv_const_smul_field]
  intro h0
  have h0v := congr($h0 v)
  simp only [add_apply, smul_apply, smul_eq_mul, zero_apply] at h0v
  rcases ha.eq_or_lt with rfl | ha
  · nlinarith
  · nlinarith [mul_nonneg hb hgv.le]

section Boundaryless

variable [I.Boundaryless]

/-- On a boundaryless manifold, `x` is a critical point of `f` exactly when the coordinate
expression of `f` in the preferred extended chart at `x` has zero Fréchet derivative there. No
regularity of `f` is needed: where `f` is not differentiable, neither derivative is. -/
theorem mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero :
    x ∈ criticalPoints I f ↔ fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x) = 0 :=
  mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero_of_isInteriorPoint
    BoundarylessManifold.isInteriorPoint

/-- On a boundaryless `C¹` manifold, a point `y` of the source of the extended chart at `x` is a
critical point of `f` exactly when the coordinate expression of `f` in that chart has zero Fréchet
derivative at the chart image of `y`. No regularity of `f` is needed. This is the `criticalPoints`
form of `TauCeti.mvfderiv_eq_zero_iff_fderiv_comp_extChartAt_symm_eq_zero`. -/
theorem mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero_of_mem_source
    [IsManifold I 1 M] {y : M} (hy : y ∈ (extChartAt I x).source) :
    y ∈ criticalPoints I f ↔ fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x y) = 0 :=
  mem_criticalPoints.trans (mvfderiv_eq_zero_iff_fderiv_comp_extChartAt_symm_eq_zero hy)

/-- **Critical points over a part of a chart target.** On a boundaryless `C¹` manifold, if `U'`
lies in the target of the extended chart `φ` at `x`, then the critical points of `f` in `φ⁻¹ U'`
are the points `φ⁻¹ z` for the critical points `z ∈ U'` of the coordinate expression `f ∘ φ⁻¹`. -/
theorem criticalPoints_inter_extChartAt_source_inter_preimage [IsManifold I 1 M] {U' : Set E}
    (hU' : U' ⊆ (extChartAt I x).target) :
    criticalPoints I f ∩ ((extChartAt I x).source ∩ extChartAt I x ⁻¹' U') =
      (extChartAt I x).symm '' {z ∈ U' | fderiv ℝ (f ∘ (extChartAt I x).symm) z = 0} := by
  set φ := extChartAt I x
  ext y
  refine ⟨fun ⟨hc, hys, hyU⟩ ↦ ⟨φ y, ⟨hyU,
    (mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero_of_mem_source hys).1 hc⟩,
    φ.left_inv hys⟩, ?_⟩
  rintro ⟨z, ⟨hzU, hz0⟩, rfl⟩
  have hzs : φ.symm z ∈ φ.source := φ.map_target (hU' hzU)
  rw [← φ.right_inv (hU' hzU)] at hz0
  exact ⟨(mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero_of_mem_source hzs).2 hz0,
    hzs, by rwa [mem_preimage, φ.right_inv (hU' hzU)]⟩

/-- A function is Morse on `s` exactly when it is smooth on `s` and each of its critical points in
`s` is nondegenerate. -/
theorem isMorseOn_iff_criticalPoints :
    IsMorseOn I f s ↔
      ContMDiffOn I 𝓘(ℝ) ∞ f s ∧
        ∀ x ∈ s, x ∈ criticalPoints I f → IsManifoldNondegenerateCriticalPoint I f x :=
  isMorseOn_iff_criticalPoints_of_subset_interior fun _ _ ↦ BoundarylessManifold.isInteriorPoint

/-- If the only critical points of `f` are a global minimum `x₀` and a point `x₁` with a larger
value, then `x₀` is the only point at which `f` attains its minimum: any other such point would be
a third critical point. -/
theorem _root_.IsMinOn.eq_of_le_of_two_criticalPoints {x₀ x₁ y : M} (hx₀ : IsMinOn f univ x₀)
    (hlt : f x₀ < f x₁) (hcrit : ∀ x ∈ criticalPoints I f, x = x₀ ∨ x = x₁)
    (hy : f y ≤ f x₀) : y = x₀ := by
  have hy' : IsMinOn f univ y := isMinOn_univ_iff.2 fun z ↦ hy.trans (hx₀ (mem_univ z))
  refine (hcrit y (hy'.mem_criticalPoints BoundarylessManifold.isInteriorPoint)).resolve_right ?_
  rintro rfl
  exact hy.not_gt hlt

/-- If the only critical points of `f` are a global maximum `x₁` and a point `x₀` with a smaller
value, then `x₁` is the only point at which `f` attains its maximum: any other such point would be
a third critical point. -/
theorem _root_.IsMaxOn.eq_of_le_of_two_criticalPoints {x₀ x₁ y : M} (hx₁ : IsMaxOn f univ x₁)
    (hlt : f x₀ < f x₁) (hcrit : ∀ x ∈ criticalPoints I f, x = x₀ ∨ x = x₁)
    (hy : f x₁ ≤ f y) : y = x₁ := by
  have hy' : IsMaxOn f univ y := isMaxOn_univ_iff.2 fun z ↦ (hx₁ (mem_univ z)).trans hy
  refine (hcrit y (hy'.mem_criticalPoints BoundarylessManifold.isInteriorPoint)).resolve_left ?_
  rintro rfl
  exact hy.not_gt hlt

omit [I.Boundaryless] in
/-- A function on a nonempty compact boundaryless manifold has a critical point: a point where it
attains its minimum if it is continuous, and otherwise a point where it is not differentiable. -/
theorem criticalPoints_nonempty [BoundarylessManifold I M] [CompactSpace M] [Nonempty M] :
    (criticalPoints I f).Nonempty := by
  by_cases hf : Continuous f
  · obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty hf.continuousOn
    exact ⟨x, hx.mem_criticalPoints BoundarylessManifold.isInteriorPoint⟩
  · obtain ⟨x, hx⟩ := not_forall.1 (mt continuous_iff_continuousAt.2 hf)
    exact ⟨x, mem_criticalPoints_iff_mfderiv_eq_zero.2
      (mfderiv_zero_of_not_mdifferentiableAt fun hd ↦ hx hd.continuousAt)⟩

/-- A function on a boundaryless manifold has a critical point in each nonempty compact sublevel
`{f ≤ t}` on which it is continuous, for instance a point where it attains its minimum. -/
theorem exists_mem_criticalPoints_of_isCompact_sublevel {t : ℝ}
    (hf : ContinuousOn f {x | f x ≤ t}) (hK : IsCompact {x | f x ≤ t})
    (hne : {x | f x ≤ t}.Nonempty) : ∃ x ∈ criticalPoints I f, f x ≤ t := by
  obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne hf
  -- Points outside the sublevel have values above `t ≥ f x`, so `x` is a global minimum.
  have hglobal : IsMinOn f univ x := fun y _ ↦
    (le_or_gt (f y) t).elim (fun hy ↦ hmin hy) fun hy ↦ (hx.trans hy.le : f x ≤ f y)
  exact ⟨x, hglobal.mem_criticalPoints BoundarylessManifold.isInteriorPoint, hx⟩

/-- **A nonempty compact regular sublevel forces the model space to be finite dimensional.** If
`f` is continuous, the sublevel `{f ≤ b}` is compact and nonempty, and `b` is a regular value, then
`E` is finite dimensional. -/
theorem finiteDimensional_of_isCompact_sublevel [T2Space M] {b : ℝ} (hf : Continuous f)
    (hcompact : IsCompact {x | f x ≤ b}) (hb : IsRegularValue I 𝓘(ℝ) f b)
    [hK : Nonempty {x | f x ≤ b}] : FiniteDimensional ℝ E := by
  obtain ⟨x₀, hcrit, hx₀b⟩ := exists_mem_criticalPoints_of_isCompact_sublevel (I := I)
    hf.continuousOn hcompact (Set.nonempty_coe_sort.1 hK)
  -- A critical point cannot have the regular value `b`, so it lies strictly below `b`.
  have hlt : f x₀ < b := hx₀b.lt_of_ne fun heq ↦
    isRegularValue_iff_notMem_image_criticalPoints.1 hb ⟨x₀, hcrit, heq⟩
  let U : TopologicalSpace.Opens M := ⟨{x | f x < b}, isOpen_lt hf continuous_const⟩
  have : Nonempty U := ⟨⟨x₀, hlt⟩⟩
  have : CompactSpace {x | f x ≤ b} := isCompact_iff_compactSpace.1 hcompact
  have : LocallyCompactSpace U :=
    (Topology.IsOpenEmbedding.inclusion (s := (U : Set M)) (t := {x | f x ≤ b})
      -- A point of `U` lies in `{f < b}`: the underlying set of the `Opens` structure `U` is
      -- `{x | f x < b}`, and membership in it is the strict inequality by definition.
      (fun x hx ↦ by
        have hlt : f x < b := hx
        simpa using hlt.le)
      (U.isOpen.preimage continuous_subtypeVal)).locallyCompactSpace
  exact FiniteDimensional.of_locallyCompact_manifold U I

end Boundaryless

/-! ### Closedness, isolation and finiteness -/

section IsManifold

variable [IsManifold I 1 M]

/-- The critical set of a `C¹` function is closed. -/
theorem isClosed_criticalPoints (hf : ContMDiff I 𝓘(ℝ) 1 f) : IsClosed (criticalPoints I f) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  set ψ := extChartAt I x
  -- In the chart at `x` the derivative of the coordinate expression is continuous on the chart
  -- target, so its nonvanishing locus pulls back to an open neighbourhood of `x` free of critical
  -- points.
  have hg : ContDiffOn ℝ 1 (f ∘ ψ.symm) ψ.target :=
    (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn
  have hcrit : ∀ y ∈ ψ.source,
      y ∈ criticalPoints I f ↔ fderivWithin ℝ (f ∘ ψ.symm) ψ.target (ψ y) = 0 := by
    intro y hy
    have hyt : ψ y ∈ ψ.target := ψ.map_source hy
    rw [mem_criticalPoints_iff_mfderiv_eq_zero,
      ← fderivWithin_of_mem_nhdsWithin (extChartAt_target_mem_nhdsWithin_of_mem hyt)
        (I.uniqueDiffOn _ (extChartAt_target_subset_range x hyt))
        ((hg _ hyt).differentiableWithinAt one_ne_zero),
      TauCeti.fderivWithin_comp_extChartAt_symm x hy]
    -- The change of tangent coordinates is invertible, so it can be cancelled.
    have hsurj : ∀ w, tangentCoordChange I x y y (tangentCoordChange I y x y w) = w := fun w ↦ by
      rw [tangentCoordChange_comp (w := y) ⟨⟨mem_extChartAt_source y, hy⟩,
        mem_extChartAt_source y⟩, tangentCoordChange_self (mem_extChartAt_source y)]
    refine ⟨fun h ↦ ContinuousLinearMap.ext fun w ↦ ?_, fun h ↦ ContinuousLinearMap.ext fun w ↦ ?_⟩
    · exact congr($h (tangentCoordChange I x y y w))
    have := congr($h (tangentCoordChange I y x y w))
    exact ((congrArg (mfderiv I 𝓘(ℝ) f y) (hsurj w).symm).trans this).trans rfl
  refine ⟨ψ.source ∩ (fun y ↦ fderivWithin ℝ (f ∘ ψ.symm) ψ.target (ψ y)) ⁻¹' {0}ᶜ, ?_, ?_, ?_⟩
  · rintro y ⟨hy, hy0⟩ hyc
    exact hy0 ((hcrit y hy).1 hyc)
  · exact ((hg.continuousOn_fderivWithin (uniqueDiffOn_extChartAt_target x) le_rfl).comp
      (continuousOn_extChartAt x) fun y hy ↦ ψ.map_source hy).isOpen_inter_preimage
      (isOpen_extChartAt_source x) isOpen_compl_singleton
  · exact ⟨mem_extChartAt_source x, fun h0 ↦ hx ((hcrit x (mem_extChartAt_source x)).2 h0)⟩

/-- **Nondegenerate critical points in a compact set are finite in number.** If every critical
point of a `C¹` function `f` in a compact set `K` is nondegenerate, then `K` contains only finitely
many critical points of `f`. Nothing is assumed about the critical points outside `K`. -/
theorem finite_criticalPoints_inter_of_forall_isManifoldNondegenerateCriticalPoint
    (hf : ContMDiff I 𝓘(ℝ) 1 f) {K : Set M} (hK : IsCompact K)
    (hnd : ∀ x ∈ criticalPoints I f ∩ K, IsManifoldNondegenerateCriticalPoint I f x) :
    (criticalPoints I f ∩ K).Finite := by
  refine (hK.inter_left (isClosed_criticalPoints hf)).finite ?_
  rw [isDiscrete_iff_nhdsNE]
  intro x hx
  rw [inf_principal_eq_bot]
  filter_upwards [(hnd x hx).eventually_notMem_criticalPoints] with y hy using fun h ↦ hy h.1

/-- **A Morse function has finitely many critical points in each compact set.** -/
theorem IsMorse.finite_criticalPoints_inter (hf : IsMorse I f) {K : Set M} (hK : IsCompact K) :
    (criticalPoints I f ∩ K).Finite :=
  finite_criticalPoints_inter_of_forall_isManifoldNondegenerateCriticalPoint
    (hf.contMDiff.of_le (by simp)) hK
    fun _ hx ↦ hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hx.1

/-- A Morse function whose band `f⁻¹[c - δ, c + δ]` is compact, for some `0 ≤ δ`, has finitely
many critical points on the level `f⁻¹(c)`. -/
theorem IsMorse.finite_criticalPoints_inter_level (hf : IsMorse I f) {c δ : ℝ} (hδ : 0 ≤ δ)
    (hcompact : IsCompact (f ⁻¹' Icc (c - δ) (c + δ))) : (criticalPoints I f ∩ f ⁻¹' {c}).Finite :=
  (hf.finite_criticalPoints_inter hcompact).subset
    (inter_subset_inter_right _ (preimage_mono (by simp [hδ])))

/-- **Isolation of a nondegenerate critical point.** If `x` is either a regular point or a
nondegenerate critical point of a function `f` which is `C¹` at `x`, then no critical point of `f`
other than `x` lies near `x`: a regular point has a neighbourhood free of critical points, and a
nondegenerate critical point is isolated among the critical points. -/
theorem eventually_eq_of_mem_criticalPoints (hf : ContMDiffAt I 𝓘(ℝ) 1 f x)
    (hx : x ∈ criticalPoints I f → IsManifoldNondegenerateCriticalPoint I f x) :
    ∀ᶠ y in 𝓝 x, y ∈ criticalPoints I f → y = x := by
  by_cases hxc : x ∈ criticalPoints I f
  · filter_upwards [eventually_nhdsWithin_iff.1 (hx hxc).eventually_notMem_criticalPoints]
      with y hy hyc
    by_contra hyx
    exact hy hyx hyc
  · filter_upwards [(isRegularPoint_iff_notMem_criticalPoints.2 hxc).eventually_isRegularPoint hf
      le_rfl] with y hy hyc
    exact (isRegularPoint_iff_notMem_criticalPoints.1 hy hyc).elim

/-- **Nondegeneracy of critical points spreads to a neighbourhood.** If a point `x` is either a
regular point or a nondegenerate critical point of a function `f` which is `C¹` at `x`, then every
critical point of `f` near `x` is nondegenerate. -/
theorem eventually_isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
    (hf : ContMDiffAt I 𝓘(ℝ) 1 f x)
    (hx : x ∈ criticalPoints I f → IsManifoldNondegenerateCriticalPoint I f x) :
    ∀ᶠ y in 𝓝 x, y ∈ criticalPoints I f → IsManifoldNondegenerateCriticalPoint I f y := by
  filter_upwards [eventually_eq_of_mem_criticalPoints hf hx] with y hy hyc
  obtain rfl := hy hyc
  exact hx hyc

/-- **A function which is Morse on a set is Morse on an open neighbourhood of it.** On a
boundaryless manifold, a function which is smooth near `s` and Morse on `s` is Morse on an open set
containing `s`, since near a regular point or a nondegenerate critical point every critical point
is nondegenerate. -/
theorem IsMorseOn.exists_isOpen_superset [I.Boundaryless]
    (hf : ∀ᶠ y in 𝓝ˢ s, ContMDiffAt I 𝓘(ℝ) ∞ f y) (h : IsMorseOn I f s) :
    ∃ V, IsOpen V ∧ s ⊆ V ∧ IsMorseOn I f V := by
  let P : M → Prop := fun x ↦
    ContMDiffAt I 𝓘(ℝ) ∞ f x ∧ (x ∈ criticalPoints I f → IsManifoldNondegenerateCriticalPoint I f x)
  refine ⟨{x | ∀ᶠ y in 𝓝 x, P y}, isOpen_setOfPred_eventually_nhds, fun x hx ↦ ?_,
    isMorseOn_iff_criticalPoints.2
      ⟨fun x hx ↦ (hx.self_of_nhds).1.contMDiffWithinAt, fun x hx ↦ (hx.self_of_nhds).2⟩⟩
  have hfx := eventually_nhdsSet_iff_forall.1 hf x hx
  filter_upwards [hfx,
    eventually_isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
      (hfx.self_of_nhds.of_le (by simp))
      (h.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hx)] with y hy hy'
  exact ⟨hy, hy'⟩

omit [IsManifold I 1 M] in
/-- If only finitely many critical points lie in `S`, then only finitely many pairs of an index `m`
and a critical point of index `m` in `S` exist. -/
theorem finite_sigma_criticalPoints_inter {S : Set M} (hS : (criticalPoints I f ∩ S).Finite) :
    Finite (Σ m, ↥{x ∈ criticalPoints I f ∩ S | manifoldMorseIndex I f x = m}) :=
  have := hS.to_subtype
  .of_injective (fun x ↦ (⟨x.2, x.2.property.1⟩ : ↥(criticalPoints I f ∩ S)))
    fun ⟨_, _, hx⟩ ⟨_, _, hy⟩ hxy ↦ by
      cases Subtype.ext_iff.1 hxy
      cases hx.2.symm.trans hy.2
      rfl

omit [IsManifold I 1 M] in
/-- If `f` has only finitely many critical points, then only finitely many pairs of an index `m`
and a critical point of index `m` exist. -/
theorem finite_sigma_criticalPoints (h : (criticalPoints I f).Finite) :
    Finite (Σ m, ↥{x ∈ criticalPoints I f | manifoldMorseIndex I f x = m}) :=
  have := finite_sigma_criticalPoints_inter (I := I) (f := f) (S := univ) (by simpa using h)
  .of_equiv (Σ m, ↥{x ∈ criticalPoints I f ∩ univ | manifoldMorseIndex I f x = m})
    (Equiv.sigmaCongrRight fun _ ↦ Set.equivOfEq (by simp))

/-- **The critical points of a Morse function are isolated.** Near any point `x` there is no
critical point of a Morse function other than `x` itself. -/
theorem IsMorse.eventually_eq_of_mem_criticalPoints (hf : IsMorse I f) (x : M) :
    ∀ᶠ z in 𝓝 x, z ∈ criticalPoints I f → z = x :=
  TauCeti.eventually_eq_of_mem_criticalPoints ((hf.contMDiff.of_le (by simp)) x)
    hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints

/-- A Morse function on a compact manifold has finitely many critical points. -/
theorem IsMorse.finite_criticalPoints [CompactSpace M] (hf : IsMorse I f) :
    (criticalPoints I f).Finite := by simpa using hf.finite_criticalPoints_inter isCompact_univ

/-- On a compact manifold, a `C¹` function which is Morse on a set `s` containing all its critical
points has finitely many critical points. -/
theorem IsMorseOn.finite_criticalPoints_of_subset [CompactSpace M] (hm : IsMorseOn I f s)
    (hf : ContMDiff I 𝓘(ℝ) 1 f) (hs : criticalPoints I f ⊆ s) : (criticalPoints I f).Finite := by
  simpa using finite_criticalPoints_inter_of_forall_isManifoldNondegenerateCriticalPoint hf
    isCompact_univ fun x hx ↦
      hm.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints (hs hx.1) hx.1

/-- A Morse function on a compact manifold has finitely many zeros of its manifold derivative. -/
theorem IsMorse.finite_setOf_mfderiv_eq_zero [CompactSpace M] (hf : IsMorse I f) :
    {x | mfderiv I 𝓘(ℝ) f x = 0}.Finite :=
  criticalPoints_eq_setOf_mfderiv_eq_zero (I := I) (f := f) ▸ hf.finite_criticalPoints

/-- **Levels separating the critical values.** For a Morse function on a compact manifold and
`a < b`, there are levels `a < c₂ < c₁ < b` such that every critical value strictly between `a`
and `b` lies strictly between `c₂` and `c₁`. -/
theorem IsMorse.exists_lt_lt_forall_mem_Ioo [CompactSpace M] (hf : IsMorse I f) {a b : ℝ}
    (hab : a < b) :
    ∃ c₁ c₂, a < c₂ ∧ c₂ < c₁ ∧ c₁ < b ∧
      ∀ x ∈ criticalPoints I f, f x ∈ Ioo a b → f x ∈ Ioo c₂ c₁ := by
  -- The critical values in `(a, b)`, together with the midpoint, form a nonempty finite set.
  have hfin : (insert ((a + b) / 2) (f '' (criticalPoints I f ∩ f ⁻¹' Ioo a b))).Finite :=
    ((hf.finite_criticalPoints.inter_of_left _).image f).insert _
  set T := hfin.toFinset
  have hT : T.Nonempty := ⟨(a + b) / 2, by simp [T]⟩
  have hTab : ∀ v ∈ T, v ∈ Ioo a b := by
    intro v hv
    simp only [T, Finite.mem_toFinset, mem_insert_iff, mem_image] at hv
    rcases hv with rfl | ⟨x, ⟨-, hx⟩, rfl⟩
    · constructor <;> linarith
    · exact hx
  have hmem {x : M} (hx : x ∈ criticalPoints I f) (hxab : f x ∈ Ioo a b) : f x ∈ T := by
    simp only [T, Finite.mem_toFinset]
    exact mem_insert_of_mem _ ⟨x, ⟨hx, hxab⟩, rfl⟩
  have hmin := hTab _ (T.min'_mem hT)
  have hmax := hTab _ (T.max'_mem hT)
  have hle := T.min'_le _ (T.max'_mem hT)
  refine ⟨(T.max' hT + b) / 2, (a + T.min' hT) / 2, by linarith [hmin.1], by linarith,
    by linarith [hmax.2], fun x hx hxab ↦ ?_⟩
  have h₁ := T.min'_le _ (hmem hx hxab)
  have h₂ := T.le_max' _ (hmem hx hxab)
  constructor <;> linarith [hmin.1, hmax.2]

/-- **Two levels of a dense family separating the critical values.** For a Morse function on a
compact manifold, `a < b`, and a family of levels `c i` dense in `(a, b)`, there are two levels
`a < c j₂ < c j₁ < b` of the family such that every critical value strictly between `a` and `b`
lies strictly between `c j₂` and `c j₁`. This is `IsMorse.exists_lt_lt_forall_mem_Ioo` with the
levels taken from the family. -/
theorem IsMorse.exists_lt_forall_mem_Ioo_of_Ioo_subset_closure_range [CompactSpace M] {ι : Type*}
    {c : ι → ℝ} (hf : IsMorse I f) {a b : ℝ} (hab : a < b)
    (hdense : Ioo a b ⊆ closure (range c)) :
    ∃ j₁ j₂ : c ⁻¹' Ioo a b, c j₂ < c j₁ ∧
      ∀ x ∈ criticalPoints I f, f x ∈ Ioo a b → f x ∈ Ioo (c j₂) (c j₁) := by
  obtain ⟨c₁, c₂, ha₂, h₂₁, h₁b, hgap⟩ := hf.exists_lt_lt_forall_mem_Ioo hab
  obtain ⟨i₁, hi₁⟩ := exists_mem_Ioo_of_Ioo_subset_closure_range h₁b
    ((Ioo_subset_Ioo_left (ha₂.trans h₂₁).le).trans hdense)
  obtain ⟨i₂, hi₂⟩ := exists_mem_Ioo_of_Ioo_subset_closure_range ha₂
    ((Ioo_subset_Ioo_right (h₂₁.trans h₁b).le).trans hdense)
  exact ⟨⟨i₁, (ha₂.trans h₂₁).trans hi₁.1, hi₁.2⟩, ⟨i₂, hi₂.1, hi₂.2.trans (h₂₁.trans h₁b)⟩,
    hi₂.2.trans (h₂₁.trans hi₁.1), fun x hx hxv ↦
      ⟨hi₂.2.trans (hgap x hx hxv).1, (hgap x hx hxv).2.trans hi₁.1⟩⟩

/-- **A level just below a value.** For a Morse function on a compact manifold, below any value
`v` some level `c < v` lies above every critical value below `v`. -/
theorem IsMorse.exists_lt_forall_lt [CompactSpace M] (hf : IsMorse I f) (v : ℝ) :
    ∃ c < v, ∀ x ∈ criticalPoints I f, f x < v → f x < c := by
  have h : ∀ᶠ c in 𝓝[<] v, ∀ x ∈ {x ∈ criticalPoints I f | f x < v}, f x < c :=
    (hf.finite_criticalPoints.subset (sep_subset _ _)).eventually_all.2 fun _ hx ↦
      nhdsWithin_le_nhds (lt_mem_nhds hx.2)
  obtain ⟨c, hc, hcv⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨c, hcv, fun x hx hxv ↦ hc x ⟨hx, hxv⟩⟩

/-- **A level just above a value.** For a Morse function on a compact manifold, above any value
`v` some level `c > v` lies below every critical value above `v`. -/
theorem IsMorse.exists_gt_forall_gt [CompactSpace M] (hf : IsMorse I f) (v : ℝ) :
    ∃ c > v, ∀ x ∈ criticalPoints I f, v < f x → c < f x := by
  -- Apply the level below `-v` to the Morse function `-f`, which has the same critical points.
  obtain ⟨c, hcv, hc⟩ := hf.neg.exists_lt_forall_lt (-v)
  exact ⟨-c, lt_neg_of_lt_neg hcv, fun x hx hvx ↦
    neg_lt.1 (hc x (by rwa [criticalPoints_neg]) (neg_lt_neg hvx))⟩

/-- **A level of a family just below a value.** For a Morse function on a compact manifold and a
family of levels `c` dense below `v`, some level `c j < v` lies above every critical value below
`v`. -/
theorem IsMorse.exists_mem_preimage_Iio_forall_lt_of_subset_closure_range [CompactSpace M]
    (hf : IsMorse I f) {ι : Type*} {c : ι → ℝ} {v : ℝ} (hdense : Iio v ⊆ closure (range c)) :
    ∃ j : c ⁻¹' Iio v, ∀ x ∈ criticalPoints I f, f x < v → f x < c j := by
  obtain ⟨a, hav, hgap⟩ := hf.exists_lt_forall_lt v
  obtain ⟨j, hj⟩ :=
    exists_mem_Ioo_of_Ioo_subset_closure_range hav (Ioo_subset_Iio_self.trans hdense)
  exact ⟨⟨j, hj.2⟩, fun x hx hxv ↦ (hgap x hx hxv).trans hj.1⟩

/-- **A level of a family just above a value.** For a Morse function on a compact manifold and a
family of levels `c` dense above `v`, some level `c j > v` lies below every critical value above
`v`. -/
theorem IsMorse.exists_mem_preimage_Ioi_forall_gt_of_subset_closure_range [CompactSpace M]
    (hf : IsMorse I f) {ι : Type*} {c : ι → ℝ} {v : ℝ} (hdense : Ioi v ⊆ closure (range c)) :
    ∃ j : c ⁻¹' Ioi v, ∀ x ∈ criticalPoints I f, v < f x → c j < f x := by
  obtain ⟨a, hva, hgap⟩ := hf.exists_gt_forall_gt v
  obtain ⟨j, hj⟩ :=
    exists_mem_Ioo_of_Ioo_subset_closure_range hva (Ioo_subset_Ioi_self.trans hdense)
  exact ⟨⟨j, hj.1⟩, fun x hx hvx ↦ hj.2.trans (hgap x hx hvx)⟩

/-- **A level of a family just above a value, as a level of the negated family.** The level of
`TauCeti.IsMorse.exists_mem_preimage_Ioi_forall_gt_of_subset_closure_range`, indexed by the levels
of `-c` below `-v`: those on which the reversed flow of a pseudo-gradient of `f` is read. -/
theorem IsMorse.exists_mem_preimage_neg_Iio_forall_gt_of_subset_closure_range [CompactSpace M]
    (hf : IsMorse I f) {ι : Type*} {c : ι → ℝ} {v : ℝ} (hdense : Ioi v ⊆ closure (range c)) :
    ∃ j : (-c) ⁻¹' Iio (-v), ∀ x ∈ criticalPoints I f, v < f x → c j < f x := by
  obtain ⟨⟨j, hj⟩, hgap⟩ := hf.exists_mem_preimage_Ioi_forall_gt_of_subset_closure_range hdense
  exact ⟨⟨j, neg_lt_neg hj⟩, hgap⟩

/-- **Dense regular levels.** For a Morse function on a compact manifold there is a countable dense
set of levels none of which is the level of a critical point. -/
theorem IsMorse.exists_countable_dense_forall_apply_notMem [CompactSpace M] (hf : IsMorse I f) :
    ∃ L : Set ℝ, L.Countable ∧ Dense L ∧ ∀ x ∈ criticalPoints I f, f x ∉ L :=
  -- The rationals that are not one of the finitely many critical values.
  ⟨range ((↑) : ℚ → ℝ) \ f '' criticalPoints I f, (countable_range _).mono sdiff_subset,
    Rat.denseRange_cast.sdiff_finite (hf.finite_criticalPoints.image f),
    fun _ hx h ↦ h.2 (mem_image_of_mem f hx)⟩

/-- A proper Morse function bounded below has finitely many critical points in each sublevel
set. -/
theorem IsMorse.finite_criticalPoints_inter_preimage_Iic (hf : IsMorse I f) (hp : IsProperMap f)
    (hbdd : BddBelow (range f)) (b : ℝ) : (criticalPoints I f ∩ f ⁻¹' Iic b).Finite :=
  hf.finite_criticalPoints_inter (hp.isCompact_preimage_Iic hbdd b)

end IsManifold

/-! ### Morse indices on the critical set -/

/-- If every critical point has even index, then no two critical points have indices differing by
one. -/
theorem forall_manifoldMorseIndex_ne_add_one_of_even
    (heven : ∀ x ∈ criticalPoints I f, Even (manifoldMorseIndex I f x)) :
    ∀ x ∈ criticalPoints I f, ∀ y ∈ criticalPoints I f,
      manifoldMorseIndex I f x ≠ manifoldMorseIndex I f y + 1 := fun x hx y hy h ↦
  Nat.even_add_one.1 (h ▸ heven x hx) (heven y hy)

/-- At a critical point of a Morse function `f`, the index of `-f` is `j` exactly when the index of
`f` is `k`, for `j + k = dim M`. -/
theorem IsMorse.manifoldMorseIndex_neg_eq_iff (hf : IsMorse I f) (hx : x ∈ criticalPoints I f)
    {j k : ℕ} (hjk : j + k = Module.finrank ℝ E) :
    manifoldMorseIndex I (-f) x = j ↔ manifoldMorseIndex I f x = k := by
  have := (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
    hx).manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
  omega

/-- A critical point of top index of `-f`, for a Morse function `f`, is a critical point of index
`0` of `f`, read through the identification `Set.equivOfEq criticalPoints_neg`. -/
theorem IsMorse.manifoldMorseIndex_equivOfEq_eq_zero_of_neg_eq_finrank (hf : IsMorse I f)
    {x : criticalPoints I (-f)} (hx : manifoldMorseIndex I (-f) x = Module.finrank ℝ E) :
    manifoldMorseIndex I f (Set.equivOfEq criticalPoints_neg x) = 0 :=
  (hf.manifoldMorseIndex_neg_eq_iff (Set.equivOfEq criticalPoints_neg x).property
    (add_zero _)).mp hx

/-- **The Morse index of `-f` is the dimension minus the Morse index of `f`**, at every critical
point of the Morse function `f`, read on the critical points of `f` through the identification
`Set.equivOfEq criticalPoints_neg`. -/
theorem IsMorse.natCast_manifoldMorseIndex_neg_eq_neg_add_finrank (hf : IsMorse I f)
    (p : criticalPoints I (-f)) :
    (manifoldMorseIndex I (-f) p : ℤ) =
      -(manifoldMorseIndex I f (Set.equivOfEq criticalPoints_neg p) : ℤ) +
        Module.finrank ℝ E := by
  simp only [Set.equivOfEq_apply]
  have := (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
    (by simpa using p.property)).manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
  omega

/-- **Critical points of complementary index.** For a Morse function `f`, the critical points of
`-f` of index `j` are the critical points of `f` of index `k`, when `j + k = dim M`. This is the
generator-level form of `TauCeti.IsMorse.criticalCount_neg`. -/
def IsMorse.criticalPointsIndexNegEquiv (hf : IsMorse I f) {j k : ℕ}
    (hjk : j + k = Module.finrank ℝ E) :
    {p : criticalPoints I (-f) // manifoldMorseIndex I (-f) p = j} ≃
      {p : criticalPoints I f // manifoldMorseIndex I f p = k} :=
  (Set.equivOfEq criticalPoints_neg).subtypeEquiv fun p ↦
    hf.manifoldMorseIndex_neg_eq_iff (by simpa using p.property) hjk

/-- The equivalence `TauCeti.IsMorse.criticalPointsIndexNegEquiv` does not move the underlying
point. -/
@[simp]
theorem IsMorse.coe_criticalPointsIndexNegEquiv_apply (hf : IsMorse I f) {j k : ℕ}
    (hjk : j + k = Module.finrank ℝ E)
    (p : {p : criticalPoints I (-f) // manifoldMorseIndex I (-f) p = j}) :
    ((hf.criticalPointsIndexNegEquiv hjk p : criticalPoints I f) : M) = p := (rfl)

/-- The inverse of `TauCeti.IsMorse.criticalPointsIndexNegEquiv` does not move the underlying
point. -/
@[simp]
theorem IsMorse.coe_criticalPointsIndexNegEquiv_symm_apply (hf : IsMorse I f) {j k : ℕ}
    (hjk : j + k = Module.finrank ℝ E)
    (q : {q : criticalPoints I f // manifoldMorseIndex I f q = k}) :
    (((hf.criticalPointsIndexNegEquiv hjk).symm q : criticalPoints I (-f)) : M) = q := (rfl)

end TauCeti
