/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Topology.Maps.Proper.Basic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
public import TauCeti.Geometry.Manifold.Morse.Index
public import TauCeti.Geometry.Manifold.RegularValue
public import TauCeti.Topology.ConnectedComponents
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Algebra.BigOperators.Finset.Fiber
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Sum
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Dual
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.ModelWithCorners.Perfect
import TauCeti.Geometry.Manifold.RegularValue.Open
import TauCeti.Topology.Instances.Real.SeparatingGrid
import TauCeti.Topology.Order.Sublevel
import TauCeti.Topology.Perfect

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
and so does each nonempty compact sublevel of a continuous function. On a compact boundaryless
manifold with at least two points a continuous function has at least two critical points, a maximum
and a minimum. The critical set of a `C¹` function is closed, and a nondegenerate critical point is
isolated in it, so a Morse function has finitely many critical points in every compact set; for a
proper function bounded below, this applies to every sublevel set. A compact band between regular
values therefore holds finitely many critical levels, along which properties of the band can be
proved one level at a time. Above a regular value, the critical points in a compact band stay a
positive distance away in value, so the band begins with a collar free of critical points. On a
compact manifold the values of a Morse function can be cut at regular values into bands containing
at most one critical value each: by finitely many monotone regular values, and by a strictly
increasing ℤ-indexed sequence of regular values, starting below and ending above all values of `f`,
into critical bands.

Restricting `f` to an open subset `U` keeps exactly the critical points lying in `U`, so the total
critical count is additive over a finite partition of `M` into open sets, such as its connected
components. In the same way, the critical points of a function on a disjoint union `M ⊕ M'` are
those of its restrictions to `M` and `M'`, and their numbers add. On a compact boundaryless manifold
of positive dimension every component carries at least two critical points of a continuous function,
so a continuous function with fewer than four critical points lives on a preconnected manifold. In
dimension zero every point is critical, so the count is the number of points: `1` on a point and `0`
on the empty manifold. Every point is a critical point of a constant function, so on a nonempty
manifold of positive dimension a constant function has infinitely many critical points.

Critical points are counted, in total and by Morse index, with values in `ℕ∞`: an infinite
critical set has count `⊤`, never a junk natural number. The counts of a Morse function on a
compact manifold are finite, the counts by index add up to the total count, and replacing `f` by
`-f` exchanges the indices `j` and `dim M - j`. These counts are the coefficients of the Morse
polynomial in the Morse inequalities.

## Main declarations

* `TauCeti.criticalPoints`: the critical set, with `TauCeti.mem_criticalPoints_iff_mfderiv_eq_zero`,
  on boundaryless manifolds `TauCeti.mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero`,
  on a normed space `TauCeti.mem_criticalPoints_iff_fderiv_eq_zero`, and on the real line
  `TauCeti.mem_criticalPoints_iff_deriv_eq_zero`.
* `TauCeti.mfderiv_ne_zero_of_apply_eq`: on levels none of which is a critical value, no point is
  critical.
* `TauCeti.criticalPoints_const`: every point is a critical point of a constant function.
* `TauCeti.criticalPoints_pow`: the only critical point of `y ↦ yᵐ` on the real line, `m ≥ 2`,
  is `0`.
* `TauCeti.isMorseOn_iff_criticalPoints`: Morse functions in terms of the critical set.
* `TauCeti.criticalPoints_comp_subtypeVal` and `TauCeti.totalCriticalCount_comp_subtypeVal`: the
  critical points of the restriction of `f` to an open submanifold `U` are those of `f` in `U`.
* `TauCeti.criticalPoints_sumElim` and `TauCeti.totalCriticalCount_sumElim`: on a disjoint union
  `M ⊕ M'` the critical points and their count are those of the two summands together.
* `IsLocalExtr.mem_criticalPoints`, `TauCeti.criticalPoints_nonempty` and
  `TauCeti.exists_mem_criticalPoints_of_isCompact_sublevel`: Fermat's theorem on a manifold and the
  existence of critical points on compact manifolds and in compact sublevels.
* `TauCeti.finiteDimensional_of_isCompact_sublevel`: a nonempty compact sublevel of a regular
  value forces the model space to be finite dimensional.
* `TauCeti.isClosed_criticalPoints` and
  `TauCeti.IsManifoldNondegenerateCriticalPoint.eventually_notMem_criticalPoints`: the critical
  set of a `C¹` function is closed, and nondegenerate critical points are isolated in it.
* `TauCeti.exists_mem_Ioc_forall_notMem_criticalPoints` and
  `TauCeti.exists_mem_Ioc_isCompact_forall_mfderiv_ne_zero`: a compact band starting at a regular
  value begins with a compact collar free of critical points.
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
* `TauCeti.IsMorse.finite_setOf_mfderiv_eq_zero`: on a compact manifold, the zeros of the
  manifold derivative of a Morse function are finite.
* `TauCeti.IsMorse.exists_countable_dense_forall_apply_notMem`: on a compact manifold, a Morse
  function has a countable dense set of levels containing no critical point.
* `TauCeti.IsMorse.exists_criticalPoints_inter_preimage_Icc_subset`: in a compact band around
  `c`, a Morse function has no critical values close to `c` other than `c` itself.
* `TauCeti.IsMorse.exists_lt_lt_forall_mem_Ioo`: on a compact manifold, for `a < b` there are
  levels `a < c₂ < c₁ < b` such that every critical value strictly between `a` and `b` lies
  strictly between `c₂` and `c₁`.
* `TauCeti.IsMorse.exists_lt_forall_lt` and `TauCeti.IsMorse.exists_gt_forall_gt`: on a compact
  manifold, below (respectively above) any value there is a level separating it from the critical
  values below (respectively above) it.
* `TauCeti.IsMorse.band_induction`: a property of compact bands between regular values follows
  from its validity across bands without critical points, across single critical levels, and
  along triples of levels.
* `TauCeti.IsCriticalBand` and `TauCeti.IsCriticalBandCut`: compact bands with at most one
  critical value, strictly inside, and sequences of values cutting `f` into such bands, which are
  strictly increasing (`TauCeti.IsCriticalBandCut.strictMono`), with
  `TauCeti.exists_isCriticalBandCut_of_finite_image_criticalPoints` and
  `TauCeti.IsMorse.exists_isCriticalBandCut`: on a compact manifold a critical-band cut exists for
  a function with finitely many critical values, such as a Morse function, starting below and
  ending above all values of `f`.
* `TauCeti.exists_monotone_isCriticalBand_of_finite_image_criticalPoints`: the same cut indexed by
  `ℕ`, at regular values.
* `TauCeti.criticalCount` and `TauCeti.totalCriticalCount`: the extended counts of critical points,
  with `TauCeti.criticalCount_eq_zero_iff`, `TauCeti.criticalCount_eq_zero_of_odd`,
  `TauCeti.forall_manifoldMorseIndex_ne_add_one_of_even`,
  `TauCeti.natCard_sep_criticalPoints_manifoldMorseIndex_eq_toNat_criticalCount`,
  `TauCeti.natCard_criticalPoints_manifoldMorseIndex_eq_toNat_criticalCount`,
  `TauCeti.sum_criticalCount_eq_totalCriticalCount`, `TauCeti.IsMorse.totalCriticalCount_ne_top`,
  `TauCeti.two_le_totalCriticalCount` and `TauCeti.IsMorse.criticalCount_neg`.
* `TauCeti.IsMorse.setOf_neg_band_eq`: the critical points of index `i` of `-f` with values in
  `(-b, -a]` are those of `f` with values in `[a, b)` and complementary index `dim M - i`.
* `TauCeti.IsMorse.neg_band`: if `f` is Morse, `f ⁻¹' [a, b]` is compact and `a`, `b` are regular
  values of `f`, then `-f` is Morse, `(-f) ⁻¹' [-b, -a]` is compact and `-b`, `-a` are regular
  values of `-f`.
* `TauCeti.totalCriticalCount_of_isEmpty`, `TauCeti.totalCriticalCount_of_subsingleton`,
  `TauCeti.totalCriticalCount_const` and `TauCeti.totalCriticalCount_const_eq_top`: the count on
  the empty manifold, in dimension zero and for a constant function, which is `⊤` on a nonempty
  manifold of positive dimension.
* `TauCeti.isMorse_const_iff`: on a nonempty manifold a constant function is Morse exactly in
  dimension zero.
* `TauCeti.IsMorse.criticalPointsIndexNegEquiv`: the critical points of `-f` of index `j` are those
  of `f` of index `dim M - j`.
* `TauCeti.criticalCount_zero_ne_zero` and `TauCeti.IsMorse.criticalCount_finrank_ne_zero`: on a
  nonempty compact manifold the minimum is a critical point of index `0` and, for a Morse function,
  the maximum is one of index the dimension.
* `TauCeti.exists_isMinOn_isMaxOn_of_totalCriticalCount_eq_two`, with
  `IsMinOn.eq_of_le_of_two_criticalPoints` and `IsMaxOn.eq_of_le_of_two_criticalPoints`: a function
  with exactly two critical points is constant or has them as its unique minimum and maximum.
* `TauCeti.totalCriticalCount_eq_finsum_connectedComponents`: the total count is the sum of the
  counts in the connected components, when there are finitely many.
* `TauCeti.totalCriticalCount_eq_sum` and `TauCeti.totalCriticalCount_eq_sum_connectedComponents`:
  additivity of the total count over finite open partitions and over connected components.
* `TauCeti.two_mul_card_connectedComponents_le_totalCriticalCount` and
  `TauCeti.preconnectedSpace_of_totalCriticalCount_lt_four`: on a compact boundaryless manifold of
  positive dimension each component carries at least two critical points of a continuous function,
  so fewer than four critical points force the manifold to be preconnected.
* `TauCeti.sum_range_neg_one_pow_mul_toNat_criticalCount_eq_sum`,
  `TauCeti.toNat_totalCriticalCount_modEq_sum_range_neg_one_pow_mul_toNat_criticalCount` and
  `TauCeti.IsMorse.sum_range_neg_one_pow_mul_toNat_criticalCount_neg`: the signed count
  `∑ᵢ (-1)ⁱ cᵢ` is the sum of `(-1)^λ` over the critical points, it has the parity of the number
  of critical points, and the signed counts of `f` and `-f` differ by the factor `(-1)ᵐ`.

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
  rw [mem_criticalPoints_iff_fderiv_eq_zero, ← toSpanSingleton_deriv,
    ← ContinuousLinearMap.toSpanSingleton_zero, ContinuousLinearMap.toSpanSingleton_inj]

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

/-- If no level `c i` is the value of `f` at a critical point, no level `-c i` is the value of
`-f` at a critical point of `-f`, as these are the critical points of `f` (`criticalPoints_neg`). -/
theorem neg_apply_ne_of_forall_criticalPoints_ne {ι : Type*} {c : ι → ℝ}
    (hc : ∀ i (x : criticalPoints I f), c i ≠ f x) (i : ι) (x : criticalPoints I (-f)) :
    (-c) i ≠ (-f) x :=
  neg_injective.ne (hc i ⟨x, by simpa using x.property⟩)

/-- No critical point has a regular value `b`, so the critical points with values in `[a, b)` are
those with values in `[a, b]`. -/
theorem criticalPoints_inter_preimage_Ico_eq_Icc {a b : ℝ} (hb : IsRegularValue I 𝓘(ℝ) f b) :
    criticalPoints I f ∩ f ⁻¹' Ico a b = criticalPoints I f ∩ f ⁻¹' Icc a b := by
  rw [← Icc_sdiff_right, preimage_sdiff, inter_sdiff_distrib_left, sdiff_eq_left, disjoint_left]
  rintro x - ⟨hx, rfl⟩
  exact isRegularValue_iff_notMem_image_criticalPoints.1 hb ⟨x, hx, rfl⟩

/-- No critical point has a regular value `a`, so the critical points with values in `(a, b]` are
those with values in `[a, b]`. -/
theorem criticalPoints_inter_preimage_Ioc_eq_Icc {a b : ℝ} (ha : IsRegularValue I 𝓘(ℝ) f a) :
    criticalPoints I f ∩ f ⁻¹' Ioc a b = criticalPoints I f ∩ f ⁻¹' Icc a b := by
  rw [← Icc_sdiff_left, preimage_sdiff, inter_sdiff_distrib_left, sdiff_eq_left, disjoint_left]
  rintro x - ⟨hx, rfl⟩
  exact isRegularValue_iff_notMem_image_criticalPoints.1 ha ⟨x, hx, rfl⟩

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
    x ∈ criticalPoints I f := by
  by_cases hf : MDifferentiableAt I 𝓘(ℝ) f x
  · have hg : DifferentiableAt ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x) := by
      have hd := ((mdifferentiableAt_iff f x).mp hf).2
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
        Function.id_comp] at hd
      exact hd.differentiableAt (range_mem_nhds_isInteriorPoint hx)
    exact (mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero_of_differentiableAt hg).2
      (h.comp_extChartAt_symm (I := I)).fderiv_eq_zero
  · exact mem_criticalPoints_iff_mfderiv_eq_zero.2 (mfderiv_zero_of_not_mdifferentiableAt hf)

/-- An interior local minimum is a critical point. -/
theorem _root_.IsLocalMin.mem_criticalPoints (h : IsLocalMin f x) (hx : I.IsInteriorPoint x) :
    x ∈ criticalPoints I f := IsLocalExtr.mem_criticalPoints (IsMinFilter.isExtrFilter h) hx

/-- An interior local maximum is a critical point. -/
theorem _root_.IsLocalMax.mem_criticalPoints (h : IsLocalMax f x) (hx : I.IsInteriorPoint x) :
    x ∈ criticalPoints I f := IsLocalExtr.mem_criticalPoints (IsMaxFilter.isExtrFilter h) hx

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

section Boundaryless

variable [I.Boundaryless]

/-- On a boundaryless manifold, `x` is a critical point of `f` exactly when the coordinate
expression of `f` in the preferred extended chart at `x` has zero Fréchet derivative there. No
regularity of `f` is needed: where `f` is not differentiable, neither derivative is. -/
theorem mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero :
    x ∈ criticalPoints I f ↔ fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x) = 0 := by
  by_cases hf : MDifferentiableAt I 𝓘(ℝ) f x
  · rw [mem_criticalPoints, TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm]
    -- The two sides differ only in reading the zero map on the tangent space or on `E`.
    exact Iff.rfl
  · rw [mem_criticalPoints_iff_mfderiv_eq_zero, mfderiv_zero_of_not_mdifferentiableAt hf,
      fderiv_zero_of_not_differentiableAt
        (mt mdifferentiableAt_iff_differentiableAt_comp_extChartAt_symm.2 hf)]
    simp only

/-- A function is Morse on `s` exactly when it is smooth on `s` and each of its critical points in
`s` is nondegenerate. -/
theorem isMorseOn_iff_criticalPoints :
    IsMorseOn I f s ↔
      ContMDiffOn I 𝓘(ℝ) ∞ f s ∧
        ∀ x ∈ s, x ∈ criticalPoints I f → IsManifoldNondegenerateCriticalPoint I f x := by
  simp only [isMorseOn_iff, mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero]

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

/-- A function on a nonempty compact boundaryless manifold has a critical point: a point where it
attains its minimum if it is continuous, and otherwise a point where it is not differentiable. -/
theorem criticalPoints_nonempty [CompactSpace M] [Nonempty M] : (criticalPoints I f).Nonempty := by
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

/-- **A regular value has a collar without critical points above it.** If `f` is `C¹`, `a < b`,
the band `f⁻¹[a, b]` is compact and `a` is a regular value of `f`, then for some `a' ∈ (a, b]` the
band `f⁻¹[a, a']` contains no critical point of `f`. -/
theorem exists_mem_Ioc_forall_notMem_criticalPoints (hf : ContMDiff I 𝓘(ℝ) 1 f) {a b : ℝ}
    (hab : a < b) (hcompact : IsCompact (f ⁻¹' Icc a b)) (ha : IsRegularValue I 𝓘(ℝ) f a) :
    ∃ a' ∈ Ioc a b, ∀ x ∈ criticalPoints I f, f x ∉ Icc a a' := by
  rw [isRegularValue_iff_notMem_image_criticalPoints] at ha
  have hS : IsCompact (criticalPoints I f ∩ f ⁻¹' Icc a b) :=
    hcompact.inter_left (isClosed_criticalPoints hf)
  rcases (criticalPoints I f ∩ f ⁻¹' Icc a b).eq_empty_or_nonempty with hS₀ | hSne
  · exact ⟨b, ⟨hab, le_rfl⟩, fun x hx hxab ↦ hS₀.subset ⟨hx, hxab⟩⟩
  -- Stop halfway to the lowest critical value of the band, which lies strictly above `a`.
  obtain ⟨p, ⟨hp, hpab⟩, hpmin⟩ := hS.exists_isMinOn hSne hf.continuous.continuousOn
  have hap : a < f p := hpab.1.lt_of_ne fun h ↦ ha ⟨p, hp, h.symm⟩
  refine ⟨(a + f p) / 2, ⟨by linarith, by linarith [hpab.2]⟩, fun x hx hxa ↦ ?_⟩
  have hpx := isMinOn_iff.1 hpmin x ⟨hx, hxa.1, by linarith [hxa.2, hpab.2]⟩
  linarith [hxa.2]

/-- **A regular value has a compact collar without critical points above it.** If `f` is `C¹`,
`a < b`, the band `f⁻¹[a, b]` is compact and `a` is a regular value of `f`, then for some
`a' ∈ (a, b]` the band `f⁻¹[a, a']` is compact and `f` has nonzero derivative on it. This is the
form of `TauCeti.exists_mem_Ioc_forall_notMem_criticalPoints` consumed by the gradient-like flow. -/
theorem exists_mem_Ioc_isCompact_forall_mfderiv_ne_zero (hf : ContMDiff I 𝓘(ℝ) 1 f) {a b : ℝ}
    (hab : a < b) (hcompact : IsCompact (f ⁻¹' Icc a b)) (ha : IsRegularValue I 𝓘(ℝ) f a) :
    ∃ a' ∈ Ioc a b, IsCompact (f ⁻¹' Icc a a') ∧
      ∀ x, a ≤ f x → f x ≤ a' → mfderiv I 𝓘(ℝ) f x ≠ 0 := by
  obtain ⟨a', ha', h⟩ := exists_mem_Ioc_forall_notMem_criticalPoints hf hab hcompact ha
  exact ⟨a', ha', hcompact.of_isClosed_subset (isClosed_Icc.preimage hf.continuous)
    (preimage_mono (Icc_subset_Icc_right ha'.2)), fun x hxa hxb h0 ↦
      h x (mem_criticalPoints_iff_mfderiv_eq_zero.2 h0) ⟨hxa, hxb⟩⟩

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
    (hbdd : BddBelow (range f)) (b : ℝ) : (criticalPoints I f ∩ f ⁻¹' Iic b).Finite := by
  obtain ⟨a, ha⟩ := hbdd
  have hsub : f ⁻¹' Iic b = f ⁻¹' Icc a b := by
    ext y
    simp [ha (mem_range_self y)]
  rw [hsub]
  exact hf.finite_criticalPoints_inter (hp.isCompact_preimage isCompact_Icc)

/-- **Critical values are isolated in a compact band.** If the band `f⁻¹[c - δ, c + δ]` of a Morse
function is compact, then for some `0 < ε ≤ δ` the only critical points in the band
`f⁻¹[c - ε, c + ε]` are those on the level `f⁻¹(c)`. -/
theorem IsMorse.exists_criticalPoints_inter_preimage_Icc_subset (hf : IsMorse I f) {c δ : ℝ}
    (hδ : 0 < δ) (hcompact : IsCompact (f ⁻¹' Icc (c - δ) (c + δ))) :
    ∃ ε, 0 < ε ∧ ε ≤ δ ∧ criticalPoints I f ∩ f ⁻¹' Icc (c - ε) (c + ε) ⊆ f ⁻¹' {c} := by
  -- The band holds finitely many critical values; avoid those different from `c`.
  set T := f '' (criticalPoints I f ∩ f ⁻¹' Icc (c - δ) (c + δ)) \ {c}
  have hT : IsClosed T := (((hf.finite_criticalPoints_inter hcompact).image f).sdiff).isClosed
  have hcT : Tᶜ ∈ 𝓝 c := hT.isOpen_compl.mem_nhds fun hc ↦ hc.2 rfl
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hcT
  refine ⟨min ε₀ δ, lt_min hε₀ hδ, min_le_right _ _, fun y ⟨hy, hyε⟩ ↦ ?_⟩
  have h₀ := min_le_left ε₀ δ
  have h₁ := min_le_right ε₀ δ
  have hyδ : f y ∈ Icc (c - δ) (c + δ) := Icc_subset_Icc (by linarith) (by linarith) hyε
  have hyball : f y ∈ Metric.closedBall c ε₀ := by
    rw [Real.closedBall_eq_Icc]
    exact Icc_subset_Icc (by linarith) (by linarith) hyε
  by_contra hyc
  exact hball hyball ⟨⟨y, ⟨hy, hyδ⟩, rfl⟩, hyc⟩

/-- **Induction over the critical levels of a compact band.** Let `f` be a Morse function and
`a ≤ b` regular values of `f` with compact band `f⁻¹[a, b]`. A property `P s t` of intervals holds
for `[a, b]` if it holds across every compact band `f⁻¹[s, t]` without critical points, across
some `[c - ε, c + ε]` inside any compact band `f⁻¹[c - δ, c + δ]` around a critical value
`c ∈ (a, b)`, and passes from `[s, m]` and `[m, t]` to `[s, t]` when `f⁻¹[s, t]` is compact.

The proof cuts the band just above its lowest critical value and inducts on the number of critical
points in it. This is the induction along which Milnor's cell attachments across single critical
levels assemble into statements about a whole band. -/
theorem IsMorse.band_induction (hf : IsMorse I f) {P : ∀ s t : ℝ, s ≤ t → Prop} {a b : ℝ}
    (hab : a ≤ b) (hcompact : IsCompact (f ⁻¹' Icc a b)) (ha : IsRegularValue I 𝓘(ℝ) f a)
    (hb : IsRegularValue I 𝓘(ℝ) f b)
    (hregular : ∀ s t (hst : s ≤ t), IsCompact (f ⁻¹' Icc s t) →
      (∀ x ∈ criticalPoints I f, f x ∉ Icc s t) → P s t hst)
    (hlevel : ∀ p ∈ criticalPoints I f, a < f p → f p < b → ∀ δ, 0 < δ →
      IsCompact (f ⁻¹' Icc (f p - δ) (f p + δ)) →
        ∃ ε, ∃ hε : 0 < ε, ε ≤ δ ∧ P (f p - ε) (f p + ε) (by linarith))
    (htrans : ∀ s m t (hsm : s ≤ m) (hmt : m ≤ t), IsCompact (f ⁻¹' Icc s t) → P s m hsm →
      P m t hmt → P s t (hsm.trans hmt)) : P a b hab := by
  have hfc : Continuous f := hf.contMDiff.continuous
  rw [isRegularValue_iff_notMem_image_criticalPoints] at ha hb
  -- Induct on the lower end `a' ≥ a` of the band, which shrinks at each cut.
  replace hlevel (p) (hp : p ∈ criticalPoints I f) {a' : ℝ} (haa' : a ≤ a') (hac : a' < f p) :=
    hlevel p hp (haa'.trans_lt hac)
  suffices ∀ N : ℕ, ∀ a', a ≤ a' → ∀ hab : a' ≤ b,
      (criticalPoints I f ∩ f ⁻¹' Icc a' b).ncard = N → IsCompact (f ⁻¹' Icc a' b) →
        a' ∉ f '' criticalPoints I f → P a' b hab
    from this _ a le_rfl hab rfl hcompact ha
  clear ha hcompact hab
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro a' haa' hab hN hcompact ha
  have hS := hf.finite_criticalPoints_inter hcompact
  rcases (criticalPoints I f ∩ f ⁻¹' Icc a' b).eq_empty_or_nonempty with hS₀ | hSne
  · exact hregular a' b hab hcompact fun x hx hxab ↦ hS₀.subset ⟨hx, hxab⟩
  -- Cut the band just above the lowest critical value `c` in it.
  obtain ⟨p, ⟨hp, hpab⟩, hpmin⟩ := hS.isCompact.exists_isMinOn hSne hfc.continuousOn
  have hac : a' < f p := hpab.1.lt_of_ne fun h ↦ ha ⟨p, hp, h.symm⟩
  have hcb : f p < b := hpab.2.lt_of_ne fun h ↦ hb ⟨p, hp, h⟩
  have hcompact' {s t : ℝ} (hs : a' ≤ s) (ht : t ≤ b) : IsCompact (f ⁻¹' Icc s t) :=
    hcompact.of_isClosed_subset (isClosed_Icc.preimage hfc)
      (preimage_mono (Icc_subset_Icc hs ht))
  -- Some `[c - δ, c + δ]` lies in `(a', b)` and contains no critical value other than `c`.
  obtain ⟨δ, hδ, hδa, hδb⟩ : ∃ δ, 0 < δ ∧ a' < f p - δ ∧ f p + δ < b :=
    ⟨min (f p - a') (b - f p) / 2, half_pos (lt_min (sub_pos.2 hac) (sub_pos.2 hcb)),
      by linarith [min_le_left (f p - a') (b - f p)],
      by linarith [min_le_right (f p - a') (b - f p)]⟩
  obtain ⟨δ', hδ', hδ'δ, hsub⟩ :=
    hf.exists_criticalPoints_inter_preimage_Icc_subset hδ (hcompact' hδa.le hδb.le)
  obtain ⟨ε, hε, hεδ', hmid⟩ :=
    hlevel p hp haa' hac hcb δ' hδ' (hcompact' (by linarith) (by linarith))
  -- Below `c - ε` the band holds no critical point, since `c` is the lowest critical value.
  have hlow : P a' (f p - ε) (by linarith) :=
    hregular _ _ _ (hcompact' le_rfl (by linarith)) fun x hx hxI ↦ by
      have : f p ≤ f x := hpmin ⟨hx, hxI.1, by linarith [hxI.2]⟩
      linarith [hxI.2]
  -- Above `c + ε` the band holds fewer critical points, missing `p`.
  have hlt : (criticalPoints I f ∩ f ⁻¹' Icc (f p + ε) b).ncard < N := by
    rw [← hN]
    refine ncard_lt_ncard ⟨fun x hx ↦ ⟨hx.1, by linarith [hx.2.1], hx.2.2⟩,
      fun h ↦ ?_⟩ hS
    have := (h ⟨hp, hpab⟩).2.1
    linarith
  have hup : P (f p + ε) b (by linarith) :=
    ih _ hlt _ (by linarith) _ rfl (hcompact' (by linarith) le_rfl) fun ⟨x, hx, hxc⟩ ↦ by
      have := hsub ⟨hx, by rw [hxc]; linarith, by rw [hxc]; linarith⟩
      rw [mem_preimage, mem_singleton_iff, hxc] at this
      linarith
  exact htrans _ _ _ _ _ hcompact
    (htrans _ _ _ _ _ (hcompact' le_rfl (by linarith)) hlow hmid) hup

end IsManifold

/-! ### Critical-band cuts -/

variable (I) in
/-- The band `f⁻¹[s, t]` is a **critical band** of `f` when it is compact and contains at most one
critical value of `f`, which lies strictly between `s` and `t` (so in particular `s < t`). -/
structure IsCriticalBand (f : M → ℝ) (s t : ℝ) : Prop where
  /-- The band is compact. -/
  isCompact : IsCompact (f ⁻¹' Icc s t)
  /-- The band contains at most one critical value, lying strictly between `s` and `t`. -/
  exists_mem_Ioo_forall_eq : ∃ c ∈ Ioo s t, ∀ x ∈ criticalPoints I f, f x ∈ Icc s t → f x = c

variable (I) in
/-- A **critical-band cut** of `f` is a sequence of values `a : ℤ → ℝ` such that each band
`f⁻¹[a q, a (q + 1)]` is a critical band of `f`: it is compact and contains at most one critical
value, lying strictly between `a q` and `a (q + 1)`. Such a sequence is strictly increasing
(`TauCeti.IsCriticalBandCut.strictMono`), and the sublevels `q ↦ {f ≤ a q}` form the
critical-band filtration of `M`. -/
structure IsCriticalBandCut (f : M → ℝ) (a : ℤ → ℝ) : Prop where
  /-- Each band between consecutive cut values is a critical band. -/
  isCriticalBand (q : ℤ) : IsCriticalBand I f (a q) (a (q + 1))

/-- The ends of a critical band are in increasing order, since the band has a value strictly
between them. -/
theorem IsCriticalBand.lt {s t : ℝ} (h : IsCriticalBand I f s t) : s < t := by
  obtain ⟨_, hc, _⟩ := h.exists_mem_Ioo_forall_eq
  exact hc.1.trans hc.2

/-- The values of a critical-band cut are strictly increasing. -/
theorem IsCriticalBandCut.strictMono {a : ℤ → ℝ} (h : IsCriticalBandCut I f a) : StrictMono a :=
  strictMono_int_of_lt_succ fun q ↦ (h.isCriticalBand q).lt

/-- The values of a critical-band cut are monotone. -/
theorem IsCriticalBandCut.monotone {a : ℤ → ℝ} (h : IsCriticalBandCut I f a) : Monotone a :=
  h.strictMono.monotone

section Diffeomorph

variable {F G M' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [TopologicalSpace M'] [ChartedSpace G M'] {n : WithTop ℕ∞}
  {f' : M' → ℝ}

/-- **Critical bands under a diffeomorphism.** If `σ : M → M'` is a `C^n` diffeomorphism with
`1 ≤ n` and `f'⁻¹[s, t]` is a critical band of `f'`, then `(f' ∘ σ)⁻¹[s, t] = σ⁻¹(f'⁻¹[s, t])` is a
critical band of `f' ∘ σ`, with the same critical value: `σ` is a homeomorphism matching the
critical points of `f' ∘ σ` with those of `f'`. -/
theorem IsCriticalBand.comp_diffeomorph (σ : M ≃ₘ^n⟮I, J⟯ M') (hn : 1 ≤ n) {s t : ℝ}
    (h : IsCriticalBand J f' s t) : IsCriticalBand I (f' ∘ σ) s t := by
  obtain ⟨c, hc, hcrit⟩ := h.exists_mem_Ioo_forall_eq
  exact ⟨σ.toHomeomorph.isCompact_preimage.2 h.isCompact, c, hc, fun x hx hfx ↦
    hcrit (σ x) (((σ.isLocalDiffeomorph x).mem_criticalPoints_comp_iff hn).1 hx) hfx⟩

/-- **Critical-band cuts under a diffeomorphism.** If `σ : M → M'` is a `C^n` diffeomorphism with
`1 ≤ n`, every critical-band cut of `f'` is a critical-band cut of `f' ∘ σ`. -/
theorem IsCriticalBandCut.comp_diffeomorph {a : ℤ → ℝ} (σ : M ≃ₘ^n⟮I, J⟯ M') (hn : 1 ≤ n)
    (h : IsCriticalBandCut J f' a) : IsCriticalBandCut I (f' ∘ σ) a :=
  ⟨fun q ↦ (h.isCriticalBand q).comp_diffeomorph σ hn⟩

end Diffeomorph

/-- **Critical-band cuts exist on compact manifolds with finitely many critical values.** A
continuous function `f` on a compact manifold with finitely many critical values has a
critical-band cut `a : ℤ → ℝ` which starts below and ends above all values of `f`, so that the
filtration `q ↦ {f ≤ a q}` is finite. -/
theorem exists_isCriticalBandCut_of_finite_image_criticalPoints [CompactSpace M]
    (hf : Continuous f) (hfin : (f '' criticalPoints I f).Finite) :
    ∃ a : ℤ → ℝ, IsCriticalBandCut I f a ∧ (∃ q₀, ∀ x, a q₀ < f x) ∧ ∃ q₁, ∀ x, f x ≤ a q₁ := by
  -- Cut at the points of a grid separating the critical values.
  obtain ⟨a, ha, hbot, htop, hreg, hsub⟩ := hfin.exists_strictMono_notMem_subsingleton_inter_Icc
  obtain ⟨m, hm⟩ := (isCompact_range hf).bddBelow
  obtain ⟨m', hm'⟩ := (isCompact_range hf).bddAbove
  obtain ⟨q₀, hq₀⟩ := (hbot.eventually (eventually_lt_atBot m)).exists
  obtain ⟨q₁, hq₁⟩ := (htop.eventually (eventually_ge_atTop m')).exists
  refine ⟨a, ⟨fun q ↦ ⟨(isClosed_Icc.preimage hf).isCompact, ?_⟩⟩,
    ⟨q₀, fun x ↦ hq₀.trans_le (hm (mem_range_self x))⟩,
    ⟨q₁, fun x ↦ (hm' (mem_range_self x)).trans hq₁⟩⟩
  by_cases hx : ∃ x ∈ criticalPoints I f, f x ∈ Icc (a q) (a (q + 1))
  · obtain ⟨x, hx, hfx⟩ := hx
    have hxC : f x ∈ f '' criticalPoints I f := mem_image_of_mem f hx
    exact ⟨f x, ⟨hfx.1.lt_of_ne fun h ↦ hreg q (by rwa [h]),
      hfx.2.lt_of_ne fun h ↦ hreg (q + 1) (by rwa [← h])⟩,
      fun y hy hfy ↦ hsub q ⟨mem_image_of_mem f hy, hfy⟩ ⟨hxC, hfx⟩⟩
  · push Not at hx
    have := ha (lt_add_one q)
    exact ⟨(a q + a (q + 1)) / 2, ⟨by linarith, by linarith⟩,
      fun y hy hfy ↦ absurd hfy (hx y hy)⟩

/-- **Critical-band cuts indexed by `ℕ`.** A continuous function `f` with finitely many critical
values on a compact manifold can be cut at regular values `s 0 ≤ s 1 ≤ ⋯ ≤ s (N + 1)`, with
`s 0 < f ≤ s (N + 1)`, such that each band `f⁻¹[s j, s (j + 1)]` is a critical band. This is the
form of a critical-band cut (`TauCeti.exists_isCriticalBandCut_of_finite_image_criticalPoints`)
taken by the Morse–Bott inequalities. -/
theorem exists_monotone_isCriticalBand_of_finite_image_criticalPoints [CompactSpace M]
    (hf : Continuous f) (hfin : (f '' criticalPoints I f).Finite) :
    ∃ (s : ℕ → ℝ) (N : ℕ), Monotone s ∧ (∀ x, s 0 < f x) ∧ (∀ x, f x ≤ s (N + 1)) ∧
      (∀ j, IsCriticalBand I f (s j) (s (j + 1))) ∧ ∀ j, IsRegularValue I 𝓘(ℝ) f (s j) := by
  obtain ⟨a, ha, ⟨q₀, hq₀⟩, ⟨q₁, hq₁⟩⟩ :=
    exists_isCriticalBandCut_of_finite_image_criticalPoints (I := I) hf hfin
  have hband (j : ℕ) : IsCriticalBand I f (a (q₀ + j)) (a (q₀ + (j + 1))) := by
    simpa [add_assoc] using ha.isCriticalBand (q₀ + j)
  refine ⟨fun j ↦ a (q₀ + j), (q₁ - q₀).toNat, fun j k hjk ↦ ha.monotone (by lia),
    fun x ↦ by simpa using hq₀ x, fun x ↦ (hq₁ x).trans (ha.monotone (by lia)), hband,
    fun j ↦ ?_⟩
  rcases j with _ | j
  · exact isRegularValue_of_notMem_range fun ⟨x, hx⟩ ↦ (by simpa using hq₀ x : _ < f x).ne' hx
  -- The critical value of a critical band lies strictly inside it, so its upper end is regular.
  obtain ⟨c, hc, hcrit⟩ := (hband j).exists_mem_Ioo_forall_eq
  refine isRegularValue_iff_notMem_image_criticalPoints.2 fun ⟨x, hx, hfx⟩ ↦ hc.2.ne ?_
  replace hfx : f x = a (q₀ + (j + 1)) := by simpa using hfx
  rw [← hcrit x hx ⟨hfx ▸ hc.1.le.trans hc.2.le, hfx.le⟩, hfx]

/-- **Critical-band cuts exist for Morse functions on compact manifolds.** A Morse function `f` on
a compact manifold has a critical-band cut `a : ℤ → ℝ` which starts below and ends above all values
of `f`, so that the filtration `q ↦ {f ≤ a q}` is finite. -/
theorem IsMorse.exists_isCriticalBandCut [IsManifold I 1 M] [CompactSpace M] (hf : IsMorse I f) :
    ∃ a : ℤ → ℝ, IsCriticalBandCut I f a ∧ (∃ q₀, ∀ x, a q₀ < f x) ∧ ∃ q₁, ∀ x, f x ≤ a q₁ :=
  exists_isCriticalBandCut_of_finite_image_criticalPoints hf.contMDiff.continuous
    (hf.finite_criticalPoints.image f)

/-! ### Counting critical points -/

variable (I) in
/-- The number of critical points of `f`, in `ℕ∞`; it is `⊤` when there are infinitely many. -/
noncomputable def totalCriticalCount (f : M → ℝ) : ℕ∞ := (criticalPoints I f).encard

variable (I) in
/-- The number of critical points of `f` of Morse index `j`, in `ℕ∞`; it is `⊤` when there are
infinitely many. -/
noncomputable def criticalCount (f : M → ℝ) (j : ℕ) : ℕ∞ :=
  {x ∈ criticalPoints I f | manifoldMorseIndex I f x = j}.encard

/-- The total critical count is the extended cardinality of the critical set. -/
theorem totalCriticalCount_def : totalCriticalCount I f = (criticalPoints I f).encard := (rfl)

/-- The critical count in index `j` is the extended cardinality of the critical points of index
`j`. -/
theorem criticalCount_def (j : ℕ) :
    criticalCount I f j = {x ∈ criticalPoints I f | manifoldMorseIndex I f x = j}.encard := (rfl)

/-- The critical count in index `j` vanishes exactly when no critical point has index `j`. -/
theorem criticalCount_eq_zero_iff (j : ℕ) :
    criticalCount I f j = 0 ↔ ∀ x ∈ criticalPoints I f, manifoldMorseIndex I f x ≠ j := by
  simp [criticalCount_def, encard_eq_zero, eq_empty_iff_forall_notMem]

/-- If every critical point has even index, then no critical point has odd index `j`. -/
theorem criticalCount_eq_zero_of_odd
    (heven : ∀ x ∈ criticalPoints I f, Even (manifoldMorseIndex I f x)) {j : ℕ} (hj : Odd j) :
    criticalCount I f j = 0 :=
  (criticalCount_eq_zero_iff j).2 fun x hx hxj ↦ Nat.not_even_iff_odd.2 hj (hxj ▸ heven x hx)

/-- If every critical point has even index, then no two critical points have indices differing by
one. -/
theorem forall_manifoldMorseIndex_ne_add_one_of_even
    (heven : ∀ x ∈ criticalPoints I f, Even (manifoldMorseIndex I f x)) :
    ∀ x ∈ criticalPoints I f, ∀ y ∈ criticalPoints I f,
      manifoldMorseIndex I f x ≠ manifoldMorseIndex I f y + 1 := fun x hx y hy h ↦
  Nat.even_add_one.1 (h ▸ heven x hx) (heven y hy)

/-- The number of critical points of a given index is at most the number of critical points. -/
theorem criticalCount_le_totalCriticalCount (j : ℕ) :
    criticalCount I f j ≤ totalCriticalCount I f := encard_le_encard (sep_subset _ _)

/-- The number of critical points of index `j` is the cardinality of the set of critical points
of index `j`; both are `0` when there are infinitely many. -/
theorem natCard_sep_criticalPoints_manifoldMorseIndex_eq_toNat_criticalCount (j : ℕ) :
    Nat.card {x ∈ criticalPoints I f | manifoldMorseIndex I f x = j} =
      (criticalCount I f j).toNat := by rw [Nat.card_coe_set_eq, ncard_def, criticalCount_def]

/-- The number of critical points of index `j` is the cardinality of the type of critical points
of index `j`; both are `0` when there are infinitely many. -/
@[simp]
theorem natCard_criticalPoints_manifoldMorseIndex_eq_toNat_criticalCount (j : ℕ) :
    Nat.card {p : criticalPoints I f // manifoldMorseIndex I f p = j} =
      (criticalCount I f j).toNat :=
  (Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ criticalPoints I f)
    (manifoldMorseIndex I f · = j))).trans
    (natCard_sep_criticalPoints_manifoldMorseIndex_eq_toNat_criticalCount j)

/-- A function on the empty manifold has no critical points. -/
@[simp]
theorem totalCriticalCount_of_isEmpty [IsEmpty M] : totalCriticalCount I f = 0 := by
  rw [totalCriticalCount_def, eq_empty_of_isEmpty (criticalPoints I f), encard_empty]

/-- On a manifold modelled on a zero-dimensional space every point is critical, so the number of
critical points of any function is the number of points; on a single point it is `1`. -/
theorem totalCriticalCount_of_subsingleton [Subsingleton E] :
    totalCriticalCount I f = ENat.card M := by
  rw [totalCriticalCount_def, criticalPoints_eq_univ_of_subsingleton, encard_univ]

/-- The number of critical points of a constant function is the number of points. -/
theorem totalCriticalCount_const (c : ℝ) : totalCriticalCount I (fun _ : M ↦ c) = ENat.card M := by
  rw [totalCriticalCount_def, criticalPoints_const, encard_univ]

/-- **A constant function has infinitely many critical points** on a nonempty manifold of positive
dimension, such as the circle: its critical count is `⊤`, not a junk natural number. -/
theorem totalCriticalCount_const_eq_top [Nontrivial E] [Nonempty M] (c : ℝ) :
    totalCriticalCount I (fun _ : M ↦ c) = ⊤ := by
  -- `M` is a `T1` space without isolated points, so every neighbourhood of a point is infinite.
  have := I.perfectSpace M
  have : T1Space H := I.isClosedEmbedding.isEmbedding.t1Space
  have := ChartedSpace.t1Space H M
  obtain ⟨x⟩ := ‹Nonempty M›
  rw [totalCriticalCount_def, criticalPoints_const, encard_eq_top_iff]
  exact infinite_of_mem_nhds x univ_mem

/-- On a manifold modelled on a zero-dimensional space every point is critical of index `0`, so
the number of critical points of index `0` is the number of points, possibly `⊤`. -/
@[simp]
theorem criticalCount_zero_of_subsingleton [Subsingleton E] :
    criticalCount I f 0 = ENat.card M := by simp [criticalCount_def, encard_univ]

/-- On a manifold modelled on a zero-dimensional space every Morse index is `0`, so there are no
critical points of positive index. -/
theorem criticalCount_eq_zero_of_subsingleton [Subsingleton E] {j : ℕ} (hj : j ≠ 0) :
    criticalCount I f j = 0 := by simp [criticalCount_def, hj.symm]

/-- A function and its negation have the same number of critical points. -/
@[simp]
theorem totalCriticalCount_neg : totalCriticalCount I (-f) = totalCriticalCount I f := by
  rw [totalCriticalCount_def, totalCriticalCount_def, criticalPoints_neg]

/-- The number of critical points of the restriction of `f` to an open submanifold `U` is the
number of critical points of `f` in `U`. -/
@[simp]
theorem totalCriticalCount_comp_subtypeVal {U : Opens M} :
    totalCriticalCount I (f ∘ Subtype.val : U → ℝ) = (criticalPoints I f ∩ U).encard := by
  rw [totalCriticalCount_def, criticalPoints_comp_subtypeVal,
    ← Subtype.val_injective.encard_image, image_preimage_eq_inter_range, Subtype.range_val]

/-- **The critical count of a disjoint union** `M ⊕ M'` is the sum of the critical counts of the
restrictions of the function to `M` and to `M'`. -/
@[simp]
theorem totalCriticalCount_sumElim {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']
    {g : M' → ℝ} :
    totalCriticalCount I (Sum.elim f g) = totalCriticalCount I f + totalCriticalCount I g := by
  simp only [totalCriticalCount_def, criticalPoints_sumElim]
  rw [encard_union_eq disjoint_image_inl_image_inr, Sum.inl_injective.encard_image,
    Sum.inr_injective.encard_image]

/-- **The critical count is additive over components.** If `M` has finitely many connected
components, the number of critical points of `f` is the sum over the components of the numbers of
critical points of `f` in each. -/
theorem totalCriticalCount_eq_finsum_connectedComponents [Finite (ConnectedComponents M)] :
    totalCriticalCount I f = ∑ᶠ C : ConnectedComponents M,
      (criticalPoints I f ∩ ConnectedComponents.mk ⁻¹' {C}).encard := by
  have hd : Pairwise (Disjoint on fun C : ConnectedComponents M ↦
      criticalPoints I f ∩ ConnectedComponents.mk ⁻¹' {C}) := fun _ _ h ↦
    ((disjoint_singleton.2 h).preimage _).mono inter_subset_right inter_subset_right
  rw [totalCriticalCount_def, ← encard_iUnion_of_finite hd, ← inter_iUnion, ← preimage_iUnion,
    iUnion_of_singleton, preimage_univ, inter_univ]

/-- **Additivity of the critical count.** If finitely many pairwise disjoint open subsets `U i`
cover `M`, for instance the connected components of a compact manifold, then the number of
critical points of `f` is the sum of the numbers of critical points of its restrictions to the
`U i`. -/
theorem totalCriticalCount_eq_sum {ι : Type*} [Fintype ι] (U : ι → Opens M)
    (hd : Pairwise (Disjoint on U)) (hU : ⨆ i, U i = ⊤) :
    totalCriticalCount I f = ∑ i, totalCriticalCount I (f ∘ (Subtype.val : U i → M)) := by
  have hd' : Pairwise (Disjoint on fun i ↦ criticalPoints I f ∩ U i) := fun i j hij ↦
    (Opens.coe_disjoint.mpr (hd hij)).inter_left' _ |>.inter_right' _
  simp_rw [totalCriticalCount_comp_subtypeVal, ← finsum_eq_sum_of_fintype,
    ← encard_iUnion_of_finite hd', ← inter_iUnion, ← Opens.coe_iSup, hU, Opens.coe_top,
    inter_univ, totalCriticalCount_def]

/-- **The component sum formula for critical points.** If `M` is locally connected with finitely
many connected components, for instance compact and boundaryless, then the number of critical
points of `f` is the sum over the components `C` of the numbers of critical points of the
restrictions of `f` to `C`, each component carrying its structure as an open submanifold. -/
theorem totalCriticalCount_eq_sum_connectedComponents [LocallyConnectedSpace M]
    [Fintype (ConnectedComponents M)] :
    totalCriticalCount I f =
      ∑ C : ConnectedComponents M, totalCriticalCount I (f ∘ (Subtype.val : C.opens → M)) :=
  totalCriticalCount_eq_sum _ ConnectedComponents.pairwise_disjoint_opens
    ConnectedComponents.iSup_opens

/-- A continuous function on a compact boundaryless manifold with at least two points has at least
two critical points: a point of maximum and a point of minimum, which can coincide only for a
constant function, all of whose points are critical. -/
theorem two_le_totalCriticalCount [I.Boundaryless] [CompactSpace M] [Nontrivial M]
    (hf : Continuous f) : 2 ≤ totalCriticalCount I f := by
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hf.continuousOn
  obtain ⟨q, -, hq⟩ := isCompact_univ.exists_isMinOn univ_nonempty hf.continuousOn
  rw [isMaxOn_univ_iff] at hp
  rw [isMinOn_univ_iff] at hq
  have hpair {x y : M} (hxy : x ≠ y) (hx : x ∈ criticalPoints I f)
      (hy : y ∈ criticalPoints I f) : 2 ≤ (criticalPoints I f).encard :=
    (encard_pair hxy).symm.le.trans (encard_le_encard (pair_subset hx hy))
  rw [totalCriticalCount_def]
  obtain hpq | rfl := ne_or_eq p q
  · exact hpair hpq
      (IsLocalMax.mem_criticalPoints (.of_forall hp) BoundarylessManifold.isInteriorPoint)
      (IsLocalMin.mem_criticalPoints (.of_forall hq) BoundarylessManifold.isInteriorPoint)
  · -- The maximum and the minimum are attained at the same point, so `f` is constant and every
    -- point is a local maximum.
    have hcrit (x : M) : x ∈ criticalPoints I f :=
      IsLocalMax.mem_criticalPoints (.of_forall fun y ↦ (hp y).trans (hq x))
        BoundarylessManifold.isInteriorPoint
    obtain ⟨x, y, hxy⟩ := exists_pair_ne M
    exact hpair hxy (hcrit x) (hcrit y)

/-- On a compact boundaryless manifold of positive dimension, every continuous function has at
least two critical points on each connected component, so its critical count is at least twice the
number of components. -/
theorem two_mul_card_connectedComponents_le_totalCriticalCount [I.Boundaryless] [CompactSpace M]
    [Nontrivial E] (hf : Continuous f) :
    2 * ENat.card (ConnectedComponents M) ≤ totalCriticalCount I f := by
  have : LocallyConnectedSpace H := I.toHomeomorph.locallyConnectedSpace
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  have : PerfectSpace H := perfectSpace_iff_forall_not_isolated.2 fun x ↦ by
    simpa using (PerfectSpace.not_isolated (I.toHomeomorph x)).map I.toHomeomorph.symm
  have := Fintype.ofFinite (ConnectedComponents M)
  rw [totalCriticalCount_eq_sum_connectedComponents, ENat.card_eq_coe_fintype_card, mul_comm,
    ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun C _ ↦ ?_
  -- Each component is a nonempty compact boundaryless manifold with no isolated points.
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
  have : Nonempty (ConnectedComponents.mk x).opens := ⟨⟨x, ConnectedComponents.mem_opens.2 rfl⟩⟩
  have := ChartedSpace.perfectSpace (H := H) (X := (ConnectedComponents.mk x).opens)
  have := PerfectSpace.nontrivial (ConnectedComponents.mk x).opens
  have : CompactSpace (ConnectedComponents.mk x).opens :=
    isCompact_iff_compactSpace.1 (ConnectedComponents.isClopen_opens _).isClosed.isCompact
  exact two_le_totalCriticalCount (hf.comp continuous_subtypeVal)

/-- A compact boundaryless manifold of positive dimension carrying a continuous function with fewer
than four critical points is preconnected, hence connected when nonempty: each connected component
carries at least two of the critical points. -/
theorem preconnectedSpace_of_totalCriticalCount_lt_four [I.Boundaryless] [CompactSpace M]
    [Nontrivial E] (hf : Continuous f) (h4 : totalCriticalCount I f < 4) : PreconnectedSpace M := by
  have hle := two_mul_card_connectedComponents_le_totalCriticalCount (I := I) hf
  have : Subsingleton (ConnectedComponents M) := by
    rw [← ENat.card_le_one_iff_subsingleton]
    by_contra! h
    have : (4 : ℕ∞) ≤ 2 * ENat.card (ConnectedComponents M) :=
      calc (4 : ℕ∞) = 2 * 2 := by norm_num
        _ ≤ 2 * ENat.card (ConnectedComponents M) := by
          gcongr; simpa [one_add_one_eq_two] using Order.add_one_le_of_lt h
    exact (this.trans hle).not_gt h4
  exact preconnectedSpace_iff_connectedComponent.2 fun x ↦ eq_univ_of_forall fun _ ↦
    ConnectedComponents.coe_eq_coe'.1 (Subsingleton.elim _ _)

/-- A continuous function on a compact boundaryless manifold with exactly two critical points
attains its minimum at one of them, `x₀`, and its maximum at the other, `x₁`. Either
`f x₀ < f x₁`, or `f` is constant, every point is critical, and `M` consists of `x₀` and `x₁`. -/
theorem exists_isMinOn_isMaxOn_of_totalCriticalCount_eq_two [I.Boundaryless] [CompactSpace M]
    (hf : Continuous f) (h2 : totalCriticalCount I f = 2) :
    ∃ x₀ x₁ : M, IsMinOn f univ x₀ ∧ IsMaxOn f univ x₁ ∧ x₀ ≠ x₁ ∧
      criticalPoints I f = {x₀, x₁} ∧
      (f x₀ < f x₁ ∨ (∀ x, f x = f x₀) ∧ criticalPoints I f = univ) := by
  obtain ⟨p, q, hpq, hpq'⟩ := encard_eq_two.1 ((totalCriticalCount_def (I := I)).symm.trans h2)
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn ⟨p, mem_univ p⟩ hf.continuousOn
  obtain ⟨x₁, -, hx₁⟩ := isCompact_univ.exists_isMaxOn ⟨p, mem_univ p⟩ hf.continuousOn
  rcases (hx₀ (mem_univ x₁)).lt_or_eq with hlt | hconst
  · -- The minimum and the maximum are two distinct critical points, so they are all of them.
    have h₀ := hx₀.mem_criticalPoints (I := I) BoundarylessManifold.isInteriorPoint
    have h₁ := hx₁.mem_criticalPoints (I := I) BoundarylessManifold.isInteriorPoint
    have hne : x₀ ≠ x₁ := fun h ↦ hlt.ne (congrArg f h)
    refine ⟨x₀, x₁, hx₀, hx₁, hne, ?_, .inl hlt⟩
    rw [hpq', mem_insert_iff, mem_singleton_iff] at h₀ h₁
    rw [hpq']
    ext x
    simp only [mem_insert_iff, mem_singleton_iff]
    grind
  -- A constant function: every point is a minimum and a maximum, and every point is critical.
  have hall (x : M) : f x = f x₀ := le_antisymm (hconst ▸ hx₁ (mem_univ x)) (hx₀ (mem_univ x))
  have hmin (x : M) : IsMinOn f univ x := isMinOn_univ_iff.2 fun y ↦ by rw [hall x, hall y]
  have hmax (x : M) : IsMaxOn f univ x := isMaxOn_univ_iff.2 fun y ↦ by rw [hall x, hall y]
  have hcrit : criticalPoints I f = univ :=
    eq_univ_of_forall fun x ↦ (hmin x).mem_criticalPoints BoundarylessManifold.isInteriorPoint
  exact ⟨p, q, hmin p, hmax q, hpq, hpq', .inr ⟨fun x ↦ by rw [hall x, hall p], hcrit⟩⟩

/-- There are no critical points of index larger than the dimension. -/
theorem criticalCount_eq_zero_of_finrank_lt {j : ℕ} (hj : Module.finrank ℝ E < j) :
    criticalCount I f j = 0 := by
  rw [criticalCount_def, encard_eq_zero, eq_empty_iff_forall_notMem]
  rintro x ⟨-, rfl⟩
  exact (manifoldMorseIndex_le_finrank.trans_lt hj).false

/-- The numbers of critical points of the indices `0, …, dim M` add up to the number of critical
points. -/
theorem sum_criticalCount_eq_totalCriticalCount :
    ∑ j ∈ Finset.range (Module.finrank ℝ E + 1), criticalCount I f j = totalCriticalCount I f := by
  have hU : criticalPoints I f = ⋃ j : Fin (Module.finrank ℝ E + 1),
      {x ∈ criticalPoints I f | manifoldMorseIndex I f x = j} := by
    ext x
    simp only [mem_iUnion]
    refine ⟨fun hx ↦ ⟨⟨manifoldMorseIndex I f x,
      Nat.lt_succ_of_le manifoldMorseIndex_le_finrank⟩, hx, rfl⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
  have hdisj : Pairwise (Disjoint on fun j : Fin (Module.finrank ℝ E + 1) ↦
      {x ∈ criticalPoints I f | manifoldMorseIndex I f x = j}) := fun i j hij ↦
    disjoint_left.2 fun x hi hj ↦ hij (Fin.ext (hi.2.symm.trans hj.2))
  rw [totalCriticalCount_def, hU, encard_iUnion_of_finite hdisj, finsum_eq_sum_of_fintype,
    ← Fin.sum_univ_eq_sum_range]
  rfl

/-- The signed count `∑ᵢ (-1)ⁱ cᵢ` of the critical points of `f`, by index, is the sum of `(-1)^λ`
over the critical points, `λ` being the Morse index, when the critical set is finite.
Here `n` is any bound for the dimension of `M`. -/
theorem sum_range_neg_one_pow_mul_toNat_criticalCount_eq_sum (h : (criticalPoints I f).Finite)
    {n : ℕ} (hn : Module.finrank ℝ E ≤ n) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (criticalCount I f i).toNat =
      ∑ x ∈ h.toFinset, (-1 : ℤ) ^ manifoldMorseIndex I f x := by
  rw [← sum_card_filter_nsmul_eq_sum_comp fun x _ ↦
      Finset.mem_range.2 (Nat.lt_succ_of_le (manifoldMorseIndex_le_finrank.trans hn))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : {x ∈ criticalPoints I f | manifoldMorseIndex I f x = i} =
      ↑({x ∈ h.toFinset | manifoldMorseIndex I f x = i} : Finset M) := by
    ext x
    simp
  rw [criticalCount_def, hi, encard_coe_eq_coe_finsetCard]
  simp [mul_comm]

/-- Terms of index above the dimension of `M` do not contribute to a signed count
`∑ᵢ (-1)ⁱ cᵢ` of critical points, so it may be truncated at `dim M`. -/
theorem sum_range_neg_one_pow_mul_toNat_criticalCount_of_finrank_le {n : ℕ}
    (hn : Module.finrank ℝ E ≤ n) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (criticalCount I f i).toNat =
      ∑ i ∈ Finset.range (Module.finrank ℝ E + 1), (-1 : ℤ) ^ i * (criticalCount I f i).toNat := by
  refine (Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun i _ hi' ↦ ?_).symm
  rw [criticalCount_eq_zero_of_finrank_lt (by simp_all), ENat.toNat_zero, Nat.cast_zero, mul_zero]

/-- **Parity of the critical count.** If `f` has finitely many critical points, their number is
congruent modulo `2` to the signed count `∑ᵢ (-1)ⁱ cᵢ`, for any bound `n` of the dimension of
`M`. -/
theorem toNat_totalCriticalCount_modEq_sum_range_neg_one_pow_mul_toNat_criticalCount
    (h : (criticalPoints I f).Finite) {n : ℕ} (hn : Module.finrank ℝ E ≤ n) :
    ((totalCriticalCount I f).toNat : ℤ) ≡
      ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (criticalCount I f i).toNat [ZMOD 2] := by
  rw [sum_range_neg_one_pow_mul_toNat_criticalCount_eq_sum h hn,
    totalCriticalCount_def, h.encard_eq_coe_toFinset_card, ENat.toNat_natCast,
    Finset.card_eq_sum_ones]
  push_cast
  refine Int.ModEq.sum fun x _ ↦ ?_
  exact (by simpa using ((show (-1 : ℤ) ≡ 1 [ZMOD 2] by decide).pow (manifoldMorseIndex I f x)) :
    (-1 : ℤ) ^ manifoldMorseIndex I f x ≡ 1 [ZMOD 2]).symm

/-- **Duality of critical counts.** Replacing a Morse function by its negation exchanges the
numbers of critical points of index `j` and `dim M - j`. -/
theorem IsMorse.criticalCount_neg (hf : IsMorse I f) {j : ℕ} (hj : j ≤ Module.finrank ℝ E) :
    criticalCount I (-f) j = criticalCount I f (Module.finrank ℝ E - j) := by
  rw [criticalCount_def, criticalCount_def, criticalPoints_neg]
  congr 1
  refine sep_ext_iff.2 fun x hx ↦ ?_
  have := (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
    hx).manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
  omega

/-- **Critical points of complementary index.** For a Morse function `f`, the critical points of
`-f` of index `j` are the critical points of `f` of index `k`, when `j + k = dim M`. This is the
generator-level form of `TauCeti.IsMorse.criticalCount_neg`. -/
def IsMorse.criticalPointsIndexNegEquiv (hf : IsMorse I f) {j k : ℕ}
    (hjk : j + k = Module.finrank ℝ E) :
    {p : criticalPoints I (-f) // manifoldMorseIndex I (-f) p = j} ≃
      {p : criticalPoints I f // manifoldMorseIndex I f p = k} :=
  (Set.equivOfEq criticalPoints_neg).subtypeEquiv fun p ↦ by
    have := (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
      (by simpa using p.property)).manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
    simp only [Set.equivOfEq_apply]
    omega

/-- The equivalence `TauCeti.IsMorse.criticalPointsIndexNegEquiv` does not move the underlying
point. -/
@[simp]
theorem IsMorse.coe_criticalPointsIndexNegEquiv_apply (hf : IsMorse I f) {j k : ℕ}
    (hjk : j + k = Module.finrank ℝ E)
    (p : {p : criticalPoints I (-f) // manifoldMorseIndex I (-f) p = j}) :
    ((hf.criticalPointsIndexNegEquiv hjk p : criticalPoints I f) : M) = p := by
  simp [criticalPointsIndexNegEquiv]

/-- The inverse of `TauCeti.IsMorse.criticalPointsIndexNegEquiv` does not move the underlying
point. -/
@[simp]
theorem IsMorse.coe_criticalPointsIndexNegEquiv_symm_apply (hf : IsMorse I f) {j k : ℕ}
    (hjk : j + k = Module.finrank ℝ E)
    (q : {q : criticalPoints I f // manifoldMorseIndex I f q = k}) :
    (((hf.criticalPointsIndexNegEquiv hjk).symm q : criticalPoints I (-f)) : M) = q := by
  simp [criticalPointsIndexNegEquiv]

/-- The critical points of index `i` of `-f` with values in `(-b, -a]` are the critical points of
`f` with values in `[a, b)` and complementary index `dim M - i`. -/
theorem IsMorse.setOf_neg_band_eq (hf : IsMorse I f) (a b : ℝ) (i : ℕ) :
    {x ∈ criticalPoints I (-f) ∩ (-f) ⁻¹' Ioc (-b) (-a) | manifoldMorseIndex I (-f) x = i} =
      {x ∈ criticalPoints I f ∩ f ⁻¹' Ico a b |
        manifoldMorseIndex I f x + i = Module.finrank ℝ E} := by
  ext x
  simp only [criticalPoints_neg, mem_ofPred_eq, mem_inter_iff, mem_preimage, Pi.neg_apply,
    mem_Ioc, mem_Ico, neg_lt_neg_iff, neg_le_neg_iff]
  constructor <;> rintro ⟨⟨hx, h₁, h₂⟩, h₃⟩ <;>
  · have := (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
      hx).manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
    exact ⟨⟨hx, h₂, h₁⟩, by omega⟩

/-- If `f` is a Morse function on all of `M` whose band `f ⁻¹' [a, b]` is compact and whose
endpoints `a` and `b` are regular values, then `-f` is a Morse function on all of `M` whose band
`(-f) ⁻¹' [-b, -a]` is compact and whose endpoints `-b` and `-a` are regular values. -/
theorem IsMorse.neg_band (hf : IsMorse I f) {a b : ℝ}
    (hcompact : IsCompact (f ⁻¹' Icc a b)) (ha : IsRegularValue I 𝓘(ℝ) f a)
    (hb : IsRegularValue I 𝓘(ℝ) f b) :
    IsMorse I (-f) ∧ IsCompact ((-f) ⁻¹' Icc (-b) (-a)) ∧ IsRegularValue I 𝓘(ℝ) (-f) (-b) ∧
      IsRegularValue I 𝓘(ℝ) (-f) (-a) :=
  ⟨hf.neg, by rwa [preimage_neg_Icc_neg], isRegularValue_neg_iff.2 (by rwa [neg_neg]),
    isRegularValue_neg_iff.2 (by rwa [neg_neg])⟩

/-- **Signed counts of `f` and `-f`.** For a Morse function `f` on a manifold of dimension `m`, the
signed counts `∑ᵢ (-1)ⁱ cᵢ` of the critical points of `-f` and of `f` differ by the factor `(-1)ᵐ`,
since the critical points of index `i` of `-f` are those of index `m - i` of `f`. -/
theorem IsMorse.sum_range_neg_one_pow_mul_toNat_criticalCount_neg (hf : IsMorse I f) {n : ℕ}
    (hn : Module.finrank ℝ E ≤ n) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (criticalCount I (-f) i).toNat =
      (-1) ^ Module.finrank ℝ E *
        ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (criticalCount I f i).toNat := by
  rw [sum_range_neg_one_pow_mul_toNat_criticalCount_of_finrank_le hn,
    sum_range_neg_one_pow_mul_toNat_criticalCount_of_finrank_le hn, Finset.mul_sum,
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi : i ≤ Module.finrank ℝ E := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
  rw [add_tsub_cancel_right, hf.criticalCount_neg (Nat.sub_le _ _), Nat.sub_sub_self hi]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hi
  simp [hd, pow_add, mul_assoc, ← mul_assoc ((-1 : ℤ) ^ i), ← mul_pow]

section Compact

variable [IsManifold I 1 M] [CompactSpace M]

/-- A Morse function on a compact manifold has finitely many critical points. -/
theorem IsMorse.totalCriticalCount_ne_top (hf : IsMorse I f) : totalCriticalCount I f ≠ ⊤ :=
  encard_ne_top_iff.2 hf.finite_criticalPoints

/-- A Morse function on a compact manifold has finitely many critical points of each index. -/
theorem IsMorse.criticalCount_ne_top (hf : IsMorse I f) (j : ℕ) : criticalCount I f j ≠ ⊤ :=
  ne_top_of_le_ne_top hf.totalCriticalCount_ne_top (criticalCount_le_totalCriticalCount j)

end Compact

/-! ### Critical points of extreme index -/

section Extreme

variable [I.Boundaryless] [CompactSpace M] [Nonempty M]

/-- A `C²` function on a nonempty compact boundaryless manifold has a critical point of index `0`,
at a point of minimum. -/
theorem criticalCount_zero_ne_zero (hf : ContMDiff I 𝓘(ℝ) 2 f) : criticalCount I f 0 ≠ 0 := by
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty hf.continuous.continuousOn
  have hmin : IsLocalMin f x := hx.isLocalMin Filter.univ_mem
  rw [criticalCount_def]
  exact encard_ne_zero_of_mem
    ⟨hmin.mem_criticalPoints BoundarylessManifold.isInteriorPoint,
      manifoldMorseIndex_eq_zero_of_isLocalMin ((hf x).of_le one_le_two)
        BoundarylessManifold.isInteriorPoint hmin⟩

/-- A Morse function on a nonempty compact boundaryless manifold has a critical point of index
the dimension of the manifold, at a point of maximum. -/
theorem IsMorse.criticalCount_finrank_ne_zero (hf : IsMorse I f) :
    criticalCount I f (Module.finrank ℝ E) ≠ 0 := by
  have h := criticalCount_zero_ne_zero (I := I) (hf.neg.contMDiff.of_le (by norm_cast))
  rwa [hf.criticalCount_neg (Nat.zero_le _), Nat.sub_zero] at h

end Extreme

end TauCeti
