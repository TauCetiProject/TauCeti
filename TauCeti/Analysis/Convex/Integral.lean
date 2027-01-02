/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Algebra.Order.Interval.Set.Group
import TauCeti.Analysis.CompletelyMonotone.Power
import TauCeti.Analysis.Convex.Function.Basic
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.Convex.Monotone
import TauCeti.Analysis.Convex.Subdifferential.Nonempty

/-!
# Variants of Jensen's inequality, and integrability of convex functions

Mathlib proves Jensen's inequality `g (⨍ x, f x ∂μ) ≤ ⨍ x, g (f x) ∂μ` for a Bochner integrable
`f : α → E` with values almost everywhere in a closed convex set `s`, and a convex function `g`
that is *continuous* on `s` (`ConvexOn.map_average_le`). This file weakens continuity to lower
semicontinuity on `s`. A convex function that is lower semicontinuous on a closed convex set need
not be continuous at its boundary, and in infinite dimensions closed convex sets often have empty
interior. For instance, on `s = {(x, y) ∈ ℝ² | y ^ 2 ≤ x ≤ 1}` the function with
`g (x, y) = y ^ 2 / x` for `x > 0` and `g (0, 0) = 0` is convex (a perspective of `y ^ 2`) and
lower semicontinuous on `s` (as `g ≥ 0 = g (0, 0)`), but not continuous at the origin, since
`g = 1` along the curve `x = y ^ 2`. Only the values of `g` on `s` matter, so a convex function
defined on `s` alone may be extended to `E` arbitrarily.

Jensen's inequality also holds on an *open* convex set `s` for a function continuous on `s`
(`ConcaveOn.le_map_integral_of_isOpen`): the integral of `f` then lies in `s` itself
(`Convex.integral_mem_of_isOpen`), and the function has a supporting affine function there
(`ConcaveOn.exists_continuousLinearMap_le_add`). The set `s` must be open in the ambient space
`E`. A convex cone that is open only within a subspace, such as the positive definite matrices
among the Hermitian ones, is handled through its preimage under a continuous linear projection
onto that subspace, such as the Hermitian part. This covers functions like the matrix logarithm,
which have no continuous extension to the boundary of the cone.

On an open convex set, equality holds in Jensen's inequality exactly when some supporting affine
function `y ↦ g m + ℓ (y - m)` of `g` at the mean `m = ∫ f` agrees with `g ∘ f` almost everywhere
(`ConvexOn.map_integral_eq_integral_comp_iff_of_continuousAt`, for `g` continuous at `m`;
`ConvexOn.map_integral_eq_integral_comp_iff` on the real line, where the slope `ℓ` is
multiplication by a real number and continuity is automatic).

The file also shows that a real function convex or concave on a compact interval `Icc a b` is
integrable there for every locally finite measure (`ConvexOn.integrableOn_Icc`,
`ConcaveOn.integrableOn_Icc`), with no continuity hypothesis at the endpoints. On a half-line, a
convex function integrable against `t⁻²` is nonincreasing
(`ConvexOn.antitoneOn_of_integrableOn_div_sq`), since otherwise it would grow at least linearly.
The increment `f b - f a` of a function convex and continuous on `[a, b]` is the integral of its
right derivative (`ConvexOn.integral_rightDeriv`), which is integrable even if it is unbounded near
`a` or `b`.
A function convex on `(c, ∞)` with limit `0` at `+∞` is the integral of minus its right derivative
over `(t, ∞)` (`ConvexOn.ofReal_eq_setLIntegral_Ioi_neg_derivWithin`). On a whole
finite-dimensional space of positive dimension, the exponential of a convex function is never
integrable for an additive Haar measure (`ConvexOn.lintegral_exp_eq_top`).

## Implementation notes

Lower semicontinuity of `g` on the closed set `s` is exactly closedness of the epigraph
`{p | p.1 ∈ s ∧ g p.1 ≤ p.2}` (`lowerSemicontinuousOn_iff_isClosed_epigraph`), and the epigraph of
a convex function is convex, so `Convex.average_mem` applies to `x ↦ (f x, g (f x))`. Concave,
upper semicontinuous functions are treated through hypographs.

On an open convex set, `∫ f ∈ s` follows by separating `∫ f` from `s` with a continuous linear
functional (`geometric_hahn_banach_open_point`). Integrating a supporting affine function of `g`
at `∫ f` (`ConcaveOn.exists_continuousLinearMap_le_add`, from
`TauCeti.Analysis.Convex.Subdifferential.Nonempty`) gives the inequality.

The semicontinuous statements, their order and their proofs are adapted from Mathlib's
`Mathlib/Analysis/Convex/Integral.lean` (`ConvexOn.average_mem_epigraph`,
`ConcaveOn.average_mem_hypograph`, `ConvexOn.map_average_le`, `ConvexOn.map_set_average_le`,
`ConvexOn.map_integral_le` and their concave counterparts), with `ContinuousOn` replaced by
semicontinuity through `lowerSemicontinuousOn_iff_isClosed_epigraph` and
`upperSemicontinuousOn_iff_isClosed_hypograph`.

## Main results

* `ConvexOn.map_average_le_of_lowerSemicontinuousOn`,
  `ConvexOn.map_setAverage_le_of_lowerSemicontinuousOn` and
  `ConvexOn.map_integral_le_of_lowerSemicontinuousOn`: Jensen's inequality for averages over a
  finite nonzero measure, for averages over a set of finite positive measure, and for integrals
  against a probability measure, for convex functions lower semicontinuous on a closed convex set.
* `ConcaveOn.le_map_average_of_upperSemicontinuousOn`,
  `ConcaveOn.le_map_setAverage_of_upperSemicontinuousOn` and
  `ConcaveOn.le_map_integral_of_upperSemicontinuousOn`: the concave counterparts.
* `Convex.integral_mem_of_isOpen`: an integral against a probability measure of a function with
  values almost everywhere in an open convex set lies in that set.
* `Convex.setAverage_mem_interior`: the barycenter of a convex set of positive finite Haar measure
  is an interior point of the set.
* `ConvexOn.map_integral_le_of_isOpen`, `ConcaveOn.le_map_integral_of_isOpen`: Jensen's
  inequality for integrals against a probability measure, for functions convex (or concave) and
  continuous on an open convex set.
* `Real.rpow_average_le_average_rpow`: Jensen's inequality for the powers `x ↦ x ^ p` with `p ≤ 0`
  or `1 ≤ p`.
* `ConvexOn.map_integral_eq_integral_comp_iff_of_continuousAt`,
  `ConvexOn.map_integral_eq_integral_comp_iff`: the equality case of Jensen's inequality on an
  open convex set of a real Banach space, for a convex function continuous at the mean, and on an
  open convex subset of `ℝ`.
* `ConcaveOn.map_integral_eq_integral_comp_iff_of_continuousAt` and
  `ConcaveOn.map_integral_eq_integral_comp_iff` give the corresponding criteria for concave
  functions using supporting affine functions from above.
* `MeasureTheory.Integrable.integral_mem_closedConvexHull_image`,
  `MeasureTheory.Integrable.average_mem_closedConvexHull_image` and
  `MeasureTheory.IntegrableOn.setAverage_mem_closedConvexHull_image`: an integral against a
  probability measure, or an average, lies in the closed convex hull of the values of the
  function on any set of full measure.
* `ConvexOn.integrableOn_Icc`, `ConcaveOn.integrableOn_Icc`: a real function convex (or concave)
  on `Icc a b` is integrable there for every locally finite measure. It need not be continuous at
  the endpoints, but it is continuous on `Ioo a b` and bounded on `Icc a b`.
* `ConvexOn.antitoneOn_of_integrableOn_div_sq`: a function `φ` convex on `[Y, ∞)` with `φ(t) / t²`
  integrable on `(Y, ∞)` is nonincreasing on `[Y, ∞)`.
* `ConvexOn.intervalIntegrable_rightDeriv`, `ConvexOn.integral_rightDeriv`: the right derivative of
  a function `f` convex and continuous on `[a, b]` is integrable, with integral `f b - f a`.
* `ConvexOn.ofReal_eq_setLIntegral_Ioi_neg_derivWithin`: a function that is convex on `(c, ∞)` and
  tends to `0` at `+∞` is the integral of minus its right derivative.
* `ConvexOn.lintegral_exp_eq_top`: the exponential of a convex function on a finite-dimensional
  real normed space of positive dimension has infinite integral for every additive Haar measure.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Propositions 1.2.11 and 1.2.12.
* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, 2nd ed., Cambridge University
  Press, 1952, Theorem 90, p. 74 (the equality case).
-/

public section

open MeasureTheory Set
open scoped ENNReal Topology

variable {α E : Type*} {m0 : MeasurableSpace α} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {μ : Measure α} {s : Set E} {t : Set α} {f : α → E} {g : E → ℝ}

/-! ### Jensen's inequality for semicontinuous functions -/

/-- If `g` is convex and lower semicontinuous on a closed convex set `s`, `μ` is a finite nonzero
measure and `f` sends `μ`-almost every point to `s`, then the pair of averages of `f` and `g ∘ f`
lies in the epigraph of `g` over `s`, provided both `f` and `g ∘ f` are integrable. -/
theorem ConvexOn.average_mem_epigraph_of_lowerSemicontinuousOn [IsFiniteMeasure μ] [NeZero μ]
    (hg : ConvexOn ℝ s g) (hgc : LowerSemicontinuousOn g s) (hsc : IsClosed s)
    (hfs : ∀ᵐ x ∂μ, f x ∈ s) (hfi : Integrable f μ) (hgi : Integrable (g ∘ f) μ) :
    (⨍ x, f x ∂μ, ⨍ x, g (f x) ∂μ) ∈ {p : E × ℝ | p.1 ∈ s ∧ g p.1 ≤ p.2} :=
  average_pair hfi hgi ▸ hg.convex_epigraph.average_mem
    ((lowerSemicontinuousOn_iff_isClosed_epigraph hsc).1 hgc)
    (hfs.mono fun _ hx ↦ ⟨hx, le_rfl⟩) (hfi.prodMk hgi)

/-- If `g` is concave and upper semicontinuous on a closed convex set `s`, `μ` is a finite nonzero
measure and `f` sends `μ`-almost every point to `s`, then the pair of averages of `f` and `g ∘ f`
lies in the hypograph of `g` over `s`, provided both `f` and `g ∘ f` are integrable. -/
theorem ConcaveOn.average_mem_hypograph_of_upperSemicontinuousOn [IsFiniteMeasure μ] [NeZero μ]
    (hg : ConcaveOn ℝ s g) (hgc : UpperSemicontinuousOn g s) (hsc : IsClosed s)
    (hfs : ∀ᵐ x ∂μ, f x ∈ s) (hfi : Integrable f μ) (hgi : Integrable (g ∘ f) μ) :
    (⨍ x, f x ∂μ, ⨍ x, g (f x) ∂μ) ∈ {p : E × ℝ | p.1 ∈ s ∧ p.2 ≤ g p.1} :=
  average_pair hfi hgi ▸ hg.convex_hypograph.average_mem
    ((upperSemicontinuousOn_iff_isClosed_hypograph hsc).1 hgc)
    (hfs.mono fun _ hx ↦ ⟨hx, le_rfl⟩) (hfi.prodMk hgi)

/-- **Jensen's inequality** for lower semicontinuous functions: if `g` is convex and lower
semicontinuous on a closed convex set `s`, `μ` is a finite nonzero measure and `f` sends
`μ`-almost every point to `s`, then the value of `g` at the average of `f` is at most the average
of `g ∘ f`, provided both `f` and `g ∘ f` are integrable. -/
theorem ConvexOn.map_average_le_of_lowerSemicontinuousOn [IsFiniteMeasure μ] [NeZero μ]
    (hg : ConvexOn ℝ s g) (hgc : LowerSemicontinuousOn g s) (hsc : IsClosed s)
    (hfs : ∀ᵐ x ∂μ, f x ∈ s) (hfi : Integrable f μ) (hgi : Integrable (g ∘ f) μ) :
    g (⨍ x, f x ∂μ) ≤ ⨍ x, g (f x) ∂μ :=
  (hg.average_mem_epigraph_of_lowerSemicontinuousOn hgc hsc hfs hfi hgi).2

/-- **Jensen's inequality** for upper semicontinuous functions: if `g` is concave and upper
semicontinuous on a closed convex set `s`, `μ` is a finite nonzero measure and `f` sends
`μ`-almost every point to `s`, then the average of `g ∘ f` is at most the value of `g` at the
average of `f`, provided both `f` and `g ∘ f` are integrable. -/
theorem ConcaveOn.le_map_average_of_upperSemicontinuousOn [IsFiniteMeasure μ] [NeZero μ]
    (hg : ConcaveOn ℝ s g) (hgc : UpperSemicontinuousOn g s) (hsc : IsClosed s)
    (hfs : ∀ᵐ x ∂μ, f x ∈ s) (hfi : Integrable f μ) (hgi : Integrable (g ∘ f) μ) :
    ⨍ x, g (f x) ∂μ ≤ g (⨍ x, f x ∂μ) :=
  (hg.average_mem_hypograph_of_upperSemicontinuousOn hgc hsc hfs hfi hgi).2

/-- **Jensen's inequality** for lower semicontinuous functions and set averages: if `g` is convex
and lower semicontinuous on a closed convex set `s` and `f` sends almost every point of a set `t`
of finite positive measure to `s`, then the value of `g` at the average of `f` over `t` is at most
the average of `g ∘ f` over `t`, provided both `f` and `g ∘ f` are integrable on `t`. -/
theorem ConvexOn.map_setAverage_le_of_lowerSemicontinuousOn (hg : ConvexOn ℝ s g)
    (hgc : LowerSemicontinuousOn g s) (hsc : IsClosed s) (h0 : μ t ≠ 0) (ht : μ t ≠ ∞)
    (hfs : ∀ᵐ x ∂μ.restrict t, f x ∈ s) (hfi : IntegrableOn f t μ)
    (hgi : IntegrableOn (g ∘ f) t μ) :
    g (⨍ x in t, f x ∂μ) ≤ ⨍ x in t, g (f x) ∂μ :=
  have := Fact.mk ht.lt_top
  have := NeZero.mk h0
  hg.map_average_le_of_lowerSemicontinuousOn hgc hsc hfs hfi hgi

/-- **Jensen's inequality** for upper semicontinuous functions and set averages: if `g` is concave
and upper semicontinuous on a closed convex set `s` and `f` sends almost every point of a set `t`
of finite positive measure to `s`, then the average of `g ∘ f` over `t` is at most the value of
`g` at the average of `f` over `t`, provided both `f` and `g ∘ f` are integrable on `t`. -/
theorem ConcaveOn.le_map_setAverage_of_upperSemicontinuousOn (hg : ConcaveOn ℝ s g)
    (hgc : UpperSemicontinuousOn g s) (hsc : IsClosed s) (h0 : μ t ≠ 0) (ht : μ t ≠ ∞)
    (hfs : ∀ᵐ x ∂μ.restrict t, f x ∈ s) (hfi : IntegrableOn f t μ)
    (hgi : IntegrableOn (g ∘ f) t μ) :
    ⨍ x in t, g (f x) ∂μ ≤ g (⨍ x in t, f x ∂μ) :=
  have := Fact.mk ht.lt_top
  have := NeZero.mk h0
  hg.le_map_average_of_upperSemicontinuousOn hgc hsc hfs hfi hgi

/-- **Jensen's inequality** for lower semicontinuous functions and probability measures: if `g` is
convex and lower semicontinuous on a closed convex set `s` and `f` sends `μ`-almost every point to
`s`, then `g (∫ f) ≤ ∫ g ∘ f`, provided both `f` and `g ∘ f` are integrable. -/
theorem ConvexOn.map_integral_le_of_lowerSemicontinuousOn [IsProbabilityMeasure μ]
    (hg : ConvexOn ℝ s g) (hgc : LowerSemicontinuousOn g s) (hsc : IsClosed s)
    (hfs : ∀ᵐ x ∂μ, f x ∈ s) (hfi : Integrable f μ) (hgi : Integrable (g ∘ f) μ) :
    g (∫ x, f x ∂μ) ≤ ∫ x, g (f x) ∂μ := by
  simpa only [average_eq_integral] using
    hg.map_average_le_of_lowerSemicontinuousOn hgc hsc hfs hfi hgi

/-- **Jensen's inequality** for upper semicontinuous functions and probability measures: if `g` is
concave and upper semicontinuous on a closed convex set `s` and `f` sends `μ`-almost every point to
`s`, then `∫ g ∘ f ≤ g (∫ f)`, provided both `f` and `g ∘ f` are integrable. -/
theorem ConcaveOn.le_map_integral_of_upperSemicontinuousOn [IsProbabilityMeasure μ]
    (hg : ConcaveOn ℝ s g) (hgc : UpperSemicontinuousOn g s) (hsc : IsClosed s)
    (hfs : ∀ᵐ x ∂μ, f x ∈ s) (hfi : Integrable f μ) (hgi : Integrable (g ∘ f) μ) :
    ∫ x, g (f x) ∂μ ≤ g (∫ x, f x ∂μ) := by
  simpa only [average_eq_integral] using
    hg.le_map_average_of_upperSemicontinuousOn hgc hsc hfs hfi hgi

/-! ### Jensen's inequality on open convex sets -/

/-- The integral of an integrable function against a probability measure lies in every open convex
set that contains almost all of its values. -/
theorem Convex.integral_mem_of_isOpen [IsProbabilityMeasure μ] (hs : Convex ℝ s) (hso : IsOpen s)
    (hfs : ∀ᵐ x ∂μ, f x ∈ s) (hfi : Integrable f μ) : ∫ x, f x ∂μ ∈ s := by
  by_contra h
  -- A functional separating `∫ f` from `s` is strictly smaller at almost every value of `f`, so
  -- its integral along `f`, which is its value at `∫ f`, would be strictly smaller too.
  obtain ⟨φ, hφ⟩ := geometric_hahn_banach_open_point hs hso h
  have hpos : ∀ᵐ x ∂μ, 0 < φ (∫ x, f x ∂μ) - φ (f x) :=
    hfs.mono fun x hx ↦ sub_pos.2 (hφ _ hx)
  have hzero : ∫ x, (φ (∫ x, f x ∂μ) - φ (f x)) ∂μ = 0 := by
    rw [integral_sub (integrable_const _) (φ.integrable_comp hfi), φ.integral_comp_comm hfi]
    simp
  obtain ⟨x, hx, hx0⟩ := (hpos.and ((integral_eq_zero_iff_of_nonneg_ae
    (hpos.mono fun _ h ↦ h.le) ((integrable_const _).sub (φ.integrable_comp hfi))).1 hzero)).exists
  exact hx.ne' hx0

/-- **The barycenter of a convex set is an interior point.** For an additive Haar measure `μ` on a
finite-dimensional real normed space, the barycenter of a convex set of positive finite measure
lies in its interior. The set need not be closed or Borel measurable. -/
theorem Convex.setAverage_mem_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {s : Set E} (hs : Convex ℝ s) (h0 : μ s ≠ 0) (htop : μ s ≠ ∞) :
    ⨍ x in s, x ∂μ ∈ interior s := by
  have hb : Bornology.IsBounded s := (Measure.isBounded_iff_measure_ne_top_of_convex μ hs
    (hs.addHaar_pos_iff_interior_nonempty.1 (pos_iff_ne_zero.2 h0))).2 htop
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 htop
  have : NeZero (μ.restrict s) := ⟨by simpa using h0⟩
  have hint : Integrable (fun x ↦ x) (μ.restrict s) := by
    obtain ⟨R, hR⟩ := hb.exists_norm_le
    exact .of_bound measurable_id.aestronglyMeasurable R
      ((ae_restrict_mem₀ (hs.nullMeasurableSet μ)).mono hR)
  rw [average_eq']
  exact hs.interior.integral_mem_of_isOpen isOpen_interior
    (Measure.ae_smul_measure (hs.ae_restrict_mem_interior μ) _)
    (hint.smul_measure (by simpa using h0))

/-- **Jensen's inequality** on open convex sets: if `g` is concave and continuous on an open convex
set `s` and `f` sends `μ`-almost every point to `s`, then `∫ g ∘ f ≤ g (∫ f)` for a probability
measure `μ`, provided both `f` and `g ∘ f` are integrable. -/
theorem ConcaveOn.le_map_integral_of_isOpen [IsProbabilityMeasure μ] (hg : ConcaveOn ℝ s g)
    (hgc : ContinuousOn g s) (hso : IsOpen s) (hfs : ∀ᵐ x ∂μ, f x ∈ s) (hfi : Integrable f μ)
    (hgi : Integrable (g ∘ f) μ) : ∫ x, g (f x) ∂μ ≤ g (∫ x, f x ∂μ) := by
  set m := ∫ x, f x ∂μ
  have hm : s ∈ 𝓝 m := hso.mem_nhds (hg.1.integral_mem_of_isOpen hso hfs hfi)
  -- Integrate a supporting affine function `x ↦ g m + ℓ (x - m)` of `g` at `m`.
  obtain ⟨ℓ, hℓ⟩ := hg.exists_continuousLinearMap_le_add hm (hgc.continuousAt hm)
  calc ∫ x, g (f x) ∂μ ≤ ∫ x, (g m + ℓ (f x - m)) ∂μ :=
        integral_mono_ae hgi ((integrable_const _).add (ℓ.integrable_comp (hfi.sub
          (integrable_const m)))) (hfs.mono fun x hx ↦ hℓ _ hx)
    _ = g m := by
        have hfm : Integrable (fun x ↦ f x - m) μ := hfi.sub (integrable_const m)
        rw [integral_add (integrable_const _) (ℓ.integrable_comp hfm), ℓ.integral_comp_comm hfm,
          integral_sub hfi (integrable_const m)]
        simp [m]

/-- **Jensen's inequality** on open convex sets: if `g` is convex and continuous on an open convex
set `s` and `f` sends `μ`-almost every point to `s`, then `g (∫ f) ≤ ∫ g ∘ f` for a probability
measure `μ`, provided both `f` and `g ∘ f` are integrable. -/
theorem ConvexOn.map_integral_le_of_isOpen [IsProbabilityMeasure μ] (hg : ConvexOn ℝ s g)
    (hgc : ContinuousOn g s) (hso : IsOpen s) (hfs : ∀ᵐ x ∂μ, f x ∈ s) (hfi : Integrable f μ)
    (hgi : Integrable (g ∘ f) μ) : g (∫ x, f x ∂μ) ≤ ∫ x, g (f x) ∂μ := by
  simpa [integral_neg] using hg.neg.le_map_integral_of_isOpen hgc.neg hso hfs hfi hgi.neg

/-! ### Jensen's inequality for real powers -/

/-- **Jensen's inequality for real powers.** For `p ≤ 0` or `1 ≤ p` and a function `f` positive
almost everywhere on a finite nonzero measure, the `p`-th power of the average of `f` is at most the
average of `f ^ p`, provided `f ^ p` is integrable. If `f` is not integrable its average is `0` by
convention, and the inequality still holds. -/
theorem Real.rpow_average_le_average_rpow {α : Type*} {m0 : MeasurableSpace α} {μ : Measure α}
    [IsFiniteMeasure μ] [NeZero μ] {f : α → ℝ} {p : ℝ} (hp : p ≤ 0 ∨ 1 ≤ p)
    (hf : ∀ᵐ x ∂μ, 0 < f x) (hfp : Integrable (fun x ↦ f x ^ p) μ) :
    (⨍ x, f x ∂μ) ^ p ≤ ⨍ x, f x ^ p ∂μ := by
  have hpos : 0 ≤ ⨍ x, f x ^ p ∂μ :=
    integral_nonneg_of_ae ((Measure.ae_smul_measure hf _).mono fun x hx ↦ (rpow_pos_of_pos hx p).le)
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  by_cases hfi : Integrable f μ
  · have hconv : ConvexOn ℝ (Ioi 0) fun x : ℝ ↦ x ^ p := by
      rcases hp with hp | hp
      · simpa using (TauCeti.isCompletelyMonotoneOnIoi_rpow_neg (neg_nonneg.2 hp)).convexOn
      · exact (convexOn_rpow hp).subset Ioi_subset_Ici_self (convex_Ioi 0)
    -- the average is the integral against the normalised measure
    exact hconv.map_integral_le_of_isOpen (continuousOn_id.rpow_const fun x hx ↦ .inl hx.ne')
      isOpen_Ioi (Measure.ae_smul_measure hf _) hfi.to_average hfp.to_average
  · have h0 : ⨍ x, f x ∂μ = 0 := by rw [average_eq, integral_undef hfi, smul_zero]
    rwa [h0, zero_rpow hp0]

/-! ### The equality case of Jensen's inequality on open convex sets -/

/-- **Equality case of Jensen's inequality.** Let `g` be convex on an open convex set `s` of a
real Banach space and continuous at the mean `m = ∫ f` of an integrable function `f` with values
almost everywhere in `s`, for a probability measure `μ`, and let `g ∘ f` be integrable. Then
`g m = ∫ g ∘ f` if and only if there is a continuous linear `ℓ` such that the affine function
`y ↦ g m + ℓ (y - m)` lies below `g` on `s` and agrees with `g ∘ f` almost everywhere. -/
theorem ConvexOn.map_integral_eq_integral_comp_iff_of_continuousAt [IsProbabilityMeasure μ]
    (hg : ConvexOn ℝ s g) (hso : IsOpen s) (hgc : ContinuousAt g (∫ a, f a ∂μ))
    (hfs : ∀ᵐ a ∂μ, f a ∈ s) (hf : Integrable f μ) (hgf : Integrable (g ∘ f) μ) :
    g (∫ a, f a ∂μ) = ∫ a, g (f a) ∂μ ↔
      ∃ ℓ : E →L[ℝ] ℝ, (∀ y ∈ s, g (∫ a, f a ∂μ) + ℓ (y - ∫ a, f a ∂μ) ≤ g y) ∧
        ∀ᵐ a ∂μ, g (f a) = g (∫ a, f a ∂μ) + ℓ (f a - ∫ a, f a ∂μ) := by
  set m := ∫ a, f a ∂μ
  -- Every affine function `y ↦ g m + ℓ (y - m)` has integral `g m` along `f`.
  have hint (ℓ : E →L[ℝ] ℝ) : Integrable (fun a ↦ g m + ℓ (f a - m)) μ ∧
      ∫ a, (g m + ℓ (f a - m)) ∂μ = g m := by
    have hfm : Integrable (fun a ↦ f a - m) μ := hf.sub (integrable_const m)
    refine ⟨(integrable_const _).add (ℓ.integrable_comp hfm), ?_⟩
    rw [integral_add (integrable_const _) (ℓ.integrable_comp hfm), ℓ.integral_comp_comm hfm,
      integral_sub hf (integrable_const m)]
    simp [m]
  refine ⟨fun h ↦ ?_, fun ⟨ℓ, _, hℓ⟩ ↦ by rw [integral_congr_ae hℓ, (hint ℓ).2]⟩
  obtain ⟨ℓ, hℓ⟩ := hg.exists_continuousLinearMap_add_le
    (hso.mem_nhds (hg.1.integral_mem_of_isOpen hso hfs hf)) hgc
  -- The gap between `g ∘ f` and the supporting affine function is nonnegative with integral
  -- `∫ g ∘ f - g m = 0`, so it vanishes almost everywhere.
  have hgap : ∀ᵐ a ∂μ, 0 ≤ g (f a) - (g m + ℓ (f a - m)) :=
    hfs.mono fun a ha ↦ sub_nonneg.2 (hℓ _ ha)
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hgap (hgf.sub (hint ℓ).1)).1 (by
    rw [integral_sub (f := fun a ↦ g (f a)) hgf (hint ℓ).1, (hint ℓ).2, h, sub_self])
  exact ⟨ℓ, hℓ, hzero.mono fun a ha ↦ sub_eq_zero.1 ha⟩

/-- **Equality case of Jensen's inequality** on the real line. Let `φ` be convex on an open convex
set `s ⊆ ℝ`, `μ` a probability measure, and `f` an integrable function with values almost
everywhere in `s` such that `φ ∘ f` is integrable. Then `φ (∫ f) = ∫ φ ∘ f` if and only if there
is a slope `c` such that the line through `(∫ f, φ (∫ f))` of slope `c` lies below `φ` on `s` and
agrees with `φ ∘ f` almost everywhere. -/
theorem ConvexOn.map_integral_eq_integral_comp_iff [IsProbabilityMeasure μ] {s : Set ℝ}
    {φ : ℝ → ℝ} {f : α → ℝ} (hφ : ConvexOn ℝ s φ) (hso : IsOpen s) (hfs : ∀ᵐ a ∂μ, f a ∈ s)
    (hf : Integrable f μ) (hφf : Integrable (φ ∘ f) μ) :
    φ (∫ a, f a ∂μ) = ∫ a, φ (f a) ∂μ ↔
      ∃ c : ℝ, (∀ y ∈ s, φ (∫ a, f a ∂μ) + c * (y - ∫ a, f a ∂μ) ≤ φ y) ∧
        ∀ᵐ a ∂μ, φ (f a) = φ (∫ a, f a ∂μ) + c * (f a - ∫ a, f a ∂μ) := by
  rw [hφ.map_integral_eq_integral_comp_iff_of_continuousAt hso
    ((hφ.continuousOn hso).continuousAt
      (hso.mem_nhds (hφ.1.integral_mem_of_isOpen hso hfs hf))) hfs hf hφf]
  -- A continuous linear map `ℓ : ℝ →L[ℝ] ℝ` is multiplication by `ℓ 1`.
  constructor
  · rintro ⟨ℓ, h⟩
    rw [show ℓ = ContinuousLinearMap.mul ℝ ℝ (ℓ 1) from ContinuousLinearMap.ext_ring (by simp)]
      at h
    exact ⟨ℓ 1, by simpa only [ContinuousLinearMap.mul_apply'] using h⟩
  · rintro ⟨c, h⟩
    exact ⟨ContinuousLinearMap.mul ℝ ℝ c, by simpa only [ContinuousLinearMap.mul_apply'] using h⟩

/-- For a concave function continuous at the mean, equality in Jensen's inequality holds
exactly when a supporting affine function from above at the mean agrees with the function
at almost every value of `f`. -/
theorem ConcaveOn.map_integral_eq_integral_comp_iff_of_continuousAt [IsProbabilityMeasure μ]
    (hg : ConcaveOn ℝ s g) (hso : IsOpen s) (hgc : ContinuousAt g (∫ a, f a ∂μ))
    (hfs : ∀ᵐ a ∂μ, f a ∈ s) (hf : Integrable f μ) (hgf : Integrable (g ∘ f) μ) :
    g (∫ a, f a ∂μ) = ∫ a, g (f a) ∂μ ↔
      ∃ ℓ : E →L[ℝ] ℝ, (∀ y ∈ s, g y ≤ g (∫ a, f a ∂μ) + ℓ (y - ∫ a, f a ∂μ)) ∧
        ∀ᵐ a ∂μ, g (f a) = g (∫ a, f a ∂μ) + ℓ (f a - ∫ a, f a ∂μ) := by
  have h := hg.neg.map_integral_eq_integral_comp_iff_of_continuousAt hso hgc.neg hfs hf hgf.neg
  simp only [Pi.neg_apply, integral_neg, neg_inj] at h
  rw [h]
  exact ((Equiv.neg _).exists_congr (by
    intro ℓ
    simp only [Equiv.neg_apply, FunLike.coe_neg, Pi.neg_apply, ← neg_add, neg_le_neg_iff,
      neg_inj])).symm

/-- On the real line, equality in Jensen's inequality for a concave function is equivalent
to agreement at almost every value of `f` with a supporting line from above at the mean. -/
theorem ConcaveOn.map_integral_eq_integral_comp_iff [IsProbabilityMeasure μ] {s : Set ℝ}
    {φ : ℝ → ℝ} {f : α → ℝ} (hφ : ConcaveOn ℝ s φ) (hso : IsOpen s) (hfs : ∀ᵐ a ∂μ, f a ∈ s)
    (hf : Integrable f μ) (hφf : Integrable (φ ∘ f) μ) :
    φ (∫ a, f a ∂μ) = ∫ a, φ (f a) ∂μ ↔
      ∃ c : ℝ, (∀ y ∈ s, φ y ≤ φ (∫ a, f a ∂μ) + c * (y - ∫ a, f a ∂μ)) ∧
        ∀ᵐ a ∂μ, φ (f a) = φ (∫ a, f a ∂μ) + c * (f a - ∫ a, f a ∂μ) := by
  have h := hφ.neg.map_integral_eq_integral_comp_iff hso hfs hf hφf.neg
  simp only [Pi.neg_apply, integral_neg, neg_inj] at h
  rw [h]
  exact ((Equiv.neg ℝ).exists_congr (by
    intro c
    simp only [Equiv.neg_apply, neg_mul, ← neg_add, neg_le_neg_iff, neg_inj])).symm

/-! ### Closed convex hulls of the values -/

/-- The integral of an integrable function against a probability measure lies in the closed convex
hull of the values of the function on any set of full measure. -/
theorem MeasureTheory.Integrable.integral_mem_closedConvexHull_image [IsProbabilityMeasure μ]
    (hfi : Integrable f μ) (ht : ∀ᵐ x ∂μ, x ∈ t) : ∫ x, f x ∂μ ∈ closedConvexHull ℝ (f '' t) :=
  convex_closedConvexHull.integral_mem isClosed_closedConvexHull
    (ht.mono fun _ hx ↦ subset_closedConvexHull (mem_image_of_mem f hx)) hfi

/-- The average of an integrable function over a finite nonzero measure lies in the closed convex
hull of the values of the function on any set of full measure. -/
theorem MeasureTheory.Integrable.average_mem_closedConvexHull_image [IsFiniteMeasure μ]
    [NeZero μ] (hfi : Integrable f μ) (ht : ∀ᵐ x ∂μ, x ∈ t) :
    ⨍ x, f x ∂μ ∈ closedConvexHull ℝ (f '' t) :=
  convex_closedConvexHull.average_mem isClosed_closedConvexHull
    (ht.mono fun _ hx ↦ subset_closedConvexHull (mem_image_of_mem f hx)) hfi

/-- The average of a function over a null measurable set `t` of finite positive measure, on which
it is integrable, lies in the closed convex hull of its values on `t`. -/
theorem MeasureTheory.IntegrableOn.setAverage_mem_closedConvexHull_image
    (hfi : IntegrableOn f t μ) (htm : NullMeasurableSet t μ) (h0 : μ t ≠ 0) (ht : μ t ≠ ∞) :
    ⨍ x in t, f x ∂μ ∈ closedConvexHull ℝ (f '' t) :=
  convex_closedConvexHull.set_average_mem isClosed_closedConvexHull h0 ht
    ((ae_restrict_mem₀ htm).mono fun _ hx ↦ subset_closedConvexHull (mem_image_of_mem f hx)) hfi

/-! ### Integrability of convex functions on compact intervals -/

/-- A real function convex on `Icc a b` is integrable on `Icc a b` for every locally finite
measure: it is continuous on `Ioo a b`, below `max (φ a) (φ b)`, and above
`2 φ ((a + b) / 2) - max (φ a) (φ b)`. -/
theorem ConvexOn.integrableOn_Icc {a b : ℝ} {φ : ℝ → ℝ} {μ : Measure ℝ}
    [IsLocallyFiniteMeasure μ] (hφ : ConvexOn ℝ (Icc a b) φ) : IntegrableOn φ (Icc a b) μ := by
  rcases lt_or_ge b a with hba | hab
  · simp [Icc_eq_empty_of_lt hba]
  rw [integrableOn_Icc_iff_integrableOn_Ioo' (ha := isCompact_singleton.measure_lt_top.ne)
    (hb := isCompact_singleton.measure_lt_top.ne)]
  have hcont : ContinuousOn φ (Ioo a b) := by
    simpa only [interior_Icc] using hφ.continuousOn_interior
  refine IntegrableOn.of_bound measure_Ioo_lt_top (hcont.aestronglyMeasurable measurableSet_Ioo)
    (max |φ a| |φ b| + 2 * |φ ((a + b) / 2)|) ?_
  refine (ae_restrict_mem measurableSet_Ioo).mono fun y hy ↦ ?_
  have hy' := Ioo_subset_Icc_self hy
  have hy'' := add_sub_mem_Icc hy'
  have ha := left_mem_Icc.2 hab
  have hb := right_mem_Icc.2 hab
  have h₁ := hφ.le_max_of_mem_Icc ha hb hy'
  have h₂ := hφ.le_max_of_mem_Icc ha hb hy''
  have h₃ := hφ.two_mul_map_add_div_two_le hy'
  have h₄ : max (φ a) (φ b) ≤ max |φ a| |φ b| := max_le_max (le_abs_self _) (le_abs_self _)
  have h₅ := neg_abs_le (φ ((a + b) / 2))
  have h₆ := abs_nonneg (φ ((a + b) / 2))
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- A real function concave on `Icc a b` is integrable on `Icc a b` for every locally finite
measure. -/
theorem ConcaveOn.integrableOn_Icc {a b : ℝ} {φ : ℝ → ℝ} {μ : Measure ℝ}
    [IsLocallyFiniteMeasure μ] (hφ : ConcaveOn ℝ (Icc a b) φ) : IntegrableOn φ (Icc a b) μ := by
  simpa using hφ.neg.integrableOn_Icc.neg

/-- **A convex function integrable against `t⁻²` is nonincreasing.** If `φ` is convex on `[Y, ∞)`
and `φ(t) / t²` is integrable on `(Y, ∞)`, then `φ` is nonincreasing on `[Y, ∞)`. -/
theorem ConvexOn.antitoneOn_of_integrableOn_div_sq {Y : ℝ} {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ (Ici Y) φ) (hint : IntegrableOn (fun t ↦ φ t / t ^ 2) (Ioi Y)) :
    AntitoneOn φ (Ici Y) := by
  intro a ha b hb hab
  by_contra! hlt
  have hab' : a < b := hab.lt_of_ne fun h ↦ hlt.ne (congrArg φ h)
  -- beyond `b`, `φ` lies above its chord through `a` and `b`, whose slope `m` is positive
  set m := (φ b - φ a) / (b - a)
  have hm : 0 < m := div_pos (sub_pos.2 hlt) (sub_pos.2 hab')
  have hchord {t : ℝ} (ht : b < t) : φ b + m * (t - b) ≤ φ t := by
    have h := hφ.slope_mono_adjacent ha (mem_Ici.2 ((mem_Ici.1 hb).trans ht.le)) hab' ht
    rw [le_div_iff₀ (sub_pos.2 ht)] at h
    linarith
  -- so `φ t ≥ (m / 2) t` for large `t`, and `t⁻¹` would be integrable at infinity
  set Z := max (max b 1) (2 * (m * b - φ b) / m)
  have hbZ : b ≤ Z := (le_max_left _ _).trans (le_max_left _ _)
  have hintZ := hint.mono_set (Ioi_subset_Ioi ((mem_Ici.1 hb).trans hbZ))
  refine not_integrableOn_Ioi_inv (a := Z) ((hintZ.const_mul (2 / m)).mono'
    measurable_inv.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_))
  have ht : Z < t := ht
  have ht0 : 0 < t :=
    one_pos.trans_le (((le_max_right b 1).trans (le_max_left _ _)).trans ht.le)
  have hlin : 2 * (m * b - φ b) < t * m := (div_lt_iff₀ hm).1 ((le_max_right _ _).trans_lt ht)
  have hφt := hchord (hbZ.trans_lt ht)
  rw [Real.norm_of_nonneg (inv_nonneg.2 ht0.le), div_mul_div_comm, le_div_iff₀ (by positivity),
    show t⁻¹ * (m * t ^ 2) = m * t by field_simp]
  linarith

/-! ### Convex functions as integrals of their right derivatives -/

/-- The right derivative of a function convex and continuous on `[a, b]` is integrable on `[a, b]`,
also if it is unbounded near `a` or `b`. -/
theorem ConvexOn.intervalIntegrable_rightDeriv {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ConvexOn ℝ (Icc a b) f) (hcont : ContinuousOn f (Icc a b)) :
    IntervalIntegrable (fun x ↦ derivWithin f (Ioi x) x) volume a b := by
  rcases hab.eq_or_lt with rfl | hab
  · exact IntervalIntegrable.refl
  -- Subtracting the right derivative at a point `c` between `a` and `b` gives a derivative of
  -- constant sign on each side of `c`.
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  set F : ℝ → ℝ := fun x ↦ derivWithin f (Ioi x) x
  have hmono : MonotoneOn F (Ioo a b) := by
    simpa only [interior_Icc] using hf.monotoneOn_rightDeriv
  have hderiv (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivWithinAt f (F x) (Ioi x) x :=
    hf.hasDerivWithinAt_rightDeriv_of_mem_interior (by rwa [interior_Icc])
  have hlin (x : ℝ) : HasDerivWithinAt (fun x ↦ F c * x) (F c) (Ioi x) x := by
    simpa using ((hasDerivAt_id x).const_mul (F c)).hasDerivWithinAt
  have hleft : IntegrableOn (fun x ↦ F c - F x) (Ioc a c) :=
    intervalIntegral.integrableOn_deriv_right_of_nonneg (g := fun x ↦ F c * x - f x)
      ((by fun_prop : ContinuousOn (fun x ↦ F c * x) (Icc a c)).sub
        (hcont.mono (Icc_subset_Icc_right hcb.le)))
      (fun x hx ↦ (hlin x).sub (hderiv x ⟨hx.1, hx.2.trans hcb⟩))
      fun x hx ↦ sub_nonneg.2 (hmono ⟨hx.1, hx.2.trans hcb⟩ ⟨hac, hcb⟩ hx.2.le)
  have hright : IntegrableOn (fun x ↦ F x - F c) (Ioc c b) :=
    intervalIntegral.integrableOn_deriv_right_of_nonneg (g := fun x ↦ f x - F c * x)
      ((hcont.mono (Icc_subset_Icc_left hac.le)).sub
        (by fun_prop : ContinuousOn (fun x ↦ F c * x) (Icc c b)))
      (fun x hx ↦ (hderiv x ⟨hac.trans hx.1, hx.2⟩).sub (hlin x))
      fun x hx ↦ sub_nonneg.2 (hmono ⟨hac, hcb⟩ ⟨hac.trans hx.1, hx.2⟩ hx.1.le)
  refine IntervalIntegrable.trans (b := c) ?_ ?_
  · have := (intervalIntegrable_const (c := F c)).sub
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hac.le).2 hleft)
    simpa only [sub_sub_cancel] using this
  · have := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hcb.le).2 hright).add
      (intervalIntegrable_const (c := F c))
    simpa only [sub_add_cancel] using this

/-- **The fundamental theorem of calculus for a convex function.** The integral over `[a, b]` of the
right derivative of a function convex and continuous on `[a, b]` is the increment of the
function. -/
theorem ConvexOn.integral_rightDeriv {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ConvexOn ℝ (Icc a b) f) (hcont : ContinuousOn f (Icc a b)) :
    ∫ x in a..b, derivWithin f (Ioi x) x = f b - f a :=
  intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hcont
    (fun _ hx ↦ hf.hasDerivWithinAt_rightDeriv_of_mem_interior (by rwa [interior_Icc]))
    (hf.intervalIntegrable_rightDeriv hab hcont)

open Filter in
/-- A function `f` that is convex on `(c, ∞)` and tends to `0` at `+∞` is the integral of minus its
right derivative: `f t = ∫_{v > t} (-f'₊(v)) dv` for `t > c`. -/
theorem ConvexOn.ofReal_eq_setLIntegral_Ioi_neg_derivWithin {f : ℝ → ℝ} {c : ℝ}
    (hconv : ConvexOn ℝ (Ioi c) f) (hlim : Tendsto f atTop (𝓝 0)) {t : ℝ} (ht : c < t) :
    ENNReal.ofReal (f t) = ∫⁻ v in Ioi t, ENNReal.ofReal (-derivWithin f (Ioi v) v) := by
  have hanti := hconv.antitoneOn_of_isBoundedUnder (IsUpperSet.Ioi c) hlim.isBoundedUnder_le
  set g : ℝ → ℝ := fun v ↦ -derivWithin f (Ioi v) v
  -- the fundamental theorem of calculus with right derivatives on `[t, b]`
  have hFTC (b : ℝ) (hb : t ≤ b) :
      ENNReal.ofReal (f t - f b) = ∫⁻ v in Ioc t b, ENNReal.ofReal (g v) := by
    have hsub : Icc t b ⊆ Ioi c := fun v hv ↦ ht.trans_le hv.1
    have hconv' := hconv.subset hsub (convex_Icc t b)
    have hcont := (hconv.continuousOn isOpen_Ioi).mono hsub
    have hii := hconv'.intervalIntegrable_rightDeriv hb hcont
    have hFTC := hconv'.integral_rightDeriv hb hcont
    rw [intervalIntegral.integral_of_le hb] at hFTC
    have hg : ∫ v in Ioc t b, g v = f t - f b := by
      simp only [g, integral_neg, hFTC, neg_sub]
    rw [← hg, ofReal_integral_eq_lintegral_ofReal (f := g) hii.1.neg]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    exact neg_nonneg.mpr (hanti.mono (Ioi_subset_Ioi (ht.trans hv.1).le)).derivWithin_nonpos
  -- let `b → ∞`
  have hcov : AECover (volume.restrict (Ioi t)) atTop fun b : ℝ ↦ Iic b :=
    aecover_Iic tendsto_id
  have h₁ := hcov.lintegral_tendsto_of_countably_generated
    (f := fun v ↦ ENNReal.ofReal (g v)) (by fun_prop)
  have h₂ : Tendsto (fun b ↦ ENNReal.ofReal (f t - f b)) atTop (𝓝 (ENNReal.ofReal (f t))) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_const_nhds.sub hlim)
  refine tendsto_nhds_unique h₂ (h₁.congr' ?_)
  filter_upwards [eventually_ge_atTop t] with b hb
  rw [hFTC b hb, Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic]

/-! ### Exponentials of convex functions -/

/-- For a convex function `g` on a finite-dimensional real normed space of positive dimension, the
exponential `exp ∘ g` has infinite integral for every additive Haar measure `μ`. -/
theorem ConvexOn.lintegral_exp_eq_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {g : E → ℝ} (hg : ConvexOn ℝ univ g) :
    ∫⁻ θ, ENNReal.ofReal (Real.exp (g θ)) ∂μ = ∞ := by
  have hm : Measurable fun θ ↦ ENNReal.ofReal (Real.exp (g θ)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (continuousOn_univ.1 (hg.continuousOn isOpen_univ)).measurable)
  -- The sum of `exp ∘ g` and its reflection, which has the same integral, is bounded below by a
  -- positive constant: `g 0 ≤ (g θ + g (-θ)) / 2`, so `exp (g 0) ≤ exp (g θ) + exp (g (-θ))`.
  have hle (θ : E) : ENNReal.ofReal (Real.exp (g 0)) ≤
      ENNReal.ofReal (Real.exp (g θ)) + ENNReal.ofReal (Real.exp (g (-θ))) := by
    have hmid := hg.2 (mem_univ θ) (mem_univ (-θ)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [smul_neg, add_neg_cancel, smul_eq_mul, smul_eq_mul] at hmid
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_total (g (-θ)) (g θ) with h | h
    · nlinarith [Real.exp_le_exp.2 (show g 0 ≤ g θ by linarith), Real.exp_pos (g (-θ))]
    · nlinarith [Real.exp_le_exp.2 (show g 0 ≤ g (-θ) by linarith), Real.exp_pos (g θ)]
  have htop : ∫⁻ _θ, ENNReal.ofReal (Real.exp (g 0)) ∂μ = ∞ := by
    rw [lintegral_const, measure_univ_of_isAddLeftInvariant, ENNReal.mul_top]
    exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have h2 : ∫⁻ _θ, ENNReal.ofReal (Real.exp (g 0)) ∂μ ≤
      2 * ∫⁻ θ, ENNReal.ofReal (Real.exp (g θ)) ∂μ := by
    calc ∫⁻ _θ, ENNReal.ofReal (Real.exp (g 0)) ∂μ
        ≤ ∫⁻ θ, (ENNReal.ofReal (Real.exp (g θ)) + ENNReal.ofReal (Real.exp (g (-θ)))) ∂μ :=
          lintegral_mono hle
      _ = ∫⁻ θ, ENNReal.ofReal (Real.exp (g θ)) ∂μ + ∫⁻ θ, ENNReal.ofReal (Real.exp (g (-θ))) ∂μ :=
          lintegral_add_left hm _
      _ = 2 * ∫⁻ θ, ENNReal.ofReal (Real.exp (g θ)) ∂μ := by
          rw [lintegral_neg_eq_self (fun θ ↦ ENNReal.ofReal (Real.exp (g θ))), two_mul]
  rw [htop, top_le_iff, ENNReal.mul_eq_top] at h2
  simpa using h2
