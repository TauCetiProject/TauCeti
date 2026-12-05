/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Algebra.Order.Interval.Set.Group
import TauCeti.Analysis.Convex.Function.Basic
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

The file also shows that a real function convex or concave on a compact interval `Icc a b` is
integrable there for every locally finite measure (`ConvexOn.integrableOn_Icc`,
`ConcaveOn.integrableOn_Icc`), with no continuity hypothesis at the endpoints.

## Implementation notes

Lower semicontinuity of `g` on the closed set `s` is exactly closedness of the epigraph
`{p | p.1 ∈ s ∧ g p.1 ≤ p.2}` (`lowerSemicontinuousOn_iff_isClosed_epigraph`), and the epigraph of
a convex function is convex, so `Convex.average_mem` applies to `x ↦ (f x, g (f x))`. Concave,
upper semicontinuous functions are treated through hypographs.

On an open convex set, `∫ f ∈ s` follows by separating `∫ f` from `s` with a continuous linear
functional (`geometric_hahn_banach_open_point`). The supporting affine function at `∫ f` is a
continuous linear subgradient of `g` extended by `⊤` off `s`
(`TauCeti.nonempty_subdifferential_of_continuousAt`), and integrating it gives the inequality.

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
* `ConvexOn.exists_continuousLinearMap_add_le`, `ConcaveOn.exists_continuousLinearMap_le_add`: a
  function convex (or concave) on a neighbourhood of a point and continuous at that point has a
  supporting affine function there with continuous linear slope.
* `ConvexOn.map_integral_le_of_isOpen`, `ConcaveOn.le_map_integral_of_isOpen`: Jensen's
  inequality for integrals against a probability measure, for functions convex (or concave) and
  continuous on an open convex set.
* `MeasureTheory.Integrable.integral_mem_closedConvexHull_image`,
  `MeasureTheory.Integrable.average_mem_closedConvexHull_image` and
  `MeasureTheory.IntegrableOn.setAverage_mem_closedConvexHull_image`: an integral against a
  probability measure, or an average, lies in the closed convex hull of the values of the
  function on any set of full measure.
* `ConvexOn.integrableOn_Icc`, `ConcaveOn.integrableOn_Icc`: a real function convex (or concave)
  on `Icc a b` is integrable there for every locally finite measure. It need not be continuous at
  the endpoints, but it is continuous on `Ioo a b` and bounded on `Icc a b`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Propositions 1.2.11 and 1.2.12.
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

/-- **Supporting affine functions.** A function `g` convex on a neighbourhood `s` of `a` and
continuous at `a` lies above an affine function through `(a, g a)` on `s`: there is a continuous
linear `ℓ` with `g a + ℓ (x - a) ≤ g x` for every `x ∈ s`. -/
theorem ConvexOn.exists_continuousLinearMap_add_le {F : Type*} [AddCommGroup F]
    [TopologicalSpace F] [Module ℝ F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    {s : Set F} {g : F → ℝ} {a : F} (hg : ConvexOn ℝ s g) (hs : s ∈ 𝓝 a)
    (hgc : ContinuousAt g a) : ∃ ℓ : F →L[ℝ] ℝ, ∀ x ∈ s, g a + ℓ (x - a) ≤ g x := by
  classical
  have ha : a ∈ s := mem_of_mem_nhds hs
  -- Extended by `⊤` off `s`, `g` is still continuous at `a`, so it has a continuous linear
  -- subgradient there.
  let G : F → EReal := fun x ↦ if x ∈ s then (g x : EReal) else ⊤
  have hepi : {p : F × ℝ | G p.1 ≤ p.2} = {p | p.1 ∈ s ∧ g p.1 ≤ p.2} := by
    ext p
    by_cases hp : p.1 ∈ s
    · simp only [G, hp, ite_true, Set.mem_ofPred_eq, true_and]
      exact_mod_cast Iff.rfl
    · simp [G, hp]
  have hGa : (fun x ↦ (g x : EReal)) =ᶠ[𝓝 a] G :=
    Filter.mem_of_superset hs fun x hx ↦ by simp [G, hx]
  obtain ⟨ℓ, hℓ⟩ := TauCeti.nonempty_subdifferential_of_continuousAt
    (hepi ▸ hg.convex_epigraph) (by simp [G, ha]) (by simp [G, ha])
    ((continuous_coe_real_ereal.continuousAt.comp hgc).congr hGa)
  refine ⟨ℓ, fun x hx ↦ ?_⟩
  have h := ((TauCeti.mem_subdifferential_iff _).1 hℓ).2.2 x
  simp only [G, hx, ha, ite_true, LinearMap.flip_apply, topDualPairing_apply] at h
  rwa [← EReal.coe_add, EReal.coe_le_coe_iff] at h

/-- **Supporting affine functions.** A function `g` concave on a neighbourhood `s` of `a` and
continuous at `a` lies below an affine function through `(a, g a)` on `s`: there is a continuous
linear `ℓ` with `g x ≤ g a + ℓ (x - a)` for every `x ∈ s`. -/
theorem ConcaveOn.exists_continuousLinearMap_le_add {F : Type*} [AddCommGroup F]
    [TopologicalSpace F] [Module ℝ F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    {s : Set F} {g : F → ℝ} {a : F} (hg : ConcaveOn ℝ s g) (hs : s ∈ 𝓝 a)
    (hgc : ContinuousAt g a) : ∃ ℓ : F →L[ℝ] ℝ, ∀ x ∈ s, g x ≤ g a + ℓ (x - a) := by
  obtain ⟨ℓ, hℓ⟩ := hg.neg.exists_continuousLinearMap_add_le hs hgc.neg
  refine ⟨-ℓ, fun x hx ↦ ?_⟩
  have h := hℓ x hx
  simp only [Pi.neg_apply, neg_apply] at h ⊢
  linarith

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
