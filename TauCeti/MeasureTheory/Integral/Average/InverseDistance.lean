/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Integral.Bochner.Holder

/-!
# Averages weighted by inverse powers of the distance

Let `ν` be a finite measure on a compact space `α`, let `j : α → X` be a continuous map into a real
inner product space, and let `g : α → ℝ` be integrable. For `β ≥ 0` the average of `g` with weights
the inverse powers of the distance to `z`,

`U(z) = (∫ ‖z - j y‖ ^ (-β) dν(y))⁻¹ ∫ g(y) ‖z - j y‖ ^ (-β) dν(y)`,

is a `C¹` function on the complement of `j(α)`. It is the continuous form of Shepard's
interpolation, and it extends `g` from the set `j(α)` to the whole space: the closer `z` is to the
set, the more the weights concentrate near the points of the set closest to `z`. When `ν` is
infinite or `g` is not integrable, the integrals diverge and `U` is `0` off `j(α)`, so that the
regularity statements do not need these assumptions.

The quantitative statements assume that `ν` is **regular from below** of dimension `s`: every ball
of radius `r ≤ R` centred at a point of `j(α)` has measure at least `c r ^ s`. Then the total weight
at a point at distance `δ ≤ R` from `j(α)` is at least `2 ^ (-β) c δ ^ (s - β)`, and Jensen's
inequality bounds the `q`-th powers of `U(z) - a` and of the derivative of `U` by integrals which do
not involve the total weight any more. For `β = 2 s + q` the derivative satisfies

`‖DU(z)‖ ^ q ≤ C ∫∫ (‖z - j y‖ + ‖j y - j y'‖) ^ (-(2 s + q)) |g y - g y'| ^ q dν(y') dν(y)`.

Integrating in `z` over a space of dimension `d < 2 s + q` leaves the kernel
`‖j y - j y'‖ ^ (d - 2 s - q)`, that of a fractional Sobolev energy of `g`. This is the estimate
behind the extension of functions of fractional smoothness from subsets of a Euclidean space.

## Main declarations

* `TauCeti.invDistAverage`: the average `U(z)`.
* `TauCeti.invDistAverage_congr_ae`, `TauCeti.invDistAverage_add`, `TauCeti.invDistAverage_smul`,
  `TauCeti.invDistAverage_const`: `U` is a linear function of the class of `g`, and reproduces
  constants.
* `TauCeti.contDiffOn_invDistAverage`: `U` is `C¹` off the closed set `j(α)`.
* `TauCeti.eNorm_invDistAverage_sub_rpow_le`: the bound on `‖U(z) - a‖ ^ q` for a constant `a`.
* `TauCeti.eNorm_fderiv_invDistAverage_rpow_le`: the bound on `‖DU(z)‖ ^ q`.

## References

* D. Shepard, *A two-dimensional interpolation function for irregularly-spaced data*, Proc. 23rd
  ACM National Conference (1968), 517–524, for the weights.
* A. Jonsson and H. Wallin, *Function Spaces on Subsets of `ℝⁿ`*, Math. Reports 2, Harwood, 1984,
  for the extension of functions of fractional smoothness from regular sets by averages.
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal Topology

namespace TauCeti

variable {α X : Type*} [MeasurableSpace α] [NormedAddCommGroup X]

/-- The average of `g` for the measure `ν` with weights `‖z - j y‖ ^ (-β)`, the inverse powers of
the distance from `z` to the points `j y`. It is meaningful for `z` off the range of `j`. -/
def invDistAverage (ν : Measure α) (j : α → X) (β : ℝ) (g : α → ℝ) (z : X) : ℝ :=
  (∫ y, ‖z - j y‖ ^ (-β) ∂ν)⁻¹ * ∫ y, g y * ‖z - j y‖ ^ (-β) ∂ν

/-- The average is the weighted integral divided by the total weight. -/
theorem invDistAverage_def (ν : Measure α) (j : α → X) (β : ℝ) (g : α → ℝ) (z : X) :
    invDistAverage ν j β g z =
      (∫ y, ‖z - j y‖ ^ (-β) ∂ν)⁻¹ * ∫ y, g y * ‖z - j y‖ ^ (-β) ∂ν :=
  (rfl)

/-- The probability measure with density `‖z - j y‖ ^ (-β)`, up to normalization, whose mean is
`invDistAverage ν j β g z`. -/
private def invDistMeasure (ν : Measure α) (j : α → X) (β : ℝ) (z : X) : Measure α :=
  ν.withDensity fun y ↦ ENNReal.ofReal ((∫ y, ‖z - j y‖ ^ (-β) ∂ν)⁻¹ * ‖z - j y‖ ^ (-β))

variable [TopologicalSpace α] [CompactSpace α] [OpensMeasurableSpace α]
  {ν : Measure α} {j : α → X} {β : ℝ} {g : α → ℝ} {z : X}

omit [MeasurableSpace α] [CompactSpace α] [OpensMeasurableSpace α] in
/-- Off the range of `j` the weights depend continuously on the parameter. -/
private theorem continuous_norm_sub_rpow (hj : Continuous j) (hz : z ∉ range j) :
    Continuous fun y ↦ ‖z - j y‖ ^ (-β) :=
  (continuous_const.sub hj).norm.rpow_const fun y ↦
    .inl (norm_ne_zero_iff.2 (sub_ne_zero.2 fun h ↦ hz ⟨y, h.symm⟩))

omit [MeasurableSpace α] [TopologicalSpace α] [CompactSpace α] [OpensMeasurableSpace α] in
/-- A point off the range of `j` has positive distance from each `j y`. -/
private theorem norm_sub_pos (hz : z ∉ range j) (y : α) : 0 < ‖z - j y‖ :=
  norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hz ⟨y, h.symm⟩)

/-- The weights are integrable. -/
private theorem integrable_norm_sub_rpow [IsFiniteMeasure ν] (hj : Continuous j)
    (hz : z ∉ range j) : Integrable (fun y ↦ ‖z - j y‖ ^ (-β)) ν :=
  (continuous_norm_sub_rpow hj hz).integrable_of_hasCompactSupport (.of_compactSpace _)

/-- The total weight is positive. -/
private theorem integral_norm_sub_rpow_pos [IsFiniteMeasure ν] [NeZero ν] (hj : Continuous j)
    (hz : z ∉ range j) : 0 < ∫ y, ‖z - j y‖ ^ (-β) ∂ν := by
  rw [integral_pos_iff_support_of_nonneg (fun y ↦ by positivity) (integrable_norm_sub_rpow hj hz)]
  have : Function.support (fun y ↦ ‖z - j y‖ ^ (-β)) = univ :=
    eq_univ_of_forall fun y ↦ (Real.rpow_pos_of_pos (norm_sub_pos hz y) _).ne'
  rw [this]
  exact NeZero.pos _

/-- The weights are bounded from above and from below, so that multiplication by them does not
affect integrability. -/
private theorem integrable_mul_norm_sub_rpow_iff (hj : Continuous j) (hz : z ∉ range j) :
    Integrable (fun y ↦ g y * ‖z - j y‖ ^ (-β)) ν ↔ Integrable g ν := by
  have key {f : α → ℝ} {b : ℝ} (hf : Integrable f ν) :
      Integrable (fun y ↦ f y * ‖z - j y‖ ^ (-b)) ν := by
    have hc := continuous_norm_sub_rpow (β := b) hj hz
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    exact hf.mul_bdd (c := C) hc.measurable.aestronglyMeasurable
      (.of_forall fun y ↦ hC y (mem_univ y))
  refine ⟨fun h ↦ (key (b := -β) h).congr (.of_forall fun y ↦ ?_), key⟩
  beta_reduce
  rw [mul_assoc, ← Real.rpow_add (norm_sub_pos hz y), add_neg_cancel, Real.rpow_zero, mul_one]

/-- For an infinite measure, or a function which is not integrable, the integrals defining the
average diverge, and its value is `0`. -/
private theorem invDistAverage_eq_zero (hj : Continuous j) (hz : z ∉ range j)
    (h : ¬(IsFiniteMeasure ν ∧ Integrable g ν)) : invDistAverage ν j β g z = 0 := by
  rw [invDistAverage_def]
  by_cases hν : IsFiniteMeasure ν
  · rw [integral_undef fun hi ↦ h ⟨hν, (integrable_mul_norm_sub_rpow_iff hj hz).1 hi⟩, mul_zero]
  · rw [integral_undef (f := fun y ↦ ‖z - j y‖ ^ (-β)) fun hi ↦ hν ?_, inv_zero, zero_mul]
    have h1 := (integrable_mul_norm_sub_rpow_iff (g := fun _ ↦ (1 : ℝ)) (β := β) hj hz).1
      (by simpa using hi)
    exact (integrable_const_iff.1 h1).resolve_left one_ne_zero

/-- The normalized weights have total mass `1`. -/
private theorem isProbabilityMeasure_invDistMeasure [IsFiniteMeasure ν] [NeZero ν]
    (hj : Continuous j) (hz : z ∉ range j) : IsProbabilityMeasure (invDistMeasure ν j β z) := by
  have hW := integral_norm_sub_rpow_pos (ν := ν) (β := β) hj hz
  constructor
  rw [invDistMeasure, withDensity_apply _ .univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((integrable_norm_sub_rpow hj hz).const_mul _)
      (.of_forall fun y ↦ by positivity), integral_const_mul, inv_mul_cancel₀ hW.ne',
    ENNReal.ofReal_one]

omit [CompactSpace α] in
/-- Integration against the normalized weights. -/
private theorem integral_invDistMeasure (hj : Continuous j) (hz : z ∉ range j)
    (f : α → ℝ) : ∫ y, f y ∂invDistMeasure ν j β z =
      (∫ y, ‖z - j y‖ ^ (-β) ∂ν)⁻¹ * ∫ y, f y * ‖z - j y‖ ^ (-β) ∂ν := by
  have hm : Measurable fun y ↦ (∫ y, ‖z - j y‖ ^ (-β) ∂ν)⁻¹ * ‖z - j y‖ ^ (-β) :=
    ((continuous_norm_sub_rpow hj hz).const_mul _).measurable
  have : 0 ≤ ∫ y, ‖z - j y‖ ^ (-β) ∂ν := integral_nonneg fun y ↦ by positivity
  rw [invDistMeasure, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  beta_reduce
  rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  ring

/-- A `ν`-integrable function is integrable for the normalized weights. -/
private theorem integrable_invDistMeasure (hj : Continuous j) (hz : z ∉ range j)
    (hg : Integrable g ν) : Integrable g (invDistMeasure ν j β z) := by
  have hc : Continuous fun y ↦ (∫ y, ‖z - j y‖ ^ (-β) ∂ν)⁻¹ * ‖z - j y‖ ^ (-β) :=
    (continuous_norm_sub_rpow hj hz).const_mul _
  rw [invDistMeasure, integrable_withDensity_iff_integrable_smul' hc.measurable.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hc.max continuous_const (g := fun _ ↦ 0)).continuousOn
  refine hg.bdd_mul (c := C) ?_ (.of_forall fun y ↦ ?_)
  · exact hc.measurable.ennreal_ofReal.ennreal_toReal.aestronglyMeasurable
  · simpa only [ENNReal.toReal_ofReal'] using hC y (mem_univ y)

omit [CompactSpace α] in
/-- The average is the mean for the normalized weights. -/
private theorem invDistAverage_eq_integral (hj : Continuous j) (hz : z ∉ range j) :
    invDistAverage ν j β g z = ∫ y, g y ∂invDistMeasure ν j β z :=
  (integral_invDistMeasure hj hz g).symm

omit [TopologicalSpace α] [CompactSpace α] [OpensMeasurableSpace α] in
/-- The average depends only on the `ν`-class of the function. -/
theorem invDistAverage_congr_ae {g' : α → ℝ} (h : g =ᵐ[ν] g') :
    invDistAverage ν j β g z = invDistAverage ν j β g' z := by
  rw [invDistAverage_def, invDistAverage_def]
  congr 1
  exact integral_congr_ae (h.mono fun y hy ↦ by simp only [hy])

omit [TopologicalSpace α] [CompactSpace α] [OpensMeasurableSpace α] in
/-- The average is homogeneous. -/
theorem invDistAverage_smul (a : ℝ) :
    invDistAverage ν j β (a • g) z = a • invDistAverage ν j β g z := by
  simp only [invDistAverage_def, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
  ring

/-- The average is additive on integrable functions, at the points off the range of `j`. -/
theorem invDistAverage_add (hj : Continuous j) (hz : z ∉ range j)
    {g' : α → ℝ} (hg : Integrable g ν) (hg' : Integrable g' ν) :
    invDistAverage ν j β (g + g') z = invDistAverage ν j β g z + invDistAverage ν j β g' z := by
  by_cases hν : IsFiniteMeasure ν
  swap
  · simp [invDistAverage_eq_zero hj hz fun h ↦ hν h.1]
  simp only [invDistAverage_eq_integral hj hz, Pi.add_apply]
  exact integral_add (integrable_invDistMeasure hj hz hg) (integrable_invDistMeasure hj hz hg')

/-- The average of a constant function is this constant, at the points off the range of `j`. -/
theorem invDistAverage_const [IsFiniteMeasure ν] [NeZero ν] (hj : Continuous j)
    (hz : z ∉ range j) (a : ℝ) : invDistAverage ν j β (fun _ ↦ a) z = a := by
  have := isProbabilityMeasure_invDistMeasure (ν := ν) (β := β) hj hz
  simp [invDistAverage_eq_integral hj hz]

/-- Jensen's inequality for the average of `g - a`. -/
private theorem eNorm_invDistAverage_sub_rpow_le_lintegral_invDistMeasure [IsFiniteMeasure ν]
    [NeZero ν] (hj : Continuous j) (hz : z ∉ range j) (hg : Integrable g ν)
    {q : ℝ} (hq : 1 ≤ q) (a : ℝ) :
    ‖invDistAverage ν j β g z - a‖ₑ ^ q ≤ ∫⁻ y, ‖g y - a‖ₑ ^ q ∂invDistMeasure ν j β z := by
  have := isProbabilityMeasure_invDistMeasure (ν := ν) (β := β) hj hz
  have h := enorm_integral_rpow_le_measure_univ_rpow_mul (μ := invDistMeasure ν j β z)
    (fun y ↦ g y - a) hq
  rwa [integral_sub (integrable_invDistMeasure hj hz hg) (integrable_const _), integral_const,
    probReal_univ, one_smul, measure_univ, ENNReal.one_rpow, one_mul,
    ← invDistAverage_eq_integral hj hz] at h

section Derivative

variable [InnerProductSpace ℝ X]

omit [MeasurableSpace α] [TopologicalSpace α] [CompactSpace α] [OpensMeasurableSpace α] in
/-- The weight `‖x - w‖ ^ (-β)` is `C¹` in `(x, w)` off the diagonal. -/
private theorem contDiffOn_norm_sub_rpow :
    ContDiffOn ℝ 1 (fun w : X × X ↦ ‖w.1 - w.2‖ ^ (-β)) {w | w.1 ≠ w.2} := fun w hw ↦
  ((contDiffAt_norm_rpow_of_ne (-β) (sub_ne_zero.2 hw)).comp w
    (contDiffAt_fst.sub contDiffAt_snd)).contDiffWithinAt

omit [MeasurableSpace α] [TopologicalSpace α] [CompactSpace α] [OpensMeasurableSpace α] in
/-- The derivative of `‖x - w‖ ^ (-β)` has norm `β ‖x - w‖ ^ (-β - 1)`. -/
private theorem norm_fderiv_norm_sub_rpow (hβ : 0 ≤ β) {x w : X} (h : x ≠ w) :
    ‖fderiv ℝ (fun x ↦ ‖x - w‖ ^ (-β)) x‖ = β * ‖x - w‖ ^ (-β - 1) := by
  rw [fderiv_comp_sub (f := fun x ↦ ‖x‖ ^ (-β)), norm_fderiv_norm_rpow _ (.inl (sub_ne_zero.2 h)),
    abs_neg, abs_of_nonneg hβ]

/-- Differentiation of a weighted integral under the integral sign. -/
private theorem hasFDerivAt_integral_mul_norm_sub_rpow (hj : Continuous j) (hz : z ∉ range j)
    (hg : Integrable g ν) :
    HasFDerivAt (fun z ↦ ∫ y, g y * ‖z - j y‖ ^ (-β) ∂ν)
      (∫ y, g y • fderiv ℝ (fun x ↦ ‖x - j y‖ ^ (-β)) z ∂ν) z :=
  hasFDerivAt_integral_smul_of_contDiffOn hg hj
    (isOpen_ne_fun continuous_fst continuous_snd) contDiffOn_norm_sub_rpow
    fun y h ↦ hz ⟨y, h.symm⟩

/-- The average with inverse distance weights is `C¹` off the range of `j`. -/
theorem contDiffOn_invDistAverage (hj : Continuous j) :
    ContDiffOn ℝ 1 (invDistAverage ν j β g) (range j)ᶜ := by
  by_cases h : IsFiniteMeasure ν ∧ Integrable g ν
  swap
  · exact (contDiffOn_const (c := (0 : ℝ))).congr fun z hz ↦ invDistAverage_eq_zero hj hz h
  obtain ⟨_, hg⟩ := h
  rcases eq_zero_or_neZero ν with rfl | _
  · exact (contDiffOn_const (c := (0 : ℝ))).congr fun z _ ↦ by simp [invDistAverage_def]
  have key {f : α → ℝ} (hf : Integrable f ν) :
      ContDiffOn ℝ 1 (fun z ↦ ∫ y, f y * ‖z - j y‖ ^ (-β) ∂ν) (range j)ᶜ :=
    contDiffOn_integral_smul_of_contDiffOn hf hj
      (isOpen_ne_fun continuous_fst continuous_snd) contDiffOn_norm_sub_rpow
      fun z hz y h ↦ hz ⟨y, h.symm⟩
  refine ContDiffOn.mul (ContDiffOn.inv ?_ fun z hz ↦ (integral_norm_sub_rpow_pos hj hz).ne')
    (key hg)
  simpa using key (integrable_const (1 : ℝ))

/-- The derivative of the average: only the differences of `g` from the average contribute, since
the weights are normalized. -/
private theorem fderiv_invDistAverage [IsFiniteMeasure ν] [NeZero ν] (hj : Continuous j)
    (hz : z ∉ range j) (hg : Integrable g ν) :
    fderiv ℝ (invDistAverage ν j β g) z = (∫ y, ‖z - j y‖ ^ (-β) ∂ν)⁻¹ •
      ∫ y, (g y - invDistAverage ν j β g z) • fderiv ℝ (fun x ↦ ‖x - j y‖ ^ (-β)) z ∂ν := by
  set a := invDistAverage ν j β g z
  have hopen : (range j)ᶜ ∈ 𝓝 z := (isCompact_range hj).isClosed.isOpen_compl.mem_nhds hz
  have hga : Integrable (fun y ↦ g y - a) ν := hg.sub (integrable_const a)
  have hint {f : α → ℝ} (hf : Integrable f ν) {x : X} (hx : x ∉ range j) :
      Integrable (fun y ↦ f y * ‖x - j y‖ ^ (-β)) ν :=
    (integrable_mul_norm_sub_rpow_iff hj hx).2 hf
  -- Near `z`, the average minus its value at `z` is the average of `g - a`.
  have heq : ∀ x ∉ range j, invDistAverage ν j β g x - a =
      (∫ y, ‖x - j y‖ ^ (-β) ∂ν)⁻¹ * ∫ y, (g y - a) * ‖x - j y‖ ^ (-β) ∂ν := fun x hx ↦ by
    have hW := (integral_norm_sub_rpow_pos (ν := ν) (β := β) hj hx).ne'
    simp_rw [sub_mul]
    rw [integral_sub (hint hg hx) (hint (integrable_const a) hx), integral_const_mul, mul_sub,
      mul_left_comm _ a, inv_mul_cancel₀ hW, mul_one, invDistAverage_def]
  have hz0 : ∫ y, (g y - a) * ‖z - j y‖ ^ (-β) ∂ν = 0 := by
    have h := heq z hz
    rw [sub_self, eq_comm, mul_eq_zero] at h
    exact h.resolve_left (inv_ne_zero (integral_norm_sub_rpow_pos hj hz).ne')
  have hW : DifferentiableAt ℝ (fun x ↦ (∫ y, ‖x - j y‖ ^ (-β) ∂ν)⁻¹) z := by
    refine DifferentiableAt.inv ?_ (integral_norm_sub_rpow_pos hj hz).ne'
    simpa using (hasFDerivAt_integral_mul_norm_sub_rpow (β := β) hj hz
      (integrable_const (μ := ν) (1 : ℝ))).differentiableAt
  have hprod := hW.hasFDerivAt.mul (hasFDerivAt_integral_mul_norm_sub_rpow (β := β) hj hz hga)
  rw [hz0, zero_smul, add_zero] at hprod
  have hsum := (hprod.congr_of_eventuallyEq (Filter.mem_of_superset hopen heq)).add_const a
  exact (hsum.congr_of_eventuallyEq (.of_forall fun x ↦ by simp)).fderiv

end Derivative

section Estimates

omit [MeasurableSpace α] [TopologicalSpace α] [CompactSpace α] [OpensMeasurableSpace α] in
/-- The distance from `z` to the range of `j` is at most its distance to `j y`. -/
private theorem infDist_le_norm_sub (z : X) (y : α) : infDist z (range j) ≤ ‖z - j y‖ :=
  (infDist_le_dist_of_mem (mem_range_self y)).trans_eq (dist_eq_norm _ _)

omit [MeasurableSpace α] [OpensMeasurableSpace α] in
/-- A point off the range of `j` has positive distance from the range. -/
private theorem infDist_range_pos [Nonempty α] (hj : Continuous j) (hz : z ∉ range j) :
    0 < infDist z (range j) :=
  ((isCompact_range hj).isClosed.notMem_iff_infDist_pos (range_nonempty j)).1 hz

variable [IsFiniteMeasure ν] {c R s : ℝ}

/-- The lower bound of the total weight: the ball of radius `δ`, the distance from `z` to the range
of `j`, about a nearest point lies at distance at most `2 δ` from `z`. -/
private theorem inv_integral_norm_sub_rpow_le [Nonempty α] (hj : Continuous j)
    (hz : z ∉ range j) (hβ : 0 ≤ β) (hc : 0 < c)
    (hlow : ∀ y r, 0 < r → r ≤ R → ENNReal.ofReal (c * r ^ s) ≤ ν (j ⁻¹' closedBall (j y) r))
    (hzR : infDist z (range j) ≤ R) :
    (∫ y, ‖z - j y‖ ^ (-β) ∂ν)⁻¹ ≤ 2 ^ β / c * infDist z (range j) ^ (β - s) := by
  obtain ⟨_, ⟨y₀, rfl⟩, hy₀⟩ := (isCompact_range hj).exists_infDist_eq_dist (range_nonempty j) z
  have hd := infDist_range_pos hj hz
  set d := infDist z (range j)
  have hS : MeasurableSet (j ⁻¹' closedBall (j y₀) d) :=
    (isClosed_closedBall.preimage hj).measurableSet
  have hνS : c * d ^ s ≤ ν.real (j ⁻¹' closedBall (j y₀) d) :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 (hlow y₀ d hd hzR)
  have hW : (2 * d) ^ (-β) * (c * d ^ s) ≤ ∫ y, ‖z - j y‖ ^ (-β) ∂ν := by
    calc (2 * d) ^ (-β) * (c * d ^ s)
        ≤ (2 * d) ^ (-β) * ν.real (j ⁻¹' closedBall (j y₀) d) := by gcongr
      _ ≤ ∫ y in j ⁻¹' closedBall (j y₀) d, ‖z - j y‖ ^ (-β) ∂ν := by
          refine setIntegral_ge_of_const_le_real hS (measure_ne_top _ _) (fun y hy ↦ ?_)
            (integrable_norm_sub_rpow hj hz).integrableOn
          refine Real.rpow_le_rpow_of_nonpos (norm_sub_pos hz y) ?_ (neg_nonpos.2 hβ)
          rw [← dist_eq_norm]
          linarith [dist_triangle_right z (j y) (j y₀), mem_closedBall.1 hy]
      _ ≤ ∫ y, ‖z - j y‖ ^ (-β) ∂ν :=
          setIntegral_le_integral (integrable_norm_sub_rpow hj hz)
            (.of_forall fun y ↦ by positivity)
  refine (inv_anti₀ (by positivity) hW).trans_eq ?_
  rw [Real.mul_rpow two_pos.le hd.le, Real.rpow_neg two_pos.le, Real.rpow_neg hd.le,
    Real.rpow_sub hd]
  field_simp

/-- An integral for the normalized weights is bounded without the total weight. -/
private theorem lintegral_invDistMeasure_le [Nonempty α] (hj : Continuous j)
    (hz : z ∉ range j) (hβ : 0 ≤ β) (hc : 0 < c)
    (hlow : ∀ y r, 0 < r → r ≤ R → ENNReal.ofReal (c * r ^ s) ≤ ν (j ⁻¹' closedBall (j y) r))
    (hzR : infDist z (range j) ≤ R) (f : α → ℝ≥0∞) :
    ∫⁻ y, f y ∂invDistMeasure ν j β z ≤ ∫⁻ y, ENNReal.ofReal
      (2 ^ β / c * infDist z (range j) ^ (β - s) * ‖z - j y‖ ^ (-β)) * f y ∂ν := by
  rw [invDistMeasure, lintegral_withDensity_eq_lintegral_mul_non_measurable _
    ((continuous_norm_sub_rpow hj hz).const_mul _).measurable.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine lintegral_mono fun y ↦ ?_
  rw [Pi.mul_apply]
  gcongr
  exact inv_integral_norm_sub_rpow_le hj hz hβ hc hlow hzR

omit [TopologicalSpace α] [CompactSpace α] [OpensMeasurableSpace α] [IsFiniteMeasure ν] in
/-- A measure which is regular from below on a nonempty space does not vanish. -/
private theorem neZero_of_lower_bound [Nonempty α] (hR : 0 < R) (hc : 0 < c)
    (hlow : ∀ y r, 0 < r → r ≤ R → ENNReal.ofReal (c * r ^ s) ≤ ν (j ⁻¹' closedBall (j y) r)) :
    NeZero ν := by
  refine ⟨fun h ↦ ?_⟩
  have := hlow (Classical.arbitrary α) R hR le_rfl
  rw [h, FunLike.coe_zero, Pi.zero_apply, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
  exact absurd this (not_le.2 (by positivity))

omit [TopologicalSpace α] [CompactSpace α] [OpensMeasurableSpace α] in
/-- A finite measure on a nonempty space can only be regular from below of dimension `s ≥ 0`: for
`s < 0` the lower bounds `c r ^ s` tend to infinity as `r → 0`. -/
private theorem nonneg_of_lower_bound [Nonempty α] (hR : 0 < R) (hc : 0 < c)
    (hlow : ∀ y r, 0 < r → r ≤ R → ENNReal.ofReal (c * r ^ s) ≤ ν (j ⁻¹' closedBall (j y) r)) :
    0 ≤ s := by
  by_contra! hs
  have hlim := (tendsto_rpow_neg_nhdsGT_zero hs).const_mul_atTop hc
  obtain ⟨r, hr, hrR⟩ := ((hlim.eventually_gt_atTop (ν.real univ)).and
    (Ioc_mem_nhdsGT hR)).exists
  have h := (hlow (Classical.arbitrary α) r hrR.1 hrR.2).trans (measure_mono (subset_univ _))
  exact hr.not_ge ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 h)

omit [OpensMeasurableSpace α] in
/-- A measurable function for which the bound of `eNorm_invDistAverage_sub_rpow_le` is finite is
integrable. -/
private theorem integrable_of_lintegral_ne_top (hj : Continuous j) (hz : z ∉ range j)
    (hg : AEStronglyMeasurable g ν) {q γ : ℝ} (hq : 1 ≤ q) {a : ℝ}
    (h : ∫⁻ y, ENNReal.ofReal (‖z - j y‖ ^ (-γ)) * ‖g y - a‖ₑ ^ q ∂ν ≠ ∞) : Integrable g ν := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_norm_sub_rpow (β := -γ) hj hz).continuousOn
  have hle (y : α) : ‖g y - a‖ₑ ≤
      1 + ENNReal.ofReal C * (ENNReal.ofReal (‖z - j y‖ ^ (-γ)) * ‖g y - a‖ₑ ^ q) := by
    have h1 : 1 ≤ ENNReal.ofReal C * ENNReal.ofReal (‖z - j y‖ ^ (-γ)) := by
      have hy := norm_sub_pos hz y
      rw [← ENNReal.ofReal_mul' (by positivity), ENNReal.one_le_ofReal]
      calc (1 : ℝ) = ‖z - j y‖ ^ (- -γ) * ‖z - j y‖ ^ (-γ) := by
            rw [← Real.rpow_add hy, neg_add_cancel, Real.rpow_zero]
        _ ≤ C * ‖z - j y‖ ^ (-γ) := by
            gcongr
            exact (Real.le_norm_self _).trans (hC y (mem_univ y))
    rw [← mul_assoc]
    rcases le_total ‖g y - a‖ₑ 1 with hy | hy
    · exact hy.trans le_self_add
    · calc ‖g y - a‖ₑ ≤ ‖g y - a‖ₑ ^ q := ENNReal.le_rpow_self_of_one_le hy hq
        _ ≤ ENNReal.ofReal C * ENNReal.ofReal (‖z - j y‖ ^ (-γ)) * ‖g y - a‖ₑ ^ q :=
            le_mul_of_one_le_left zero_le h1
        _ ≤ _ := le_add_self
  have hga : Integrable (fun y ↦ g y - a) ν := by
    refine ⟨hg.sub aestronglyMeasurable_const, (lintegral_mono hle).trans_lt ?_⟩
    rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_one]
    finiteness
  exact (hga.add (integrable_const a)).congr (.of_forall fun y ↦ sub_add_cancel (g y) a)

/-- **The deviation of the average from a constant.** Let `ν` be regular from below of dimension
`s`, and let `z` be at distance `0 < δ ≤ R` from the range of `j`. For `q ≥ 1` and `γ ≤ β`,
`‖U(z) - a‖ ^ q ≤ (2 ^ β / c) δ ^ (γ - s) ∫ ‖z - j y‖ ^ (-γ) ‖g y - a‖ ^ q dν(y)`. -/
theorem eNorm_invDistAverage_sub_rpow_le [Nonempty α] (hj : Continuous j)
    (hz : z ∉ range j) (hg : AEStronglyMeasurable g ν) {q γ : ℝ} (hq : 1 ≤ q) (hβ : 0 ≤ β)
    (hγ : γ ≤ β) (hc : 0 < c)
    (hlow : ∀ y r, 0 < r → r ≤ R → ENNReal.ofReal (c * r ^ s) ≤ ν (j ⁻¹' closedBall (j y) r))
    (hzR : infDist z (range j) ≤ R) (a : ℝ) :
    ‖invDistAverage ν j β g z - a‖ₑ ^ q ≤
      ENNReal.ofReal (2 ^ β / c * infDist z (range j) ^ (γ - s)) *
        ∫⁻ y, ENNReal.ofReal (‖z - j y‖ ^ (-γ)) * ‖g y - a‖ₑ ^ q ∂ν := by
  have hd := infDist_range_pos hj hz
  have := neZero_of_lower_bound (hd.trans_le hzR) hc hlow
  by_cases htop : ∫⁻ y, ENNReal.ofReal (‖z - j y‖ ^ (-γ)) * ‖g y - a‖ₑ ^ q ∂ν = ∞
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  replace hg := integrable_of_lintegral_ne_top hj hz hg hq htop
  refine (eNorm_invDistAverage_sub_rpow_le_lintegral_invDistMeasure hj hz hg hq a).trans
    ((lintegral_invDistMeasure_le hj hz hβ hc hlow hzR _).trans ?_)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y ↦ ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  gcongr ENNReal.ofReal ?_ * _
  rw [mul_assoc, mul_assoc]
  gcongr _ * ?_
  -- `d ^ (β - γ) ≤ ‖z - j y‖ ^ (β - γ)`
  have hy := norm_sub_pos hz y
  calc infDist z (range j) ^ (β - s) * ‖z - j y‖ ^ (-β)
      = infDist z (range j) ^ (γ - s) * (infDist z (range j) ^ (β - γ) * ‖z - j y‖ ^ (-β)) := by
        rw [← mul_assoc, ← Real.rpow_add hd]; ring_nf
    _ ≤ infDist z (range j) ^ (γ - s) * (‖z - j y‖ ^ (β - γ) * ‖z - j y‖ ^ (-β)) := by
        gcongr
        exact infDist_le_norm_sub z y
    _ = infDist z (range j) ^ (γ - s) * ‖z - j y‖ ^ (-γ) := by
        rw [← Real.rpow_add hy]; ring_nf

/-- The elementary inequality behind the gradient estimate: `d ≤ min A B` and
`A + e ≤ 3 max A B`. -/
private theorem rpow_mul_rpow_neg_mul_rpow_neg_le {d A B e β : ℝ} (hd : 0 < d) (hA : d ≤ A)
    (hB : d ≤ B) (he : 0 ≤ e) (heAB : e ≤ A + B) (hβ : 0 ≤ β) :
    d ^ β * (A ^ (-β) * B ^ (-β)) ≤ 3 ^ β * (A + e) ^ (-β) := by
  have hA0 := hd.trans_le hA
  have hB0 := hd.trans_le hB
  have h1 : A + e ≤ 3 * max A B := by linarith [le_max_left A B, le_max_right A B]
  calc d ^ β * (A ^ (-β) * B ^ (-β)) ≤ max A B ^ (-β) := by
        rcases le_total A B with h | h
        · rw [max_eq_right h, ← mul_assoc, Real.rpow_neg hA0.le, ← div_eq_mul_inv]
          exact mul_le_of_le_one_left (by positivity)
            ((div_le_one (by positivity)).2 (Real.rpow_le_rpow hd.le hA hβ))
        · rw [max_eq_left h, mul_left_comm, Real.rpow_neg hB0.le, ← div_eq_mul_inv]
          exact mul_le_of_le_one_right (by positivity)
            ((div_le_one (by positivity)).2 (Real.rpow_le_rpow hd.le hB hβ))
    _ = 3 ^ β * (3 * max A B) ^ (-β) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3),
          mul_inv_cancel_left₀ (by positivity)]
    _ ≤ 3 ^ β * (A + e) ^ (-β) := by
        gcongr 3 ^ β * ?_
        exact Real.rpow_le_rpow_of_nonpos (by positivity) h1 (neg_nonpos.2 hβ)

/-- The product of the normalized weights and of the factor `(β / δ) ^ q` of the derivative is
bounded by the kernel of the gradient estimate, for `β = 2 s + q`. -/
private theorem gradient_kernel_le {d A B e s q : ℝ} (hd : 0 < d) (hA : d ≤ A) (hB : d ≤ B)
    (he : 0 ≤ e) (heAB : e ≤ A + B) (hs : 0 ≤ s) (hq : 0 ≤ q) (M : ℝ) :
    ((2 * s + q) / d) ^ q * (M * d ^ (2 * s + q - s) * A ^ (-(2 * s + q))) *
        (M * d ^ (2 * s + q - s) * B ^ (-(2 * s + q))) ≤
      (2 * s + q) ^ q * M ^ 2 * 3 ^ (2 * s + q) * (A + e) ^ (-(2 * s + q)) := by
  set β : ℝ := 2 * s + q with hβdef
  have hβ : 0 ≤ β := by positivity
  have hexp : (β / d) ^ q * (d ^ (β - s) * d ^ (β - s)) = β ^ q * d ^ β := by
    rw [Real.div_rpow hβ hd.le, div_mul_eq_mul_div, mul_div_assoc, ← Real.rpow_add hd,
      ← Real.rpow_sub hd]
    congr 2
    rw [hβdef]
    ring
  calc _ = (β / d) ^ q * (d ^ (β - s) * d ^ (β - s)) * M ^ 2 * (A ^ (-β) * B ^ (-β)) := by ring
    _ = β ^ q * M ^ 2 * (d ^ β * (A ^ (-β) * B ^ (-β))) := by rw [hexp]; ring
    _ ≤ β ^ q * M ^ 2 * (3 ^ β * (A + e) ^ (-β)) := by
        exact mul_le_mul_of_nonneg_left
          (rpow_mul_rpow_neg_mul_rpow_neg_le hd hA hB he heAB hβ) (by positivity)
    _ = _ := by ring

variable [InnerProductSpace ℝ X]

/-- The derivative of the average is bounded by the mean deviation of `g` divided by the
distance. -/
private theorem eNorm_fderiv_invDistAverage_le [Nonempty α] [NeZero ν] (hj : Continuous j)
    (hz : z ∉ range j) (hg : Integrable g ν) (hβ : 0 ≤ β) :
    ‖fderiv ℝ (invDistAverage ν j β g) z‖ₑ ≤ ENNReal.ofReal (β / infDist z (range j)) *
      ∫⁻ y, ‖g y - invDistAverage ν j β g z‖ₑ ∂invDistMeasure ν j β z := by
  have hd := infDist_range_pos hj hz
  have hW := integral_norm_sub_rpow_pos (ν := ν) (β := β) hj hz
  rw [invDistMeasure, lintegral_withDensity_eq_lintegral_mul_non_measurable _
    ((continuous_norm_sub_rpow hj hz).const_mul _).measurable.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top), fderiv_invDistAverage hj hz hg, ← integral_smul,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y ↦ ?_)
  have hy := norm_sub_pos hz y
  rw [Pi.mul_apply, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_comm,
    ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), norm_smul, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 hW.le), mul_left_comm]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [mul_left_comm]
  gcongr _ * ?_
  rw [norm_fderiv_norm_sub_rpow hβ (sub_ne_zero.1 (norm_pos_iff.1 hy)), Real.rpow_sub_one hy.ne',
    div_mul_eq_mul_div, mul_div_assoc]
  gcongr
  exact infDist_le_norm_sub z y

omit [IsFiniteMeasure ν] in
/-- In the degenerate cases the average vanishes near `z`, and so does its derivative. -/
private theorem fderiv_invDistAverage_eq_zero (hj : Continuous j) (hz : z ∉ range j)
    (h : ¬(Nonempty α ∧ IsFiniteMeasure ν ∧ Integrable g ν)) :
    fderiv ℝ (invDistAverage ν j β g) z = 0 := by
  have h0 : invDistAverage ν j β g =ᶠ[𝓝 z] fun _ ↦ 0 := by
    filter_upwards [(isCompact_range hj).isClosed.isOpen_compl.mem_nhds hz] with x hx
    rcases isEmpty_or_nonempty α with _ | hα
    · simp [invDistAverage_def, Measure.eq_zero_of_isEmpty ν]
    · exact invDistAverage_eq_zero hj hx fun h' ↦ h ⟨hα, h'⟩
  rw [h0.fderiv_eq, fderiv_const_apply]

omit [IsFiniteMeasure ν] in
/-- **The derivative of the average.** Let `ν` be regular from below of dimension `s`, and let `z`
be at distance `0 < δ ≤ R` from the range of `j`. For `q ≥ 1`, the derivative at `z` of the
average with weights `‖z - j y‖ ^ (-(2 s + q))` satisfies
`‖DU(z)‖ ^ q ≤ C ∫∫ (‖z - j y‖ + ‖j y - j y'‖) ^ (-(2 s + q)) ‖g y - g y'‖ ^ q dν(y') dν(y)`
with `C` depending only on `s`, `q` and `c`: the distance `δ` does not appear. -/
theorem eNorm_fderiv_invDistAverage_rpow_le (hj : Continuous j) (hz : z ∉ range j) {q : ℝ}
    (hq : 1 ≤ q) (hc : 0 < c)
    (hlow : ∀ y r, 0 < r → r ≤ R → ENNReal.ofReal (c * r ^ s) ≤ ν (j ⁻¹' closedBall (j y) r))
    (hzR : infDist z (range j) ≤ R) :
    ‖fderiv ℝ (invDistAverage ν j (2 * s + q) g) z‖ₑ ^ q ≤
      ENNReal.ofReal ((2 * s + q) ^ q * (2 ^ (2 * s + q) / c) ^ 2 * 3 ^ (2 * s + q)) *
        ∫⁻ y, ∫⁻ y', ENNReal.ofReal ((‖z - j y‖ + ‖j y - j y'‖) ^ (-(2 * s + q))) *
          ‖g y - g y'‖ₑ ^ q ∂ν ∂ν := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  by_cases h : Nonempty α ∧ IsFiniteMeasure ν ∧ Integrable g ν
  swap
  · rw [← ofReal_norm, fderiv_invDistAverage_eq_zero hj hz h, norm_zero, ENNReal.ofReal_zero,
      ENNReal.zero_rpow_of_pos (by linarith)]
    exact zero_le
  obtain ⟨_, _, hg⟩ := h
  have hd := infDist_range_pos hj hz
  have := neZero_of_lower_bound (hd.trans_le hzR) hc hlow
  have hs := nonneg_of_lower_bound (hd.trans_le hzR) hc hlow
  set β : ℝ := 2 * s + q
  have hβ : 0 ≤ β := by positivity
  have := isProbabilityMeasure_invDistMeasure (ν := ν) (β := β) hj hz
  set d := infDist z (range j)
  set M := 2 ^ β / c
  calc ‖fderiv ℝ (invDistAverage ν j β g) z‖ₑ ^ q
      ≤ ENNReal.ofReal (β / d) ^ q *
          (∫⁻ y, ‖g y - invDistAverage ν j β g z‖ₑ ∂invDistMeasure ν j β z) ^ q := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hq0]
        exact ENNReal.rpow_le_rpow (eNorm_fderiv_invDistAverage_le hj hz hg hβ) hq0
    _ ≤ ENNReal.ofReal ((β / d) ^ q) *
          ∫⁻ y, ∫⁻ y', ‖g y - g y'‖ₑ ^ q ∂invDistMeasure ν j β z ∂invDistMeasure ν j β z := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0]
        gcongr _ * ?_
        refine (rpow_lintegral_le_measure_univ_rpow_mul hq).trans ?_
        rw [measure_univ, ENNReal.one_rpow, one_mul]
        refine lintegral_mono fun y ↦ ?_
        simp_rw [eNorm_sub_rev (g y)]
        exact eNorm_invDistAverage_sub_rpow_le_lintegral_invDistMeasure hj hz hg hq _
    _ ≤ ENNReal.ofReal ((β / d) ^ q) *
          ∫⁻ y, ENNReal.ofReal (M * d ^ (β - s) * ‖z - j y‖ ^ (-β)) *
            ∫⁻ y', ENNReal.ofReal (M * d ^ (β - s) * ‖z - j y'‖ ^ (-β)) *
              ‖g y - g y'‖ₑ ^ q ∂ν ∂ν := by
        gcongr _ * ?_
        refine (lintegral_invDistMeasure_le hj hz hβ hc hlow hzR _).trans
          (lintegral_mono fun y ↦ ?_)
        gcongr _ * ?_
        exact lintegral_invDistMeasure_le hj hz hβ hc hlow hzR _
    _ ≤ _ := by
        simp_rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun y ↦ lintegral_mono fun y' ↦ ?_
        rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        gcongr ENNReal.ofReal ?_ * _
        exact gradient_kernel_le hd (infDist_le_norm_sub z y) (infDist_le_norm_sub z y')
          (norm_nonneg _) (by
            simpa only [norm_sub_rev (j y) z] using
              norm_sub_le_norm_sub_add_norm_sub (j y) z (j y')) hs hq0 M

end Estimates

end TauCeti
