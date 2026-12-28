/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Group.IntegralConvolution
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.Probability.CDF
public import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
import TauCeti.MeasureTheory.Measure.Stieltjes.Basic

/-!
# Cumulative distribution functions

This file records basic properties of cumulative distribution functions. In particular, the cdf
of an atomless real probability measure is continuous, and convolution averages translated cdfs.

A probability measure `μ` on `ℕ` becomes a real law by pushing it forward along the cast
`ℕ → ℝ`. The resulting cumulative distribution function is determined by the cumulative masses of
`μ` itself: it vanishes below the origin, where the pushforward has no mass at all, and at a
nonnegative point `x` it is the mass `μ` gives to the initial segment below the natural floor of
`x`. Every discrete law on `ℕ` therefore reads its real cdf off its own cumulative masses.

## Main results

* `HasDerivAt.cdf_mem_Ioo` shows that a cdf with positive derivative at a point takes a value
  in `(0, 1)` there.
* `MeasureTheory.Measure.integral_indicator_Iic_one_eq_cdf` identifies the integral of a
  half-line indicator with the cdf of a real probability measure;
* `MeasureTheory.Measure.cdf_conv` computes the cdf of a convolution;
* `MeasureTheory.Measure.cdf_smul_add_smul` and
  `MeasureTheory.Measure.cdf_ofReal_smul_add_ofReal_smul` compute the cdf of a convex
  combination of real probability laws, in particular of a contamination `(1 - ε) F + ε H`;
* `MeasureTheory.Measure.memLp_cdf_comp` proves `Lᵖ` membership of a cdf composed with an
  a.e. measurable function on a finite measure space;
* `MeasureTheory.Measure.cdf_map` computes the cdf of an almost-everywhere measurable pushforward;
* `MeasureTheory.Measure.measurable_of_measurable_cdf` shows that a family of real probability
  laws is measurable as soon as its cdf at each point is measurable in the parameter;
* `MeasureTheory.FiniteMeasure.measurable_uncurry_measureReal_Iic` shows that the mass of a closed
  ray, the cdf of a probability law, is jointly measurable in a finite measure and the endpoint;
* `MeasureTheory.Measure.integrable_cdf_of_aemeasurable` shows that the cdf at a point of an
  a.e. measurable family of real probability laws is integrable in the parameter;
* `ProbabilityTheory.dense_setOf_continuousAt_cdf` shows that the continuity points of the
  cdf of any real measure are dense;
* `ProbabilityTheory.cdf_zero` computes the cdf of the zero measure, and
  `ProbabilityTheory.continuousOn_cdf_zero` shows that it is continuous away from zero;
* `MeasureTheory.Measure.nonempty_setOf_le_cdf` and `MeasureTheory.Measure.nonempty_setOf_lt_cdf`
  show that a level below one is reached, respectively strictly exceeded, by the cdf at some
  point, and `MeasureTheory.Measure.bddBelow_setOf_le_cdf` and
  `MeasureTheory.Measure.bddBelow_setOf_lt_cdf` show that the points where a level above zero is
  reached, respectively strictly exceeded, are bounded below;
* `MeasureTheory.Measure.continuousAt_cdf_iff` characterizes continuity of a real probability
  law's cdf at a point by vanishing singleton mass;
* `MeasureTheory.Measure.continuous_cdf_of_noAtoms` and `MeasureTheory.Measure.continuous_cdf_iff`
  characterize global cdf continuity of real probability laws by null singletons;
* `MeasureTheory.Measure.measure_Ioo_eq_zero_of_cdf_eq` shows that an open interval on which the
  cdf is constant is null;
* `MeasureTheory.Measure.measure_plateau_eq_zero` and
  `MeasureTheory.Measure.ae_not_of_lt_of_cdf_eq` show that the part of a plateau of the cdf lying
  to the right of a point is null, so almost no mass lies on the plateau of a level above that
  point;
* `MeasureTheory.Measure.cdf_eq_zero_of_measure_Iio_eq_zero` shows that an atomless law with no
  mass below a point has cdf zero there, and
  `MeasureTheory.Measure.cdf_eq_zero_of_lt_of_measure_Iio_eq_zero` shows without atomlessness that
  the cdf vanishes strictly below such a point;
* `MeasureTheory.Measure.cdf_eq_zero_of_ae_lt` and `MeasureTheory.Measure.cdf_eq_one_of_ae_le`
  show that the cdf is zero at a point below almost every sample and one at a point bounding
  almost every sample from above, so that by
  `MeasureTheory.Measure.nonempty_setOf_le_cdf_of_ae_le` an almost surely bounded law reaches
  every level at most `1`;
* `MeasureTheory.Measure.exists_mem_finset_cdf_eq_measureReal_of_isLowerSet` shows that for a law
  carried by a finite set, the mass of a lower set of positive mass is the cdf at a point of that
  set inside the lower set;
* `MeasureTheory.Measure.measureReal_Iio_le_iff_forall_cdf_le` characterizes an upper bound on the
  mass of an open ray by the same upper bound on the cdf at every point strictly to its left,
  `MeasureTheory.Measure.measureReal_Ioc_eq_cdf_sub` computes the mass of a half-open interval as
  a cdf increment, and `MeasureTheory.Measure.measureReal_Ioi_eq_one_sub_cdf` computes the mass of
  an open upper ray as one minus the cdf;
* `TauCeti.Probability.one_sub_cdf_zero_eq_one` and
  `TauCeti.Probability.one_sub_cdf_zero_eq_one_of_absolutelyContinuous` show that survival starts
  at one for an atomless or absolutely continuous law carried by the nonnegative half-line;
* `MeasureTheory.Measure.measure_Ioc_pos_iff_cdf_lt` characterizes positive interval mass by a
  strict increase of the cdf;
* `MeasureTheory.Measure.support_eq_univ_of_strictMono_cdf` shows that a strictly increasing cdf
  has full topological support;
* `MeasureTheory.Measure.strictMonoOn_cdf_of_subset_support` proves strict increase on any
  interval contained in the support;
* `MeasureTheory.Measure.cdf_pos_of_mem_support_of_lt` and
  `MeasureTheory.Measure.cdf_lt_one_of_mem_support_of_lt` derive strict cdf bounds from a
  support point on the appropriate side of the cutoff;
* `MeasureTheory.Measure.cdf_pos_iff_of_support_eq_Icc` and
  `MeasureTheory.Measure.cdf_lt_one_iff_of_support_eq_Icc` characterize where the cdf of a law
  with closed-interval support `Icc a b` is below one (for the second, no further assumption) and
  positive (for the first, when the law is also carried by the open interval `Ioo a b`, since an
  atom at `a` would give positive cdf at `a`);
* `MeasureTheory.Measure.cdf_lt_one_of_strictMonoOn_Ici` gives a strict upper bound for cdfs
  that increase strictly on a right half-line;
* `MeasureTheory.Measure.cdf_sublevel_measure` evaluates the measure of a CDF sublevel set for
  an atomless real law;
* `MeasureTheory.Measure.measureReal_Iio_neg` relates the lower tail of a symmetric real law to
  its cdf;
* `MeasureTheory.Measure.cdf_neg` computes the cdf of a reflected law, and
  `MeasureTheory.Measure.cdf_neg_of_measure_singleton_eq_zero` expresses it through the cdf away
  from atoms;
* `MeasureTheory.Measure.cdf_map_abs_of_nonneg` and `MeasureTheory.Measure.cdf_map_abs_of_neg`
  evaluate the cdf of the image of a real law under absolute value, and
  `MeasureTheory.Measure.cdf_map_abs_of_isNegInvariant` specializes it to symmetric laws;
* `MeasureTheory.Measure.cdf_map_orderIso` evaluates the cdf of the image of a real law under an
  order isomorphism of `ℝ`;
* `MeasureTheory.Measure.cdf_map_const_mul_sqrt` evaluates the cdf of the image of a real law
  under a positive multiple of the square root;
* `MeasureTheory.Measure.leftLim_cdf` identifies the left limit of the cdf at a point with the
  mass of the open ray to its left;
* `MeasureTheory.Measure.measureReal_singleton_eq_cdf_sub_leftLim` and
  `MeasureTheory.Measure.cdf_eq_measureReal_Iio_add_measureReal_singleton` identify the mass of a
  point with the jump of the cdf there;
* `Set.OrdConnected.mem_of_measureReal_Iio_le_of_le_cdf` shows that a cumulative-crossing point
  lies in every interval carrying the full mass of the measure;
* `MeasureTheory.Measure.cdf_map_natCast` evaluates the cdf at a nonnegative point;
* `MeasureTheory.Measure.cdf_map_natCast_of_neg` evaluates it below the origin;
* `MeasureTheory.Measure.cdf_map_intCast` evaluates an integer-valued law's cdf using the
  integer floor, including at negative points;
* `MeasureTheory.Measure.cdf_map_coe_nnreal` evaluates the cdf of an almost-everywhere measurable
  `ℝ≥0`-valued function cast to `ℝ`;
* `MeasureTheory.Measure.exists_nat_le_measureReal_Iic` and
  `MeasureTheory.Measure.exists_nat_lt_measureReal_Iic` show that every level below one is
  reached, respectively strictly exceeded, by a finite cumulative mass of a natural-valued law.

## Adapted from

`continuous_cdf_of_noAtoms` and `cdf_sublevel_measure` are adapted from Cameron Freer's
independent implementation in `Graphon/MeasureIso.lean` at commit
`9f7be59fa754d260a544b4cfd83d6a5b94f7552e`:
<https://github.com/cameronfreer/graphon/commit/9f7be59fa754d260a544b4cfd83d6a5b94f7552e>,
under the same names; the graphon-specific packaging was removed. The original work is
copyright Cameron Freer and licensed under Apache 2.0.

These two results are the input to the probability integral transform
`MeasureTheory.Measure.cdf_map_eq_volume_restrict` in `TauCeti.Probability.Quantile`, which is
adapted from the same source, and they realize the measure-preserving equivalence of an
atomless standard-Borel space with the unit interval proved as Theorem A.7 in S. Janson,
*Graphons, cut norm and distance, couplings and rearrangements*, Arkiv för Matematik 52 (2014).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-- Where a distribution function has a positive derivative, its value is strictly between `0` and
`1`: at a point with value `0` or `1` it has a local extremum. -/
theorem HasDerivAt.cdf_mem_Ioo {P : Measure ℝ} {ξ f : ℝ} (hderiv : HasDerivAt (cdf P) f ξ)
    (hf : 0 < f) : cdf P ξ ∈ Ioo 0 1 := by
  refine ⟨(cdf_nonneg P ξ).lt_of_ne fun h ↦ hf.ne' ?_, (cdf_le_one P ξ).lt_of_ne fun h ↦ hf.ne' ?_⟩
  · have hmin : IsLocalMin (cdf P) ξ := .of_forall fun x ↦ h.symm.trans_le (cdf_nonneg P x)
    exact hmin.hasDerivAt_eq_zero hderiv
  · have hmax : IsLocalMax (cdf P) ξ := .of_forall fun x ↦ (cdf_le_one P x).trans_eq h.symm
    exact hmax.hasDerivAt_eq_zero hderiv

namespace ProbabilityTheory

/-- The continuity points of the cumulative distribution function of a real measure are dense. -/
theorem dense_setOf_continuousAt_cdf (μ : Measure ℝ) : Dense {x | ContinuousAt (cdf μ) x} := by
  simpa only [Set.compl_ofPred, not_not] using
    (cdf μ).mono.countable_not_continuousAt.dense_compl ℝ

/-- The cdf of the zero measure is the default step cdf at zero. -/
@[simp]
theorem cdf_zero (x : ℝ) : cdf (0 : Measure ℝ) x = if 0 ≤ x then 1 else 0 := by
  have hdirac (y : ℝ) : cdf (Measure.dirac 0) y = if 0 ≤ y then 1 else 0 := by
    rw [cdf_eq_real, measureReal_def]
    by_cases h : (0 : ℝ) ≤ y <;> simp [Measure.dirac_apply' _ measurableSet_Iic, h]
  have hstep : cdf (0 : Measure ℝ) x = cdf (Measure.dirac 0) x := by
    set f : Unit → ℚ → ℝ := fun a r ↦ (preCDF (0 : Measure (Unit × ℝ)) r a).toReal
    have hf : f () = fun _ ↦ f () 0 := funext fun r ↦ by simp [f, preCDF, Measure.IicSnd]
    have hnot : ¬IsRatStieltjesPoint f () := fun h ↦ by
      have h1 := h.tendsto_atTop_one
      have h0 := h.tendsto_atBot_zero
      rw [hf, tendsto_const_nhds_iff] at h1 h0
      exact one_ne_zero (h1.symm.trans h0)
    rw [← StieltjesFunction.iInf_rat_gt_eq, ← StieltjesFunction.iInf_rat_gt_eq]
    congr! 2 with q
    rw [cdf, Measure.prod_zero, condCDF, stieltjesOfMeasurableRat_eq, hdirac]
    -- The rewrites spell out the function `fun a r ↦ (preCDF 0 r a).toReal` of `condCDF`, which
    -- is `f` by definition: `set` folds only the occurrences present when it ran. Restate the
    -- goal through `f` so that `hnot` applies.
    change toRatCDF f () q = _
    simp only [toRatCDF, hnot, ↓reduceIte, defaultRatCDF, ← not_lt, ite_not, Rat.cast_lt_zero]
  exact hstep.trans (hdirac x)

/-- The cdf of the zero measure is continuous away from zero. -/
theorem continuousOn_cdf_zero : ContinuousOn (cdf (0 : Measure ℝ)) {0}ᶜ := by
  intro x hx
  have h : ∀ᶠ y in 𝓝 x, (0 ≤ y ↔ 0 ≤ x) := by
    rcases lt_or_gt_of_ne hx with h | h
    · filter_upwards [Iio_mem_nhds h] with y hy using iff_of_false (not_le.2 hy) (not_le.2 h)
    · filter_upwards [Ioi_mem_nhds h] with y hy using iff_of_true hy.le h.le
  refine ContinuousAt.continuousWithinAt
    ((continuousAt_const (y := cdf (0 : Measure ℝ) x)).congr ?_)
  filter_upwards [h] with y hy
  simp only [cdf_zero, hy]

end ProbabilityTheory

namespace MeasureTheory.Measure

/-- The integral of the indicator of `(-∞, x]` under a real probability law is its cdf at `x`. -/
theorem integral_indicator_Iic_one_eq_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    ∫ y, (Iic x).indicator (1 : ℝ → ℝ) y ∂μ = cdf μ x := by
  rw [integral_indicator_one measurableSet_Iic, cdf_eq_real]

/-- Fubini for the upper tail of one finite measure integrated against another. -/
theorem integral_measureReal_Ici (ν ρ : Measure ℝ) [IsFiniteMeasure ν]
    [IsFiniteMeasure ρ] : ∫ t, ν.real (Ici t) ∂ρ = ∫ s, ρ.real (Iic s) ∂ν := by
  have hT : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} :=
    measurableSet_le measurable_fst measurable_snd
  have hF : Integrable (Function.uncurry fun t s : ℝ ↦
      {p : ℝ × ℝ | p.1 ≤ p.2}.indicator (1 : ℝ × ℝ → ℝ) (t, s)) (ρ.prod ν) :=
    (integrable_const (1 : ℝ)).indicator hT
  calc ∫ t, ν.real (Ici t) ∂ρ
      = ∫ t, ∫ s, {p : ℝ × ℝ | p.1 ≤ p.2}.indicator (1 : ℝ × ℝ → ℝ) (t, s) ∂ν ∂ρ := by
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        exact (integral_indicator_one (μ := ν) measurableSet_Ici).symm.trans
          (integral_congr_ae (.of_forall fun s ↦ by simp [indicator]))
    _ = ∫ s, ∫ t, {p : ℝ × ℝ | p.1 ≤ p.2}.indicator (1 : ℝ × ℝ → ℝ) (t, s) ∂ρ ∂ν :=
        integral_integral_swap hF
    _ = ∫ s, ρ.real (Iic s) ∂ν := by
        refine integral_congr_ae (.of_forall fun s ↦ ?_)
        exact (integral_congr_ae (.of_forall fun t ↦ by simp [indicator])).trans
          (integral_indicator_one (μ := ρ) measurableSet_Iic)

/-- The mass of a lower half-line is integrable in its endpoint against a finite measure. -/
theorem integrable_measureReal_Iic (ρ ν : Measure ℝ) [IsFiniteMeasure ρ]
    [IsFiniteMeasure ν] : Integrable (fun s ↦ ρ.real (Iic s)) ν := by
  have hm : Monotone fun s ↦ ρ.real (Iic s) := fun a b hab ↦
    measureReal_mono (Iic_subset_Iic.2 hab)
  exact Integrable.of_mem_Icc 0 (ρ.real univ) hm.measurable.aemeasurable
    (ae_of_all _ fun _ ↦ ⟨measureReal_nonneg, measureReal_mono (subset_univ _)⟩)

/-- A function dominating a lower half-line indicator has integral at least the cdf there. -/
theorem cdf_le_integral_of_indicator_le (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {g : ℝ → ℝ} (hg : Integrable g ρ) {p : ℝ}
    (h : ∀ x, (Iic p).indicator (1 : ℝ → ℝ) x ≤ g x) :
    cdf ρ p ≤ ∫ x, g x ∂ρ := by
  rw [cdf_eq_real]
  have hg0 : 0 ≤ᵐ[ρ] g :=
    ae_of_all _ fun x ↦ (indicator_nonneg (fun _ _ ↦ zero_le_one) x).trans (h x)
  exact hg.measureReal_le_integral hg0 fun x hx ↦ by simpa [hx] using h x

/-- A function bounded above by a lower half-line indicator has integral at most the cdf there. -/
theorem integral_le_cdf_of_le_indicator (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {g : ℝ → ℝ} {q : ℝ}
    (h : ∀ x, g x ≤ (Iic q).indicator (1 : ℝ → ℝ) x) :
    ∫ x, g x ∂ρ ≤ cdf ρ q := by
  rw [cdf_eq_real]
  exact integral_le_measureReal (measure_ne_top ρ _) (ae_of_all _ h)

/-- A cdf composed with an a.e. measurable function belongs to every `Lᵖ` on a finite measure
space, since its values lie in `[0, 1]`. -/
theorem memLp_cdf_comp (ν : Measure ℝ) {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} (hf : AEMeasurable f μ) (p : ℝ≥0∞) :
    MemLp (cdf ν ∘ f) p μ := by
  refine MemLp.of_bound ((monotone_cdf ν).measurable.comp_aemeasurable hf).aestronglyMeasurable
    1 (ae_of_all _ fun x => ?_)
  rw [Function.comp_apply, Real.norm_of_nonneg (cdf_nonneg _ _)]
  exact cdf_le_one _ _

/-- A family of real probability laws is measurable, for the Giry measurable structure on
`Measure ℝ`, as soon as its cdf at each point depends measurably on the parameter: the closed
rays `Iic x` form a π-system generating the Borel σ-algebra. -/
theorem measurable_of_measurable_cdf {α : Type*} [MeasurableSpace α] (K : α → Measure ℝ)
    [∀ a, IsProbabilityMeasure (K a)] (h : ∀ x, Measurable fun a ↦ cdf (K a) x) :
    Measurable K :=
  .measure_of_isPiSystem_of_isProbabilityMeasure (borel_eq_generateFrom_Iic ℝ) isPiSystem_Iic <| by
    simp_rw [forall_mem_range, ← ofReal_cdf]
    exact fun x ↦ (h x).ennreal_ofReal

/-- The mass of the closed ray `Iic t` is jointly measurable in a finite measure on `ℝ` and the
point `t`. For a probability measure it is the cumulative distribution function. -/
@[fun_prop]
theorem _root_.MeasureTheory.FiniteMeasure.measurable_uncurry_measureReal_Iic :
    Measurable (Function.uncurry fun (μ : FiniteMeasure ℝ) (t : ℝ) ↦
      (μ : Measure ℝ).real (Iic t)) := by
  -- The finite measure, as a kernel from (measure, point) pairs, evaluated on the moving section
  -- `Iic t` of a measurable set.
  let η : Kernel (FiniteMeasure ℝ × ℝ) ℝ :=
    Kernel.mk (fun q ↦ (q.1 : Measure ℝ)) (measurable_subtypeVal.comp measurable_fst)
  have hηq (q : FiniteMeasure ℝ × ℝ) : η q = (q.1 : Measure ℝ) := congrFun (Kernel.coe_mk _ _) q
  have hsec (q : FiniteMeasure ℝ × ℝ) :
      Prod.mk q ⁻¹' {r : (FiniteMeasure ℝ × ℝ) × ℝ | r.2 ≤ r.1.2} = Iic q.2 := by
    ext r
    simp
  have hη := Kernel.measurable_kernel_prodMk_left_of_finite (κ := η)
    (measurableSet_le measurable_snd (measurable_snd.comp measurable_fst))
    fun q ↦ hηq q ▸ inferInstance
  have h : (Function.uncurry fun (μ : FiniteMeasure ℝ) (t : ℝ) ↦ (μ : Measure ℝ).real (Iic t)) =
      fun q ↦ (η q (Prod.mk q ⁻¹' {r : (FiniteMeasure ℝ × ℝ) × ℝ | r.2 ≤ r.1.2})).toReal := by
    ext ⟨μ, t⟩
    rw [Function.uncurry_apply_pair, measureReal_def, hηq, hsec]
  rw [h]
  exact hη.ennreal_toReal

/-- The cdf at a point of an a.e. measurable family of real probability laws is integrable in
the parameter against a finite measure, since it takes values in `[0, 1]`. -/
theorem integrable_cdf_of_aemeasurable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {K : α → Measure ℝ} (hK : AEMeasurable K μ)
    (hKprob : ∀ᵐ a ∂μ, IsProbabilityMeasure (K a)) (x : ℝ) :
    Integrable (fun a ↦ cdf (K a) x) μ := by
  refine Integrable.of_bound (C := 1) ?_ (ae_of_all _ fun a ↦ ?_)
  · refine ((measurable_coe (measurableSet_Iic (a := x))).ennreal_toReal.comp_aemeasurable
      hK).aestronglyMeasurable.congr ?_
    filter_upwards [hKprob] with a ha
    simp [cdf_eq_real, measureReal_def]
  · simp [abs_of_nonneg (cdf_nonneg _ _), cdf_le_one]

/-- The cdf of an almost-everywhere measurable pushforward is the real mass of the preimage of the
corresponding closed ray. -/
theorem cdf_map {I : Type*} [MeasurableSpace I] (μ : Measure I) [IsProbabilityMeasure μ]
    (label : I → ℝ) (hlabel : AEMeasurable label μ) (x : ℝ) :
    cdf (μ.map label) x = μ.real (label ⁻¹' Iic x) := by
  rw [cdf_eq_real, map_measureReal_apply_of_aemeasurable hlabel measurableSet_Iic]

/-- The cdf of the image of a probability measure under an order isomorphism of `ℝ` (an
increasing homeomorphism) is the cdf of the measure composed with the inverse isomorphism. -/
@[simp]
theorem cdf_map_orderIso (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : ℝ ≃o ℝ) (x : ℝ) :
    cdf (μ.map f) x = cdf μ (f.symm x) := by
  rw [cdf_map μ f f.monotone.measurable.aemeasurable, f.preimage_Iic, cdf_eq_real]

/-- The cdf of a convolution is the average of the translated cdfs of its second factor. -/
theorem cdf_conv (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (x : ℝ) : cdf (μ ∗ ν) x = ∫ y, cdf ν (x - y) ∂μ := by
  rw [cdf_eq_real, ← integral_indicator_one measurableSet_Iic]
  rw [integral_conv (f := (Iic x).indicator (1 : ℝ → ℝ))
    ((integrable_const (1 : ℝ)).indicator measurableSet_Iic)]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [cdf_eq_real, ← integral_indicator_one measurableSet_Iic]
  apply integral_congr_ae
  filter_upwards [] with z
  simp only [indicator_apply, Pi.one_apply, mem_Iic, le_sub_iff_add_le, add_comm y z]

/-- The cdf of a convex combination `a • μ + b • ν`, `a + b = 1`, of real probability laws is the
same convex combination of their cdfs. -/
theorem cdf_smul_add_smul {a b : ℝ≥0∞} (hab : a + b = 1) (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (x : ℝ) :
    cdf (a • μ + b • ν) x = a.toReal * cdf μ x + b.toReal * cdf ν x := by
  have := TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul hab μ ν
  simp only [cdf_eq_real]
  exact TauCeti.MeasureTheory.measureReal_smul_add_smul_apply
    (ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_self_add))
    (ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_add_self))

/-- The cdf of the contamination `(1 - ε) F + ε H` of a real probability law `F` by a real
probability law `H`, for `0 ≤ ε ≤ 1`, is `(1 - ε) cdf F + ε cdf H`. -/
theorem cdf_ofReal_smul_add_ofReal_smul {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (F H : Measure ℝ)
    [IsProbabilityMeasure F] [IsProbabilityMeasure H] (x : ℝ) :
    cdf (ENNReal.ofReal (1 - ε) • F + ENNReal.ofReal ε • H) x =
      (1 - ε) * cdf F x + ε * cdf H x := by
  have := TauCeti.MeasureTheory.isProbabilityMeasure_ofReal_smul_add_ofReal_smul h0 h1 F H
  simp only [cdf_eq_real,
    TauCeti.MeasureTheory.measureReal_ofReal_smul_add_ofReal_smul_apply h0 h1 F H]

/-- Below the level `1` some point has cumulative mass at least the level, because the cumulative
distribution function tends to `1` at `+∞`. -/
theorem nonempty_setOf_le_cdf (μ : Measure ℝ) {t : ℝ} (ht : t < 1) :
    {x : ℝ | t ≤ cdf μ x}.Nonempty :=
  ((tendsto_cdf_atTop μ).eventually (eventually_gt_nhds ht)).exists.imp fun _ h ↦ h.le

/-- Above the level `0` the points whose cumulative mass reaches the level are bounded below,
because the cumulative distribution function tends to `0` at `-∞`. -/
theorem bddBelow_setOf_le_cdf (μ : Measure ℝ) {t : ℝ} (ht : 0 < t) :
    BddBelow {x : ℝ | t ≤ cdf μ x} := by
  obtain ⟨a, ha⟩ :=
    eventually_atBot.mp ((tendsto_cdf_atBot μ).eventually (eventually_lt_nhds ht))
  refine ⟨a, fun x hx ↦ ?_⟩
  by_contra hxa
  exact absurd (ha x (not_le.mp hxa).le) (not_lt.mpr hx)

/-- Below the level `1` some point has cumulative mass strictly above the level, because the
cumulative distribution function tends to `1` at `+∞`. -/
theorem nonempty_setOf_lt_cdf (μ : Measure ℝ) {t : ℝ} (ht : t < 1) :
    {x : ℝ | t < cdf μ x}.Nonempty :=
  ((tendsto_cdf_atTop μ).eventually (eventually_gt_nhds ht)).exists

/-- Above the level `0` the points whose cumulative mass strictly exceeds the level are bounded
below, because the cumulative distribution function tends to `0` at `-∞`. -/
theorem bddBelow_setOf_lt_cdf (μ : Measure ℝ) {t : ℝ} (ht : 0 < t) :
    BddBelow {x : ℝ | t < cdf μ x} :=
  (bddBelow_setOf_le_cdf μ ht).mono (ofPred_subset_ofPred.2 fun _ ↦ le_of_lt)

/-- The upper tail of a probability measure on the reals is one minus its cumulative distribution
function. -/
theorem measureReal_Ioi_eq_one_sub_cdf (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ) :
    ν.real (Ioi x) = 1 - cdf ν x := by
  rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, cdf_eq_real]

/-- For a symmetric real law, the mass below `-x` is the mass above `x`, which is
`1 - cdf μ x`. -/
theorem measureReal_Iio_neg (μ : Measure ℝ) [IsProbabilityMeasure μ] [μ.IsNegInvariant]
    (x : ℝ) : μ.real (Iio (-x)) = 1 - cdf μ x := by
  rw [← Set.neg_Ioi, measureReal_def, Measure.measure_neg, ← measureReal_def,
    measureReal_Ioi_eq_one_sub_cdf]

/-- **The cumulative distribution function of the reflected law.** The law of `-X` puts mass
`1 - μ (Iio (-x))` on `Iic x`. -/
theorem cdf_neg (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    cdf μ.neg x = 1 - μ.real (Iio (-x)) := by
  rw [cdf_eq_real, neg_def, map_measureReal_apply measurable_neg measurableSet_Iic, neg_preimage,
    Set.neg_Iic, ← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio]

/-- If `μ` has no atom at `-x`, the law of `-X` puts mass `1 - cdf μ (-x)` on `Iic x`. -/
theorem cdf_neg_of_measure_singleton_eq_zero {μ : Measure ℝ} [IsProbabilityMeasure μ] {x : ℝ}
    (hx : μ {-x} = 0) : cdf μ.neg x = 1 - cdf μ (-x) := by
  rw [cdf_neg, measureReal_congr (Iio_ae_eq_Iic' hx), cdf_eq_real]

/-- The cdf of the image of `μ` under absolute value at a nonnegative point `x` is the mass of
`[-x, x]`, that is, the cdf of `μ` at `x` minus its left limit at `-x`. -/
theorem cdf_map_abs_of_nonneg (μ : Measure ℝ) [IsProbabilityMeasure μ] {x : ℝ} (hx : 0 ≤ x) :
    cdf (μ.map (|·|)) x = cdf μ x - μ.real (Iio (-x)) := by
  have hpre : (|·|) ⁻¹' Iic x = Iic x \ Iio (-x) := by
    ext y
    simp [abs_le, and_comm]
  rw [cdf_map _ _ continuous_abs.measurable.aemeasurable, hpre,
    measureReal_sdiff (Iio_subset_Iic_self.trans (Iic_subset_Iic.2 (by linarith)))
      measurableSet_Iio, cdf_eq_real]

/-- The image of `μ` under absolute value puts no mass on the negative half-line. -/
theorem cdf_map_abs_of_neg (μ : Measure ℝ) [IsProbabilityMeasure μ] {x : ℝ} (hx : x < 0) :
    cdf (μ.map (|·|)) x = 0 := by
  have hpre : (|·|) ⁻¹' Iic x = ∅ :=
    eq_empty_of_forall_notMem fun y hy => not_le.2 hx ((abs_nonneg y).trans hy)
  rw [cdf_map _ _ continuous_abs.measurable.aemeasurable, hpre,
    measureReal_empty]

/-- The cdf of the image of a symmetric law under absolute value at `x ≥ 0` is
`2 * cdf μ x - 1`. -/
theorem cdf_map_abs_of_isNegInvariant (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [μ.IsNegInvariant] {x : ℝ} (hx : 0 ≤ x) : cdf (μ.map (|·|)) x = 2 * cdf μ x - 1 := by
  rw [μ.cdf_map_abs_of_nonneg hx, μ.measureReal_Iio_neg x]
  ring

/-- At positive scale `s`, the image of `μ` under `y ↦ s * √y` puts no mass on the negative
half-line, and at `x ≥ 0` its cdf is the cdf of `μ` at `(x / s) ^ 2`. -/
theorem cdf_map_const_mul_sqrt (μ : Measure ℝ) [IsProbabilityMeasure μ] {s : ℝ} (hs : 0 < s)
    (x : ℝ) :
    cdf (μ.map fun y ↦ s * √y) x = if x < 0 then 0 else cdf μ ((x / s) ^ 2) := by
  rw [cdf_map _ _ (by fun_prop)]
  by_cases hx : x < 0
  · have hpre : (fun y ↦ s * √y) ⁻¹' Iic x = ∅ :=
      eq_empty_of_forall_notMem fun y hy ↦
        not_le.2 hx ((mul_nonneg hs.le (Real.sqrt_nonneg y)).trans hy)
    rw [hpre, measureReal_empty, ite_eq_left hx]
  · have hpre : (fun y ↦ s * √y) ⁻¹' Iic x = Iic ((x / s) ^ 2) := by
      ext y
      simp only [mem_preimage, mem_Iic, ← le_div_iff₀' hs, Real.sqrt_le_iff,
        div_nonneg (le_of_not_gt hx) hs.le, true_and]
    rw [hpre, ← cdf_eq_real, ite_eq_right hx]

/-- The cdf of an integer-valued law cast to the reals is its cumulative mass through the integer
floor of the argument. Unlike natural floor, integer floor also accounts for negative values. -/
theorem cdf_map_intCast (μ : Measure ℤ) [IsProbabilityMeasure μ] (x : ℝ) :
    cdf (μ.map (Int.cast : ℤ → ℝ)) x = μ.real (Iic ⌊x⌋) := by
  rw [cdf_map _ _ (by fun_prop), Int.preimage_Iic]

/-- The cdf of an almost-everywhere measurable `ℝ≥0`-valued function cast to `ℝ` is
`μ.real {ω | f ω ≤ x.toNNReal}` at nonnegative points and `0` below the origin. -/
theorem cdf_map_coe_nnreal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ≥0} (hf : AEMeasurable f μ) (x : ℝ) :
    cdf (μ.map fun ω ↦ (f ω : ℝ)) x =
      if 0 ≤ x then μ.real {ω | f ω ≤ x.toNNReal} else 0 := by
  rw [cdf_map μ _ hf.coe_nnreal_real]
  split_ifs with hx
  · congr 1
    ext ω
    simp only [mem_preimage, mem_Iic, mem_ofPred_eq, ← NNReal.coe_le_coe, Real.coe_toNNReal x hx]
  · have hempty : (fun ω ↦ (f ω : ℝ)) ⁻¹' Iic x = ∅ :=
      eq_empty_of_forall_notMem fun ω hω ↦
        not_le.2 (lt_of_not_ge hx) ((f ω).coe_nonneg.trans hω)
    rw [hempty, measureReal_empty]

section Nat

variable (μ : Measure ℕ) [IsProbabilityMeasure μ]

/-- At a nonnegative point, the cdf of a natural-valued law cast to the reals is the cumulative
mass of the initial segment below the natural floor of that point. -/
theorem cdf_map_natCast {x : ℝ} (hx : 0 ≤ x) :
    cdf (μ.map (Nat.cast : ℕ → ℝ)) x = μ.real (Iic ⌊x⌋₊) := by
  have hpre : (Nat.cast : ℕ → ℝ) ⁻¹' Iic x = Iic ⌊x⌋₊ := by
    ext k
    simp only [mem_preimage, mem_Iic]
    exact (Nat.le_floor_iff hx).symm
  rw [cdf_map _ _ (by fun_prop), hpre]

/-- Below the origin, the cdf of a natural-valued law cast to the reals vanishes: the law is
carried by the natural numbers. -/
theorem cdf_map_natCast_of_neg {x : ℝ} (hx : x < 0) :
    cdf (μ.map (Nat.cast : ℕ → ℝ)) x = 0 := by
  have hpre : (Nat.cast : ℕ → ℝ) ⁻¹' Iic x = ∅ := by
    ext k
    simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
    exact lt_of_lt_of_le hx (Nat.cast_nonneg k)
  rw [cdf_map _ _ (by fun_prop), hpre,
    measureReal_empty]

/-- Every level below one is reached by a finite cumulative mass of a natural-valued probability
law. This existence proof supplies the witness required by `Nat.find`. -/
theorem exists_nat_le_measureReal_Iic {u : ℝ} (hu : u < 1) : ∃ k : ℕ, u ≤ μ.real (Iic k) := by
  obtain ⟨x, hx⟩ := nonempty_setOf_le_cdf (μ.map (Nat.cast : ℕ → ℝ)) hu
  refine ⟨⌈x⌉₊, ?_⟩
  have h := hx.trans (monotone_cdf (μ.map (Nat.cast : ℕ → ℝ)) (Nat.le_ceil x))
  simpa only [cdf_map_natCast μ (Nat.cast_nonneg _), Nat.floor_natCast] using h

/-- Every level below one is strictly below some cumulative mass of a natural-valued law. -/
theorem exists_nat_lt_measureReal_Iic {u : ℝ} (hu : u < 1) :
    ∃ n : ℕ, u < μ.real (Iic n) := by
  obtain ⟨n, hn⟩ := μ.exists_nat_le_measureReal_Iic (u := (u + 1) / 2) (by linarith)
  exact ⟨n, lt_of_lt_of_le (by linarith) hn⟩

end Nat

/-- The mass of a point under a real probability law is the jump of its cumulative distribution
function there. -/
theorem measureReal_singleton_eq_cdf_sub_leftLim (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (x : ℝ) : ν.real {x} = cdf ν x - leftLim (cdf ν) x := by
  have h := (cdf ν).measure_singleton x
  rw [measure_cdf] at h
  rw [measureReal_def, h, ENNReal.toReal_ofReal (sub_nonneg.2 ((cdf ν).mono.leftLim_le le_rfl))]

/-- The cumulative distribution function of a real probability measure `ν` is continuous at `x`
if and only if `ν` assigns mass zero to `{x}`. -/
theorem continuousAt_cdf_iff (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ) :
    ContinuousAt (cdf ν) x ↔ ν {x} = 0 := by
  rw [(cdf ν).continuousAt_iff_measure_singleton_eq_zero, measure_cdf]

/-- **CDF continuity from null singletons.** The cumulative distribution function of a
probability measure on `ℝ` is continuous when every singleton has measure zero. -/
theorem continuous_cdf_of_noAtoms (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] : Continuous (cdf ν) :=
  continuous_iff_continuousAt.2 fun x ↦ (continuousAt_cdf_iff ν x).2 (measure_singleton x)

/-- The cumulative distribution function of a real probability measure `ν` is continuous if and
only if every singleton has `ν`-measure zero. -/
theorem continuous_cdf_iff (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Continuous (cdf ν) ↔ NullSingletonClass ν :=
  ⟨fun h ↦ ⟨fun x ↦ (continuousAt_cdf_iff ν x).1 h.continuousAt⟩,
    fun _ ↦ continuous_cdf_of_noAtoms ν⟩

/-- A real probability law gives no mass to an open interval on which its cumulative distribution
function is constant. -/
theorem measure_Ioo_eq_zero_of_cdf_eq (ν : Measure ℝ) [IsProbabilityMeasure ν] {y b : ℝ}
    (h : ∀ z ∈ Ioo y b, cdf ν z = cdf ν y) : ν (Ioo y b) = 0 := by
  rcases le_or_gt b y with hby | hyb
  · rw [Ioo_eq_empty (not_lt.2 hby), measure_empty]
  have hlim : leftLim (cdf ν) b = cdf ν y :=
    leftLim_eq_of_tendsto <| tendsto_const_nhds.congr'
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT hyb) fun z hz ↦ (h z hz).symm)
  rw [← measure_cdf ν, StieltjesFunction.measure_Ioo, hlim, sub_self, ENNReal.ofReal_zero]

/-- The part of the plateau of `cdf ν` that lies strictly to the right of a point `y` is null: the
atom of a real law sits at the *left* end of its plateau and never strictly inside one. -/
theorem measure_plateau_eq_zero {ν : Measure ℝ} [IsProbabilityMeasure ν] {y : ℝ} :
    ν {z | y < z ∧ cdf ν y = cdf ν z} = 0 := by
  rcases (cdf_le_one ν y).lt_or_eq with hy | hy
  swap
  · -- A point of level `1` has no mass above it.
    refine measure_mono_null (t := Ioi y) (fun z hz ↦ hz.1) ?_
    rw [← compl_Iic, prob_compl_eq_zero_iff measurableSet_Iic, ← ofReal_cdf ν y, hy]
    simp
  -- `S` is the plateau of `cdf ν` at the level `cdf ν y`, cut off at `y`.
  set S : Set ℝ := {z | y < z ∧ cdf ν y = cdf ν z} with hSdef
  -- `cdf ν` rises to `1 > cdf ν y`, so it eventually leaves the level `cdf ν y` for good, and no
  -- plateau point can lie above the bound that this produces.
  have hbdd : BddAbove S := by
    obtain ⟨M, hM⟩ :=
      eventually_atTop.mp ((tendsto_cdf_atTop ν).eventually (eventually_gt_nhds hy))
    refine ⟨M, fun z hz ↦ le_of_not_gt fun hzM ↦ ?_⟩
    exact absurd (hM z (le_of_lt hzM)) (not_lt_of_ge hz.2.symm.le)
  by_cases hSne : S.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hSne, measure_empty]
  -- Let `b` be the top point of the plateau: `S ⊆ (y, b]`, and the cumulative function is still
  -- `cdf ν y` at every point of `(y, b)`.
  set b : ℝ := sSup S with hbdef
  have hle : ∀ z : ℝ, z ∈ S → z ≤ b := fun z hz ↦ le_csSup hbdd hz
  have hstab : ∀ z : ℝ, y < z → z < b → cdf ν z = cdf ν y := by
    intro z hz1 hz2
    obtain ⟨w, hw, hzw⟩ := exists_lt_of_lt_csSup (s := S) (b := z) hSne (hbdef ▸ hz2)
    exact le_antisymm ((monotone_cdf ν hzw.le).trans (le_of_eq ((hSdef ▸ hw).2).symm))
      (monotone_cdf ν hz1.le)
  by_cases hb : cdf ν b = cdf ν y
  · -- The top point has the level of `y`, so `(y, b]` has the null increment `cdf ν b - cdf ν y`.
    refine measure_mono_null (t := Ioc y b) (fun z hz ↦ ⟨hz.1, hle z hz⟩) ?_
    rw [← measure_cdf ν, StieltjesFunction.measure_Ioc, hb, sub_self, ENNReal.ofReal_zero]
  · -- Otherwise `b` is no plateau point, so `S ⊆ (y, b)`, where the cumulative function is
    -- constant.
    refine measure_mono_null (t := Ioo y b) (fun z hz ↦ ⟨hz.1, lt_of_le_of_ne (hle z hz) ?_⟩) ?_
    · rintro rfl
      exact hb (hz.2.symm)
    · exact measure_Ioo_eq_zero_of_cdf_eq ν fun z hz ↦ hstab z hz.1 hz.2

/-- Above any point `y`, almost no mass lies on the plateau of `cdf ν` at the level `cdf ν y`. -/
theorem ae_not_of_lt_of_cdf_eq (ν : Measure ℝ) [IsProbabilityMeasure ν] (y : ℝ) :
    ∀ᶠ x in ae ν, ¬ (y < x ∧ cdf ν y = cdf ν x) :=
  ae_iff.mpr <| by simpa using measure_plateau_eq_zero (ν := ν) (y := y)

/-- For almost every sample, comparison with its cdf value detects all upper bounds
on the sample simultaneously, even when the cdf has plateaus. -/
theorem ae_cdf_le_cdf_iff (ν : Measure ℝ) [IsZeroOrProbabilityMeasure ν] :
    ∀ᵐ y ∂ν, ∀ x, cdf ν y ≤ cdf ν x ↔ y ≤ x := by
  rcases eq_zero_or_isProbabilityMeasure ν with rfl | h
  · simp [ae_zero]
  have hq : ∀ᵐ y ∂ν, ∀ q : ℚ, ¬ ((q : ℝ) < y ∧ cdf ν q = cdf ν y) :=
    ae_all_iff.2 fun q ↦ ν.ae_not_of_lt_of_cdf_eq q
  filter_upwards [hq] with y hy x
  refine ⟨fun h ↦ le_of_not_gt fun hxy ↦ ?_, fun h ↦ monotone_cdf ν h⟩
  obtain ⟨q, hxq, hqy⟩ := exists_rat_btwn hxy
  exact hy q ⟨hqy, le_antisymm (monotone_cdf ν hqy.le) (h.trans (monotone_cdf ν hxq.le))⟩

/-- The left limit of the cumulative distribution function of a real probability law at a point is
the mass of the open ray to the left of that point. -/
theorem leftLim_cdf (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ) :
    leftLim (cdf ν) x = ν.real (Iio x) := by
  have h := (cdf ν).measure_Iio (tendsto_cdf_atBot ν) x
  rw [measure_cdf, sub_zero] at h
  have hnonneg : 0 ≤ leftLim (cdf ν) x :=
    (cdf_nonneg ν (x - 1)).trans ((cdf ν).mono.le_leftLim (by linarith))
  rw [measureReal_def, h, ENNReal.toReal_ofReal hnonneg]

/-- The cumulative distribution function of a real probability law at a point is the mass of the
open ray to the left of the point plus the mass of the point itself. -/
theorem cdf_eq_measureReal_Iio_add_measureReal_singleton (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (x : ℝ) : cdf ν x = ν.real (Iio x) + ν.real {x} := by
  rw [measureReal_singleton_eq_cdf_sub_leftLim, leftLim_cdf, add_sub_cancel]

/-- The mass of the open ray to the left of a point is at most a level exactly when the cumulative
distribution function stays at most that level at every point strictly to the left. -/
theorem measureReal_Iio_le_iff_forall_cdf_le (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {x t : ℝ} : ν.real (Iio x) ≤ t ↔ ∀ y < x, cdf ν y ≤ t := by
  rw [← leftLim_cdf]
  exact ⟨fun h y hy ↦ ((cdf ν).mono.le_leftLim hy).trans h, fun h ↦
    le_of_tendsto ((cdf ν).mono.tendsto_leftLim x) (eventually_nhdsWithin_of_forall h)⟩

/-- The mass of a bounded interval `Ioc a b` is the increment of the cumulative distribution
function between its endpoints. -/
theorem measureReal_Ioc_eq_cdf_sub (ν : Measure ℝ) [IsProbabilityMeasure ν] {a b : ℝ}
    (hab : a ≤ b) : ν.real (Ioc a b) = cdf ν b - cdf ν a := by
  rw [← Iic_sdiff_Iic, measureReal_sdiff (Iic_subset_Iic.2 hab) measurableSet_Iic, cdf_eq_real,
    cdf_eq_real]

/-- A probability measure with no mass below `c` has cdf zero at every point strictly below `c`. -/
theorem cdf_eq_zero_of_lt_of_measure_Iio_eq_zero (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {c x : ℝ}
    (hc : ν (Iio c) = 0) (hx : x < c) : cdf ν x = 0 := by
  rw [cdf_eq_real]
  exact measureReal_mono_null (Iic_subset_Iio.mpr hx) (by simp [Measure.real, hc])

/-- An atomless law that gives no mass to the open half-line below `c` has cdf zero at `c`. -/
theorem cdf_eq_zero_of_measure_Iio_eq_zero (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] {c : ℝ} (hc : ν (Iio c) = 0) : cdf ν c = 0 := by
  have h : ν (Iic c) = 0 := (measure_congr Iio_ae_eq_Iic).symm.trans hc
  rw [cdf_eq_real, measureReal_def, h, ENNReal.toReal_zero]

/-- The cdf is zero at a point strictly below almost every sample. -/
theorem cdf_eq_zero_of_ae_lt (ν : Measure ℝ) [IsProbabilityMeasure ν] {x : ℝ}
    (hν : ∀ᵐ y ∂ν, x < y) : cdf ν x = 0 := by
  rw [cdf_eq_real, measureReal_eq_zero_iff]
  exact measure_eq_zero_iff_ae_notMem.2 (hν.mono fun _ hy ↦ not_le_of_gt hy)

/-- The cdf is one at a point bounding almost every sample from above. -/
theorem cdf_eq_one_of_ae_le (ν : Measure ℝ) [IsProbabilityMeasure ν] {x : ℝ}
    (hν : ∀ᵐ y ∂ν, y ≤ x) : cdf ν x = 1 := by
  have heq : Iic x =ᵐ[ν] univ := Filter.eventuallyEqSet_univ.2 hν
  rw [cdf_eq_real, measureReal_congr heq, probReal_univ]

/-- A probability law almost surely bounded above reaches full cumulative mass at the bound, so
the cumulative distribution function reaches every level at most `1`, the endpoint level `1`
included. -/
theorem nonempty_setOf_le_cdf_of_ae_le (ν : Measure ℝ) [IsProbabilityMeasure ν] {b t : ℝ}
    (hν : ∀ᵐ y ∂ν, y ≤ b) (ht : t ≤ 1) : {x : ℝ | t ≤ cdf ν x}.Nonempty :=
  ⟨b, ht.trans_eq (cdf_eq_one_of_ae_le ν hν).symm⟩

/-- For a law carried by a finite set `s`, a lower set of positive mass carries the same mass as
the closed ray below its largest point in `s`, so that mass is a cumulative mass at a point of `s`
inside the lower set. -/
theorem exists_mem_finset_cdf_eq_measureReal_of_isLowerSet (ν : Measure ℝ)
    [IsProbabilityMeasure ν] {s : Finset ℝ} (hs : ∀ᵐ y ∂ν, y ∈ s) {S : Set ℝ} (hS : IsLowerSet S)
    (h0 : ν.real S ≠ 0) : ∃ z ∈ s, z ∈ S ∧ cdf ν z = ν.real S := by
  classical
  let t := s.filter (· ∈ S)
  have ht : t.Nonempty := by
    by_contra h
    refine h0 ((measureReal_congr ?_).trans (measureReal_empty (μ := ν)))
    filter_upwards [hs] with y hy
    simp only [mem_empty_iff_false, iff_false]
    exact fun hy' ↦ h ⟨y, Finset.mem_filter.mpr ⟨hy, hy'⟩⟩
  obtain ⟨hzs, hzS⟩ := Finset.mem_filter.mp (t.max'_mem ht)
  refine ⟨t.max' ht, hzs, hzS, ?_⟩
  rw [cdf_eq_real]
  apply measureReal_congr
  filter_upwards [hs] with y hy
  exact ⟨fun h ↦ hS h hzS, fun h ↦ t.le_max' y (Finset.mem_filter.mpr ⟨hy, h⟩)⟩

/-- A half-open interval has positive mass exactly when the cdf strictly increases across its
endpoints. -/
theorem measure_Ioc_pos_iff_cdf_lt (ν : Measure ℝ) [IsProbabilityMeasure ν] {a b : ℝ} :
    0 < ν (Ioc a b) ↔ cdf ν a < cdf ν b := by
  calc
    0 < ν (Ioc a b) ↔ 0 < (cdf ν).measure (Ioc a b) := by rw [measure_cdf]
    _ ↔ cdf ν a < cdf ν b := by
      rw [StieltjesFunction.measure_Ioc, ENNReal.ofReal_pos, sub_pos]

/-- A real probability law with a strictly increasing cdf has full topological support. -/
theorem support_eq_univ_of_strictMono_cdf (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : StrictMono (cdf ν)) : ν.support = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro x
  rw [mem_support_iff_forall]
  intro U hU
  obtain ⟨a, b, hx, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
  have hIoc : 0 < ν (Ioc a x) := (measure_Ioc_pos_iff_cdf_lt ν).mpr (hν hx.1)
  exact hIoc.trans_le (measure_mono fun y hy ↦ hab ⟨hy.1, hy.2.trans_lt hx.2⟩)

/-- The cdf increases strictly on every order-connected set contained in the support. -/
theorem strictMonoOn_cdf_of_subset_support (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {s : Set ℝ} (hs : s.OrdConnected) (hν : s ⊆ ν.support) : StrictMonoOn (cdf ν) s := by
  intro a ha b hb hab
  rw [← measure_Ioc_pos_iff_cdf_lt]
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  exact ((mem_support_iff_forall _).mp (hν (hs.out ha hb ⟨hac.le, hcb.le⟩)) (Ioo a b)
    (Ioo_mem_nhds hac hcb)).trans_le (measure_mono Ioo_subset_Ioc_self)

/-- A support point strictly below a cutoff forces the cdf at the cutoff to be positive. -/
theorem cdf_pos_of_mem_support_of_lt (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {x y : ℝ} (hy : y ∈ μ.support) (hyx : y < x) : 0 < cdf μ x := by
  rw [cdf_eq_real, measureReal_def]
  apply ENNReal.toReal_pos
  · exact ((mem_support_iff_forall y).mp hy (Iic x)
      (mem_of_superset (Iio_mem_nhds hyx) Iio_subset_Iic_self)).ne'
  · finiteness

/-- A support point strictly above a cutoff forces the cdf at the cutoff to be less than one. -/
theorem cdf_lt_one_of_mem_support_of_lt (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {x y : ℝ} (hy : y ∈ μ.support) (hxy : x < y) : cdf μ x < 1 := by
  have htail : 0 < μ.real (Ioi x) := by
    rw [measureReal_def]
    apply ENNReal.toReal_pos
    · exact ((mem_support_iff_forall y).mp hy (Ioi x) (Ioi_mem_nhds hxy)).ne'
    · finiteness
  rw [measureReal_Ioi_eq_one_sub_cdf] at htail
  linarith

/-- A law carried by an open interval with full closed-interval support has positive cdf
exactly above the lower endpoint. -/
theorem cdf_pos_iff_of_support_eq_Icc (ν : Measure ℝ) [IsProbabilityMeasure ν] {a b x : ℝ}
    (hν : ∀ᵐ y ∂ν, y ∈ Ioo a b) (hsupport : ν.support = Icc a b) :
    0 < cdf ν x ↔ a < x := by
  obtain ⟨y, hy⟩ := hν.exists
  have hab : a ≤ b := (hy.1.trans hy.2).le
  have hmono := strictMonoOn_cdf_of_subset_support ν ordConnected_Icc
    (by rw [hsupport])
  constructor
  · contrapose!
    intro hx
    simp [cdf_eq_zero_of_ae_lt ν (hν.mono fun _ hz ↦ hx.trans_lt hz.1)]
  · intro hx
    by_cases h : b ≤ x
    · simp [cdf_eq_one_of_ae_le ν (hν.mono fun _ hz ↦ hz.2.le.trans h)]
    · exact (cdf_nonneg ν a).trans_lt
        (hmono ⟨le_rfl, hab⟩ ⟨hx.le, (not_le.mp h).le⟩ hx)

/-- A law with full closed-interval support has cdf below one exactly below the upper endpoint.
Unlike `cdf_pos_iff_of_support_eq_Icc`, this needs no assumption on the endpoint masses, since
the cdf at `x` does not count an atom above `x`. -/
theorem cdf_lt_one_iff_of_support_eq_Icc (ν : Measure ℝ) [IsProbabilityMeasure ν] {a b x : ℝ}
    (hsupport : ν.support = Icc a b) : cdf ν x < 1 ↔ x < b := by
  have hae : ∀ᵐ y ∂ν, y ∈ Icc a b := hsupport ▸ Measure.support_mem_ae
  constructor
  · contrapose!
    intro hx
    simp [cdf_eq_one_of_ae_le ν (hae.mono fun _ hz ↦ hz.2.trans hx)]
  · intro hx
    obtain ⟨y, hy⟩ := hae.exists
    have hb : b ∈ ν.support := by rw [hsupport]; exact ⟨hy.1.trans hy.2, le_rfl⟩
    exact cdf_lt_one_of_mem_support_of_lt ν hb hx

/-- A cdf that increases strictly on a right half-line is below one at every finite cutoff. -/
theorem cdf_lt_one_of_strictMonoOn_Ici (ν : Measure ℝ) {c : ℝ}
    (hν : StrictMonoOn (cdf ν) (Ici c)) (x : ℝ) : cdf ν x < 1 := by
  have hlt := hν (a := max x c) (b := max x c + 1) (le_max_right _ _)
    ((le_max_right x c).trans (lt_add_one _).le) (lt_add_one _)
  exact ((monotone_cdf ν (le_max_left x c)).trans_lt hlt).trans_le (cdf_le_one ν _)

/-- The measure of the sublevel set `{x | cdf ν x ≤ y}` is `ENNReal.ofReal y` when
`y < 1`. -/
theorem cdf_sublevel_measure (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (y : ℝ) (hy1 : y < 1) :
    ν {x | cdf ν x ≤ y} = ENNReal.ofReal y := by
  set S : Set ℝ := {x | cdf ν x ≤ y}
  have hScl : IsClosed S := isClosed_Iic.preimage (continuous_cdf_of_noAtoms ν)
  have hevt : ∀ᶠ x in atTop, y < cdf ν x :=
    (tendsto_cdf_atTop ν).eventually (eventually_gt_nhds hy1)
  obtain ⟨M, hM⟩ := eventually_atTop.mp hevt
  have hSbdd : BddAbove S := by
    refine ⟨M, fun x hx => ?_⟩
    by_contra hxM
    exact absurd (hM x (le_of_lt (not_le.mp hxM))) (not_lt.2 hx)
  by_cases hSne : S.Nonempty
  · set q := sSup S
    have hq_mem : q ∈ S := hScl.csSup_mem hSne hSbdd
    have hSeq : S = Iic q := by
      ext x
      constructor
      · intro hx; exact le_csSup hSbdd hx
      · intro hx
        exact le_trans ((cdf ν).mono hx) hq_mem
    have hcdfq : cdf ν q = y := by
      refine le_antisymm hq_mem ?_
      have htend : Tendsto (cdf ν) (𝓝[>] q) (𝓝 (cdf ν q)) :=
        ((continuous_cdf_of_noAtoms ν).tendsto q).mono_left nhdsWithin_le_nhds
      have hevt2 : ∀ᶠ x in 𝓝[>] q, y ≤ cdf ν x := by
        refine Filter.eventually_of_mem self_mem_nhdsWithin (fun x hx => ?_)
        have : x ∉ S := fun hxS => absurd (le_csSup hSbdd hxS) (not_le.2 hx)
        exact le_of_lt (not_le.mp this)
      exact ge_of_tendsto htend hevt2
    rw [hSeq, ← ofReal_cdf ν q, hcdfq]
  · rw [not_nonempty_iff_eq_empty] at hSne
    have hyle : y ≤ 0 := by
      have hfor : ∀ᶠ x in atBot, y ≤ cdf ν x := by
        refine Filter.Eventually.of_forall (fun x => ?_)
        have : x ∉ S := by rw [hSne]; simp
        exact le_of_lt (not_le.mp this)
      exact ge_of_tendsto (tendsto_cdf_atBot ν) hfor
    have hνS : ν S = 0 := by rw [hSne]; exact measure_empty
    rw [ENNReal.ofReal_eq_zero.mpr hyle]
    exact hνS

end MeasureTheory.Measure

namespace Set.OrdConnected

/-- A point `q` at which the level `t` lies between the left limit and the value of the cumulative
distribution function lies in every interval of full mass: otherwise the interval lies entirely
on one side of `q`, and the mass on that side is `0` or `1`. -/
theorem mem_of_measureReal_Iio_le_of_le_cdf {μ : Measure ℝ} {s : Set ℝ} {t : ℝ}
    [IsProbabilityMeasure μ] (hs : s.OrdConnected) (hμs : ∀ᵐ x ∂μ, x ∈ s) {q : ℝ}
    (hIio : μ.real (Iio q) ≤ t) (hIic : t ≤ cdf μ q) (h0 : 0 < t) (h1 : t < 1) : q ∈ s := by
  by_contra hq
  have hside : (∀ x ∈ s, x < q) ∨ ∀ x ∈ s, q < x := by
    by_contra! h
    obtain ⟨⟨a, ha, hqa⟩, b, hb, hbq⟩ := h
    exact hq (hs.out hb ha ⟨hbq, hqa⟩)
  rcases hside with hlt | hgt
  · have hfull : μ (Iio q) = μ univ :=
      (ae_mem_iff_measure_eq measurableSet_Iio.nullMeasurableSet).1 (hμs.mono hlt)
    rw [measureReal_def, hfull, measure_univ, ENNReal.toReal_one] at hIio
    exact hIio.not_gt h1
  · have hnull : μ (Iic q) = 0 :=
      measure_eq_zero_iff_ae_notMem.2 (hμs.mono fun x hx hxq ↦ (hgt x hx).not_ge hxq)
    rw [cdf_eq_real, measureReal_def, hnull, ENNReal.toReal_zero] at hIic
    exact hIic.not_gt h0

end Set.OrdConnected

namespace TauCeti.Probability

variable {μ : Measure ℝ}

/-- **Survival starts at one.** An atomless probability law carried by the nonnegative half-line
has survival probability one at zero. -/
theorem one_sub_cdf_zero_eq_one [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (h0 : μ (Iio 0) = 0) :
    1 - cdf μ 0 = 1 := by
  rw [Measure.cdf_eq_zero_of_measure_Iio_eq_zero μ h0, sub_zero]

/-- **Survival starts at one for an absolutely continuous law.** A probability law absolutely
continuous with respect to Lebesgue measure and carried by the nonnegative half-line has survival
probability one at zero. -/
theorem one_sub_cdf_zero_eq_one_of_absolutelyContinuous [IsProbabilityMeasure μ]
    (hac : μ ≪ (volume : Measure ℝ)) (h0 : μ (Iio 0) = 0) : 1 - cdf μ 0 = 1 := by
  have : NullSingletonClass μ := ⟨fun t ↦ hac (measure_singleton t)⟩
  exact one_sub_cdf_zero_eq_one h0

end TauCeti.Probability
