/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Universal
public import TauCeti.MeasureTheory.Function.MetricDerivative.StieltjesMeasure
public import TauCeti.Analysis.Sobolev.Local.FirstOrder
public import TauCeti.Analysis.Sobolev.WeakDeriv.AbsolutelyContinuous
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Absolutely continuous curves in spaces with the Radon–Nikodým property

In a real Banach space with the Radon–Nikodým property every absolutely continuous curve is
differentiable almost everywhere, its derivative is Bochner integrable, and the curve is the
indefinite integral of its derivative. The derivative is then also the weak derivative, so locally
absolutely continuous curves belong to `W^{1,1}_loc(ℝ; X)` and locally Lipschitz curves to
`W^{1,p}_loc(ℝ; X)` for every `p`. This is one half of the characterization of the
Radon–Nikodým property by differentiability of absolutely continuous (equivalently, Lipschitz)
curves; for finite-dimensional targets the same conclusions are
`AbsolutelyContinuousOnInterval.intervalIntegrable_deriv_of_finiteDimensional` and
`AbsolutelyContinuousOnInterval.integral_deriv_eq_sub_of_finiteDimensional`.

The finite-horizon Stieltjes vector measure `BoundedVariationOn.vectorMeasureIcc` of an absolutely
continuous curve on `[a, b]` gives `f t - f s` on `(s, t]`, and its variation measure is
absolutely continuous with respect to Lebesgue measure on `[a, b]`
(`AbsolutelyContinuousOnInterval.variation_vectorMeasureIcc_absolutelyContinuous`). The
Radon–Nikodým property provides a Bochner density `g` for it, so `f t = f a + ∫ u in a..t, g u`,
and the Lebesgue differentiation theorem gives `f' = g` almost everywhere.

## Main results

* `AbsolutelyContinuousOnInterval.ae_differentiableAt_of_hasRNP`: an absolutely continuous curve
  into a space with the Radon–Nikodým property is differentiable almost everywhere on its
  interval.
* `AbsolutelyContinuousOnInterval.intervalIntegrable_deriv_of_hasRNP` and
  `AbsolutelyContinuousOnInterval.integral_deriv_eq_sub_of_hasRNP`: its derivative is interval
  integrable and integrates to the increment of the curve.
* `TauCeti.HasRNP.ae_differentiableAt_of_forall_absolutelyContinuousOnInterval` and
  `LocallyLipschitz.ae_differentiableAt_of_hasRNP`: locally absolutely continuous and locally
  Lipschitz curves `ℝ → X` are differentiable almost everywhere.
* `AbsolutelyContinuousOnInterval.ae_hasDerivAt_of_hasRNP`: an absolutely continuous curve has
  its derivative as a derivative almost everywhere on its interval.
* `AbsolutelyContinuousOnInterval.hasWeakLineDerivOn_of_hasRNP`: the derivative of an absolutely
  continuous curve is its weak derivative on the open interval.
* `TauCeti.HasRNP.memW1pLoc_of_forall_absolutelyContinuousOnInterval`: a locally absolutely
  continuous curve `ℝ → X` with locally `Lᵖ` derivative belongs to `W^{1,p}_loc(ℝ; X)`;
  `TauCeti.HasRNP.memW1pLoc_one_of_forall_absolutelyContinuousOnInterval` is the case `p = 1`,
  which needs no hypothesis on the derivative, and `LocallyLipschitz.memW1pLoc_of_hasRNP` gives
  every exponent for locally Lipschitz curves.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Section 1.3.
* J. Diestel and J. J. Uhl, Jr., *Vector Measures*, Mathematical Surveys 15, American
  Mathematical Society, 1977, Chapter III.
* W. Arendt, C. J. K. Batty, M. Hieber and F. Neubrander, *Vector-valued Laplace Transforms
  and Cauchy Problems*, second edition, Birkhäuser, 2011, Section 1.2.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : ℝ → X} {a b : ℝ}

namespace AbsolutelyContinuousOnInterval

/-- An absolutely continuous curve on `[a, b]` into a space with the Radon–Nikodým property has
an interval integrable almost-everywhere derivative on `[a, b]`. -/
private theorem exists_ae_hasDerivAt_of_hasRNP (hf : AbsolutelyContinuousOnInterval f a b)
    (hX : TauCeti.HasRNP X) (hab : a ≤ b) :
    ∃ g : ℝ → X, IntervalIntegrable g volume a b ∧
      ∀ᵐ t, t ∈ Icc a b → HasDerivAt f (g t) t := by
  have := hX.completeSpace
  have hBV : BoundedVariationOn f (Icc a b) := by
    simpa [uIcc_of_le hab] using hf.boundedVariationOn
  have hcont : ContinuousOn f (Icc a b) := by simpa [uIcc_of_le hab] using hf.continuousOn
  have hfr (x : ℝ) (hx : x ∈ Icc a b) : ContinuousWithinAt f (Icc x b) x :=
    (hcont x hx).mono (Icc_subset_Icc_left hx.1)
  obtain ⟨g, hg, hm⟩ := (hX.hasRNPWith (volume.restrict (Icc a b))).exists_density
    (hBV.vectorMeasureIcc hab) (hf.variation_vectorMeasureIcc_absolutelyContinuous hBV hab)
  -- `IntegrableOn g s` is by definition integrability for the restriction of the measure to `s`.
  have hgI : IntegrableOn g (Icc a b) := hg
  have hgi : IntervalIntegrable g volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 (hgI.mono_set Ioc_subset_Icc_self)
  -- The increments of `f` are the integrals of the density `g`.
  have hincr (t : ℝ) (ht : t ∈ Icc a b) : f t = f a + ∫ u in a..t, g u := by
    have h : hBV.vectorMeasureIcc hab (Ioc a t) =
        (volume.restrict (Icc a b)).withDensityᵥ g (Ioc a t) := by
      rw [hm]
    rw [hBV.vectorMeasureIcc_Ioc hab (hfr a (left_mem_Icc.2 hab)) (hfr t ht)
        (left_mem_Icc.2 hab) ht ht.1,
      withDensityᵥ_apply hg measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.2 (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)),
      ← intervalIntegral.integral_of_le ht.1] at h
    rw [← h, add_sub_cancel]
  exact ⟨g, hgi, (ae_restrict_iff' measurableSet_Icc).1
    (TauCeti.intervalIntegral.ae_hasDerivAt_of_forall_eq_add_integral hab f hgi hincr)⟩

/-- In a real normed space with the Radon–Nikodým property, an absolutely continuous curve is
differentiable at almost every point of its interval. -/
theorem ae_differentiableAt_of_hasRNP (hf : AbsolutelyContinuousOnInterval f a b)
    (hX : TauCeti.HasRNP X) : ∀ᵐ t, t ∈ uIcc a b → DifferentiableAt ℝ f t := by
  wlog hab : a ≤ b
  · simpa only [uIcc_comm] using this hf.symm hX (le_of_not_ge hab)
  obtain ⟨g, -, hg⟩ := hf.exists_ae_hasDerivAt_of_hasRNP hX hab
  filter_upwards [hg] with t ht hmem
  exact (ht (by rwa [uIcc_of_le hab] at hmem)).differentiableAt

/-- In a real normed space with the Radon–Nikodým property, an absolutely continuous curve has
its derivative as a derivative at almost every point of its half-open interval. -/
theorem ae_hasDerivAt_of_hasRNP (hf : AbsolutelyContinuousOnInterval f a b)
    (hX : TauCeti.HasRNP X) : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt f (deriv f t) t := by
  filter_upwards [hf.ae_differentiableAt_of_hasRNP hX] with t ht hmem
  exact (ht (uIoc_subset_uIcc hmem)).hasDerivAt

/-- In a real normed space with the Radon–Nikodým property, the derivative of an absolutely
continuous curve is interval integrable. -/
theorem intervalIntegrable_deriv_of_hasRNP (hf : AbsolutelyContinuousOnInterval f a b)
    (hX : TauCeti.HasRNP X) : IntervalIntegrable (deriv f) volume a b := by
  wlog hab : a ≤ b
  · exact (this hf.symm hX (le_of_not_ge hab)).symm
  obtain ⟨g, hgi, hg⟩ := hf.exists_ae_hasDerivAt_of_hasRNP hX hab
  refine hgi.congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [hg] with t ht hmem
  rw [uIoc_of_le hab] at hmem
  exact (ht (Ioc_subset_Icc_self hmem)).deriv.symm

/-- *Fundamental theorem of calculus* for an absolutely continuous curve in a real normed space
with the Radon–Nikodým property: the curve is the integral of its derivative. -/
theorem integral_deriv_eq_sub_of_hasRNP (hf : AbsolutelyContinuousOnInterval f a b)
    (hX : TauCeti.HasRNP X) : ∫ t in a..b, deriv f t = f b - f a := by
  have := hX.completeSpace
  exact hf.integral_eq_sub_of_ae_hasDerivAt_of_intervalIntegrable (hf.ae_hasDerivAt_of_hasRNP hX)
    (hf.intervalIntegrable_deriv_of_hasRNP hX)

/-- In a real normed space with the Radon–Nikodým property, the derivative of an absolutely
continuous curve is its weak derivative on the open interval. -/
theorem hasWeakLineDerivOn_of_hasRNP (hf : AbsolutelyContinuousOnInterval f a b)
    (hX : TauCeti.HasRNP X) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ f (deriv f) 1 := by
  have := hX.completeSpace
  exact hf.hasWeakLineDerivOn_of_ae_hasDerivAt (hf.ae_hasDerivAt_of_hasRNP hX)
    (hf.intervalIntegrable_deriv_of_hasRNP hX)

end AbsolutelyContinuousOnInterval

/-- In a real normed space with the Radon–Nikodým property, a curve `ℝ → X` which is absolutely
continuous on every compact interval is differentiable almost everywhere. -/
theorem TauCeti.HasRNP.ae_differentiableAt_of_forall_absolutelyContinuousOnInterval
    (hX : TauCeti.HasRNP X) (hf : ∀ a b, AbsolutelyContinuousOnInterval f a b) :
    ∀ᵐ t, DifferentiableAt ℝ f t := by
  have h : ∀ᵐ t, ∀ n : ℕ, t ∈ uIcc (-(n : ℝ)) n → DifferentiableAt ℝ f t :=
    ae_all_iff.2 fun n ↦ (hf _ _).ae_differentiableAt_of_hasRNP hX
  filter_upwards [h] with t ht
  obtain ⟨n, hn⟩ := exists_nat_ge |t|
  exact ht n (by rw [uIcc_of_le (by linarith [abs_nonneg t])]; exact abs_le.1 hn)

/-- In a real normed space with the Radon–Nikodým property, a locally Lipschitz curve `ℝ → X`
is differentiable almost everywhere. -/
theorem LocallyLipschitz.ae_differentiableAt_of_hasRNP (hf : LocallyLipschitz f)
    (hX : TauCeti.HasRNP X) : ∀ᵐ t, DifferentiableAt ℝ f t :=
  hX.ae_differentiableAt_of_forall_absolutelyContinuousOnInterval hf.absolutelyContinuousOnInterval

/-- In a real normed space with the Radon–Nikodým property, a curve `ℝ → X` which is absolutely
continuous on every compact interval and whose derivative is locally `Lᵖ` belongs to
`W^{1,p}_loc(ℝ; X)`. -/
theorem TauCeti.HasRNP.memW1pLoc_of_forall_absolutelyContinuousOnInterval {p : ℝ≥0∞}
    (hX : TauCeti.HasRNP X) (hf : ∀ a b, AbsolutelyContinuousOnInterval f a b)
    (hf' : TauCeti.MemLpLoc p univ (deriv f)) : TauCeti.MemW1pLoc p ⊤ f := by
  have := hX.completeSpace
  refine TauCeti.memW1pLoc_iff_locally.2 fun x _ ↦
    ⟨⟨Ioo (x - 1) (x + 1), isOpen_Ioo⟩, ⟨by linarith, by linarith⟩, le_top, ?_⟩
  -- On a bounded open interval, the derivative is the weak derivative in the unique direction.
  refine (Module.Basis.singleton Unit ℝ).memW1pLoc_iff_apply.2
    ⟨((hf (x - 1) (x + 1)).continuousOn.mono (Ioo_subset_Icc_self.trans Icc_subset_uIcc)).memLpLoc,
      fun _ ↦ ⟨deriv f, ?_, hf'.mono_set (subset_univ _)⟩⟩
  rw [Module.Basis.singleton_apply]
  exact (hf _ _).hasWeakLineDerivOn_of_hasRNP hX

/-- In a real normed space with the Radon–Nikodým property, a curve `ℝ → X` which is absolutely
continuous on every compact interval belongs to `W^{1,1}_loc(ℝ; X)`. -/
theorem TauCeti.HasRNP.memW1pLoc_one_of_forall_absolutelyContinuousOnInterval
    (hX : TauCeti.HasRNP X) (hf : ∀ a b, AbsolutelyContinuousOnInterval f a b) :
    TauCeti.MemW1pLoc 1 ⊤ f := by
  refine hX.memW1pLoc_of_forall_absolutelyContinuousOnInterval hf
    (TauCeti.memLpLoc_iff_locally.2 fun x _ ↦ ⟨Icc (x - 1) (x + 1), ?_, ?_⟩)
  · rw [nhdsWithin_univ]
    exact Icc_mem_nhds (by linarith) (by linarith)
  · have hle : x - 1 ≤ x + 1 := by linarith
    have hi := (hf (x - 1) (x + 1)).intervalIntegrable_deriv_of_hasRNP hX
    exact (memLp_one_iff_integrable.2
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hle).1 hi)).memLpLoc

/-- In a real normed space with the Radon–Nikodým property, a locally Lipschitz curve `ℝ → X`
belongs to `W^{1,p}_loc(ℝ; X)` for every exponent `p`. -/
theorem LocallyLipschitz.memW1pLoc_of_hasRNP {p : ℝ≥0∞} (hf : LocallyLipschitz f)
    (hX : TauCeti.HasRNP X) : TauCeti.MemW1pLoc p ⊤ f := by
  have := hX.completeSpace
  refine hX.memW1pLoc_of_forall_absolutelyContinuousOnInterval hf.absolutelyContinuousOnInterval
    (TauCeti.memLpLoc_of_forall_eventually_norm_le (aestronglyMeasurable_deriv f _)
      fun z _ ↦ ?_)
  -- The derivative is bounded by the local Lipschitz constant.
  obtain ⟨K, t, ht, hK⟩ := hf z
  exact ⟨K, (eventually_mem_nhds_iff.2 ht).mono fun _ hy ↦ norm_deriv_le_of_lipschitzOn hy hK⟩
