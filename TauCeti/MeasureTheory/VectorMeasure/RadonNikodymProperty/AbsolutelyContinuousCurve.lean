/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Universal
public import TauCeti.MeasureTheory.Function.MetricDerivative.Variation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Absolutely continuous curves in spaces with the Radon–Nikodým property

In a real Banach space with the Radon–Nikodým property every absolutely continuous curve is
differentiable almost everywhere, its derivative is Bochner integrable, and the curve is the
indefinite integral of its derivative. This is one half of the characterization of the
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

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Section 1.3.
* J. Diestel and J. J. Uhl, Jr., *Vector Measures*, Mathematical Surveys 15, American
  Mathematical Society, 1977, Chapter III.
* W. Arendt, C. J. K. Batty, M. Hieber and F. Neubrander, *Vector-valued Laplace Transforms
  and Cauchy Problems*, second edition, Birkhäuser, 2011, Section 1.2.
-/

public section

open MeasureTheory Set Filter Topology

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
  refine ⟨g, hgi, ?_⟩
  filter_upwards [hgi.ae_hasDerivAt_integral, volume.ae_ne a, volume.ae_ne b]
    with t ht hta htb hmem
  rw [uIcc_of_le hab] at ht
  have hIoo : Ioo a b ∈ 𝓝 t :=
    Ioo_mem_nhds (lt_of_le_of_ne hmem.1 hta.symm) (lt_of_le_of_ne hmem.2 htb)
  exact ((ht hmem a (left_mem_Icc.2 hab)).const_add (f a)).congr_of_eventuallyEq
    (eventually_of_mem hIoo fun u hu ↦ hincr u (Ioo_subset_Icc_self hu))

/-- In a real normed space with the Radon–Nikodým property, an absolutely continuous curve is
differentiable at almost every point of its interval. -/
theorem ae_differentiableAt_of_hasRNP (hf : AbsolutelyContinuousOnInterval f a b)
    (hX : TauCeti.HasRNP X) : ∀ᵐ t, t ∈ uIcc a b → DifferentiableAt ℝ f t := by
  wlog hab : a ≤ b
  · simpa only [uIcc_comm] using this hf.symm hX (le_of_not_ge hab)
  obtain ⟨g, -, hg⟩ := hf.exists_ae_hasDerivAt_of_hasRNP hX hab
  filter_upwards [hg] with t ht hmem
  exact (ht (by rwa [uIcc_of_le hab] at hmem)).differentiableAt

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
  refine hf.integral_eq_sub_of_ae_hasDerivAt_of_intervalIntegrable ?_
    (hf.intervalIntegrable_deriv_of_hasRNP hX)
  filter_upwards [hf.ae_differentiableAt_of_hasRNP hX] with t ht hmem
  exact (ht (uIoc_subset_uIcc hmem)).hasDerivAt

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
  hX.ae_differentiableAt_of_forall_absolutelyContinuousOnInterval fun _ _ ↦
    (hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
      isCompact_uIcc).choose_spec.absolutelyContinuousOnInterval
