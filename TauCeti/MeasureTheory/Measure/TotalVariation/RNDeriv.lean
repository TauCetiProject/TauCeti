/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.Integral.Scheffe
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Total variation through densities

For finite measures `P` and `Q` with densities `p = dP/dμ` and `q = dQ/dμ` relative to a σ-finite
measure `μ` dominating both, the total variation distance is the `L¹(μ)` distance of the
densities:

```text
tvDist P Q = ∫ |p - q| dμ.
```

Mathlib's `MeasureTheory.tvDist_eq_integral_abs_rnDeriv_of_ac` is the case `μ = Q`; the form here
allows any dominating measure, such as `P + Q`, which dominates every pair of finite measures.

For probability measures this gives *Scheffé's identity*: the overlap `∫ min p q dμ` of the two
densities is `1 - tvDist P Q / 2`. The overlap is the least total error of a test between `P` and
`Q`, and it is the quantity that the Le Cam and Bretagnolle–Huber inequalities bound from below.

## Main results

* `MeasureTheory.isHahnDecomposition_setOf_rnDeriv_le` and
  `MeasureTheory.isHahnDecomposition_setOf_toReal_rnDeriv_le`: the sets `{dP/dμ ≤ dQ/dμ}` and
  `{(dP/dμ).toReal ≤ (dQ/dμ).toReal}` are Hahn decompositions for `P` and `Q`;
* `MeasureTheory.measureReal_setOf_rnDeriv_lt_sub_eq_tvDist_div_two` and
  `MeasureTheory.measureReal_setOf_rnDeriv_add_lt_sub_eq_tvDist_div_two`: for measures of equal
  finite total mass, the event `{dQ/dμ < dP/dμ}` (in particular `{dQ/d(P+Q) < dP/d(P+Q)}`)
  attains half the total variation distance;
* `MeasureTheory.tvDist_eq_integral_abs_rnDeriv_sub_rnDeriv`: `tvDist P Q = ∫ |p - q| dμ` for any
  σ-finite `μ` dominating the finite measures `P` and `Q`;
* `MeasureTheory.integral_min_rnDeriv_eq_one_sub_tvDist_div_two`: Scheffé's identity
  `∫ min p q dμ = 1 - tvDist P Q / 2` for probability measures;
* `MeasureTheory.tendsto_tvDist_of_ae_tendsto_rnDeriv`: almost everywhere convergence of the
  densities of probability measures to the density of a probability measure gives convergence in
  total variation.

## References

* A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer, 2009, Lemma 2.1, p. 84.
-/

public section

open Filter Set Topology

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {P Q μ : Measure α}

/-- The set where the Radon–Nikodym derivative of `P` with respect to a common dominating
measure `μ` is at most that of `Q` is a Hahn decomposition for `P` and `Q`. Its complement is
`{x | Q.rnDeriv μ x < P.rnDeriv μ x}`. -/
theorem isHahnDecomposition_setOf_rnDeriv_le [P.HaveLebesgueDecomposition μ]
    [Q.HaveLebesgueDecomposition μ] (hP : P ≪ μ) (hQ : Q ≪ μ) :
    IsHahnDecomposition P Q {x | P.rnDeriv μ x ≤ Q.rnDeriv μ x} := by
  set s := {x | P.rnDeriv μ x ≤ Q.rnDeriv μ x}
  have hs : MeasurableSet s := measurableSet_le (P.measurable_rnDeriv μ) (Q.measurable_rnDeriv μ)
  refine ⟨hs, ?_, ?_⟩
  · rw [← P.withDensity_rnDeriv_eq μ hP, ← Q.withDensity_rnDeriv_eq μ hQ,
      restrict_withDensity hs, restrict_withDensity hs]
    exact withDensity_mono (ae_restrict_mem hs)
  · rw [← P.withDensity_rnDeriv_eq μ hP, ← Q.withDensity_rnDeriv_eq μ hQ,
      restrict_withDensity hs.compl, restrict_withDensity hs.compl]
    exact withDensity_mono ((ae_restrict_mem hs.compl).mono fun _ hx ↦ (not_le.1 hx).le)

/-- For a finite measure `P` and a measure `Q` of the same total mass (e.g. two probability
measures) dominated by a common measure `μ`, the event `{x | Q.rnDeriv μ x < P.rnDeriv μ x}`
attains half the total variation distance: `P.real A - Q.real A = tvDist P Q / 2`. -/
theorem measureReal_setOf_rnDeriv_lt_sub_eq_tvDist_div_two [IsFiniteMeasure P]
    [P.HaveLebesgueDecomposition μ] [Q.HaveLebesgueDecomposition μ] (h : P univ = Q univ)
    (hP : P ≪ μ) (hQ : Q ≪ μ) :
    P.real {x | Q.rnDeriv μ x < P.rnDeriv μ x} - Q.real {x | Q.rnDeriv μ x < P.rnDeriv μ x} =
      tvDist P Q / 2 := by
  have hcompl : {x | P.rnDeriv μ x ≤ Q.rnDeriv μ x}ᶜ = {x | Q.rnDeriv μ x < P.rnDeriv μ x} := by
    ext x; simp
  rw [← hcompl]
  exact (isHahnDecomposition_setOf_rnDeriv_le hP hQ).measureReal_compl_sub_eq_tvDist_div_two h

/-- For a finite measure `P` and a measure `Q` of the same total mass (e.g. two probability
measures), the likelihood-ratio event `{x | Q.rnDeriv (P + Q) x < P.rnDeriv (P + Q) x}` attains
half the total variation distance: `P.real A - Q.real A = tvDist P Q / 2` (Tsybakov, Lemma 2.1). -/
theorem measureReal_setOf_rnDeriv_add_lt_sub_eq_tvDist_div_two [IsFiniteMeasure P]
    (h : P univ = Q univ) :
    P.real {x | Q.rnDeriv (P + Q) x < P.rnDeriv (P + Q) x} -
      Q.real {x | Q.rnDeriv (P + Q) x < P.rnDeriv (P + Q) x} = tvDist P Q / 2 := by
  have : IsFiniteMeasure Q := ⟨h ▸ measure_lt_top P univ⟩
  exact measureReal_setOf_rnDeriv_lt_sub_eq_tvDist_div_two h
    (Measure.absolutelyContinuous_self_add P Q) (Measure.absolutelyContinuous_add_self P Q)

/-- The set where the density of `P` with respect to a common dominating σ-finite measure `μ` lies
below that of `Q` is a Hahn decomposition for `P` and `Q`. -/
theorem isHahnDecomposition_setOf_toReal_rnDeriv_le [SigmaFinite P] [SigmaFinite Q]
    [SigmaFinite μ] (hP : P ≪ μ) (hQ : Q ≪ μ) :
    IsHahnDecomposition P Q {x | (P.rnDeriv μ x).toReal ≤ (Q.rnDeriv μ x).toReal} := by
  set s := {x | (P.rnDeriv μ x).toReal ≤ (Q.rnDeriv μ x).toReal}
  have hs : MeasurableSet s :=
    measurableSet_le (P.measurable_rnDeriv μ).ennreal_toReal
      (Q.measurable_rnDeriv μ).ennreal_toReal
  -- Restricted to either side of `s`, both measures have densities with respect to `μ`.
  have hres (t : Set α) (ht : MeasurableSet t) (R : Measure α) [SigmaFinite R] (hR : R ≪ μ) :
      R.restrict t = (μ.restrict t).withDensity (R.rnDeriv μ) := by
    rw [← restrict_withDensity ht, R.withDensity_rnDeriv_eq μ hR]
  refine ⟨hs, ?_, ?_⟩
  · rw [hres s hs P hP, hres s hs Q hQ]
    refine withDensity_mono ?_
    filter_upwards [ae_restrict_mem hs, ae_restrict_of_ae (P.rnDeriv_ne_top μ),
      ae_restrict_of_ae (Q.rnDeriv_ne_top μ)] with x hx hPx hQx
    exact (ENNReal.toReal_le_toReal hPx hQx).1 hx
  · rw [hres sᶜ hs.compl P hP, hres sᶜ hs.compl Q hQ]
    refine withDensity_mono ?_
    filter_upwards [ae_restrict_mem hs.compl, ae_restrict_of_ae (P.rnDeriv_ne_top μ),
      ae_restrict_of_ae (Q.rnDeriv_ne_top μ)] with x hx hPx hQx
    exact (ENNReal.toReal_le_toReal hQx hPx).1 (not_le.1 hx).le

/-- The total variation distance between finite measures `P` and `Q` is the `L¹(μ)` distance
`∫ |dP/dμ - dQ/dμ| dμ` of their densities, for every σ-finite measure `μ` dominating both. -/
theorem tvDist_eq_integral_abs_rnDeriv_sub_rnDeriv [IsFiniteMeasure P] [IsFiniteMeasure Q]
    [SigmaFinite μ] (hP : P ≪ μ) (hQ : Q ≪ μ) :
    tvDist P Q = ∫ x, |(P.rnDeriv μ x).toReal - (Q.rnDeriv μ x).toReal| ∂μ := by
  set p : α → ℝ := fun x ↦ (P.rnDeriv μ x).toReal
  set q : α → ℝ := fun x ↦ (Q.rnDeriv μ x).toReal
  have hpi : Integrable p μ := Measure.integrable_toReal_rnDeriv
  have hqi : Integrable q μ := Measure.integrable_toReal_rnDeriv
  have habs : Integrable (fun x ↦ |p x - q x|) μ := (hpi.sub hqi).abs
  have h := isHahnDecomposition_setOf_toReal_rnDeriv_le hP hQ
  set s := {x | p x ≤ q x}
  -- On the Hahn set `s = {p ≤ q}` the masses differ by `∫ (q - p)`, on `sᶜ` by `∫ (p - q)`.
  have hs : Q.real s - P.real s = ∫ x in s, |p x - q x| ∂μ := by
    rw [← Measure.setIntegral_toReal_rnDeriv hQ, ← Measure.setIntegral_toReal_rnDeriv hP,
      ← integral_sub hqi.integrableOn hpi.integrableOn]
    refine setIntegral_congr_fun h.measurableSet fun x (hx : p x ≤ q x) ↦ ?_
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hx)]
  have hsc : P.real sᶜ - Q.real sᶜ = ∫ x in sᶜ, |p x - q x| ∂μ := by
    rw [← Measure.setIntegral_toReal_rnDeriv hP, ← Measure.setIntegral_toReal_rnDeriv hQ,
      ← integral_sub hpi.integrableOn hqi.integrableOn]
    refine setIntegral_congr_fun h.measurableSet.compl fun x (hx : ¬p x ≤ q x) ↦ ?_
    rw [abs_of_nonneg (sub_nonneg.2 (not_le.1 hx).le)]
  linarith [h.tvDist_eq, integral_add_compl h.measurableSet habs]

/-- **Scheffé's identity.** For probability measures `P` and `Q` and a σ-finite measure `μ`
dominating both, the overlap `∫ min (dP/dμ) (dQ/dμ) dμ` of the densities is
`1 - tvDist P Q / 2`. -/
theorem integral_min_rnDeriv_eq_one_sub_tvDist_div_two [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [SigmaFinite μ] (hP : P ≪ μ) (hQ : Q ≪ μ) :
    ∫ x, min (P.rnDeriv μ x).toReal (Q.rnDeriv μ x).toReal ∂μ = 1 - tvDist P Q / 2 := by
  have hpi : Integrable (fun x ↦ (P.rnDeriv μ x).toReal) μ := Measure.integrable_toReal_rnDeriv
  have hqi : Integrable (fun x ↦ (Q.rnDeriv μ x).toReal) μ := Measure.integrable_toReal_rnDeriv
  have hmin (a b : ℝ) : min a b = (a + b - |a - b|) / 2 := by
    linarith [min_add_max a b, max_sub_min_eq_abs' a b]
  have hsum : Integrable (fun x ↦ (P.rnDeriv μ x).toReal + (Q.rnDeriv μ x).toReal) μ :=
    hpi.add hqi
  have habs : Integrable (fun x ↦ |(P.rnDeriv μ x).toReal - (Q.rnDeriv μ x).toReal|) μ :=
    (hpi.sub hqi).abs
  simp_rw [hmin]
  rw [integral_div, integral_sub hsum habs, integral_add hpi hqi,
    Measure.integral_toReal_rnDeriv hP, Measure.integral_toReal_rnDeriv hQ,
    ← tvDist_eq_integral_abs_rnDeriv_sub_rnDeriv hP hQ]
  simp only [probReal_univ]
  ring

/-- **Scheffé's lemma for measures.** If the densities of probability measures `P i` with respect to
a σ-finite measure `μ` converge `μ`-almost everywhere to the density of a probability measure `Q`,
then `P i` converges to `Q` in total variation. -/
theorem tendsto_tvDist_of_ae_tendsto_rnDeriv {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {P : ι → Measure α} [∀ i, IsProbabilityMeasure (P i)] [IsProbabilityMeasure Q] [SigmaFinite μ]
    (hP : ∀ i, P i ≪ μ) (hQ : Q ≪ μ)
    (h : ∀ᵐ x ∂μ, Tendsto (fun i ↦ (P i).rnDeriv μ x) l (𝓝 (Q.rnDeriv μ x))) :
    Tendsto (fun i ↦ tvDist (P i) Q) l (𝓝 0) := by
  have hint (R : Measure α) [IsProbabilityMeasure R] (hR : R ≪ μ) :
      ∫ x, (R.rnDeriv μ x).toReal ∂μ = 1 := by
    rw [Measure.integral_toReal_rnDeriv hR, probReal_univ]
  simp_rw [fun i ↦ tvDist_eq_integral_abs_rnDeriv_sub_rnDeriv (hP i) hQ, ← Real.norm_eq_abs]
  refine tendsto_integral_norm_sub_of_tendsto_integral (fun i ↦ Measure.integrable_toReal_rnDeriv)
    Measure.integrable_toReal_rnDeriv (fun i ↦ .of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
    (by simp only [hint _ (hP _), hint Q hQ, tendsto_const_nhds])
  filter_upwards [h, Q.rnDeriv_ne_top μ] with x hx hQx
  exact (ENNReal.tendsto_toReal hQx).comp hx

end MeasureTheory
