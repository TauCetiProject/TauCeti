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
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.WithDensity.Sub
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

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

This gives *Scheffé's identity*: `tvDist P Q` is `P univ + Q univ - 2 ∫ min p q dμ`. For probability
measures, the overlap `∫ min p q dμ` of the two densities is `1 - tvDist P Q / 2`. The overlap is
the least total error of a test between `P` and `Q`, and it is the quantity that the Le Cam and
Bretagnolle–Huber inequalities bound from below. These identities only need `μ` to dominate `P`: a
part of `Q` singular to `μ` is then singular to `P`, and does not change the overlap.

The largest excess `sup_A (P A - Q A)` over measurable events is the integral of the positive part
of `p - q`. Relative to `Q` itself, and with a weight `b`, it is

```text
sup_A (P A - b Q A) = ∫ (dP/dQ - b)⁺ dQ + P_s univ,
```

where `P_s` is the part of `P` singular to `Q`. For probability measures and `b = exp ε` this is the
*hockey-stick divergence* of differential privacy.

## Main results

* `MeasureTheory.measureReal_setOf_rnDeriv_lt_sub_eq_tvDist_div_two` and
  `MeasureTheory.measureReal_setOf_rnDeriv_add_lt_sub_eq_tvDist_div_two`: for measures of equal
  finite total mass, the event `{dQ/dμ < dP/dμ}` (in particular `{dQ/d(P+Q) < dP/d(P+Q)}`)
  attains half the total variation distance;
* `MeasureTheory.tvDist_eq_integral_abs_rnDeriv_sub_rnDeriv`: `tvDist P Q = ∫ |p - q| dμ` for any
  dominating measure `μ` with respect to which the finite measures `P` and `Q` have Lebesgue
  decompositions;
* `MeasureTheory.iSup_measure_sub_eq_lintegral_rnDeriv_sub`: for a finite measure `Q`, the largest
  excess of `P` over `Q` is `∫⁻ (p - q) dμ`, with truncated subtraction, when `μ` dominates `P`;
* `MeasureTheory.iSup_measure_sub_mul_eq_lintegral_rnDeriv_sub_add` and
  `MeasureTheory.iSup_mul_measure_sub_eq_lintegral_sub_rnDeriv`: for a finite measure `Q`, the
  largest excess of `P` over `b • Q`, and of `b • Q` over `P`, by the density of `P` with respect to
  `Q` and its singular part;
* `MeasureTheory.etvDist_add_two_mul_lintegral_min_rnDeriv`: Scheffé's identity
  `etvDist P Q + 2 * ∫⁻ min p q dμ = P univ + Q univ`, written as a sum, which needs no finiteness
  of `P` and `Q`;
* `MeasureTheory.tvDist_eq_measureReal_univ_add_sub_two_mul_integral_min_rnDeriv`: Scheffé's
  identity `tvDist P Q = P univ + Q univ - 2 * ∫ min p q dμ` for finite measures, whose masses may
  differ;
* `MeasureTheory.integral_min_rnDeriv_eq_one_sub_tvDist_div_two`: Scheffé's identity
  `∫ min p q dμ = 1 - tvDist P Q / 2` for probability measures;
* `MeasureTheory.tendsto_tvDist_of_ae_tendsto_rnDeriv`: almost everywhere convergence of the
  densities of probability measures to the density of a probability measure gives convergence in
  total variation.

## References

* A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer, 2009, Lemma 2.1, p. 84.

## Provenance

`tvDist_eq_measureReal_univ_add_sub_two_mul_integral_min_rnDeriv` is the statement
`tvDist_eq_add_sub_two_mul_integral_min` of
Statlib (https://github.com/stat-lib/statlib), commit `8c95743db43600d829d675bf3f8675be65e1ef10`,
Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`Statlib/Divergence/TotalVariation/Integral.lean` by Rémy Degenne. The proof here is different.
-/

public section

open Filter Set Topology
open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {P Q μ : Measure α}

/-- For a finite measure `P` and a measure `Q` of the same total mass (e.g. two probability
measures) dominated by a common measure `μ` with respect to which both have Lebesgue
decompositions (automatic for σ-finite `μ`), the event `{x | Q.rnDeriv μ x < P.rnDeriv μ x}`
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

/-- The total variation distance between finite measures `P` and `Q` is the `L¹(μ)` distance
`∫ |dP/dμ - dQ/dμ| dμ` of their densities, for every dominating measure `μ` with respect to which
both have Lebesgue decompositions (automatic for σ-finite `μ`). -/
theorem tvDist_eq_integral_abs_rnDeriv_sub_rnDeriv [IsFiniteMeasure P] [IsFiniteMeasure Q]
    [P.HaveLebesgueDecomposition μ] [Q.HaveLebesgueDecomposition μ] (hP : P ≪ μ) (hQ : Q ≪ μ) :
    tvDist P Q = ∫ x, |(P.rnDeriv μ x).toReal - (Q.rnDeriv μ x).toReal| ∂μ := by
  set p : α → ℝ := fun x ↦ (P.rnDeriv μ x).toReal
  set q : α → ℝ := fun x ↦ (Q.rnDeriv μ x).toReal
  have hpi : Integrable p μ := Measure.integrable_toReal_rnDeriv
  have hqi : Integrable q μ := Measure.integrable_toReal_rnDeriv
  have hsub : P.toSignedMeasure - Q.toSignedMeasure = μ.withDensityᵥ (p - q) := by
    refine VectorMeasure.ext fun s hs ↦ ?_
    rw [Measure.toSignedMeasure_sub_apply hs, withDensityᵥ_apply (hpi.sub hqi) hs]
    simp only [Pi.sub_apply]
    rw [integral_sub hpi.integrableOn hqi.integrableOn,
      Measure.setIntegral_toReal_rnDeriv' hP hs, Measure.setIntegral_toReal_rnDeriv' hQ hs]
  rw [tvDist, etvDist_eq_etvDist_toSignedMeasure, VectorMeasure.etvDist, hsub, ← measureReal_def,
    Measure.variation_real_univ_withDensityᵥ (hpi.sub hqi)]
  simp only [Pi.sub_apply, Real.norm_eq_abs, p, q]

/-- For a finite measure `Q` and any measure `P`, the largest excess `P A - Q A` over measurable
events is the integral `∫⁻ (dP/dμ - dQ/dμ) dμ` of the truncated difference of the densities, for
every measure `μ` that dominates `P` and with respect to which both have Lebesgue decompositions
(automatic for σ-finite `μ` and s-finite `P`). The part of `Q` singular to `μ` does not
contribute. -/
theorem iSup_measure_sub_eq_lintegral_rnDeriv_sub [IsFiniteMeasure Q]
    [P.HaveLebesgueDecomposition μ] [Q.HaveLebesgueDecomposition μ] (hP : P ≪ μ) :
    (⨆ (A : Set α) (_ : MeasurableSet A), P A - Q A) =
      ∫⁻ x, P.rnDeriv μ x - Q.rnDeriv μ x ∂μ := by
  have h := iSup_withDensity_sub_withDensity_add (Q.measurable_rnDeriv μ).aemeasurable
    (P.measurable_rnDeriv μ).aemeasurable
    (ne_top_of_le_ne_top (Measure.lintegral_rnDeriv_lt_top Q μ).ne (setLIntegral_le_lintegral _ _))
    (Q.mutuallySingular_singularPart μ)
  simpa only [Q.rnDeriv_add_singularPart μ, Measure.withDensity_rnDeriv_eq _ _ hP] using h

/-- **The hockey-stick divergence.** For a finite measure `Q` and a measure `P` with a Lebesgue
decomposition with respect to `Q` (automatic for s-finite `P`), the largest value of `P A - b * Q A`
over measurable events is `∫⁻ (dP/dQ - b) dQ`, with truncated subtraction, plus the mass of the part
of `P` singular to `Q`. The weight `b` may be infinite. For `b = 1` it is the largest excess of `P`
over `Q`. -/
theorem iSup_measure_sub_mul_eq_lintegral_rnDeriv_sub_add [IsFiniteMeasure Q]
    [P.HaveLebesgueDecomposition Q] (b : ℝ≥0∞) :
    (⨆ (A : Set α) (_ : MeasurableSet A), P A - b * Q A) =
      ∫⁻ x, P.rnDeriv Q x - b ∂Q + P.singularPart Q univ := by
  have hb : ∫⁻ _ in {x | b < P.rnDeriv Q x}, b ∂Q ≠ ∞ := by
    obtain rfl | hb := eq_or_ne b ∞
    · simp
    · exact (lintegral_const_lt_top hb).ne
  have h := iSup_withDensity_add_sub_withDensity (P.measurable_rnDeriv Q).aemeasurable
    (aemeasurable_const (b := b)) hb (P.mutuallySingular_singularPart Q)
  simpa only [P.rnDeriv_add_singularPart Q, withDensity_const, _root_.smul_apply, smul_eq_mul]
    using h

/-- For a finite measure `Q` and a measure `P` with a Lebesgue decomposition with respect to `Q`
(automatic for s-finite `P`), the largest value of `b * Q A - P A` over measurable events is
`∫⁻ (b - dP/dQ) dQ`, with truncated subtraction. The part of `P` singular to `Q` does not
contribute, and the weight `b` may be infinite. -/
theorem iSup_mul_measure_sub_eq_lintegral_sub_rnDeriv [IsFiniteMeasure Q]
    [P.HaveLebesgueDecomposition Q] (b : ℝ≥0∞) :
    (⨆ (A : Set α) (_ : MeasurableSet A), b * Q A - P A) = ∫⁻ x, b - P.rnDeriv Q x ∂Q := by
  have key {c : ℝ≥0∞} (hc : c ≠ ∞) :
      (⨆ (A : Set α) (_ : MeasurableSet A), c * Q A - P A) = ∫⁻ x, c - P.rnDeriv Q x ∂Q := by
    have hfin : ∫⁻ x in {x | P.rnDeriv Q x < c}, P.rnDeriv Q x ∂Q ≠ ∞ :=
      ne_top_of_le_ne_top (lintegral_const_lt_top hc).ne
        (setLIntegral_mono measurable_const fun _ hx ↦ le_of_lt hx)
    have h := iSup_withDensity_sub_withDensity_add (P.measurable_rnDeriv Q).aemeasurable
      (aemeasurable_const (b := c)) hfin (P.mutuallySingular_singularPart Q)
    simpa only [P.rnDeriv_add_singularPart Q, withDensity_const, _root_.smul_apply, smul_eq_mul]
      using h
  obtain rfl | hb := eq_or_ne b ∞
  · -- Both sides are the suprema of their values at the natural numbers.
    simp_rw [← ENNReal.iSup_natCast, ENNReal.iSup_mul, ENNReal.iSup_sub]
    rw [lintegral_iSup (f := fun (n : ℕ) x ↦ (n : ℝ≥0∞) - P.rnDeriv Q x)
      (fun _ ↦ measurable_const.sub (P.measurable_rnDeriv Q))
      fun _ _ hmn _ ↦ tsub_le_tsub_right (Nat.mono_cast hmn) _]
    simp_rw [← key (ENNReal.natCast_ne_top _)]
    rw [iSup_comm]
    exact iSup_congr fun _ ↦ iSup_comm
  · exact key hb

/-- **Scheffé's identity in `ℝ≥0∞`.** For any two measures `P` and `Q` with Lebesgue
decompositions with respect to `μ`, if `μ` dominates `P`, then the total variation distance plus
twice the overlap `∫⁻ min (dP/dμ) (dQ/dμ) dμ` of the densities is the sum of the total masses. -/
theorem etvDist_add_two_mul_lintegral_min_rnDeriv [P.HaveLebesgueDecomposition μ]
    [Q.HaveLebesgueDecomposition μ] (hP : P ≪ μ) :
    etvDist P Q + 2 * ∫⁻ x, min (P.rnDeriv μ x) (Q.rnDeriv μ x) ∂μ = P univ + Q univ := by
  rw [← etvDist_add_two_mul_measure_univ_inf P Q, inf_eq_withDensity_min_rnDeriv hP,
    withDensity_apply _ .univ, Measure.restrict_univ]

/-- **Scheffé's identity for finite measures.** For finite measures `P` and `Q` with Lebesgue
decompositions with respect to `μ` (automatic for σ-finite `μ`), the total variation distance is the
sum of the total masses minus twice the overlap `∫ min (dP/dμ) (dQ/dμ) dμ` of the densities, as soon
as `μ` dominates `P`. No equality of the masses is needed. -/
theorem tvDist_eq_measureReal_univ_add_sub_two_mul_integral_min_rnDeriv [IsFiniteMeasure P]
    [IsFiniteMeasure Q] [P.HaveLebesgueDecomposition μ] [Q.HaveLebesgueDecomposition μ]
    (hP : P ≪ μ) :
    tvDist P Q = P.real univ + Q.real univ -
      2 * ∫ x, min (P.rnDeriv μ x).toReal (Q.rnDeriv μ x).toReal ∂μ := by
  have hlt : ∀ᵐ x ∂μ, min (P.rnDeriv μ x) (Q.rnDeriv μ x) < ∞ :=
    (P.rnDeriv_lt_top μ).mono fun _ hx ↦ min_lt_of_left_lt hx
  rw [tvDist_eq_measureReal_univ_add_sub_two_mul_measureReal_inf,
    inf_eq_withDensity_min_rnDeriv hP, withDensity_real_apply_eq_integral
      ((P.measurable_rnDeriv μ).min (Q.measurable_rnDeriv μ)).aemeasurable
      (hlt.mono fun _ hx _ ↦ hx) MeasurableSet.univ.nullMeasurableSet, setIntegral_univ]
  congr 2
  refine integral_congr_ae ?_
  filter_upwards [P.rnDeriv_ne_top μ, Q.rnDeriv_ne_top μ] with x hPx hQx
  exact ENNReal.toReal_min hPx hQx

/-- **Scheffé's identity.** For probability measures `P` and `Q` with Lebesgue decompositions with
respect to `μ` (automatic for σ-finite `μ`), the overlap `∫ min (dP/dμ) (dQ/dμ) dμ` of the densities
is `1 - tvDist P Q / 2` as soon as `μ` dominates `P`. -/
theorem integral_min_rnDeriv_eq_one_sub_tvDist_div_two [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [P.HaveLebesgueDecomposition μ] [Q.HaveLebesgueDecomposition μ]
    (hP : P ≪ μ) :
    ∫ x, min (P.rnDeriv μ x).toReal (Q.rnDeriv μ x).toReal ∂μ = 1 - tvDist P Q / 2 := by
  rw [tvDist_eq_measureReal_univ_add_sub_two_mul_integral_min_rnDeriv hP, probReal_univ,
    probReal_univ]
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
