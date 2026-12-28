/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.Integral.Lebesgue.Sub
import TauCeti.MeasureTheory.Integral.Scheffe
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.WithDensity.Lattice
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
Bretagnolle–Huber inequalities bound from below.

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
* `MeasureTheory.iSup_measure_sub_eq_lintegral_rnDeriv_sub`: the largest excess of `P` over `Q` is
  `∫⁻ (p - q) dμ`, with truncated subtraction;
* `MeasureTheory.iSup_measure_sub_mul_eq_lintegral_rnDeriv_sub_add` and
  `MeasureTheory.iSup_mul_measure_sub_eq_lintegral_sub_rnDeriv`: the largest excess of `P` over
  `b • Q`, and of `b • Q` over `P`, by the density of `P` with respect to `Q` and its singular part;
* `MeasureTheory.etvDist_add_two_mul_lintegral_min_rnDeriv` and
  `MeasureTheory.tvDist_eq_measureReal_univ_add_sub_two_mul_integral_min_rnDeriv`: Scheffé's
  identity for measures of any mass;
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

/-- On a measurable event, the excess of a measure with density `f` over one with density `g` is at
most the integral of the truncated difference `f - g`. -/
private theorem withDensity_apply_sub_le_lintegral {f g : α → ℝ≥0∞} (hg : Measurable g)
    {A : Set α} (hA : MeasurableSet A) :
    μ.withDensity f A - μ.withDensity g A ≤ ∫⁻ x, f x - g x ∂μ := by
  rw [withDensity_apply f hA, withDensity_apply g hA]
  exact (lintegral_sub_le _ _ hg).trans (setLIntegral_le_lintegral A _)

/-- The largest excess over measurable events of a measure with density `f` relative to `μ` and
singular part `ρ` over a finite measure with density `g`: the singular part counts in full, and the
rest is the integral of the truncated difference `f - g`. -/
theorem iSup_withDensity_add_sub_withDensity {f g : α → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) (hg_fin : ∫⁻ x, g x ∂μ ≠ ∞) {ρ : Measure α} (hρ : ρ ⟂ₘ μ) :
    (⨆ (A : Set α) (_ : MeasurableSet A), (μ.withDensity f + ρ) A - μ.withDensity g A) =
      ∫⁻ x, f x - g x ∂μ + ρ univ := by
  refine le_antisymm (iSup₂_le fun A hA ↦ ?_) ?_
  · exact add_tsub_le_tsub_add.trans
      (add_le_add (withDensity_apply_sub_le_lintegral hg hA) (measure_mono (subset_univ A)))
  · -- The supremum is attained at the union of `{g < f}` with a set carrying `ρ`.
    set t := {x | g x < f x} with ht_def
    have hm : MeasurableSet (t ∪ hρ.nullSetᶜ) :=
      (measurableSet_lt hg hf).union hρ.measurableSet_nullSet.compl
    have hA : (t ∪ hρ.nullSetᶜ : Set α) =ᵐ[μ] t :=
      union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.2 hρ.measure_compl_nullSet)
    have hρA : ρ (t ∪ hρ.nullSetᶜ) = ρ univ := by
      refine measure_congr (ae_eq_univ.2 (measure_mono_null ?_ hρ.measure_nullSet))
      rw [compl_union, compl_compl]
      exact inter_subset_right
    refine le_iSup₂_of_le (t ∪ hρ.nullSetᶜ) hm ?_
    rw [_root_.add_apply, withDensity_apply f hm, withDensity_apply g hm, setLIntegral_congr hA,
      setLIntegral_congr hA, hρA, ht_def, ← lintegral_tsub_add_setLIntegral_setOf_lt hf hg,
      add_right_comm, ENNReal.add_sub_cancel_right
        (ne_top_of_le_ne_top hg_fin (setLIntegral_le_lintegral _ _))]

/-- The largest excess over measurable events of a finite measure with density `g` relative to `μ`
over a measure with density `f` and singular part `ρ`: the singular part does not contribute, and
the excess is the integral of the truncated difference `g - f`. -/
theorem iSup_withDensity_sub_withDensity_add {f g : α → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) (hg_fin : ∫⁻ x, g x ∂μ ≠ ∞) {ρ : Measure α} (hρ : ρ ⟂ₘ μ) :
    (⨆ (A : Set α) (_ : MeasurableSet A), μ.withDensity g A - (μ.withDensity f + ρ) A) =
      ∫⁻ x, g x - f x ∂μ := by
  refine le_antisymm (iSup₂_le fun A hA ↦ ?_) ?_
  · -- Discarding `ρ` increases the excess, which leaves the case of two densities.
    exact (tsub_le_tsub_left le_self_add _).trans (withDensity_apply_sub_le_lintegral hf hA)
  · -- The supremum is attained on `{f < g}`, outside a set carrying `ρ`.
    set t := {x | f x < g x} with ht_def
    have hm : MeasurableSet (t ∩ hρ.nullSet) :=
      (measurableSet_lt hf hg).inter hρ.measurableSet_nullSet
    have hA : (t ∩ hρ.nullSet : Set α) =ᵐ[μ] t :=
      inter_ae_eq_left_of_ae_eq_univ (ae_eq_univ.2 hρ.measure_compl_nullSet)
    have hρA : ρ (t ∩ hρ.nullSet) = 0 := measure_mono_null inter_subset_right hρ.measure_nullSet
    have hfin : ∫⁻ x in t, f x ∂μ ≠ ∞ := ne_top_of_le_ne_top hg_fin
      ((setLIntegral_mono hg fun _ hx ↦ le_of_lt hx).trans (setLIntegral_le_lintegral _ _))
    refine le_iSup₂_of_le (t ∩ hρ.nullSet) hm ?_
    rw [_root_.add_apply, withDensity_apply f hm, withDensity_apply g hm, setLIntegral_congr hA,
      setLIntegral_congr hA, hρA, add_zero, ht_def,
      ← lintegral_tsub_add_setLIntegral_setOf_lt hg hf, ENNReal.add_sub_cancel_right hfin]

/-- The largest excess `P A - Q A` over measurable events is the integral `∫⁻ (dP/dμ - dQ/dμ) dμ`
of the truncated difference of the densities, for every dominating measure `μ` with respect to
which both have Lebesgue decompositions (automatic for σ-finite `μ` and `P`). The measure `P` need
not be finite. -/
theorem iSup_measure_sub_eq_lintegral_rnDeriv_sub [IsFiniteMeasure Q]
    [P.HaveLebesgueDecomposition μ] [Q.HaveLebesgueDecomposition μ] (hP : P ≪ μ) (hQ : Q ≪ μ) :
    (⨆ (A : Set α) (_ : MeasurableSet A), P A - Q A) =
      ∫⁻ x, P.rnDeriv μ x - Q.rnDeriv μ x ∂μ := by
  have h := iSup_withDensity_add_sub_withDensity (P.measurable_rnDeriv μ) (Q.measurable_rnDeriv μ)
    (Measure.lintegral_rnDeriv_lt_top Q μ).ne (Measure.MutuallySingular.zero_left (μ := μ))
  simpa only [add_zero, Measure.withDensity_rnDeriv_eq _ _ hP,
    Measure.withDensity_rnDeriv_eq _ _ hQ, FunLike.coe_zero, Pi.zero_apply] using h

/-- **The hockey-stick divergence.** The largest value of `P A - b * Q A` over measurable events is
`∫⁻ (dP/dQ - b) dQ`, with truncated subtraction, plus the mass of the part of `P` singular to `Q`.
For `b = 1` it is the largest excess of `P` over `Q`. -/
theorem iSup_measure_sub_mul_eq_lintegral_rnDeriv_sub_add [IsFiniteMeasure Q]
    [P.HaveLebesgueDecomposition Q] {b : ℝ≥0∞} (hb : b ≠ ∞) :
    (⨆ (A : Set α) (_ : MeasurableSet A), P A - b * Q A) =
      ∫⁻ x, P.rnDeriv Q x - b ∂Q + P.singularPart Q univ := by
  have h := iSup_withDensity_add_sub_withDensity (P.measurable_rnDeriv Q)
    (measurable_const (a := b)) (by simpa using ENNReal.mul_ne_top hb (measure_ne_top Q univ))
    (P.mutuallySingular_singularPart Q)
  simpa only [P.rnDeriv_add_singularPart Q, withDensity_const, _root_.smul_apply, smul_eq_mul]
    using h

/-- The largest value of `b * Q A - P A` over measurable events is `∫⁻ (b - dP/dQ) dQ`, with
truncated subtraction. The part of `P` singular to `Q` does not contribute. -/
theorem iSup_mul_measure_sub_eq_lintegral_sub_rnDeriv [IsFiniteMeasure Q]
    [P.HaveLebesgueDecomposition Q] {b : ℝ≥0∞} (hb : b ≠ ∞) :
    (⨆ (A : Set α) (_ : MeasurableSet A), b * Q A - P A) = ∫⁻ x, b - P.rnDeriv Q x ∂Q := by
  have h := iSup_withDensity_sub_withDensity_add (P.measurable_rnDeriv Q)
    (measurable_const (a := b)) (by simpa using ENNReal.mul_ne_top hb (measure_ne_top Q univ))
    (P.mutuallySingular_singularPart Q)
  simpa only [P.rnDeriv_add_singularPart Q, withDensity_const, _root_.smul_apply, smul_eq_mul]
    using h

/-- The infimum of two measures dominated by `μ` has density `min (dP/dμ) (dQ/dμ)`. -/
theorem inf_eq_withDensity_min_rnDeriv [P.HaveLebesgueDecomposition μ]
    [Q.HaveLebesgueDecomposition μ] (hP : P ≪ μ) (hQ : Q ≪ μ) :
    P ⊓ Q = μ.withDensity fun x ↦ min (P.rnDeriv μ x) (Q.rnDeriv μ x) := by
  conv_lhs => rw [← P.withDensity_rnDeriv_eq μ hP, ← Q.withDensity_rnDeriv_eq μ hQ]
  exact (withDensity_inf (P.measurable_rnDeriv μ) (Q.measurable_rnDeriv μ)).symm

/-- **Scheffé's identity in `ℝ≥0∞`.** For any two measures dominated by `μ`, with Lebesgue
decompositions with respect to it, the total variation distance plus twice the overlap
`∫⁻ min (dP/dμ) (dQ/dμ) dμ` of the densities is the sum of the total masses. -/
theorem etvDist_add_two_mul_lintegral_min_rnDeriv [P.HaveLebesgueDecomposition μ]
    [Q.HaveLebesgueDecomposition μ] (hP : P ≪ μ) (hQ : Q ≪ μ) :
    etvDist P Q + 2 * ∫⁻ x, min (P.rnDeriv μ x) (Q.rnDeriv μ x) ∂μ = P univ + Q univ := by
  rw [← etvDist_add_two_mul_measure_univ_inf P Q, inf_eq_withDensity_min_rnDeriv hP hQ,
    withDensity_apply _ .univ, Measure.restrict_univ]

/-- **Scheffé's identity for finite measures.** For finite measures `P` and `Q` dominated by `μ`,
with Lebesgue decompositions with respect to it (automatic for σ-finite `μ`), the total variation
distance is the sum of the total masses minus twice the overlap `∫ min (dP/dμ) (dQ/dμ) dμ` of the
densities. No equality of the masses is needed. -/
theorem tvDist_eq_measureReal_univ_add_sub_two_mul_integral_min_rnDeriv [IsFiniteMeasure P]
    [IsFiniteMeasure Q] [P.HaveLebesgueDecomposition μ] [Q.HaveLebesgueDecomposition μ]
    (hP : P ≪ μ) (hQ : Q ≪ μ) :
    tvDist P Q = P.real univ + Q.real univ -
      2 * ∫ x, min (P.rnDeriv μ x).toReal (Q.rnDeriv μ x).toReal ∂μ := by
  have hpi : Integrable (fun x ↦ (P.rnDeriv μ x).toReal) μ := Measure.integrable_toReal_rnDeriv
  have hqi : Integrable (fun x ↦ (Q.rnDeriv μ x).toReal) μ := Measure.integrable_toReal_rnDeriv
  have hsum : Integrable (fun x ↦ (P.rnDeriv μ x).toReal + (Q.rnDeriv μ x).toReal) μ :=
    hpi.add hqi
  have hinf : Integrable (fun x ↦ min (P.rnDeriv μ x).toReal (Q.rnDeriv μ x).toReal) μ :=
    hpi.inf hqi
  have hmin (a b : ℝ) : |a - b| = a + b - 2 * min a b := by
    linarith [min_add_max a b, max_sub_min_eq_abs' a b]
  simp_rw [tvDist_eq_integral_abs_rnDeriv_sub_rnDeriv hP hQ, hmin]
  rw [integral_sub hsum (hinf.const_mul 2), integral_add hpi hqi,
    integral_const_mul, ← setIntegral_univ (f := fun x ↦ (P.rnDeriv μ x).toReal),
    ← setIntegral_univ (f := fun x ↦ (Q.rnDeriv μ x).toReal),
    Measure.setIntegral_toReal_rnDeriv' hP .univ, Measure.setIntegral_toReal_rnDeriv' hQ .univ]

/-- **Scheffé's identity.** For probability measures `P` and `Q` and a σ-finite measure `μ`
dominating both, the overlap `∫ min (dP/dμ) (dQ/dμ) dμ` of the densities is
`1 - tvDist P Q / 2`. -/
theorem integral_min_rnDeriv_eq_one_sub_tvDist_div_two [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [SigmaFinite μ] (hP : P ≪ μ) (hQ : Q ≪ μ) :
    ∫ x, min (P.rnDeriv μ x).toReal (Q.rnDeriv μ x).toReal ∂μ = 1 - tvDist P Q / 2 := by
  rw [tvDist_eq_measureReal_univ_add_sub_two_mul_integral_min_rnDeriv hP hQ, probReal_univ,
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
