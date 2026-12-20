/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Basic
public import TauCeti.MeasureTheory.Function.Lp.PiLp
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.FiniteFamily
import TauCeti.MeasureTheory.Function.Lp.MixedNorm.Interchange
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Finite-sum estimates in mixed norms and Bochner spaces

Bounds for finite sums with measurable scalar coefficients transfer from a normed
space to mixed norms by Minkowski's inequality. The sequence, spatial and coefficient
exponents are increasing for the upper estimate and decreasing for the reverse estimate.
The coefficient family may have any joint law, and the constant is preserved.

For finite spatial exponent, a common σ-finite carrier for a finite Bochner tuple
removes the σ-finiteness assumption on the spatial measure. The resulting Bochner
estimates replace the sequence exponent by its minimum or maximum with the spatial
exponent. No completeness assumption on the fibre is needed.

The finite-index probability estimate `MeasureTheory.Measure.eLpNorm_eLpNorm_le_iSup` bounds
an iterated `L^r` norm by the largest coordinate norm, for any target with continuous extended
norm and any spatial measure.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Propositions 7.1.4–7.1.5, pp. 57–58.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

/-- For a probability measure on a finite index type with measurable singletons, the `L^r` norm
in `w` of the `ℓ^r(ρ)` norms of `(fᵢ(w))ᵢ` is at most the largest `L^r` norm of the `fᵢ`. -/
theorem eLpNorm_eLpNorm_le_iSup {ι Ω ε : Type*} [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace Ω] [TopologicalSpace ε] [ContinuousENorm ε]
    {μ : Measure Ω} (ρ : Measure ι) [IsProbabilityMeasure ρ] {r : ℝ} (hr : 0 < r) {f : ι → Ω → ε}
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) :
    eLpNorm (fun w ↦ eLpNorm (fun i ↦ f i w) (.ofReal r) ρ) (.ofReal r) μ ≤
      ⨆ i, eLpNorm (f i) (.ofReal r) μ := by
  have hr0 : ENNReal.ofReal r ≠ 0 := by simpa using hr
  have hmeas := (TauCeti.aemeasurable_eLpNorm_finite hf hr0
    ENNReal.ofReal_ne_top (ρ := ρ)).aestronglyMeasurable
  refine eLpNorm_le_of_lintegral_rpow_le hr0 ENNReal.ofReal_ne_top hmeas ?_
  simp only [eNorm_eq_self]
  rw [TauCeti.lintegral_eLpNorm_finite_rpow hf hr0 ENNReal.ofReal_ne_top,
    ← lintegral_rpow_enorm_eq_eLpNorm_rpow hr0 ENNReal.ofReal_ne_top .of_discrete]
  exact lintegral_le_const (.of_forall fun i ↦ ENNReal.rpow_le_rpow
    (by simpa only [eNorm_eq_self] using le_iSup (fun j ↦ eLpNorm (f j) (.ofReal r) μ) i)
    ENNReal.toReal_nonneg)

/-- The `L^r` norm of the `r`-th root of the probability of membership in a finite measurable
set family is bounded by the `r`-th root of its largest spatial measure. -/
theorem eLpNorm_measure_setOf_mem_rpow_le_iSup {ι Ω : Type*} [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace Ω] {μ : Measure Ω}
    (ρ : Measure ι) [IsProbabilityMeasure ρ] {r : ℝ} (hr : 0 < r)
    {s : ι → Set Ω} (hs : ∀ i, MeasurableSet (s i)) :
    eLpNorm (fun w ↦ ρ {i | w ∈ s i} ^ (1 / r)) (.ofReal r) μ ≤
      (⨆ i, μ (s i)) ^ (1 / r) := by
  classical
  have hr0 : ENNReal.ofReal r ≠ 0 := by positivity
  have hnorm (w : Ω) :
      eLpNorm (fun i ↦ (s i).indicator (fun _ ↦ (1 : ℝ≥0∞)) w) (.ofReal r) ρ =
        ρ {i | w ∈ s i} ^ (1 / r) := by
    have heq : (fun i ↦ (s i).indicator (fun _ ↦ (1 : ℝ≥0∞)) w) =
        {i | w ∈ s i}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext i
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    rw [heq, eLpNorm_indicator_const (Set.toFinite _).measurableSet.nullMeasurableSet
      hr0 ENNReal.ofReal_ne_top]
    simp only [eNorm_eq_self, one_mul, ENNReal.toReal_ofReal hr.le]
  have hcoord (i : ι) : eLpNorm ((s i).indicator (fun _ ↦ (1 : ℝ≥0∞))) (.ofReal r) μ =
      μ (s i) ^ (1 / r) := by
    rw [eLpNorm_indicator_const (hs i).nullMeasurableSet hr0 ENNReal.ofReal_ne_top]
    simp only [eNorm_eq_self, one_mul, ENNReal.toReal_ofReal hr.le]
  have h := eLpNorm_eLpNorm_le_iSup (μ := μ) ρ hr
    (f := fun i ↦ (s i).indicator (fun _ ↦ (1 : ℝ≥0∞)))
    (fun i ↦ (measurable_const.indicator (hs i)).aestronglyMeasurable)
  simpa only [hnorm, hcoord, ENNReal.iSup_rpow_of_pos (by positivity : 0 < 1 / r)] using h

end MeasureTheory.Measure

namespace TauCeti

variable {ι Ω T 𝕜 E : Type*} [Fintype ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] [MeasurableSpace Ω] [MeasurableSpace T]
  [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {P : Measure Ω} {μ : Measure T} {p q r s : ℝ≥0∞} {C : ℝ≥0∞}

/-- A fibre type estimate transfers to mixed norms with the same constant whenever
the sequence, spatial and random exponents are in increasing order. -/
theorem eLpNorm_eLpNorm_sum_smul_le_of_type_bound [SFinite P] [SFinite μ]
    {ξ : ι → Ω → 𝕜} (hξ : ∀ i, AEStronglyMeasurable (ξ i) P)
    (h : ∀ x : ι → E, eLpNorm (fun ω ↦ ∑ i, ξ i ω • x i) s P ≤
      C * eLpNorm x p Measure.count)
    {f : ι → T → E} (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (hpr : p ≤ r) (hrs : r ≤ s) :
    eLpNorm (fun ω ↦ eLpNorm (fun t ↦ ∑ i, ξ i ω • f i t) r μ) s P ≤
      C * eLpNorm (fun i ↦ eLpNorm (f i) r μ) p Measure.count := by
  have hF := aestronglyMeasurable_sum_smul_prod ξ f hξ hf
  have hG : AEStronglyMeasurable (fun z : ι × T ↦ f z.1 z.2) (Measure.count.prod μ) :=
    aestronglyMeasurable_uncurry_of_countable hf
  calc
    _ ≤ eLpNorm (fun t ↦ eLpNorm (fun ω ↦ ∑ i, ξ i ω • f i t) s P) r μ :=
      eLpNorm_eLpNorm_swap_le hF.prod_swap hrs
    _ ≤ C * eLpNorm (fun t ↦ eLpNorm (fun i ↦ f i t) p Measure.count) r μ :=
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' r hF.eLpNorm_prod_left
        (.of_forall fun t ↦ h (fun i ↦ f i t))
    _ ≤ _ := mul_le_mul_right (eLpNorm_eLpNorm_swap_le hG hpr) C

/-- A fibre cotype estimate transfers to mixed norms with the same constant whenever
the random, spatial and sequence exponents are in increasing order. -/
theorem eLpNorm_count_eLpNorm_le_of_cotype_bound [SFinite P] [SFinite μ]
    {ξ : ι → Ω → 𝕜} (hξ : ∀ i, AEStronglyMeasurable (ξ i) P)
    (h : ∀ x : ι → E, eLpNorm x q Measure.count ≤
      C * eLpNorm (fun ω ↦ ∑ i, ξ i ω • x i) s P)
    {f : ι → T → E} (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (hsr : s ≤ r) (hrq : r ≤ q) :
    eLpNorm (fun i ↦ eLpNorm (f i) r μ) q Measure.count ≤
      C * eLpNorm (fun ω ↦ eLpNorm (fun t ↦ ∑ i, ξ i ω • f i t) r μ) s P := by
  have hF := aestronglyMeasurable_sum_smul_prod ξ f hξ hf
  have hG : AEStronglyMeasurable (fun z : ι × T ↦ f z.1 z.2) (Measure.count.prod μ) :=
    aestronglyMeasurable_uncurry_of_countable hf
  calc
    _ ≤ eLpNorm (fun t ↦ eLpNorm (fun i ↦ f i t) q Measure.count) r μ :=
      eLpNorm_eLpNorm_swap_le hG.prod_swap hrq
    _ ≤ C * eLpNorm (fun t ↦ eLpNorm (fun ω ↦ ∑ i, ξ i ω • f i t) s P) r μ :=
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' r hG.eLpNorm_prod_left
        (.of_forall fun t ↦ h (fun i ↦ f i t))
    _ ≤ _ := mul_le_mul_right (eLpNorm_eLpNorm_swap_le hF hsr) C

/-- A finite family in a finite-exponent Bochner space has one measurable carrier set
with σ-finite restricted measure on which both mixed norms are the corresponding norms
of Bochner random sums and of the sequence of Bochner norms. -/
theorem exists_sigmaFinite_restrict_mixedNorm_eq [Fact (1 ≤ r)] {ξ : ι → Ω → 𝕜}
    (hξ : ∀ i, AEStronglyMeasurable (ξ i) P) (f : ι → Lp E r μ) (hr : r ≠ ∞) :
    ∃ A, MeasurableSet A ∧ SigmaFinite (μ.restrict A) ∧
      eLpNorm (fun ω ↦ eLpNorm (fun t ↦ ∑ i, ξ i ω • f i t) r (μ.restrict A)) s P =
        eLpNorm (fun ω ↦ ∑ i, ξ i ω • f i) s P ∧
      eLpNorm (fun i ↦ eLpNorm (f i) r (μ.restrict A)) p Measure.count =
        eLpNorm f p Measure.count := by
  classical
  obtain ⟨A, hA, hσ, hsum⟩ := Lp.exists_sigmaFinite_restrict_sum_smul_eq (𝕜 := 𝕜) f hr
  have hcoord (i : ι) : eLpNorm (f i) r (μ.restrict A) = ‖f i‖ₑ := by
    simpa using hsum (Pi.single i 1)
  have hm : AEStronglyMeasurable (fun ω ↦ ∑ i, ξ i ω • f i) P :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (hξ i).smul_const (f i)
  refine ⟨A, hA, hσ, ?_, ?_⟩
  · simp_rw [hsum]
    exact eLpNorm_eNorm _ hm
  · simp_rw [hcoord]
    exact eLpNorm_eNorm _ .of_discrete

/-- A finite type estimate at sequence exponent `p` passes to Bochner `Lʳ` at
sequence exponent `min p r`, with the same constant, when `r` is at most the
random moment. The spatial measure is arbitrary, and infinite random moments
are allowed. -/
theorem eLpNorm_sum_smul_lp_le_of_type_bound [SFinite P] [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    {ξ : ι → Ω → 𝕜} (hξ : ∀ i, AEStronglyMeasurable (ξ i) P)
    (h : ∀ x : ι → E, eLpNorm (fun ω ↦ ∑ i, ξ i ω • x i) s P ≤
      C * eLpNorm x p Measure.count)
    (f : ι → Lp E r μ) (hr : r ≠ ∞) (hrs : r ≤ s) :
    eLpNorm (fun ω ↦ ∑ i, ξ i ω • f i) s P ≤
      C * eLpNorm f (min p r) Measure.count := by
  have : Fact (1 ≤ min p r) := ⟨le_min Fact.out Fact.out⟩
  obtain ⟨A, -, hσ, hsum, hcoord⟩ := exists_sigmaFinite_restrict_mixedNorm_eq hξ f hr
  rw [← hsum, ← hcoord]
  exact eLpNorm_eLpNorm_sum_smul_le_of_type_bound hξ
    (fun x ↦ (h x).trans (mul_le_mul_right (eLpNorm_count_le_of_exponent_le
      (min_le_left p r) x) C))
    (fun i ↦ (Lp.aestronglyMeasurable (f i)).mono_measure Measure.restrict_le_self)
    (min_le_right p r) hrs

/-- A finite cotype estimate at sequence exponent `q` passes to Bochner `Lʳ` at
sequence exponent `max q r`, with the same constant, when the random moment is
at most `r`. The spatial measure is arbitrary, and `q` may be infinity. -/
theorem eLpNorm_lp_le_of_cotype_bound [SFinite P] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    {ξ : ι → Ω → 𝕜} (hξ : ∀ i, AEStronglyMeasurable (ξ i) P)
    (h : ∀ x : ι → E, eLpNorm x q Measure.count ≤
      C * eLpNorm (fun ω ↦ ∑ i, ξ i ω • x i) s P)
    (f : ι → Lp E r μ) (hr : r ≠ ∞) (hsr : s ≤ r) :
    eLpNorm f (max q r) Measure.count ≤
      C * eLpNorm (fun ω ↦ ∑ i, ξ i ω • f i) s P := by
  obtain ⟨A, -, hσ, hsum, hcoord⟩ := exists_sigmaFinite_restrict_mixedNorm_eq hξ f hr
  rw [← hsum, ← hcoord]
  exact eLpNorm_count_eLpNorm_le_of_cotype_bound hξ
    (fun x ↦ (eLpNorm_count_le_of_exponent_le (le_max_left q r) x).trans (h x))
    (fun i ↦ (Lp.aestronglyMeasurable (f i)).mono_measure Measure.restrict_le_self)
    hsr (le_max_right q r)

end TauCeti
