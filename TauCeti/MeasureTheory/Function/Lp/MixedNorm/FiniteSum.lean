/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Basic
public import TauCeti.MeasureTheory.Function.Lp.PiLp
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.LpSeminorm.Support
import TauCeti.MeasureTheory.Function.Lp.MixedNorm.Interchange
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable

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

For a single finite sum, the two one-sided mixed-norm bounds compare its Bochner
moment with the spatial norm of its pointwise moments. On a probability space these
give bounds at the minimum and maximum of the exponents. Only coefficients indexed
by the summation set need be almost everywhere strongly measurable.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Propositions 7.1.4–7.1.5, pp. 57–58.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

section NormedRing

variable {Ω T ι 𝕜 E : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
  [NormedRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  {P : Measure Ω} {μ : Measure T} {a : ι → Ω → 𝕜} {p s : ℝ≥0∞} [Fact (1 ≤ s)]

/-- Finitely many functions in `Lˢ(μ; E)` with `s < ∞` have a common carrier on which `μ` is
σ-finite, and restricting `μ` to it changes neither of the two mixed norms of their random sum. -/
private theorem exists_sigmaFinite_restrict_mixedNorms_eq
    (t : Finset ι) (ha : ∀ i ∈ t, AEStronglyMeasurable (a i) P) (hs : s ≠ ∞) (f : ι → Lp E s μ) :
    ∃ B, SigmaFinite (μ.restrict B) ∧
      (∀ r, eLpNorm (fun ω ↦ eLpNorm (fun x ↦ ∑ i ∈ t, a i ω • f i x) s (μ.restrict B)) r P =
        eLpNorm (fun ω ↦ ∑ i ∈ t, a i ω • f i) r P) ∧
      ∀ r, eLpNorm (fun x ↦ eLpNorm (fun ω ↦ ∑ i ∈ t, a i ω • f i x) r P) s (μ.restrict B) =
        eLpNorm (fun x ↦ eLpNorm (fun ω ↦ ∑ i ∈ t, a i ω • f i x) r P) s μ := by
  obtain ⟨B, -, hσ, hzero, hsum⟩ :=
    Lp.exists_sigmaFinite_restrict_sum_smul_eq (𝕜 := 𝕜) (fun i : t ↦ f i) hs
  refine ⟨B, hσ, fun r ↦ ?_, fun r ↦ eLpNorm_restrict_eq_of_ae_compl_eq_zero ?_⟩
  · rw [← eLpNorm_eNorm _ (Finset.aestronglyMeasurable_fun_sum _ fun i hi ↦
      (ha i hi).smul_const (f i))]
    refine congrArg (eLpNorm · r P) (funext fun ω ↦ ?_)
    simpa only [Finset.sum_coe_sort t fun i ↦ a i ω • f i,
      fun x ↦ Finset.sum_coe_sort t fun i ↦ a i ω • f i x] using hsum fun i ↦ a i ω
  · filter_upwards [hzero] with x hx hxB
    have h0 (ω : Ω) : ∑ i ∈ t, a i ω • f i x = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hx hxB ⟨i, hi⟩, smul_zero]
    simp only [h0, eLpNorm_fun_zero]

omit [Fact (1 ≤ s)] in
private theorem aestronglyMeasurable_finsetSum_smul_Lp {ν : Measure T}
    (t : Finset ι) (ha : ∀ i ∈ t, AEStronglyMeasurable (a i) P) (f : ι → Lp E s μ) :
    AEStronglyMeasurable (fun z : T × Ω ↦ ∑ i ∈ t, a i z.2 • f i z.1) (ν.prod P) :=
  Finset.aestronglyMeasurable_fun_sum _ fun i hi ↦
    (ha i hi).comp_snd.smul (Lp.stronglyMeasurable (f i)).aestronglyMeasurable.comp_fst

/-- **Minkowski's inequality for random sums in a Bochner space**, for `p ≤ s < ∞`: the `Lˢ(μ)`
norm of the pointwise `Lᵖ(P)` norms of a finite coefficient sum is at most its `Lᵖ(P)` norm in
`Lˢ(μ; E)`. The coefficients need not be independent, and the spatial measure need not be
σ-finite. -/
theorem eLpNorm_eLpNorm_finsetSum_smul_le_eLpNorm_Lp [SFinite P]
    (t : Finset ι) (ha : ∀ i ∈ t, AEStronglyMeasurable (a i) P) (hps : p ≤ s)
    (hs : s ≠ ∞) (f : ι → Lp E s μ) :
    eLpNorm (fun x ↦ eLpNorm (fun ω ↦ ∑ i ∈ t, a i ω • f i x) p P) s μ ≤
      eLpNorm (fun ω ↦ ∑ i ∈ t, a i ω • f i) p P := by
  obtain ⟨B, _, hrandom, hspatial⟩ := exists_sigmaFinite_restrict_mixedNorms_eq t ha hs f
  rw [← hrandom, ← hspatial]
  exact eLpNorm_eLpNorm_swap_le (aestronglyMeasurable_finsetSum_smul_Lp t ha f).prod_swap hps

/-- **Minkowski's inequality for random sums in a Bochner space**, for `s ≤ p` and `s < ∞`: the
`Lᵖ(P)` norm of a finite coefficient sum in `Lˢ(μ; E)` is at most the `Lˢ(μ)` norm of its
pointwise `Lᵖ(P)` norms. The coefficients need not be independent, the spatial measure need not
be σ-finite, and `p` may be infinite. -/
theorem eLpNorm_finsetSum_smul_Lp_le_eLpNorm_eLpNorm [SFinite P]
    (t : Finset ι) (ha : ∀ i ∈ t, AEStronglyMeasurable (a i) P) (hsp : s ≤ p)
    (hs : s ≠ ∞) (f : ι → Lp E s μ) :
    eLpNorm (fun ω ↦ ∑ i ∈ t, a i ω • f i) p P ≤
      eLpNorm (fun x ↦ eLpNorm (fun ω ↦ ∑ i ∈ t, a i ω • f i x) p P) s μ := by
  obtain ⟨B, _, hrandom, hspatial⟩ := exists_sigmaFinite_restrict_mixedNorms_eq t ha hs f
  rw [← hrandom, ← hspatial]
  exact eLpNorm_eLpNorm_swap_le (aestronglyMeasurable_finsetSum_smul_Lp t ha f) hsp

/-- **Mixed-norm bounds for random sums in a Bochner space.** Over a probability space and for
`1 ≤ s < ∞`, the `Lᵖ(P)` norm of a finite coefficient sum in `Lˢ(μ; E)` lies between the `Lˢ(μ)`
norms of its pointwise random norms at the exponents `min p s` and `max p s`. The coefficients
need not be independent, and the spatial measure need not be σ-finite. -/
theorem eLpNorm_finsetSum_smul_Lp_mem_Icc [IsProbabilityMeasure P]
    (t : Finset ι) (ha : ∀ i ∈ t, AEStronglyMeasurable (a i) P) (hs : s ≠ ∞) (f : ι → Lp E s μ) :
    eLpNorm (fun ω ↦ ∑ i ∈ t, a i ω • f i) p P ∈ Set.Icc
      (eLpNorm (fun x ↦ eLpNorm (fun ω ↦ ∑ i ∈ t, a i ω • f i x) (min p s) P) s μ)
      (eLpNorm (fun x ↦ eLpNorm (fun ω ↦ ∑ i ∈ t, a i ω • f i x) (max p s) P) s μ) :=
  ⟨(eLpNorm_eLpNorm_finsetSum_smul_le_eLpNorm_Lp t ha (min_le_right p s) hs f).trans
      (eLpNorm_le_eLpNorm_of_exponent_le (min_le_left _ _)),
    (eLpNorm_le_eLpNorm_of_exponent_le (le_max_left p s)).trans
      (eLpNorm_finsetSum_smul_Lp_le_eLpNorm_eLpNorm t ha (le_max_right _ _) hs f)⟩

end NormedRing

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
  obtain ⟨A, hA, hσ, -, hsum⟩ := Lp.exists_sigmaFinite_restrict_sum_smul_eq (𝕜 := 𝕜) f hr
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
