/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.TypeCotype
public import TauCeti.MeasureTheory.Function.Lp.Basic
public import TauCeti.MeasureTheory.Function.Lp.PiLp
import TauCeti.MeasureTheory.Function.Lp.MixedNorm.Interchange
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.Analysis.Normed.Lp.PiLp.ExponentComparison
import TauCeti.Probability.Distributions.Rademacher.Realization

/-!
# Type and cotype estimates in Bochner spaces

Finite random-sum estimates pass from a normed space to its Bochner spaces by
Minkowski's inequality. For type, the sequence exponent is at most the Bochner
exponent, which is at most the random moment. For cotype both inequalities reverse.
The constant is preserved. The coefficients may have any joint law; independence
and symmetry are not needed for this transfer.

For `1 ≤ r < ∞`, the Bochner estimates have sequence exponents `min p r` for
type and `max q r` for cotype. The spatial measure is arbitrary and completeness
is not assumed. `HasType.lp` and `HasCotype.lp` specialize these estimates to
real-sign second moments.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Propositions 7.1.4–7.1.5, pp. 57–58.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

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
  classical
  have hF := aestronglyMeasurable_sum_smul_prod ξ f hξ hf
  have hG : AEStronglyMeasurable (fun z : ι × T ↦ f z.1 z.2)
      (Measure.count.prod μ) := by
    simpa only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true] using aestronglyMeasurable_sum_smul_prod (μ := Measure.count)
      (fun i j ↦ if j = i then (1 : 𝕜) else 0) f (fun _ ↦ .of_discrete) hf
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
  classical
  have hF := aestronglyMeasurable_sum_smul_prod ξ f hξ hf
  have hG : AEStronglyMeasurable (fun z : ι × T ↦ f z.1 z.2)
      (Measure.count.prod μ) := by
    simpa only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true] using aestronglyMeasurable_sum_smul_prod (μ := Measure.count)
      (fun i j ↦ if j = i then (1 : 𝕜) else 0) f (fun _ ↦ .of_discrete) hf
  calc
    _ ≤ eLpNorm (fun t ↦ eLpNorm (fun i ↦ f i t) q Measure.count) r μ :=
      eLpNorm_eLpNorm_swap_le hG.prod_swap hrq
    _ ≤ C * eLpNorm (fun t ↦ eLpNorm (fun ω ↦ ∑ i, ξ i ω • f i t) s P) r μ :=
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' r hG.eLpNorm_prod_left
        (.of_forall fun t ↦ h (fun i ↦ f i t))
    _ ≤ _ := mul_le_mul_right (eLpNorm_eLpNorm_swap_le hF hsr) C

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
  classical
  have : Fact (1 ≤ min p r) := ⟨le_min Fact.out Fact.out⟩
  have hseq (x : ι → E) : eLpNorm x p Measure.count ≤
      eLpNorm x (min p r) Measure.count := by
    rw [eLpNorm_count_eq_enorm_toLp, eLpNorm_count_eq_enorm_toLp,
      ← ofReal_norm, ← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    simpa only [WithLp.ofLp_toLp] using PiLp.norm_toLp_ofLp_le_of_le
      (WithLp.toLp (min p r) x) (ne_of_gt (zero_lt_one.trans_le Fact.out)) (min_le_left p r)
  obtain ⟨A, _, hσ, hA⟩ := Lp.exists_sigmaFinite_restrict_sum_smul_eq (𝕜 := 𝕜) f hr
  have := hσ
  have hcoord (i : ι) : eLpNorm (fun t ↦ f i t) r (μ.restrict A) = ‖f i‖ₑ := by
    simpa using hA (Pi.single i 1)
  have htransfer := eLpNorm_eLpNorm_sum_smul_le_of_type_bound
    (μ := μ.restrict A) (f := fun i t ↦ f i t) hξ
    (fun x ↦ (h x).trans (mul_le_mul_right (hseq x) C))
    (fun i ↦ (Lp.aestronglyMeasurable (f i)).mono_measure Measure.restrict_le_self)
    (min_le_right p r) hrs
  simp_rw [hA, hcoord] at htransfer
  have hm : AEStronglyMeasurable (fun ω ↦ ∑ i, ξ i ω • f i) P :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (hξ i).smul_const (f i)
  simpa only [eLpNorm_eNorm _ hm, eLpNorm_eNorm _ .of_discrete] using htransfer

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
  classical
  have : Fact (1 ≤ max q r) := ⟨(Fact.out : 1 ≤ q).trans (le_max_left q r)⟩
  have hseq (x : ι → E) : eLpNorm x (max q r) Measure.count ≤
      eLpNorm x q Measure.count := by
    rw [eLpNorm_count_eq_enorm_toLp, eLpNorm_count_eq_enorm_toLp,
      ← ofReal_norm, ← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    simpa only [WithLp.ofLp_toLp] using PiLp.norm_toLp_ofLp_le_of_le
      (WithLp.toLp q x) (ne_of_gt (zero_lt_one.trans_le Fact.out)) (le_max_left q r)
  obtain ⟨A, _, hσ, hA⟩ := Lp.exists_sigmaFinite_restrict_sum_smul_eq (𝕜 := 𝕜) f hr
  have := hσ
  have hcoord (i : ι) : eLpNorm (fun t ↦ f i t) r (μ.restrict A) = ‖f i‖ₑ := by
    simpa using hA (Pi.single i 1)
  have htransfer := eLpNorm_count_eLpNorm_le_of_cotype_bound
    (μ := μ.restrict A) (f := fun i t ↦ f i t) hξ
    (fun x ↦ (hseq x).trans (h x))
    (fun i ↦ (Lp.aestronglyMeasurable (f i)).mono_measure Measure.restrict_le_self)
    hsr (le_max_right q r)
  simp_rw [hA, hcoord] at htransfer
  have hm : AEStronglyMeasurable (fun ω ↦ ∑ i, ξ i ω • f i) P :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (hξ i).smul_const (f i)
  simpa only [eLpNorm_eNorm _ hm, eLpNorm_eNorm _ .of_discrete] using htransfer

section Rademacher

variable [NormedSpace ℝ E] [Fact (1 ≤ r)] {K : ℝ≥0}

/-- Real-sign second-moment type passes to `Lʳ` with the same constant for
`1 ≤ r ≤ 2`, with sequence exponent `min p r`. The measure is arbitrary and
the fibre need not be complete. -/
theorem HasType.lp [Fact (1 ≤ p)] (h : HasType E p K) (hr : r ≤ 2) :
    HasType (Lp E r μ) (min p r) K := by
  classical
  have : Fact (1 ≤ min p r) := ⟨le_min Fact.out Fact.out⟩
  apply hasType_iff.mpr
  intro n f
  have hb := eLpNorm_sum_smul_lp_le_of_type_bound (p := p)
    (P := Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)
    (ξ := fun i z ↦ z i) (s := ENNReal.ofReal 2) (C := (K : ℝ≥0∞))
    (fun i ↦ (measurable_pi_apply i).aestronglyMeasurable)
    (fun x ↦ ?_) f (ne_top_of_le_ne_top (by norm_num) hr) (by simpa using hr)
  · rw [eLpNorm_sum_smul_pi_rademacherMeasure_eq two_pos, rademacherMoment_two,
      eLpNorm_count_eq_enorm_toLp] at hb
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul K.coe_nonneg] at hb
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hb
  · rw [eLpNorm_sum_smul_pi_rademacherMeasure_eq two_pos, rademacherMoment_two,
      eLpNorm_count_eq_enorm_toLp]
    simpa only [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ofReal_norm] using ENNReal.ofReal_le_ofReal (h.rademacherSecondMoment_le x)

/-- Real-sign second-moment cotype passes to `Lʳ` with the same constant for
`2 ≤ r < ∞`, with sequence exponent `max q r`, including `q = ∞`. The measure
is arbitrary and the fibre need not be complete. -/
theorem HasCotype.lp [Fact (1 ≤ q)] (h : HasCotype E q K) (hr : r ≠ ∞) (h2r : 2 ≤ r) :
    HasCotype (Lp E r μ) (max q r) K := by
  classical
  have : Fact (1 ≤ max q r) := ⟨(Fact.out : 1 ≤ q).trans (le_max_left q r)⟩
  apply hasCotype_iff.mpr
  intro n f
  have hb := eLpNorm_lp_le_of_cotype_bound (q := q)
    (P := Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)
    (ξ := fun i z ↦ z i) (s := ENNReal.ofReal 2) (C := (K : ℝ≥0∞))
    (fun i ↦ (measurable_pi_apply i).aestronglyMeasurable)
    (fun x ↦ ?_) f hr (by simpa using h2r)
  · rw [eLpNorm_sum_smul_pi_rademacherMeasure_eq two_pos, rademacherMoment_two,
      eLpNorm_count_eq_enorm_toLp] at hb
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul K.coe_nonneg] at hb
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg K.coe_nonneg (rademacherSecondMoment_nonneg f))).mp hb
  · rw [eLpNorm_sum_smul_pi_rademacherMeasure_eq two_pos, rademacherMoment_two,
      eLpNorm_count_eq_enorm_toLp]
    simpa only [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ofReal_norm] using ENNReal.ofReal_le_ofReal (h.norm_toLp_le x)

end Rademacher

end TauCeti
