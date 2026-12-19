/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.TypeCotype
public import TauCeti.MeasureTheory.Function.Lp.Basic
public import TauCeti.MeasureTheory.Function.Lp.PiLp
public import TauCeti.Probability.Distributions.Rademacher.Realization
import TauCeti.MeasureTheory.Function.Lp.MixedNorm.Interchange
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable

/-!
# Type and cotype estimates in Bochner spaces

Finite random-sum estimates pass from a normed space to its Bochner spaces by
Minkowski's inequality. For type, the sequence exponent is at most the Bochner
exponent, which is at most the random moment. For cotype both inequalities reverse.
The constant is preserved. The coefficients may have any joint law; independence
and symmetry are not needed for this transfer.

For `1 ≤ r < ∞`, the Bochner estimates have sequence exponents `min p r` for
type and `max q r` for cotype. The spatial measure is arbitrary and completeness
is not assumed. `hasType_iff_eLpNorm` and `hasCotype_iff_eLpNorm` restate
real-sign second-moment type and cotype with extended seminorms of real Rademacher
sums, and `HasType.lp` and `HasCotype.lp` specialize the estimates to them.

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
  have := hσ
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
  have := hσ
  rw [← hsum, ← hcoord]
  exact eLpNorm_count_eLpNorm_le_of_cotype_bound hξ
    (fun x ↦ (eLpNorm_count_le_of_exponent_le (le_max_left q r) x).trans (h x))
    (fun i ↦ (Lp.aestronglyMeasurable (f i)).mono_measure Measure.restrict_le_self)
    hsr (le_max_right q r)

section Rademacher

variable [NormedSpace ℝ E] {K : ℝ≥0}

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- The second moment of a sum with independent real Rademacher coefficients is the
finite-average Rademacher second moment. -/
theorem eLpNorm_two_sum_smul_pi_rademacherMeasure_eq [DecidableEq ι] (x : ι → E) :
    eLpNorm (fun z : ι → ℝ ↦ ∑ i, z i • x i) 2
      (Measure.pi fun _ : ι ↦ TauCeti.Probability.rademacherMeasure) =
        ENNReal.ofReal (rademacherSecondMoment x) := by
  simpa [rademacherMoment_two] using eLpNorm_sum_smul_pi_rademacherMeasure_eq two_pos x

/-- Real-sign second-moment type, written as an estimate between extended seminorms of
real Rademacher sums and of counting-measure sequences. -/
theorem hasType_iff_eLpNorm [Fact (1 ≤ p)] :
    HasType E p K ↔ ∀ (n : ℕ) (x : Fin n → E),
      eLpNorm (fun z : Fin n → ℝ ↦ ∑ i, z i • x i) 2
        (Measure.pi fun _ ↦ TauCeti.Probability.rademacherMeasure) ≤
          K * eLpNorm x p Measure.count := by
  refine hasType_iff.trans <| forall₂_congr fun n x ↦ ?_
  rw [eLpNorm_two_sum_smul_pi_rademacherMeasure_eq, eLpNorm_count_eq_enorm_toLp,
    ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg,
    ENNReal.ofReal_le_ofReal_iff (by positivity)]

/-- Real-sign second-moment cotype, written as an estimate between extended seminorms of
counting-measure sequences and of real Rademacher sums. -/
theorem hasCotype_iff_eLpNorm [Fact (1 ≤ q)] :
    HasCotype E q K ↔ ∀ (n : ℕ) (x : Fin n → E),
      eLpNorm x q Measure.count ≤ K * eLpNorm (fun z : Fin n → ℝ ↦ ∑ i, z i • x i) 2
        (Measure.pi fun _ ↦ TauCeti.Probability.rademacherMeasure) := by
  refine hasCotype_iff.trans <| forall₂_congr fun n x ↦ ?_
  rw [eLpNorm_two_sum_smul_pi_rademacherMeasure_eq, eLpNorm_count_eq_enorm_toLp,
    ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg K.coe_nonneg (rademacherSecondMoment_nonneg x))]

variable [Fact (1 ≤ r)]

/-- Real-sign second-moment type passes to `Lʳ` with the same constant for
`1 ≤ r ≤ 2`, with sequence exponent `min p r`. The measure is arbitrary and
the fibre need not be complete. -/
theorem HasType.lp [Fact (1 ≤ p)] (h : HasType E p K) (hr : r ≤ 2) :
    HasType (Lp E r μ) (min p r) K := by
  have : Fact (1 ≤ min p r) := ⟨le_min Fact.out Fact.out⟩
  rw [hasType_iff_eLpNorm] at h ⊢
  exact fun n f ↦ eLpNorm_sum_smul_lp_le_of_type_bound
    (fun i ↦ (measurable_pi_apply i).aestronglyMeasurable) (h n) f
    (ne_top_of_le_ne_top (by norm_num) hr) hr

/-- Real-sign second-moment cotype passes to `Lʳ` with the same constant for
`2 ≤ r < ∞`, with sequence exponent `max q r`, including `q = ∞`. The measure
is arbitrary and the fibre need not be complete. -/
theorem HasCotype.lp [Fact (1 ≤ q)] (h : HasCotype E q K) (hr : r ≠ ∞) (h2r : 2 ≤ r) :
    HasCotype (Lp E r μ) (max q r) K := by
  have : Fact (1 ≤ max q r) := ⟨(Fact.out : 1 ≤ q).trans (le_max_left q r)⟩
  rw [hasCotype_iff_eLpNorm] at h ⊢
  exact fun n f ↦ eLpNorm_lp_le_of_cotype_bound
    (fun i ↦ (measurable_pi_apply i).aestronglyMeasurable) (h n) f hr h2r

end Rademacher

end TauCeti
