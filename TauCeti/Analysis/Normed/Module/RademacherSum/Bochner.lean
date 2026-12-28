/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.TypeCotype
public import TauCeti.MeasureTheory.Function.Lp.MixedNorm.FiniteSum
public import TauCeti.Probability.Distributions.Rademacher.Realization
import TauCeti.Data.ENNReal.Mul
import TauCeti.MeasureTheory.Function.Lp.PiLp

/-!
# Type and cotype estimates in Bochner spaces

Finite random-sum estimates pass from a normed space to its Bochner spaces by
Minkowski's inequality. For type, the sequence exponent is at most the Bochner
exponent, which is at most the random moment. For cotype both inequalities reverse.
The constant is preserved. The general finite-sum transfers are in
`TauCeti.MeasureTheory.Function.Lp.MixedNorm.FiniteSum`.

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

variable {T E : Type*} [MeasurableSpace T] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {μ : Measure T} {p q r : ℝ≥0∞} {K : ℝ≥0}

/-- Real-sign second-moment type, written as an estimate between extended seminorms of
real Rademacher sums and of counting-measure sequences. -/
theorem hasType_iff_eLpNorm [Fact (1 ≤ p)] :
    HasType E p K ↔ ∀ (n : ℕ) (x : Fin n → E),
      eLpNorm (fun z : Fin n → ℝ ↦ ∑ i, z i • x i) 2
        (Measure.pi fun _ ↦ TauCeti.Probability.rademacherMeasure) ≤
          K * eLpNorm x p Measure.count := by
  refine hasType_iff.trans <| forall₂_congr fun n x ↦ ?_
  rw [eLpNorm_two_sum_smul_pi_rademacherMeasure_eq, eLpNorm_count_eq_enorm_toLp,
    ← ofReal_norm, ENNReal.ofReal_le_coe_mul_ofReal_iff (norm_nonneg _)]

/-- Real-sign second-moment cotype, written as an estimate between extended seminorms of
counting-measure sequences and of real Rademacher sums. -/
theorem hasCotype_iff_eLpNorm [Fact (1 ≤ q)] :
    HasCotype E q K ↔ ∀ (n : ℕ) (x : Fin n → E),
      eLpNorm x q Measure.count ≤ K * eLpNorm (fun z : Fin n → ℝ ↦ ∑ i, z i • x i) 2
        (Measure.pi fun _ ↦ TauCeti.Probability.rademacherMeasure) := by
  refine hasCotype_iff.trans <| forall₂_congr fun n x ↦ ?_
  rw [eLpNorm_two_sum_smul_pi_rademacherMeasure_eq, eLpNorm_count_eq_enorm_toLp,
    ← ofReal_norm, ENNReal.ofReal_le_coe_mul_ofReal_iff (rademacherSecondMoment_nonneg x)]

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

end TauCeti
