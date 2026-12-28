/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.PiLp.QiuIterate.Basic
public import TauCeti.Analysis.Normed.Module.RademacherSum.Bochner
public import TauCeti.Analysis.Normed.Module.RademacherSum.Kahane
public import Mathlib.Analysis.Normed.Lp.lpSpace
import TauCeti.MeasureTheory.Function.Lp.MixedNorm.DirectSum
import TauCeti.Data.ENNReal.Mul
import TauCeti.MeasureTheory.Function.Lp.PiLp

/-!
# Uniform type and cotype of iterated mixed norms

For finite norm exponents `p, q ≥ 1`, the iterates of a real inner-product space under
`X ↦ ℓ^p_2(ℓ^q_2(X))` have type `min 2 (min p q)` and
cotype `max 2 (max p q)`, with constants independent of the number of iterations.
The same bounds hold for their ℓʳ sum whenever `r` lies between these exponents.
In particular they hold for the ℓᵖ sum of all the iterates.

Finite random-sum bounds are first transferred at a fixed random moment through
every spatial norm. The Kahane inequality is used once, at the inner-product
fibre, and monotonicity converts the final moment to the second moment. Thus
no constant is accumulated at the successive mixed-norm layers.

## References

* Y. Qiu, *On the UMD constants for a class of iterated L^p(L^q) spaces*,
  J. Funct. Anal. 263 (2012), 2409–2429, Theorem 3.10.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Theorem 4.3.17.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.QiuIterate

section Transfer

variable {ι Ω 𝕜 E : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [MeasurableSpace Ω] [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {P : Measure Ω} [SFinite P] {p q a b : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  {C : ℝ≥0∞} {ξ : ι → Ω → 𝕜}

/-- A fibre type estimate at a fixed random moment passes through every iteration,
with the same constant, when both spatial exponents lie between its two exponents. -/
theorem eLpNorm_sum_smul_le_of_type_bound (hξ : ∀ i, AEStronglyMeasurable (ξ i) P)
    (h : ∀ x : ι → E, eLpNorm (fun ω ↦ ∑ i, ξ i ω • x i) b P ≤
      C * eLpNorm x a Measure.count)
    (hap : a ≤ p) (haq : a ≤ q) (hpb : p ≤ b) (hqb : q ≤ b)
    (n : ℕ) (f : ι → QiuIterate p q E n) :
    eLpNorm (fun ω ↦ ∑ i, ξ i ω • f i) b P ≤ C * eLpNorm f a Measure.count := by
  induction n with
  | zero => exact h f
  | succ n ih =>
    apply eLpNorm_sum_smul_piLp_le_of_type_bound hξ (E := fun _ : Fin 2 ↦
      PiLp q (fun _ : Fin 2 ↦ QiuIterate p q E n)) _ f hap hpb
    intro _ x
    exact eLpNorm_sum_smul_piLp_le_of_type_bound hξ
      (E := fun _ : Fin 2 ↦ QiuIterate p q E n) (fun _ ↦ ih) x haq hqb

/-- A fibre cotype estimate at a fixed random moment passes through every iteration,
with the same constant, when both spatial exponents lie between its two exponents. -/
theorem eLpNorm_le_of_cotype_bound (hξ : ∀ i, AEStronglyMeasurable (ξ i) P)
    (h : ∀ x : ι → E, eLpNorm x b Measure.count ≤
      C * eLpNorm (fun ω ↦ ∑ i, ξ i ω • x i) a P)
    (hap : a ≤ p) (haq : a ≤ q) (hpb : p ≤ b) (hqb : q ≤ b)
    (n : ℕ) (f : ι → QiuIterate p q E n) :
    eLpNorm f b Measure.count ≤ C * eLpNorm (fun ω ↦ ∑ i, ξ i ω • f i) a P := by
  induction n with
  | zero => exact h f
  | succ n ih =>
    apply eLpNorm_piLp_le_of_cotype_bound hξ (E := fun _ : Fin 2 ↦
      PiLp q (fun _ : Fin 2 ↦ QiuIterate p q E n)) _ f hap hpb
    intro _ x
    exact eLpNorm_piLp_le_of_cotype_bound hξ
      (E := fun _ : Fin 2 ↦ QiuIterate p q E n) (fun _ ↦ ih) x haq hqb

end Transfer

section InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {p q : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- The ℓʳ sum of the mixed-norm iterates of an inner-product space has type `min 2 (min p q)`,
with a constant independent of the iteration depths, when `r` is between the smallest
and largest of `2`, `p` and `q`. -/
theorem hasType_lp {r : ℝ≥0∞} [Fact (1 ≤ r)] (hp : p ≠ ∞) (hq : q ≠ ∞)
    (hr₁ : min 2 (min p q) ≤ r) (hr₂ : r ≤ max 2 (max p q)) :
    HasType (lp (fun n : ℕ ↦ QiuIterate p q H n) r) (min 2 (min p q))
      (kahaneConst 2 (max 2 (max p q)).toReal) := by
  let a := min 2 (min p q)
  let b := max 2 (max p q)
  have : Fact (1 ≤ a) := ⟨le_min (by norm_num) (le_min Fact.out Fact.out)⟩
  have : Fact (1 ≤ b) := ⟨le_trans (by norm_num) (le_max_left 2 (max p q))⟩
  have hb : b ≠ ∞ := by simp [b, hp, hq]
  have hfibre (n : ℕ) (x : Fin n → H) :
      eLpNorm (fun z : Fin n → ℝ ↦ ∑ i, z i • x i) b
        (Measure.pi fun _ ↦ TauCeti.Probability.rademacherMeasure) ≤
          kahaneConst 2 b.toReal * eLpNorm x a Measure.count := by
    have hb₀ : 0 < b.toReal := ENNReal.toReal_pos
      (zero_lt_one.trans_le (Fact.out : 1 ≤ b)).ne' hb
    conv_lhs => rw [← ENNReal.ofReal_toReal hb]
    rw [eLpNorm_sum_smul_pi_rademacherMeasure_eq hb₀, eLpNorm_count_eq_enorm_toLp,
      ← ofReal_norm, ENNReal.ofReal_le_coe_mul_ofReal_iff (norm_nonneg _)]
    calc
      _ ≤ kahaneConst 2 b.toReal * rademacherSecondMoment x :=
        rademacherMoment_le_kahaneConst_mul_rademacherSecondMoment hb₀ x
      _ ≤ _ := by
        rw [rademacherSecondMoment_eq_norm_toLp_two ℝ]
        gcongr
        exact PiLp.norm_toLp_ofLp_le_of_le (WithLp.toLp a x)
          (zero_lt_one.trans_le (Fact.out : 1 ≤ a)).ne' (min_le_left 2 (min p q))
  rw [hasType_iff_eLpNorm]
  intro n f
  refine (eLpNorm_le_eLpNorm_of_exponent_le (le_max_left 2 (max p q))).trans ?_
  exact eLpNorm_sum_smul_directSum_le_of_type_bound
    (fun i ↦ (measurable_pi_apply i).aestronglyMeasurable)
    (fun k ↦ eLpNorm_sum_smul_le_of_type_bound
      (fun i ↦ (measurable_pi_apply i).aestronglyMeasurable)
      (hfibre n)
      (by order) (by order) (by order) (by order) k) f hr₁ hr₂

/-- The ℓʳ sum of the mixed-norm iterates of an inner-product space has cotype `max 2 (max p q)`,
with a constant independent of the iteration depths, when `r` is between the smallest
and largest of `2`, `p` and `q`. Infinite spatial exponents are allowed. -/
theorem hasCotype_lp {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hr₁ : min 2 (min p q) ≤ r) (hr₂ : r ≤ max 2 (max p q)) :
    HasCotype (lp (fun n : ℕ ↦ QiuIterate p q H n) r) (max 2 (max p q))
      (kahaneConst (min 2 (min p q)).toReal 2) := by
  let a := min 2 (min p q)
  let b := max 2 (max p q)
  have : Fact (1 ≤ a) := ⟨le_min (by norm_num) (le_min Fact.out Fact.out)⟩
  have : Fact (1 ≤ b) := ⟨le_trans (by norm_num) (le_max_left 2 (max p q))⟩
  have ha : a ≠ ∞ := ne_top_of_le_ne_top (by norm_num) (min_le_left _ _)
  have hfibre (n : ℕ) (x : Fin n → H) :
      eLpNorm x b Measure.count ≤ kahaneConst a.toReal 2 *
        eLpNorm (fun z : Fin n → ℝ ↦ ∑ i, z i • x i) a
          (Measure.pi fun _ ↦ TauCeti.Probability.rademacherMeasure) := by
    have ha₀ : 0 < a.toReal := ENNReal.toReal_pos
      (zero_lt_one.trans_le (Fact.out : 1 ≤ a)).ne' ha
    conv_rhs => arg 2; rw [← ENNReal.ofReal_toReal ha]
    rw [eLpNorm_sum_smul_pi_rademacherMeasure_eq ha₀, eLpNorm_count_eq_enorm_toLp,
      ← ofReal_norm, ENNReal.ofReal_le_coe_mul_ofReal_iff (rademacherMoment_nonneg _ _)]
    calc
      _ ≤ rademacherSecondMoment x := by
        rw [rademacherSecondMoment_eq_norm_toLp_two ℝ]
        exact PiLp.norm_toLp_ofLp_le_of_le (WithLp.toLp 2 x) two_ne_zero (le_max_left 2 (max p q))
      _ ≤ _ := rademacherSecondMoment_le_kahaneConst_mul_rademacherMoment ha₀ x
  rw [hasCotype_iff_eLpNorm]
  intro n f
  refine (eLpNorm_directSum_le_of_cotype_bound
    (fun i ↦ (measurable_pi_apply i).aestronglyMeasurable)
    (fun k ↦ eLpNorm_le_of_cotype_bound
      (fun i ↦ (measurable_pi_apply i).aestronglyMeasurable)
      (hfibre n)
      (by order) (by order) (by order) (by order) k) f hr₁ hr₂).trans ?_
  exact mul_le_mul_right (eLpNorm_le_eLpNorm_of_exponent_le (min_le_left 2 (min p q))) _

/-- Every binary mixed-norm iterate of an inner-product space has type `min 2 (min p q)`,
with the same constant at every depth. -/
theorem hasType (hp : p ≠ ∞) (hq : q ≠ ∞) (n : ℕ) :
    HasType (QiuIterate p q H n) (min 2 (min p q))
      (kahaneConst 2 (max 2 (max p q)).toReal) := by
  let L : QiuIterate p q H n →ₗᵢ[ℝ] lp (fun k : ℕ ↦ QiuIterate p q H k) p :=
    { toLinearMap := lp.lsingle p n
      norm_map' := lp.norm_single (zero_lt_one.trans_le (Fact.out : 1 ≤ p)) n }
  exact (hasType_lp hp hq (by order) (by order)).of_linearIsometry L

/-- Every binary mixed-norm iterate of an inner-product space has cotype `max 2 (max p q)`,
with the same constant at every depth. Infinite spatial exponents are allowed. -/
theorem hasCotype (n : ℕ) :
    HasCotype (QiuIterate p q H n) (max 2 (max p q))
      (kahaneConst (min 2 (min p q)).toReal 2) := by
  let L : QiuIterate p q H n →ₗᵢ[ℝ] lp (fun k : ℕ ↦ QiuIterate p q H k) p :=
    { toLinearMap := lp.lsingle p n
      norm_map' := lp.norm_single (zero_lt_one.trans_le (Fact.out : 1 ≤ p)) n }
  exact (hasCotype_lp (by order) (by order)).of_linearIsometry L

end InnerProduct

end TauCeti.QiuIterate
