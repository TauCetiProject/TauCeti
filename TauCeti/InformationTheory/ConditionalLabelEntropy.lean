/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.Probability.Kernel.CondDistrib
import TauCeti.Probability.Kernel.Sub

/-!
# Conditional entropy of standard-Borel labels

For labels with possibly uncountably many values, such as the subordinate partitions of a
homogeneous flow, the conditional entropy of a label `a : X → Y` given a label `b : X → Z` is
defined through the conditional distribution `ProbabilityTheory.condDistrib a b μ`, a kernel from
`Z` to `Y` (`Y` standard Borel): the information of the atom of `a` containing `x` under the
conditional probability given `b x` is integrated over `x`.

* `TauCeti.atomInformation p` is the information `-log p` of an event of probability `p`, with
  value `∞` at `p = 0`: a zero-probability atom is not assigned zero information.
* `TauCeti.conditionalLabelEntropy μ a b` is
  `∫⁻ x, atomInformation (condDistrib a b μ (b x) {a x}) ∂μ`, in `[0, ∞]`.

## Main results

* `TauCeti.atomInformation_zero`, `TauCeti.atomInformation_one`, `TauCeti.atomInformation_half`:
  the values `∞`, `0` and `log 2`.
* `TauCeti.atomInformation_mul`: information is additive on products of probabilities.
* `TauCeti.atomInformation_antitone`, `TauCeti.atomInformation_le_atomInformation`: information
  decreases as the probability increases.
* `TauCeti.atomInformation_pow` gives the information of a natural power of a weight.
* `TauCeti.atomInformation_antitone`: information decreases as the probability increases.
* `TauCeti.tendsto_atomInformation_div_atTop_zero`: the information of an event of positive
  probability, divided by `n`, tends to `0`.
* `TauCeti.continuous_atomInformation_ofReal`: `p ↦ -log p` (with value `∞` for `p ≤ 0`) is
  continuous from `ℝ` to `ℝ≥0∞`.
* `TauCeti.ofReal_mul_atomInformation_ofReal`: `p * I(p) = negMulLog p` for `p ≥ 0`.
* `TauCeti.toReal_atomInformation` converts the information of any probability to a real number.
* `TauCeti.toReal_atomInformation_measure`: on a probability space, the real part of
  `I(μ s)` is `-log μ(s)`.
* `TauCeti.conditionalLabelEntropy_eq_of_ae_eq`: the value is unchanged when the conditional
  distribution is replaced by a kernel agreeing with it almost everywhere for the law of `b`.
* `TauCeti.conditionalLabelEntropy_comp_self`, `TauCeti.conditionalLabelEntropy_self`: a
  measurable function of a label, in particular the label itself, conditioned on that label gives
  zero.
* `TauCeti.conditionalLabelEntropy_const_right`: conditioning on a constant label integrates the
  information of the atoms of `a` under `μ`.

## References

* G. A. Margulis and G. M. Tomanov, Invariant measures for actions of unipotent groups over local
  fields on homogeneous spaces, Invent. Math. 116 (1994), 347–392, §9.3, pp. 381–383,
  doi:10.1007/BF01231565.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace TauCeti

/-- The information `-log p` of an event of probability `p`, with value `∞` at `p = 0`. -/
noncomputable def atomInformation (p : ℝ≥0∞) : ℝ≥0∞ :=
  if p = 0 then ∞ else ENNReal.ofReal (-log p.toReal)

theorem atomInformation_def (p : ℝ≥0∞) :
    atomInformation p = if p = 0 then ∞ else ENNReal.ofReal (-log p.toReal) :=
  (rfl)

/-- A zero-probability event has infinite information. -/
@[simp]
theorem atomInformation_zero : atomInformation 0 = ∞ := by
  simp [atomInformation_def]

/-- A sure event has zero information. -/
@[simp]
theorem atomInformation_one : atomInformation 1 = 0 := by
  simp [atomInformation_def]

/-- An event of probability `1/2` has information `log 2`. -/
theorem atomInformation_half : atomInformation 2⁻¹ = ENNReal.ofReal (log 2) := by
  simp [atomInformation_def, log_inv]

/-- An event of positive probability has information `-log p`. -/
theorem atomInformation_of_ne_zero {p : ℝ≥0∞} (hp : p ≠ 0) :
    atomInformation p = ENNReal.ofReal (-log p.toReal) := by
  simp [atomInformation_def, hp]

/-- The information is infinite exactly at probability zero. -/
@[simp]
theorem atomInformation_eq_top_iff {p : ℝ≥0∞} : atomInformation p = ∞ ↔ p = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ atomInformation_zero⟩
  by_contra h0
  simp [atomInformation_of_ne_zero h0] at h

/-- The information of a positive real probability `p` is `-log p`. -/
theorem atomInformation_ofReal_of_pos {p : ℝ} (hp : 0 < p) :
    atomInformation (ENNReal.ofReal p) = ENNReal.ofReal (-log p) := by
  rw [atomInformation_of_ne_zero (ENNReal.ofReal_pos.2 hp).ne', ENNReal.toReal_ofReal hp.le]

/-- The information of a nonpositive real probability is `∞`. -/
theorem atomInformation_ofReal_of_nonpos {p : ℝ} (hp : p ≤ 0) :
    atomInformation (ENNReal.ofReal p) = ∞ := by
  rw [ENNReal.ofReal_of_nonpos hp, atomInformation_zero]

/-- **Information is additive.** The information of the product of two probabilities is the sum
of their informations; both sides are `∞` when either probability is zero. -/
theorem atomInformation_mul {p q : ℝ≥0∞} (hp : p ≤ 1) (hq : q ≤ 1) :
    atomInformation (p * q) = atomInformation p + atomInformation q := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp0 (ne_top_of_le_ne_top ENNReal.one_ne_top hp)
  have hq' : 0 < q.toReal := ENNReal.toReal_pos hq0 (ne_top_of_le_ne_top ENNReal.one_ne_top hq)
  have hp1 : p.toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hp)
  have hq1 : q.toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hq)
  rw [atomInformation_of_ne_zero (mul_ne_zero hp0 hq0), atomInformation_of_ne_zero hp0,
    atomInformation_of_ne_zero hq0, ENNReal.toReal_mul, log_mul hp'.ne' hq'.ne', neg_add,
    ENNReal.ofReal_add (neg_nonneg.2 (log_nonpos hp'.le hp1))
      (neg_nonneg.2 (log_nonpos hq'.le hq1))]

/-- The information of an event decreases as its probability increases. -/
@[gcongr]
theorem atomInformation_le_atomInformation {p q : ℝ≥0∞} (hpq : p ≤ q) :
    atomInformation q ≤ atomInformation p := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  have hq0 : q ≠ 0 := (pos_of_ne_zero hp |>.trans_le hpq).ne'
  rcases le_or_gt q 1 with hq | hq
  · have hqt : q ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hq
    rw [atomInformation_of_ne_zero hp, atomInformation_of_ne_zero hq0]
    exact ENNReal.ofReal_le_ofReal (neg_le_neg (log_le_log
      (ENNReal.toReal_pos hp (ne_top_of_le_ne_top hqt hpq)) (ENNReal.toReal_mono hqt hpq)))
  · -- A weight above `1` carries no information: `-log` of it is nonpositive (or `0` at `∞`).
    rw [atomInformation_of_ne_zero hq0]
    rcases eq_or_ne q ∞ with rfl | hqt
    · simp
    · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.2 (log_nonneg ?_))]
      · exact zero_le
      · simpa using ENNReal.toReal_mono hqt hq.le

/-- Information is an antitone function of the probability. -/
theorem atomInformation_antitone : Antitone atomInformation :=
  fun _ _ ↦ atomInformation_le_atomInformation

/-- Raising an atom weight to a natural power multiplies its information by that power. -/
@[simp]
theorem atomInformation_pow (q : ℝ≥0∞) (n : ℕ) :
    atomInformation (q ^ n) = atomInformation q * n := by
  by_cases hq : q = 0
  · subst q
    cases n with
    | zero => simp
    | succ n =>
      rw [zero_pow (Nat.succ_ne_zero n), atomInformation_zero, ENNReal.top_mul (by positivity)]
  rw [atomInformation_of_ne_zero (pow_ne_zero n hq), atomInformation_of_ne_zero hq,
    mul_comm _ (n : ℝ≥0∞)]
  simpa using ENNReal.ofReal_mul (q := -log q.toReal) (Nat.cast_nonneg n)

/-- The information `atomInformation` is a measurable function of the probability. -/
@[fun_prop]
theorem measurable_atomInformation : Measurable atomInformation :=
  Measurable.ite (measurableSet_singleton 0) measurable_const
    (ENNReal.measurable_ofReal.comp (measurable_log.comp ENNReal.measurable_toReal).neg)

/-- Information decreases as the probability increases. -/
theorem atomInformation_antitone : Antitone atomInformation := by
  intro p q hpq
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [atomInformation_zero]
  have hq0 : q ≠ 0 := (pos_of_ne_zero hp0 |>.trans_le hpq).ne'
  rcases eq_or_ne q ∞ with rfl | hqtop
  · simp [atomInformation_of_ne_zero hq0]
  rw [atomInformation_of_ne_zero hp0, atomInformation_of_ne_zero hq0]
  exact ENNReal.ofReal_le_ofReal (neg_le_neg (log_le_log (ENNReal.toReal_pos hp0
    (ne_top_of_le_ne_top hqtop hpq)) (ENNReal.toReal_mono hqtop hpq)))

/-- An event of probability at most `exp (-t)` has information at least `t`. -/
theorem ofReal_le_atomInformation {p : ℝ≥0∞} {t : ℝ} (h : p ≤ ENNReal.ofReal (exp (-t))) :
    ENNReal.ofReal t ≤ atomInformation p := by
  refine le_of_eq_of_le ?_ (atomInformation_antitone h)
  rw [atomInformation_ofReal_of_pos (exp_pos _), log_exp, neg_neg]

open Filter Topology in
/-- The information of an event of positive probability, divided by `n`, tends to `0`. -/
theorem tendsto_atomInformation_div_atTop_zero {p : ℝ≥0∞} (hp : p ≠ 0) :
    Tendsto (fun n : ℕ ↦ atomInformation p / n) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero
    (Or.inr (atomInformation_eq_top_iff.not.2 hp))

open Filter Topology in
/-- The information `-log p` of a real probability `p`, with value `∞` for `p ≤ 0`, is continuous
from `ℝ` to `ℝ≥0∞`. -/
theorem continuous_atomInformation_ofReal :
    Continuous fun p : ℝ ↦ atomInformation (ENNReal.ofReal p) := by
  refine continuous_iff_continuousAt.2 fun p ↦ ?_
  rcases lt_or_ge 0 p with hp | hp
  · have hev : (fun q : ℝ ↦ ENNReal.ofReal (-log q)) =ᶠ[𝓝 p]
        fun q ↦ atomInformation (ENNReal.ofReal q) :=
      (lt_mem_nhds hp).mono fun q hq ↦ (atomInformation_ofReal_of_pos hq).symm
    refine ContinuousAt.congr ?_ hev
    exact ENNReal.continuous_ofReal.continuousAt.comp
      (continuousAt_log hp.ne').neg
  · rw [ContinuousAt, atomInformation_ofReal_of_nonpos hp, ENNReal.tendsto_nhds_top_iff_nat]
    intro n
    filter_upwards [gt_mem_nhds (hp.trans_lt (exp_pos (-(n : ℝ))))] with q hq
    rcases le_or_gt q 0 with hq0 | hq0
    · rw [atomInformation_ofReal_of_nonpos hq0]
      exact ENNReal.natCast_lt_top n
    · rw [atomInformation_ofReal_of_pos hq0, ← ENNReal.ofReal_natCast,
        ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Nat.cast_nonneg n)]
      rw [← log_lt_iff_lt_exp hq0] at hq
      linarith

open Filter Topology in
/-- Atom information is continuous, including at mass zero.
It vanishes on the interval from one to infinity. -/
theorem continuous_atomInformation : Continuous atomInformation := by
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  by_cases hp : p = ∞
  · subst p
    have hc : ContinuousAt (fun _ : ℝ≥0∞ ↦ (0 : ℝ≥0∞)) ∞ := continuousAt_const
    apply hc.congr
    filter_upwards [lt_mem_nhds ENNReal.one_lt_top] with q hq
    rw [atomInformation_of_ne_zero (zero_lt_one.trans hq).ne']
    by_cases htop : q = ∞
    · simp [htop]
    have h : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono htop hq.le
    exact (ENNReal.ofReal_of_nonpos (neg_nonpos.mpr (Real.log_nonneg h))).symm
  apply (continuous_atomInformation_ofReal.continuousAt.comp (ENNReal.continuousAt_toReal hp)).congr
  filter_upwards [gt_mem_nhds (lt_top_iff_ne_top.mpr hp)] with q hq
  exact congrArg atomInformation (ENNReal.ofReal_toReal hq.ne)

/-- For `p ≥ 0`, `p` times the information of `p` is `negMulLog p`. -/
theorem ofReal_mul_atomInformation_ofReal {p : ℝ} (hp : 0 ≤ p) :
    ENNReal.ofReal p * atomInformation (ENNReal.ofReal p) = ENNReal.ofReal (negMulLog p) := by
  rcases hp.eq_or_lt with rfl | hp
  · simp
  rw [atomInformation_ofReal_of_pos hp, Real.ofReal_negMulLog hp.le]

/-- For a probability `p`, the real part of its information is `-log p`. Both sides are zero
when `p = 0`. -/
theorem toReal_atomInformation {p : ℝ≥0∞} (hp1 : p ≤ 1) :
    (atomInformation p).toReal = -Real.log p.toReal := by
  by_cases hp : p = 0
  · simp [hp]
  rw [atomInformation_of_ne_zero hp]
  apply ENNReal.toReal_ofReal
  apply neg_nonneg.mpr
  apply Real.log_nonpos ENNReal.toReal_nonneg
  exact (ENNReal.toReal_mono ENNReal.one_ne_top hp1).trans_eq ENNReal.toReal_one

/-- On a probability space, the real part of the information `atomInformation (μ s)` is
`-log μ(s)`, also for `μ s = 0`, where both sides are `0`. -/
theorem toReal_atomInformation_measure {X : Type*} {mX : MeasurableSpace X} {μ : Measure X}
    [IsProbabilityMeasure μ] (s : Set X) :
    (atomInformation (μ s)).toReal = -log (μ.real s) := by
  rw [toReal_atomInformation prob_le_one, measureReal_def]

variable {X Y Z : Type*} {mX : MeasurableSpace X} [MeasurableSpace Y] [StandardBorelSpace Y]
  [Nonempty Y] [MeasurableSpace Z] {μ : Measure X} [IsFiniteMeasure μ]

/-- The conditional entropy of the label `a` given the label `b`: the integral over `x` of the
information of the atom `{a x}` under the conditional distribution of `a` given `b = b x`. A
zero-probability atom contributes `∞`. -/
noncomputable def conditionalLabelEntropy (μ : Measure X) [IsFiniteMeasure μ] (a : X → Y)
    (b : X → Z) : ℝ≥0∞ :=
  ∫⁻ x, atomInformation (condDistrib a b μ (b x) {a x}) ∂μ

theorem conditionalLabelEntropy_def (a : X → Y) (b : X → Z) :
    conditionalLabelEntropy μ a b = ∫⁻ x, atomInformation (condDistrib a b μ (b x) {a x}) ∂μ :=
  (rfl)

/-- Every pair of labels on the empty space has zero conditional entropy. -/
@[simp] theorem conditionalLabelEntropy_of_isEmpty [IsEmpty X] (a : X → Y) (b : X → Z) :
    conditionalLabelEntropy μ a b = 0 := by
  simp [conditionalLabelEntropy_def, Measure.eq_zero_of_isEmpty μ]

/-- The information of the atom `{a x}` under the conditional distribution of `a` given `b = b x`,
the integrand of `conditionalLabelEntropy`, is almost everywhere measurable in `x`. -/
theorem aemeasurable_atomInformation_condDistrib {a : X → Y} {b : X → Z}
    (ha : AEMeasurable a μ) (hb : AEMeasurable b μ) :
    AEMeasurable (fun x ↦ atomInformation (condDistrib a b μ (b x) {a x})) μ := by
  simpa only [Kernel.comap_apply, Function.comp_def] using (measurable_atomInformation.comp
    (((condDistrib a b μ).comap Prod.fst measurable_fst).measurable_apply_singleton
      measurable_snd)).comp_aemeasurable (hb.prodMk ha)

/-- **Independence of the kernel.** Replacing the conditional distribution by a kernel that agrees
with it almost everywhere for the law of `b` does not change the conditional entropy. -/
theorem conditionalLabelEntropy_eq_of_ae_eq {a : X → Y} {b : X → Z} (hb : AEMeasurable b μ)
    {κ : Kernel Z Y} (hκ : κ =ᵐ[μ.map b] condDistrib a b μ) :
    conditionalLabelEntropy μ a b = ∫⁻ x, atomInformation (κ (b x) {a x}) ∂μ := by
  refine lintegral_congr_ae ?_
  filter_upwards [ae_of_ae_map hb hκ] with x hx
  rw [hx]

/-- **Conditioning on a function of the label.** A measurable function of `b` has conditional
entropy zero given `b`: given `b x`, the atom `{f (b x)}` is sure. -/
theorem conditionalLabelEntropy_comp_self {b : X → Z} (hb : AEMeasurable b μ) {f : Z → Y}
    (hf : Measurable f) : conditionalLabelEntropy μ (f ∘ b) b = 0 := by
  rw [conditionalLabelEntropy_eq_of_ae_eq hb (condDistrib_comp_self hb hf).symm]
  simp [Kernel.deterministic_apply, Measure.dirac_apply_of_mem (Set.mem_singleton _)]

/-- **Conditioning on itself.** A measurable label conditioned on itself has conditional entropy
zero: given `a x`, the atom `{a x}` is sure. -/
theorem conditionalLabelEntropy_self {a : X → Y} (ha : AEMeasurable a μ) :
    conditionalLabelEntropy μ a a = 0 :=
  conditionalLabelEntropy_comp_self (f := id) ha measurable_id

/-- **Conditioning on a constant.** Under a probability measure, conditioning an almost
everywhere measurable label on a constant label integrates the information of its atoms under
`μ`. -/
theorem conditionalLabelEntropy_const_right [IsProbabilityMeasure μ] [MeasurableSingletonClass Z]
    {a : X → Y} (ha : AEMeasurable a μ) (z : Z) :
    conditionalLabelEntropy μ a (fun _ ↦ z) = ∫⁻ x, atomInformation (μ (a ⁻¹' {a x})) ∂μ := by
  refine lintegral_congr fun x ↦ ?_
  simp [condDistrib_const_right_apply ha z,
    Measure.map_apply_of_aemeasurable ha (measurableSet_singleton _)]

end TauCeti
