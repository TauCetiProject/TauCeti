/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import TauCeti.InformationTheory.Channel.Defs
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Channels on finite alphabets

A channel from a finite input alphabet `A` to a finite output alphabet `B` is a matrix
`W : A → B → ℝ` with nonnegative entries whose rows sum to `1`: `W a b` is the probability of
the output `b` when the input is `a`. For a vector `p : A → ℝ` of input probabilities, this
file defines the joint law of input and output, the output law and the information density.

## Main definitions

* `TauCeti.jointMeasure p W`: the measure on `A × B` that is the sum of the Dirac measures at
  the points `(a, b)` with the weights `p a * W a b` (weight `0` if the product is
  negative). If singletons are measurable, these weights are the masses of the singletons.
* `TauCeti.outputLaw p W b = ∑ a, p a * W a b`, the law `q` of the output.
* `TauCeti.informationDensity p W a b = log (W a b / q b)`. If `W a b = 0` or `q b = 0`,
  Mathlib's conventions `x / 0 = 0` and `log 0 = 0` give the value `0`. For nonnegative `p` and
  `W`, neither case occurs where `p a * W a b > 0`. If `p a = 0`, the pair `(a, b)` has weight
  `0` in the joint law, so the value there does not affect the joint law.

## Main statements

* `TauCeti.sum_indicator_le_jointMeasure_real`: the sum of the masses `p a * W a b` over a set
  is at most the joint measure of the set, for every measurable structure on `A` and `B`.
* `TauCeti.jointMeasure_singleton`: with measurable singletons, the joint law gives `(a, b)`
  the mass `ENNReal.ofReal (p a * W a b)`.
* `TauCeti.jointMeasure_real_eq_sum`: with nonnegative masses, the joint measure of a measurable
  set is the sum of the masses over the set.
* `TauCeti.jointMeasure_real_eq_sum_of_measurableSingletonClass`: with measurable singletons, the
  same formula for every set.
* `TauCeti.isProbabilityMeasure_jointMeasure`: for an input law and a channel, the joint law is
  a probability measure.
* `TauCeti.jointMeasure_real_preimage_fst`, `TauCeti.jointMeasure_real_preimage_snd`: the
  marginals of the joint law are the input law and the output law.
* `TauCeti.mul_outputLaw_le_of_log_le_informationDensity`: if `log γ ≤ i(a; b)` and
  `0 < W a b`, then `γ * q b ≤ W a b`.

## References

* Yury Polyanskiy and Yihong Wu, *Information Theory: From Coding to Learning*, prepublication
  version of 16 August 2024.
-/

public section

open MeasureTheory Finset

namespace TauCeti

variable {A B : Type*}

section jointMeasure

variable [Fintype A] [Fintype B] [MeasurableSpace A] [MeasurableSpace B]

/-- The joint law on `A × B` of an input drawn from `p` and the output of the channel `W`:
the point mass at `(a, b)` carries `p a * W a b` (a negative product gives mass `0`). -/
noncomputable def jointMeasure (p : A → ℝ) (W : A → B → ℝ) : Measure (A × B) :=
  ∑ x : A × B, ENNReal.ofReal (p x.1 * W x.1 x.2) • Measure.dirac x

/-- The joint measure of a set, as a sum over the points of `A × B`. -/
theorem jointMeasure_apply (p : A → ℝ) (W : A → B → ℝ) (s : Set (A × B)) :
    jointMeasure p W s = ∑ x : A × B, ENNReal.ofReal (p x.1 * W x.1 x.2) * Measure.dirac x s := by
  simp [jointMeasure]

instance isFiniteMeasure_jointMeasure (p : A → ℝ) (W : A → B → ℝ) :
    IsFiniteMeasure (jointMeasure p W) := by
  have (x : A × B) : IsFiniteMeasure (ENNReal.ofReal (p x.1 * W x.1 x.2) • Measure.dirac x) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  rw [jointMeasure]
  infer_instance

/-- The sum of the masses `p a * W a b` over a set is at most its joint measure. No
measurability of the set and no sign condition is needed. -/
theorem sum_indicator_le_jointMeasure_real (p : A → ℝ) (W : A → B → ℝ) (s : Set (A × B)) :
    ∑ x, s.indicator (fun x => p x.1 * W x.1 x.2) x ≤ (jointMeasure p W).real s := by
  rw [measureReal_def, jointMeasure_apply,
    ENNReal.toReal_sum fun x _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx, Measure.dirac_apply_of_mem hx, mul_one, ENNReal.toReal_ofReal']
    exact le_max_left _ _
  · rw [Set.indicator_of_notMem hx]
    positivity

/-- With measurable singletons, the joint law gives the point `(a, b)` the mass
`p a * W a b` (or `0` if this product is negative). -/
@[simp]
theorem jointMeasure_singleton [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    (p : A → ℝ) (W : A → B → ℝ) (x : A × B) :
    jointMeasure p W {x} = ENNReal.ofReal (p x.1 * W x.1 x.2) := by
  rw [jointMeasure, ← Measure.sum_fintype, Measure.sum_smul_dirac_singleton]

/-- With nonnegative masses, the joint measure of a measurable set is the sum of the masses
`p a * W a b` over the set. -/
theorem jointMeasure_real_eq_sum {p : A → ℝ} {W : A → B → ℝ} (h : ∀ a b, 0 ≤ p a * W a b)
    {s : Set (A × B)} (hs : MeasurableSet s) :
    (jointMeasure p W).real s = ∑ x, s.indicator (fun x => p x.1 * W x.1 x.2) x := by
  rw [measureReal_def, jointMeasure_apply,
    ENNReal.toReal_sum fun x _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)]
  refine sum_congr rfl fun x _ => ?_
  rw [Measure.dirac_apply' x hs]
  by_cases hx : x ∈ s <;> simp [hx, h x.1 x.2]

/-- With measurable singletons and nonnegative masses, the joint measure of every set is the sum
of the masses `p a * W a b` over the set. -/
theorem jointMeasure_real_eq_sum_of_measurableSingletonClass [MeasurableSingletonClass A]
    [MeasurableSingletonClass B] {p : A → ℝ} {W : A → B → ℝ} (h : ∀ a b, 0 ≤ p a * W a b)
    (s : Set (A × B)) :
    (jointMeasure p W).real s = ∑ x, s.indicator (fun x => p x.1 * W x.1 x.2) x :=
  jointMeasure_real_eq_sum h .of_discrete

/-- For an input law `p` and a channel `W`, the joint law is a probability measure. -/
theorem isProbabilityMeasure_jointMeasure {p : A → ℝ} (hp : ∀ a, 0 ≤ p a)
    (hp1 : ∑ a, p a = 1) {W : A → B → ℝ} (hW : IsChannel W) :
    IsProbabilityMeasure (jointMeasure p W) := by
  have hsum : ∑ x : A × B, p x.1 * W x.1 x.2 = 1 := by
    simp [Fintype.sum_prod_type, ← mul_sum, hW.sum_eq_one, hp1]
  rw [jointMeasure, ← Measure.sum_fintype]
  exact HasSum.isProbabilityMeasure_sum_dirac (fun x => mul_nonneg (hp x.1) (hW.nonneg x.1 x.2))
    (hsum ▸ hasSum_fintype _)

end jointMeasure

section outputLaw

variable [Fintype A]

/-- The output law `q b = ∑ a, p a * W a b` of the channel `W` with input law `p`. -/
noncomputable def outputLaw (p : A → ℝ) (W : A → B → ℝ) : B → ℝ :=
  Matrix.vecMul p (Matrix.of W)

/-- The output law at `b`, written out. -/
@[simp]
theorem outputLaw_apply (p : A → ℝ) (W : A → B → ℝ) (b : B) :
    outputLaw p W b = ∑ a, p a * W a b :=
  Matrix.vecMul_apply_eq_sum p (Matrix.of W) b

/-- The output law of nonnegative weights through a nonnegative matrix is nonnegative. -/
theorem outputLaw_nonneg {p : A → ℝ} (hp : ∀ a, 0 ≤ p a) {W : A → B → ℝ}
    (hW : ∀ a b, 0 ≤ W a b) (b : B) : 0 ≤ outputLaw p W b := by
  simpa only [outputLaw_apply, dotProduct] using dotProduct_nonneg_of_nonneg hp fun a => hW a b

/-- The output law has the total mass of the input law when the rows of `W` sum to `1`. -/
theorem sum_outputLaw [Fintype B] (p : A → ℝ) {W : A → B → ℝ} (hW : ∀ a, ∑ b, W a b = 1) :
    ∑ b, outputLaw p W b = ∑ a, p a := by
  simp only [outputLaw_apply]
  rw [sum_comm]
  simp [← mul_sum, hW]

/-- The information density `i(a; b) = log (W a b / q b)`, where `q` is the output law. -/
noncomputable def informationDensity (p : A → ℝ) (W : A → B → ℝ) (a : A) (b : B) : ℝ :=
  Real.log (W a b / outputLaw p W b)

/-- The information density, written out. -/
theorem informationDensity_def (p : A → ℝ) (W : A → B → ℝ) (a : A) (b : B) :
    informationDensity p W a b = Real.log (W a b / outputLaw p W b) :=
  (rfl)

/-- If the information density at `(a, b)` is at least `log γ` and `W a b > 0`, then
`γ * q b ≤ W a b`. No sign condition on `γ` or on `p` is needed, since `Real.log` is even. -/
theorem mul_outputLaw_le_of_log_le_informationDensity {p : A → ℝ} {W : A → B → ℝ} {a : A}
    {b : B} {γ : ℝ} (hW : 0 < W a b) (h : Real.log γ ≤ informationDensity p W a b) :
    γ * outputLaw p W b ≤ W a b := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · simpa using hW.le
  rcases eq_or_ne (outputLaw p W b) 0 with hq | hq
  · rw [hq, mul_zero]
    exact hW.le
  rw [informationDensity_def, ← Real.log_abs γ, ← Real.log_abs (W a b / _),
    Real.log_le_log_iff (abs_pos.2 hγ) (abs_pos.2 (div_ne_zero hW.ne' hq)), abs_div,
    abs_of_pos hW, le_div_iff₀ (abs_pos.2 hq)] at h
  calc γ * outputLaw p W b ≤ |γ * outputLaw p W b| := le_abs_self _
    _ = |γ| * |outputLaw p W b| := abs_mul _ _
    _ ≤ W a b := h

end outputLaw

section marginals

variable [Fintype A] [Fintype B] [MeasurableSpace A] [MeasurableSpace B]

/-- The first marginal of the joint law is the input law. -/
theorem jointMeasure_real_preimage_fst [MeasurableSingletonClass A] {p : A → ℝ}
    (hp : ∀ a, 0 ≤ p a) {W : A → B → ℝ} (hW : IsChannel W) (a : A) :
    (jointMeasure p W).real (Prod.fst ⁻¹' {a}) = p a := by
  classical
  rw [jointMeasure_real_eq_sum (fun a b => mul_nonneg (hp a) (hW.nonneg a b))
    (measurable_fst (measurableSet_singleton a))]
  simp [Set.indicator_apply, Fintype.sum_prod_type, ← mul_sum, hW.sum_eq_one]

/-- The second marginal of the joint law is the output law. -/
theorem jointMeasure_real_preimage_snd [MeasurableSingletonClass B] {p : A → ℝ}
    (hp : ∀ a, 0 ≤ p a) {W : A → B → ℝ} (hW : ∀ a b, 0 ≤ W a b) (b : B) :
    (jointMeasure p W).real (Prod.snd ⁻¹' {b}) = outputLaw p W b := by
  classical
  rw [jointMeasure_real_eq_sum (fun a b => mul_nonneg (hp a) (hW a b))
    (measurable_snd (measurableSet_singleton b))]
  simp [Set.indicator_apply, Fintype.sum_prod_type]

end marginals

end TauCeti
