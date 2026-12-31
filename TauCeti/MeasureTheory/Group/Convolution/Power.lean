/-
Copyright (c) 2026 Tau Ceti Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.MeasureTheory.Group.Convolution.LIntegral

/-!
# Convolution powers of measures

This file defines `MeasureTheory.Measure.mconvolutionPower` and its additive counterpart
`MeasureTheory.Measure.convolutionPower`, using the corresponding convolution operations from
Mathlib. The lemma `mconvolutionPower_succ_of_not_sfinite` records vanishing when the measure is
not s-finite.
Both powers preserve s-finiteness, finiteness, probability, and being zero or a probability measure.
The algebraic laws include
`mconvolutionPower_one`, `mconvolutionPower_add`, `mconvolutionPower_succ'`,
`mconvolutionPower_dirac`, `mconvolutionPower_smul` and `mconvolutionPower_mconv` and their additive
counterparts. The type tag `Additive` carries multiplicative powers to additive ones
(`map_ofMul_mconvolutionPower`). The masses of sets are supermultiplicative along convolution powers
(`mconvolutionPower_apply_mul_mconvolutionPower_apply_le`, `apply_pow_le_mconvolutionPower`), in
particular the masses of points
(`mconvolutionPower_apply_singleton_mul_mconvolutionPower_apply_singleton_le`,
`apply_singleton_pow_le_mconvolutionPower`). Convolution powers are monotone in the measure
(`mconvolutionPower_mono`), and on a commutative monoid the binomial bound
`add_mconvolutionPower_succ_le` compares `(μ + ν)^{∗(n+1)}` with `μ^{∗(n+1)}` plus `n + 1`
times `(μ + ν)^{∗n} ∗ ν`. The file also records measure-theoretic, measurability,
and integration properties of additive powers, the distributivity of convolution over countable sums
(`conv_sum`), the bound of the mass of `Iic t` under a convolution in a canonically ordered monoid
(`conv_Iic_le`), the compatibility with convolution of mixtures of a family that turns addition of
indices into convolution (`bind_mconv_bind`, and `mconvolutionPower_bind_mconvolutionPower` for the
law of a randomly stopped product) and of composition-products with a convolution-additive kernel
(`compProd_conv_compProd`), and the characteristic function of a convolution power
(`charFun_convolutionPower`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory Pointwise

namespace MeasureTheory.Measure

section

variable {α : Type*} [MeasurableSpace α] [Monoid α]

/-- The `n`-fold multiplicative convolution of a measure, starting at the point mass at `1`. -/
@[to_additive convolutionPower
  /-- The `n`-fold additive convolution of a measure, starting at the point mass at `0`. -/]
def mconvolutionPower (μ : Measure α) : ℕ → Measure α
  | 0 => Measure.dirac 1
  | n + 1 => mconvolutionPower μ n ∗ₘ μ

/-- The zeroth multiplicative convolution power is the point mass at `1`. -/
@[to_additive (attr := simp) convolutionPower_zero
  /-- The zeroth additive convolution power is the point mass at `0`. -/]
theorem mconvolutionPower_zero (μ : Measure α) : μ.mconvolutionPower 0 = Measure.dirac 1 := (rfl)

/-- The successor multiplicative convolution power appends one copy of the measure on the right. -/
@[to_additive (attr := simp) convolutionPower_succ
  /-- The successor additive convolution power appends one copy of the measure on the right. -/]
theorem mconvolutionPower_succ (μ : Measure α) (n : ℕ) :
    μ.mconvolutionPower (n + 1) = μ.mconvolutionPower n ∗ₘ μ := (rfl)

/-- The type tag `Additive.ofMul` carries the multiplicative convolution powers of a measure to the
additive convolution powers of its pushforward. Theorems on additive convolution powers thus apply
to products in a monoid, which need not be commutative. -/
theorem map_ofMul_mconvolutionPower (μ : Measure α) (n : ℕ) :
    (μ.mconvolutionPower n).map Additive.ofMul = (μ.map Additive.ofMul).convolutionPower n := by
  -- `Additive α` is `α` with the same σ-algebra, and its addition is the multiplication of `α`. So
  -- `Additive.ofMul` is the identity map, and the two recursions agree by definition.
  have hid (ν : Measure α) : ν.map Additive.ofMul = (show Measure (Additive α) from ν) :=
    Measure.map_id
  rw [hid, hid]
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg (fun ν : Measure (Additive α) ↦ ν ∗ (show Measure (Additive α) from μ)) ih

/-- A successor convolution power vanishes when its measure is not s-finite. -/
@[to_additive convolutionPower_succ_of_not_sfinite
  /-- A successor convolution power vanishes when its measure is not s-finite. -/]
theorem mconvolutionPower_succ_of_not_sfinite {μ : Measure α} (hμ : ¬ SFinite μ)
    (n : ℕ) : μ.mconvolutionPower (n + 1) = 0 := by
  rw [mconvolutionPower_succ, mconv_eq_zero_of_not_sfinite_right _ hμ]

/-- Multiplicative convolution powers are s-finite; a successor power of a measure that is not
s-finite vanishes by Mathlib’s convention for the product measure. -/
@[to_additive sfinite_convolutionPower
  /-- Additive convolution powers are s-finite; a successor power of a measure that is not
  s-finite vanishes by Mathlib’s convention for the product measure. -/]
instance sfinite_mconvolutionPower (μ : Measure α) (n : ℕ) : SFinite (μ.mconvolutionPower n) := by
  induction n with
  | zero => simp only [mconvolutionPower_zero]; infer_instance
  | succ n ih =>
    by_cases hμ : SFinite μ
    · rw [mconvolutionPower_succ]
      infer_instance
    · rw [mconvolutionPower_succ_of_not_sfinite hμ n]
      infer_instance

/-- Multiplicative convolution powers of a finite measure are finite. -/
@[to_additive isFiniteMeasure_convolutionPower
  /-- Additive convolution powers of a finite measure are finite. -/]
instance isFiniteMeasure_mconvolutionPower (μ : Measure α) [IsFiniteMeasure μ] (n : ℕ) :
    IsFiniteMeasure (μ.mconvolutionPower n) := by
  induction n with
  | zero => simp only [mconvolutionPower_zero]; infer_instance
  | succ n ih => simp only [mconvolutionPower_succ]; infer_instance

/-- Multiplicative convolution powers of a probability measure are probability measures. -/
@[to_additive isProbabilityMeasure_convolutionPower
  /-- Additive convolution powers of a probability measure are probability measures. -/]
instance isProbabilityMeasure_mconvolutionPower (μ : Measure α) [IsProbabilityMeasure μ]
    (n : ℕ) : IsProbabilityMeasure (μ.mconvolutionPower n) := by
  induction n with
  | zero => simp only [mconvolutionPower_zero]; infer_instance
  | succ n ih => simp only [mconvolutionPower_succ]; infer_instance

/-- Multiplicative convolution powers of a probability measure or of the zero measure are
probability measures or the zero measure: the powers of positive order of the zero measure vanish,
and its zeroth power is the point mass at `1`. -/
@[to_additive isZeroOrProbabilityMeasure_convolutionPower
  /-- Additive convolution powers of a probability measure or of the zero measure are probability
  measures or the zero measure: the powers of positive order of the zero measure vanish, and its
  zeroth power is the point mass at `0`. -/]
instance isZeroOrProbabilityMeasure_mconvolutionPower (μ : Measure α)
    [IsZeroOrProbabilityMeasure μ] (n : ℕ) :
    IsZeroOrProbabilityMeasure (μ.mconvolutionPower n) := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | _
  · cases n with
    | zero => rw [mconvolutionPower_zero]; infer_instance
    | succ n => rw [mconvolutionPower_succ, mconv_zero]; infer_instance
  · infer_instance

end

section

variable {α : Type*} [MeasurableSpace α] [Monoid α] [MeasurableMul₂ α]

/-- The first multiplicative convolution power is the original measure. -/
@[to_additive convolutionPower_one /-- The first convolution power is the original measure. -/]
theorem mconvolutionPower_one (μ : Measure α) [SFinite μ] : μ.mconvolutionPower 1 = μ := by
  rw [mconvolutionPower_succ, mconvolutionPower_zero, dirac_one_mconv]

/-- Multiplicative convolution powers turn addition of exponents into convolution. -/
@[to_additive convolutionPower_add
  /-- Convolution powers turn addition of exponents into convolution. -/]
theorem mconvolutionPower_add (μ : Measure α) (m n : ℕ) :
    μ.mconvolutionPower (m + n) = μ.mconvolutionPower m ∗ₘ μ.mconvolutionPower n := by
  induction n with
  | zero => simp
  | succ n ih =>
      by_cases hμ : SFinite μ
      · rw [Nat.add_succ, mconvolutionPower_succ, mconvolutionPower_succ, ih, mconv_assoc]
      · rw [Nat.add_succ, mconvolutionPower_succ_of_not_sfinite hμ (m + n),
          mconvolutionPower_succ_of_not_sfinite hμ n, mconv_zero]

/-- Multiplicative convolution powers also satisfy left recursion. -/
@[to_additive convolutionPower_succ' /-- Convolution powers also satisfy left recursion. -/]
theorem mconvolutionPower_succ' (μ : Measure α) [SFinite μ] (n : ℕ) :
    μ.mconvolutionPower (n + 1) = μ ∗ₘ μ.mconvolutionPower n := by
  rw [Nat.add_comm, mconvolutionPower_add, mconvolutionPower_one]

/-- The masses of sets under multiplicative convolution powers are supermultiplicative with respect
to the product of sets. The sets need not be measurable. -/
@[to_additive convolutionPower_apply_mul_convolutionPower_apply_le
  /-- The masses of sets under convolution powers are supermultiplicative with respect to the sum of
  sets. The sets need not be measurable. -/]
theorem mconvolutionPower_apply_mul_mconvolutionPower_apply_le (μ : Measure α) (m n : ℕ)
    (s t : Set α) :
    μ.mconvolutionPower m s * μ.mconvolutionPower n t ≤ μ.mconvolutionPower (m + n) (s * t) := by
  rw [mconvolutionPower_add]
  exact apply_mul_apply_le_mconv _ _ s t

/-- The masses of points under multiplicative convolution powers are supermultiplicative. -/
@[to_additive convolutionPower_apply_singleton_mul_convolutionPower_apply_singleton_le
  /-- The masses of points under convolution powers are supermultiplicative. -/]
theorem mconvolutionPower_apply_singleton_mul_mconvolutionPower_apply_singleton_le (μ : Measure α)
    (m n : ℕ) (x y : α) :
    μ.mconvolutionPower m {x} * μ.mconvolutionPower n {y} ≤
      μ.mconvolutionPower (m + n) {x * y} := by
  simpa only [Set.singleton_mul_singleton] using
    mconvolutionPower_apply_mul_mconvolutionPower_apply_le μ m n {x} {y}

/-- The mass of the `n`-fold product set `s ^ n` under the `n`-th multiplicative convolution power
is at least the `n`-th power of the mass of `s`. The set need not be measurable. -/
@[to_additive apply_pow_le_convolutionPower
  /-- The mass of the `n`-fold sumset `n • s` under the `n`-th convolution power is at least the
  `n`-th power of the mass of `s`. The set need not be measurable. -/]
theorem apply_pow_le_mconvolutionPower (μ : Measure α) [SFinite μ] (n : ℕ) (s : Set α) :
    μ s ^ n ≤ μ.mconvolutionPower n (s ^ n) := by
  induction n with
  | zero => simp [Set.mem_one]
  | succ n ih =>
    rw [pow_succ, pow_succ, mconvolutionPower_succ]
    exact (mul_le_mul_left ih _).trans (apply_mul_apply_le_mconv _ _ _ _)

/-- The mass of `x ^ n` under the `n`-th multiplicative convolution power is at least the `n`-th
power of the mass of `x`. -/
@[to_additive apply_singleton_pow_le_convolutionPower
  /-- The mass of `n • x` under the `n`-th convolution power is at least the `n`-th power of the
  mass of `x`. -/]
theorem apply_singleton_pow_le_mconvolutionPower (μ : Measure α) [SFinite μ] (n : ℕ) (x : α) :
    μ {x} ^ n ≤ μ.mconvolutionPower n {x ^ n} := by
  simpa only [Set.singleton_pow] using apply_pow_le_mconvolutionPower μ n {x}

/-- Multiplicative convolution powers of a point mass multiply its atom repeatedly. -/
@[to_additive convolutionPower_dirac
  /-- Convolution powers of a point mass add its atom repeatedly. -/]
theorem mconvolutionPower_dirac (x : α) (n : ℕ) :
    (Measure.dirac x).mconvolutionPower n = Measure.dirac (x ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [mconvolutionPower_succ, ih, dirac_mconv_dirac, pow_succ]

/-- Scaling a measure by `c` scales its `n`-th multiplicative convolution power by `c ^ n`. -/
@[to_additive convolutionPower_smul
  /-- Scaling a measure by `c` scales its `n`-th convolution power by `c ^ n`. -/]
theorem mconvolutionPower_smul (μ : Measure α) [SFinite μ] (c : ℝ≥0∞) (n : ℕ) :
    (c • μ).mconvolutionPower n = c ^ n • μ.mconvolutionPower n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [mconvolutionPower_succ, mconvolutionPower_succ, ih, mconv_smul_left, mconv_smul_right,
      smul_smul, pow_succ]

/-- Multiplicative convolution powers are monotone in the measure. -/
@[to_additive (attr := gcongr) convolutionPower_mono
  /-- Convolution powers are monotone in the measure. -/]
theorem mconvolutionPower_mono {μ ν : Measure α} [SFinite ν] (h : μ ≤ ν) (n : ℕ) :
    μ.mconvolutionPower n ≤ ν.mconvolutionPower n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [mconvolutionPower_succ, mconvolutionPower_succ]
    exact mconv_mono ih h

end

section CommMonoid

variable {α : Type*} [MeasurableSpace α] [CommMonoid α] [MeasurableMul₂ α]

/-- Multiplicative convolution powers distribute over convolution on a commutative monoid. -/
@[to_additive convolutionPower_conv
  /-- Convolution powers distribute over convolution on a commutative additive monoid. -/]
theorem mconvolutionPower_mconv (μ ν : Measure α) [SFinite μ] [SFinite ν] (n : ℕ) :
    (μ ∗ₘ ν).mconvolutionPower n = μ.mconvolutionPower n ∗ₘ ν.mconvolutionPower n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [mconvolutionPower_succ, ih]
    rw [mconv_assoc, ← mconv_assoc (ν.mconvolutionPower n),
      mconv_comm (ν.mconvolutionPower n) μ, mconv_assoc, ← mconv_assoc, ← mconv_assoc]

/-- **A binomial bound for multiplicative convolution powers.**
`(μ + ν)^{∗(n+1)} ≤ μ^{∗(n+1)} + (n + 1) • ((μ + ν)^{∗n} ∗ₘ ν)`: the part of the power with at least
one factor `ν` is at most `n + 1` times `(μ + ν)^{∗n} ∗ₘ ν`. -/
@[to_additive add_convolutionPower_succ_le
  /-- **A binomial bound for convolution powers.**
  `(μ + ν)^{∗(n+1)} ≤ μ^{∗(n+1)} + (n + 1) • ((μ + ν)^{∗n} ∗ ν)`: the part of the power with at
  least one factor `ν` is at most `n + 1` times `(μ + ν)^{∗n} ∗ ν`. -/]
theorem add_mconvolutionPower_succ_le (μ ν : Measure α) [SFinite μ] [SFinite ν] (n : ℕ) :
    (μ + ν).mconvolutionPower (n + 1) ≤
      μ.mconvolutionPower (n + 1) + ((n : ℝ≥0∞) + 1) • ((μ + ν).mconvolutionPower n ∗ₘ ν) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hμ : μ ≤ μ + ν := Measure.le_add_right le_rfl
    calc (μ + ν).mconvolutionPower (n + 1 + 1)
        = (μ + ν).mconvolutionPower (n + 1) ∗ₘ μ + (μ + ν).mconvolutionPower (n + 1) ∗ₘ ν := by
          rw [mconvolutionPower_succ _ (n + 1), mconv_add]
      _ ≤ (μ.mconvolutionPower (n + 1) + ((n : ℝ≥0∞) + 1) •
            ((μ + ν).mconvolutionPower n ∗ₘ ν)) ∗ₘ μ +
            (μ + ν).mconvolutionPower (n + 1) ∗ₘ ν := by
          gcongr
      _ = μ.mconvolutionPower (n + 1 + 1) + ((n : ℝ≥0∞) + 1) •
            (((μ + ν).mconvolutionPower n ∗ₘ μ) ∗ₘ ν) +
            (μ + ν).mconvolutionPower (n + 1) ∗ₘ ν := by
          rw [add_mconv, mconv_smul_left, mconv_assoc, mconv_comm ν μ, ← mconv_assoc,
            ← mconvolutionPower_succ]
      _ ≤ μ.mconvolutionPower (n + 1 + 1) + ((n : ℝ≥0∞) + 1) •
            (((μ + ν).mconvolutionPower n ∗ₘ (μ + ν)) ∗ₘ ν) +
            (μ + ν).mconvolutionPower (n + 1) ∗ₘ ν := by
          gcongr
      _ = μ.mconvolutionPower (n + 1 + 1) + (((n + 1 : ℕ) : ℝ≥0∞) + 1) •
            ((μ + ν).mconvolutionPower (n + 1) ∗ₘ ν) := by
          rw [← mconvolutionPower_succ, Nat.cast_succ, add_smul ((n : ℝ≥0∞) + 1) 1, one_smul,
            add_assoc]

end CommMonoid

variable {α : Type*} [MeasurableSpace α] [AddMonoid α] [MeasurableAdd₂ α]

/-- Every positive convolution power of an absolutely continuous measure is absolutely
continuous with respect to the same left-translation-invariant measure. -/
theorem convolutionPower_succ_absolutelyContinuous {μ ν : Measure α} [SFinite μ]
    [IsAddLeftInvariant ν] (h : μ ≪ ν) (n : ℕ) :
    μ.convolutionPower (n + 1) ≪ ν := by
  rw [convolutionPower_succ]
  exact conv_absolutelyContinuous h

/-- On probability measures, each fixed convolution power depends measurably on the measure. -/
@[fun_prop]
theorem measurable_convolutionPower (n : ℕ) :
    Measurable fun μ : ProbabilityMeasure α => (μ : Measure α).convolutionPower n := by
  induction n with
  | zero => simpa only [convolutionPower_zero] using
      (measurable_const : Measurable fun _ : ProbabilityMeasure α => Measure.dirac (0 : α))
  | succ n ih =>
      have hpow : Measurable fun μ : ProbabilityMeasure α =>
          (⟨(μ : Measure α).convolutionPower n, inferInstance⟩ : ProbabilityMeasure α) :=
        ih.subtype_mk
      have hprod : Measurable fun μ : ProbabilityMeasure α =>
          ((μ : Measure α).convolutionPower n).prod (μ : Measure α) :=
        ProbabilityMeasure.measurable_fun_prod.comp (hpow.prodMk measurable_id)
      simp only [convolutionPower_succ, Measure.conv]
      convert (Measure.measurable_map _ measurable_add).comp hprod using 1
      rfl

/-- Every convolution power of the point mass at zero is again concentrated at zero. -/
@[simp]
theorem convolutionPower_dirac_zero (n : ℕ) :
    (Measure.dirac (0 : α)).convolutionPower n = Measure.dirac 0 := by
  simpa using convolutionPower_dirac (α := α) 0 n

/-- A measurable additive homomorphism transports convolution powers to convolution powers of the
pushforward measure. -/
theorem map_convolutionPower {β : Type*} [MeasurableSpace β] [AddMonoid β]
    [MeasurableAdd₂ β] (μ : Measure α) [SFinite μ] (f : α →+ β) (hf : Measurable f)
    (n : ℕ) :
    (μ.convolutionPower n).map f = (μ.map f).convolutionPower n := by
  induction n with
  | zero => simp [Measure.map_dirac' hf]
  | succ n ih =>
      rw [convolutionPower_succ, convolutionPower_succ,
        map_conv_addMonoidHom f hf, ih]

/-- Integration against a successor convolution power is iterated integration against the
preceding power and one further copy of the measure. -/
theorem lintegral_convolutionPower_succ (μ : Measure α) [SFinite μ] (n : ℕ)
    (f : α → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z, f z ∂μ.convolutionPower (n + 1) =
      ∫⁻ x, ∫⁻ y, f (x + y) ∂μ ∂μ.convolutionPower n := by
  rw [convolutionPower_succ, lintegral_conv hf]

/-- Convolution on the left distributes over countable sums of s-finite measures. -/
theorem conv_sum {ι : Type*} [Countable ι] (μ : Measure α) (ν : ι → Measure α)
    [∀ i, SFinite (ν i)] : μ ∗ Measure.sum ν = Measure.sum fun i ↦ μ ∗ ν i := by
  simp only [Measure.conv, prod_sum_right, map_sum measurable_add.aemeasurable]

/-- In a canonically ordered additive monoid, the convolution of two measures gives `Iic t` at most
the product of their masses of `Iic t`, since `x + y ≤ t` forces `x ≤ t` and `y ≤ t`. -/
theorem conv_Iic_le {M : Type*} [MeasurableSpace M] [AddCommMonoid M] [PartialOrder M]
    [CanonicallyOrderedAdd M] [MeasurableAdd₂ M] [TopologicalSpace M] [OrderClosedTopology M]
    [OpensMeasurableSpace M] (μ ν : Measure M) (t : M) :
    (μ ∗ ν) (Set.Iic t) ≤ μ (Set.Iic t) * ν (Set.Iic t) := by
  rw [conv, map_apply measurable_add measurableSet_Iic]
  calc μ.prod ν ((fun x : M × M ↦ x.1 + x.2) ⁻¹' Set.Iic t)
      ≤ μ.prod ν (Set.Iic t ×ˢ Set.Iic t) := by
        refine measure_mono fun p hp ↦ ?_
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Iic] at hp ⊢
        exact ⟨le_self_add.trans hp, le_add_self.trans hp⟩
    _ ≤ ∫⁻ x, ν (Prod.mk x ⁻¹' (Set.Iic t ×ˢ Set.Iic t)) ∂μ :=
        prod_apply_le (measurableSet_Iic.prod measurableSet_Iic)
    _ = μ (Set.Iic t) * ν (Set.Iic t) := by
        classical
        simp_rw [Set.mk_preimage_prod_right_eq_if, measure_if]
        rw [lintegral_indicator measurableSet_Iic, setLIntegral_const, mul_comm]

/-- Mixing a family of measures indexed by `ℕ` that turns addition into multiplicative convolution
commutes with convolution: `(ρ.bind K) ∗ₘ (σ.bind K) = (ρ ∗ σ).bind K` when
`K (m + n) = K m ∗ₘ K n`. -/
@[to_additive
  /-- Mixing a family of measures indexed by `ℕ` that turns addition into convolution commutes
  with convolution: `(ρ.bind K) ∗ (σ.bind K) = (ρ ∗ σ).bind K` when
  `K (m + n) = K m ∗ K n`. -/]
theorem bind_mconv_bind {E : Type*} [Monoid E] [MeasurableSpace E] [MeasurableMul₂ E]
    {K : ℕ → Measure E} (hK : ∀ m n, K (m + n) = K m ∗ₘ K n) (ρ σ : Measure ℕ) :
    ρ.bind K ∗ₘ σ.bind K = (ρ ∗ σ).bind K := by
  -- `K n = K 0 ∗ₘ K n` vanishes if `K n` is not s-finite.
  have hsf (n : ℕ) : SFinite (K n) := by
    by_contra h
    have h0 : K n = 0 := by
      rw [← zero_add n, hK, mconv_eq_zero_of_not_sfinite_right _ h]
    exact h (h0 ▸ inferInstance)
  have hKm : Measurable K := measurable_of_countable K
  have : SFinite (σ.bind K) := by
    rw [← σ.sum_smul_dirac, bind_sum _ _ hKm.aemeasurable]
    simp_rw [bind_smul _ _ hKm.aemeasurable, dirac_bind hKm]
    infer_instance
  refine ext_of_lintegral _ fun f hf => ?_
  have hfx (x : E) : Measurable fun y => f (x * y) := hf.comp (measurable_const_mul x)
  have hint : Measurable fun x => ∫⁻ y, f (x * y) ∂σ.bind K :=
    (hf.comp measurable_mul).lintegral_prod_right'
  rw [lintegral_mconv hf, lintegral_bind hKm.aemeasurable hint.aemeasurable,
    lintegral_bind hKm.aemeasurable hf.aemeasurable, lintegral_conv (by fun_prop)]
  refine lintegral_congr fun m => ?_
  calc ∫⁻ x, ∫⁻ y, f (x * y) ∂σ.bind K ∂K m
      = ∫⁻ x, ∫⁻ n, ∫⁻ y, f (x * y) ∂K n ∂σ ∂K m := by
        refine lintegral_congr fun x => ?_
        rw [lintegral_bind hKm.aemeasurable (hfx x).aemeasurable]
    _ = ∫⁻ n, ∫⁻ x, ∫⁻ y, f (x * y) ∂K n ∂K m ∂σ := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        exact measurable_from_prod_countable_left fun n =>
          (hf.comp measurable_mul).lintegral_prod_right' (ν := K n)
    _ = ∫⁻ n, ∫⁻ z, f z ∂K (m + n) ∂σ := by
        refine lintegral_congr fun n => ?_
        rw [hK, lintegral_mconv hf]

/-- **Convolution powers of a randomly stopped product.** The mixture `∑ k, ρ {k} • μ^{∗k}` of the
multiplicative convolution powers of `μ` is the law of a product of `N` independent factors with law
`μ`, where `N` is independent of them with law `ρ`. Its `n`-th convolution power is the mixture with
weights `ρ^{∗n}`. -/
@[to_additive convolutionPower_bind_convolutionPower
  /-- **Convolution powers of a randomly stopped sum.** The mixture `∑ k, ρ {k} • μ^{∗k}` of the
  convolution powers of `μ` is the law of a sum of `N` independent terms with law `μ`, where `N` is
  independent of them with law `ρ`. Its `n`-th convolution power is the mixture with weights
  `ρ^{∗n}`. -/]
theorem mconvolutionPower_bind_mconvolutionPower {E : Type*} [Monoid E] [MeasurableSpace E]
    [MeasurableMul₂ E] (ρ : Measure ℕ) (μ : Measure E) (n : ℕ) :
    (ρ.bind μ.mconvolutionPower).mconvolutionPower n =
      (ρ.convolutionPower n).bind μ.mconvolutionPower := by
  induction n with
  | zero => simp [dirac_bind (measurable_of_countable _)]
  | succ n ih =>
    rw [mconvolutionPower_succ, ih, bind_mconv_bind (mconvolutionPower_add μ),
      convolutionPower_succ]

/-- Composition-products with a kernel that turns addition into convolution commute with
convolution: `(ρ ⊗ₘ K) ∗ (σ ⊗ₘ K) = (ρ ∗ σ) ⊗ₘ K` when `K (a + a') = K a ∗ K a'`. The
convolution on the left is taken in the product monoid `A × B`. -/
theorem compProd_conv_compProd {A B : Type*} [AddMonoid A] [AddMonoid B] [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableAdd₂ A] [MeasurableAdd₂ B] [MeasurableAdd₂ (A × B)]
    {K : Kernel A B} [IsSFiniteKernel K]
    (hK : ∀ a a', K (a + a') = K a ∗ K a') (ρ σ : Measure A) [SFinite ρ] [SFinite σ] :
    (ρ ⊗ₘ K) ∗ (σ ⊗ₘ K) = (ρ ∗ σ) ⊗ₘ K := by
  refine ext_of_lintegral _ fun f hf => ?_
  have hg : Measurable fun p : (A × B) × (A × B) => f (p.1 + p.2) := hf.comp measurable_add
  rw [lintegral_conv hf, lintegral_compProd (hg.lintegral_prod_right'),
    lintegral_compProd hf, lintegral_conv (hf.lintegral_kernel_prod_right' (κ := K))]
  refine lintegral_congr fun a => ?_
  have hin (b : B) : ∫⁻ y, f ((a, b) + y) ∂(σ ⊗ₘ K) =
      ∫⁻ a', ∫⁻ b', f ((a, b) + (a', b')) ∂K a' ∂σ :=
    lintegral_compProd (hf.comp (measurable_const_add (a, b)))
  simp only [hin]
  have hK' (a' : A) : ∫⁻ e, f (a + a', e) ∂K (a + a') =
      ∫⁻ b, ∫⁻ b', f ((a, b) + (a', b')) ∂K a' ∂K a := by
    rw [hK, lintegral_conv (f := fun e => f (a + a', e)) (hf.comp measurable_prodMk_left)]
    simp only [Prod.mk_add_mk]
  simp only [hK']
  refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
  have h := Measurable.lintegral_kernel_prod_right (κ := K.comap Prod.snd measurable_snd)
    (f := fun (p : B × A) b' => f ((a, p.1) + (p.2, b'))) (by fun_prop)
  simpa only [Kernel.comap_apply, Function.uncurry_def] using h

section CharFun

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]

/-- The characteristic function of the `n`-th convolution power of a finite measure is the
`n`-th power of its characteristic function. -/
@[simp]
theorem charFun_convolutionPower (μ : Measure E) [IsFiniteMeasure μ] (n : ℕ) (t : E) :
    charFun (μ.convolutionPower n) t = charFun μ t ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [convolutionPower_succ, charFun_conv, ih, pow_succ]

end CharFun

end MeasureTheory.Measure
