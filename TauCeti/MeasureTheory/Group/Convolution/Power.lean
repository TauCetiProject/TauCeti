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

/-!
# Convolution powers of measures

This file defines the multiplicative (`Measure.mconvPow`) and additive (`Measure.convolutionPower`)
convolution powers of a measure on a measurable monoid, via `@[to_additive]`.
It records their algebraic, measure-theoretic, measurability, and integration properties,
right-invariance identities for convolution (`mconv_eq_smul_of_isMulRightInvariant`,
`mconv_eq_self_of_isMulRightInvariant`), the distributivity of convolution over countable sums
(`conv_sum`), the bound of the mass of `Iic t` under a convolution in a canonically ordered monoid
(`conv_Iic_le`), the compatibility of mixtures of a convolution-additive family with convolution
(`bind_conv_bind`) and of composition-products with a convolution-additive kernel
(`compProd_conv_compProd`), and the characteristic function of a convolution power
(`charFun_convolutionPower`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory

namespace MeasureTheory.Measure

section Monoid

variable {α : Type*} [MeasurableSpace α] [Monoid α]

/-- The `n`-fold multiplicative convolution of a measure.  The zeroth power is the point mass at
one. -/
@[to_additive convolutionPower /-- The `n`-fold additive convolution of a measure.  The zeroth
power is the point mass at zero. -/]
def mconvPow (μ : Measure α) : ℕ → Measure α
  | 0 => Measure.dirac 1
  | n + 1 => mconvPow μ n ∗ₘ μ

/-- The zeroth multiplicative convolution power is the point mass at one. -/
@[to_additive (attr := simp) convolutionPower_zero /-- The zeroth convolution power is the point
mass at zero. -/]
theorem mconvPow_zero (μ : Measure α) : μ.mconvPow 0 = Measure.dirac 1 := (rfl)

/-- A successor multiplicative convolution power appends one copy of the measure. -/
@[to_additive (attr := simp) convolutionPower_succ /-- A successor convolution power appends one
copy of the measure. -/]
theorem mconvPow_succ (μ : Measure α) (n : ℕ) :
    μ.mconvPow (n + 1) = μ.mconvPow n ∗ₘ μ := (rfl)

/-- Multiplicative convolution powers of an s-finite measure are s-finite. -/
@[to_additive sfinite_convolutionPower /-- Convolution powers of an s-finite measure are
s-finite. -/]
instance sfinite_mconvPow (μ : Measure α) [SFinite μ] (n : ℕ) :
    SFinite (μ.mconvPow n) := by
  induction n with
  | zero => simp only [mconvPow_zero]; infer_instance
  | succ n ih => simp only [mconvPow_succ]; infer_instance

/-- Multiplicative convolution powers of a finite measure are finite. -/
@[to_additive isFiniteMeasure_convolutionPower /-- Convolution powers of a finite measure are
finite. -/]
instance isFiniteMeasure_mconvPow (μ : Measure α) [IsFiniteMeasure μ] (n : ℕ) :
    IsFiniteMeasure (μ.mconvPow n) := by
  induction n with
  | zero => simp only [mconvPow_zero]; infer_instance
  | succ n ih => simp only [mconvPow_succ]; infer_instance

variable [MeasurableMul₂ α]

/-- The first multiplicative convolution power is the original measure. -/
@[to_additive convolutionPower_one /-- The first convolution power is the original measure. -/]
theorem mconvPow_one (μ : Measure α) [SFinite μ] : μ.mconvPow 1 = μ := by
  rw [mconvPow_succ, mconvPow_zero, dirac_one_mconv]

/-- Every positive multiplicative convolution power of an absolutely continuous measure is
absolutely continuous with respect to the same left-translation-invariant measure. -/
@[to_additive convolutionPower_succ_absolutelyContinuous /-- Every positive convolution power of an
absolutely continuous measure is absolutely continuous with respect to the same
left-translation-invariant measure. -/]
theorem mconvPow_succ_absolutelyContinuous {μ ν : Measure α} [SFinite μ]
    [IsMulLeftInvariant ν] (h : μ ≪ ν) (n : ℕ) :
    μ.mconvPow (n + 1) ≪ ν := by
  rw [mconvPow_succ]
  exact mconv_absolutelyContinuous h

/-- Multiplicative convolution powers turn addition of exponents into convolution. -/
@[to_additive convolutionPower_add /-- Convolution powers turn addition of exponents into
convolution. -/]
theorem mconvPow_add (μ : Measure α) [SFinite μ] (m n : ℕ) :
    μ.mconvPow (m + n) = μ.mconvPow m ∗ₘ μ.mconvPow n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.add_succ, mconvPow_succ, mconvPow_succ, ih, mconv_assoc]

/-- Multiplicative convolution powers also satisfy the recursion `μ^{∗ₘ(n + 1)} = μ ∗ₘ μ^{∗ₘn}`. -/
@[to_additive convolutionPower_succ' /-- Convolution powers also satisfy the recursion
`μ^{∗(n + 1)} = μ ∗ μ^{∗n}`. -/]
theorem mconvPow_succ' (μ : Measure α) [SFinite μ] (n : ℕ) :
    μ.mconvPow (n + 1) = μ ∗ₘ μ.mconvPow n := by
  rw [Nat.add_comm, mconvPow_add, mconvPow_one]

/-- Every multiplicative convolution power of a probability measure is a probability measure. -/
@[to_additive isProbabilityMeasure_convolutionPower /-- Every convolution power of a probability
measure is a probability measure. -/]
instance isProbabilityMeasure_mconvPow (μ : Measure α) [IsProbabilityMeasure μ]
    (n : ℕ) : IsProbabilityMeasure (μ.mconvPow n) := by
  induction n with
  | zero => simp only [mconvPow_zero]; infer_instance
  | succ n ih => simp only [mconvPow_succ]; infer_instance

/-- On probability measures, each fixed multiplicative convolution power depends measurably on the
measure. -/
@[to_additive (attr := fun_prop) measurable_convolutionPower /-- On probability measures, each fixed
convolution power depends measurably on the measure. -/]
theorem measurable_mconvPow (n : ℕ) :
    Measurable fun μ : ProbabilityMeasure α => (μ : Measure α).mconvPow n := by
  induction n with
  | zero => simpa only [mconvPow_zero] using
      (measurable_const : Measurable fun _ : ProbabilityMeasure α => Measure.dirac (1 : α))
  | succ n ih =>
      have hpow : Measurable fun μ : ProbabilityMeasure α =>
          (⟨(μ : Measure α).mconvPow n, inferInstance⟩ : ProbabilityMeasure α) :=
        ih.subtype_mk
      have hprod : Measurable fun μ : ProbabilityMeasure α =>
          ((μ : Measure α).mconvPow n).prod (μ : Measure α) :=
        ProbabilityMeasure.measurable_fun_prod.comp (hpow.prodMk measurable_id)
      simp only [mconvPow_succ, Measure.mconv]
      convert (Measure.measurable_map _ measurable_mul).comp hprod using 1
      rfl

/-- Multiplicative convolution powers of a point mass multiply its atom repeatedly. -/
@[to_additive convolutionPower_dirac /-- Convolution powers of a point mass add its atom
repeatedly. -/]
theorem mconvPow_dirac (x : α) (n : ℕ) :
    (Measure.dirac x).mconvPow n = Measure.dirac (x ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [mconvPow_succ, ih, dirac_mconv_dirac, pow_succ]

/-- Every multiplicative convolution power of the point mass at one is again concentrated at
one. -/
@[to_additive (attr := simp) convolutionPower_dirac_zero /-- Every convolution power of the point
mass at zero is again concentrated at zero. -/]
theorem mconvPow_dirac_one (n : ℕ) :
    (Measure.dirac (1 : α)).mconvPow n = Measure.dirac 1 := by
  simpa using mconvPow_dirac (α := α) 1 n

/-- A measurable monoid homomorphism transports multiplicative convolution powers to multiplicative
convolution powers of the pushforward measure. -/
@[to_additive map_convolutionPower /-- A measurable additive homomorphism transports convolution
powers to convolution powers of the pushforward measure. -/]
theorem map_mconvPow {β : Type*} [MeasurableSpace β] [Monoid β]
    [MeasurableMul₂ β] (μ : Measure α) [SFinite μ] (f : α →* β) (hf : Measurable f)
    (n : ℕ) :
    (μ.mconvPow n).map f = (μ.map f).mconvPow n := by
  induction n with
  | zero => simp [Measure.map_dirac' hf]
  | succ n ih =>
      rw [mconvPow_succ, mconvPow_succ,
        map_mconv_monoidHom f hf, ih]

/-- Integration against a successor multiplicative convolution power is iterated integration against
the preceding power and one further copy of the measure. -/
@[to_additive lintegral_convolutionPower_succ /-- Integration against a successor convolution power
is iterated integration against the preceding power and one further copy of the measure. -/]
theorem lintegral_mconvPow_succ (μ : Measure α) [SFinite μ] (n : ℕ)
    (f : α → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z, f z ∂μ.mconvPow (n + 1) =
      ∫⁻ x, ∫⁻ y, f (x * y) ∂μ ∂μ.mconvPow n := by
  rw [mconvPow_succ, lintegral_mconv hf]

/-- Convolving a right-invariant s-finite measure on the right with an s-finite measure scales it
by the total mass of the right factor. -/
@[to_additive /-- Convolving an additive right-invariant s-finite measure on the right with an
s-finite measure scales it by the total mass of the right factor. -/]
theorem mconv_eq_smul_of_isMulRightInvariant (π μ : Measure α) [SFinite π] [SFinite μ]
    [π.IsMulRightInvariant] :
    π ∗ₘ μ = (μ Set.univ) • π := by
  refine ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_mconv_eq_lintegral_prod hf,
    lintegral_prod_symm (fun p : α × α ↦ f (p.1 * p.2)) (hf.comp measurable_mul).aemeasurable]
  have hrow (y : α) : ∫⁻ x, f (x * y) ∂π = ∫⁻ x, f x ∂π := by
    conv_rhs => rw [← Measure.IsMulRightInvariant.map_mul_right_eq_self (μ := π) y]
    rw [lintegral_map hf (measurable_mul_const y)]
  simp [hrow, mul_comm]

/-- Convolving a right-invariant s-finite measure on the right with a probability measure fixes
the right-invariant measure. -/
@[to_additive /-- Convolving an additive right-invariant s-finite measure on the right with a
probability measure fixes the right-invariant measure. -/]
theorem mconv_eq_self_of_isMulRightInvariant (π μ : Measure α) [IsProbabilityMeasure μ] [SFinite π]
    [π.IsMulRightInvariant] :
    π ∗ₘ μ = π := by
  rw [mconv_eq_smul_of_isMulRightInvariant, measure_univ, one_smul]

end Monoid

section AddMonoid

variable {α : Type*} [MeasurableSpace α] [AddMonoid α] [MeasurableAdd₂ α]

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

/-- Mixing a family of measures indexed by `ℕ` that turns addition into convolution commutes
with convolution: `(ρ.bind K) ∗ (σ.bind K) = (ρ ∗ σ).bind K` when
`K (m + n) = K m ∗ K n`. -/
theorem bind_conv_bind {E : Type*} [AddMonoid E] [MeasurableSpace E] [MeasurableAdd₂ E]
    {K : ℕ → Measure E} [∀ n, SFinite (K n)] (hK : ∀ m n, K (m + n) = K m ∗ K n)
    (ρ σ : Measure ℕ) :
    ρ.bind K ∗ σ.bind K = (ρ ∗ σ).bind K := by
  have hKm : Measurable K := measurable_of_countable K
  have : SFinite (σ.bind K) := by
    rw [← σ.sum_smul_dirac, bind_sum _ _ hKm.aemeasurable]
    simp_rw [bind_smul _ _ hKm.aemeasurable, dirac_bind hKm]
    infer_instance
  refine ext_of_lintegral _ fun f hf => ?_
  have hfx (x : E) : Measurable fun y => f (x + y) := hf.comp (measurable_const_add x)
  have hint : Measurable fun x => ∫⁻ y, f (x + y) ∂σ.bind K :=
    (hf.comp measurable_add).lintegral_prod_right'
  rw [lintegral_conv hf, lintegral_bind hKm.aemeasurable hint.aemeasurable,
    lintegral_bind hKm.aemeasurable hf.aemeasurable, lintegral_conv (by fun_prop)]
  refine lintegral_congr fun m => ?_
  calc ∫⁻ x, ∫⁻ y, f (x + y) ∂σ.bind K ∂K m
      = ∫⁻ x, ∫⁻ n, ∫⁻ y, f (x + y) ∂K n ∂σ ∂K m := by
        refine lintegral_congr fun x => ?_
        rw [lintegral_bind hKm.aemeasurable (hfx x).aemeasurable]
    _ = ∫⁻ n, ∫⁻ x, ∫⁻ y, f (x + y) ∂K n ∂K m ∂σ := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        exact measurable_from_prod_countable_left fun n =>
          (hf.comp measurable_add).lintegral_prod_right' (ν := K n)
    _ = ∫⁻ n, ∫⁻ z, f z ∂K (m + n) ∂σ := by
        refine lintegral_congr fun n => ?_
        rw [hK, lintegral_conv hf]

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

end AddMonoid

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
