/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Analysis.Complex.ContinuousLog.DistLog
public import TauCeti.MeasureTheory.Group.Convolution.Power
import TauCeti.MeasureTheory.Constructions.Pi.Append
import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.MeasureTheory.Group.Convolution.Translation
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.LocallyUniform
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Map
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Wiener
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.ZeroFree
import TauCeti.MeasureTheory.Measure.LevyConvergence
import TauCeti.Probability.Independence.ConvolutionPower

/-!
# Infinitely divisible laws

The law of the sum of `n` independent draws from a measure `μ` on an additive monoid is
`TauCeti.iidSumLaw μ n`, the push-forward of the product law `Measure.pi` under the sum map. A
probability law `μ` is *infinitely divisible* (`TauCeti.IsInfinitelyDivisible`) when for every
`n ≥ 1` it is `iidSumLaw ν n` for some probability law `ν` on the same space, an `n`-th root of
`μ`.

On a second-countable real inner product space the characteristic function of `iidSumLaw ν n` is
`(charFun ν)ⁿ`, for a σ-finite measure `ν`. The zero-free result below holds in finite dimensions;
convolution and affine closure follow from convolution-power algebra.

* **No zeros (finite dimensions).** If `ν` is an `(n + 1)`-st root of `μ`, the law of `x - y`
  under `ν ⊗ ν` has characteristic function `‖charFun μ‖ ^ (2 / (n + 1))`. These functions tend
  to the indicator of `{charFun μ ≠ 0}`, which equals `1` near `0`. Lévy's continuity theorem
  makes the limit a characteristic function, hence continuous. Connectedness of the
  finite-dimensional space implies that `charFun μ` has no zeros.
* **Convolution and affine images.** Roots of `μ` and `ν` convolve to roots of `μ ∗ ν`, and an
  affine image of a root, with the translation divided by `n`, is a root of the affine image.
* **Weak limits.** On `ℝ`, the same symmetrization shows that the limit `μ₀` of infinitely
  divisible laws has a characteristic function without zeros. The `n`-th roots of the laws have
  characteristic functions `exp (distLog (charFun μₖ) / n)`, and these converge to
  `exp (distLog (charFun μ₀) / n)` by the continuity of the distinguished logarithm. By Lévy's
  continuity theorem this limit is the characteristic function of an `n`-th root of `μ₀`.

## Main definitions

* `TauCeti.iidSumLaw μ n`: the law of the sum of `n` independent draws from `μ`.
* `TauCeti.IsInfinitelyDivisible μ`: `μ` is a probability law with an `n`-th root for every
  `n ≥ 1`.

## Main results

* `TauCeti.isInfinitelyDivisible_of_forall_iidSumLaw_eq`: a law with a probability `n`-th root
  for every `n ≥ 1` is infinitely divisible.
* `TauCeti.iidSumLaw_eq_convolutionPower`, `TauCeti.charFun_iidSumLaw`: for a finite measure,
  `iidSumLaw μ n` is the `n`-th convolution power of `μ`; for a σ-finite measure its
  characteristic function is `(charFun μ)ⁿ`.
* `MeasureTheory.Measure.charFun_map_smul_sub_prod_iidSumLaw`: for a σ-finite measure `μ` on a
  second-countable real inner product space, the square of `t ↦ ‖charFun μ (r • t)‖ ^ n` is the
  characteristic function of the symmetrized sum `r • (x - y)`, with `x` and `y` drawn
  independently from `iidSumLaw μ n`.
* `TauCeti.tendstoInDistribution_smul_sub_prod_iidSumLaw_iff`: on a finite-dimensional real
  inner product space, symmetrized sums of draws from a probability law converge in distribution
  to the difference of two independent draws from a probability law `ν` exactly when these moduli
  converge to `‖charFun ν t‖` for every `t`.
* `TauCeti.IsInfinitelyDivisible.charFun_ne_zero`: the characteristic function of an infinitely
  divisible law on a finite-dimensional real inner product space has no zeros.
* `TauCeti.iidSumLaw_map_smul_add`: for a finite measure, `iidSumLaw` of the image under
  `x ↦ a • x + b` is the image of `iidSumLaw μ n` under `x ↦ a • x + n • b`.
* `TauCeti.iidSumLaw_map`: for a finite measure, `iidSumLaw` of the image under a measurable
  additive homomorphism is the image of `iidSumLaw μ n`.
* `TauCeti.hasLaw_sum_range_infinitePi`: `iidSumLaw μ n` is the law of the sum of the first `n`
  coordinates under an infinite product of copies of a probability measure `μ`.
* `TauCeti.measure_pow_le_iidSumLaw`: if every sum of `n` points of `s` lies in `t`, then
  `iidSumLaw μ n t ≥ μ s ^ n` for a σ-finite measure `μ`.
* `TauCeti.IsInfinitelyDivisible.conv`, `TauCeti.IsInfinitelyDivisible.map_smul_add`: convolutions
  and affine images of infinitely divisible laws are infinitely divisible.
* `TauCeti.IsInfinitelyDivisible.charFun_root`: an `n`-th root of an infinitely divisible law
  `μ` on `ℝ` has characteristic function `exp (distLog (charFun μ) / n)`.
* `TauCeti.isInfinitelyDivisible_of_tendsto`: a weak limit of infinitely divisible laws on `ℝ` is
  infinitely divisible.

## References

* A. Klenke, *Probability Theory: A Comprehensive Course*, 3rd ed., Universitext, Springer,
  2020, Definition 16.1, Exercise 16.1.2 and Corollary 16.9.
* V. V. Petrov, *Sums of Independent Random Variables*, Springer, 1975, Theorems II.1–II.3.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Probability Theory and Stochastic
  Modelling 99, Springer, 2021, Theorem 7.7(i), p. 152.

The proof that the characteristic function has no zeros and the characteristic function of a
root follow `CKMA/Probability/InfinitelyDivisible/CharRoot.lean`
(`charFun_ne_zero_of_isInfinitelyDivisible`, `charFun_convolutionRoot`) of the CKMA project,
https://github.com/bjbraams/lean-CKMA, which defines infinite divisibility through convolution
powers.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Complex

open scoped NNReal ENNReal

namespace TauCeti

section Defs

variable {α : Type*} [MeasurableSpace α] [AddCommMonoid α]

/-- The law of the sum of `n` independent draws from `μ`: the push-forward of the product law
`Measure.pi` under the sum map. For `n = 0` it is the point mass at `0`. -/
def iidSumLaw (μ : Measure α) (n : ℕ) : Measure α :=
  (Measure.pi fun _ : Fin n ↦ μ).map fun x ↦ ∑ i, x i

theorem iidSumLaw_def (μ : Measure α) (n : ℕ) :
    iidSumLaw μ n = (Measure.pi fun _ : Fin n ↦ μ).map fun x ↦ ∑ i, x i :=
  (rfl)

/-- The sum of no draws is `0`. -/
@[simp]
theorem iidSumLaw_zero (μ : Measure α) : iidSumLaw μ 0 = Measure.dirac 0 := by
  simp [iidSumLaw_def, Measure.pi_of_empty (fun _ : Fin 0 ↦ μ)]

/-- A single draw has the original law. -/
@[simp]
theorem iidSumLaw_one (μ : Measure α) : iidSumLaw μ 1 = μ := by
  rw [iidSumLaw_def]
  convert (measurePreserving_funUnique μ (Fin 1)).map_eq using 2
  · ext x
    simp [MeasurableEquiv.funUnique_apply]
  · congr 1

/-- For a finite measure `μ`, `iidSumLaw μ n` is the `n`-th convolution power of `μ`. -/
theorem iidSumLaw_eq_convolutionPower [MeasurableAdd₂ α] (μ : Measure α) [IsFiniteMeasure μ]
    (n : ℕ) : iidSumLaw μ n = μ.convolutionPower n := by
  simpa only [iidSumLaw_def, Fintype.card_fin] using
    Measure.map_sum_pi_eq_convolutionPower (ι := Fin n) μ

/-- For a σ-finite measure `μ`, the law of the sum of `n + 1` draws is the convolution of the law of
the sum of `n` draws with `μ`. -/
theorem _root_.MeasureTheory.Measure.iidSumLaw_succ [MeasurableAdd₂ α] (μ : Measure α)
    [SigmaFinite μ] (n : ℕ) :
    iidSumLaw μ (n + 1) = iidSumLaw μ n ∗ μ := by
  have hsum : Measurable fun x : Fin n → α ↦ ∑ i, x i := by fun_prop
  have hprod : (iidSumLaw μ n).prod μ =
      ((Measure.pi fun _ : Fin n ↦ μ).prod μ).map (Prod.map (fun x ↦ ∑ i, x i) id) := by
    rw [iidSumLaw_def, ← Measure.map_prod_map _ _ hsum measurable_id, Measure.map_id]
  have hsnoc := measurePreserving_finSnoc fun _ : Fin (n + 1) ↦ μ
  rw [Measure.conv, hprod, Measure.map_map (by fun_prop) (hsum.prodMap measurable_id),
    iidSumLaw_def, ← hsnoc.map_eq, Measure.map_map (by fun_prop) hsnoc.measurable]
  congr 1
  ext z
  simp [Fin.sum_snoc]

/-- The sum law of finitely many draws from a finite measure is finite. -/
instance isFiniteMeasure_iidSumLaw (μ : Measure α) [IsFiniteMeasure μ] (n : ℕ) :
    IsFiniteMeasure (iidSumLaw μ n) := by
  rw [iidSumLaw_def]
  infer_instance

instance isProbabilityMeasure_iidSumLaw (μ : Measure α) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (iidSumLaw μ n) := by
  rw [iidSumLaw_def]
  infer_instance

/-- A law is **infinitely divisible** when it is a probability law and, for every `n ≥ 1`, it is
the law of the sum of `n` independent identically distributed summands with values in the same
space. -/
def IsInfinitelyDivisible (μ : Measure α) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ n : ℕ, 0 < n → ∃ ν : Measure α, IsProbabilityMeasure ν ∧ iidSumLaw ν n = μ

theorem isInfinitelyDivisible_iff {μ : Measure α} :
    IsInfinitelyDivisible μ ↔ IsProbabilityMeasure μ ∧
      ∀ n : ℕ, 0 < n → ∃ ν : Measure α, IsProbabilityMeasure ν ∧ iidSumLaw ν n = μ :=
  Iff.rfl

/-- An infinitely divisible law is a probability law. -/
theorem IsInfinitelyDivisible.isProbabilityMeasure {μ : Measure α}
    (h : IsInfinitelyDivisible μ) : IsProbabilityMeasure μ :=
  h.1

/-- An infinitely divisible law has a probability `n`-th root for every `n ≥ 1`. -/
theorem IsInfinitelyDivisible.exists_iidSumLaw_eq {μ : Measure α} (h : IsInfinitelyDivisible μ)
    {n : ℕ} (hn : 0 < n) : ∃ ν : Measure α, IsProbabilityMeasure ν ∧ iidSumLaw ν n = μ :=
  h.2 n hn

/-- An infinitely divisible law has a sequence of probability laws whose `n`-th term is an `n`-th
root for every `n ≥ 1`; nothing is said about the term `n = 0`. -/
theorem IsInfinitelyDivisible.exists_seq_iidSumLaw_eq {μ : Measure α}
    (h : IsInfinitelyDivisible μ) :
    ∃ ν : ℕ → Measure α, (∀ n, IsProbabilityMeasure (ν n)) ∧
      ∀ n, 0 < n → iidSumLaw (ν n) n = μ := by
  have hroot (n : ℕ) :
      ∃ ν : Measure α, IsProbabilityMeasure ν ∧ (0 < n → iidSumLaw ν n = μ) := by
    rcases n.eq_zero_or_pos with rfl | hn
    · exact ⟨μ, h.isProbabilityMeasure, fun h0 ↦ (lt_irrefl 0 h0).elim⟩
    · obtain ⟨ν, hν, hνμ⟩ := h.exists_iidSumLaw_eq hn
      exact ⟨ν, hν, fun _ ↦ hνμ⟩
  choose ν hν hνμ using hroot
  exact ⟨ν, hν, hνμ⟩

/-- A law with a probability `n`-th root `ν n` for every `n ≥ 1` is infinitely divisible; it is a
probability law because it is `ν 1`. -/
theorem isInfinitelyDivisible_of_forall_iidSumLaw_eq {μ : Measure α} {ν : ℕ → Measure α}
    [∀ n, IsProbabilityMeasure (ν n)] (hν : ∀ n, 0 < n → iidSumLaw (ν n) n = μ) :
    IsInfinitelyDivisible μ := by
  refine ⟨?_, fun n hn ↦ ⟨ν n, inferInstance, hν n hn⟩⟩
  rw [← hν 1 one_pos, iidSumLaw_one]
  infer_instance

/-- **Convolution.** The convolution of two infinitely divisible laws is infinitely divisible:
the convolutions of their `n`-th roots are `n`-th roots of the convolution. -/
theorem IsInfinitelyDivisible.conv [MeasurableAdd₂ α]
    {μ ν : Measure α} (hμ : IsInfinitelyDivisible μ) (hν : IsInfinitelyDivisible ν) :
    IsInfinitelyDivisible (μ ∗ ν) := by
  have := hμ.1
  have := hν.1
  refine ⟨inferInstance, fun n hn ↦ ?_⟩
  obtain ⟨μ', hμ', rfl⟩ := hμ.2 n hn
  obtain ⟨ν', hν', rfl⟩ := hν.2 n hn
  refine ⟨μ' ∗ ν', inferInstance, ?_⟩
  simp only [iidSumLaw_eq_convolutionPower, Measure.convolutionPower_conv]

/-- **Affine images of sums.** The law of the sum of `n` independent draws from the image of a
finite measure `μ` under `x ↦ a • x + b` is the image of `iidSumLaw μ n` under
`x ↦ a • x + n • b`. -/
theorem iidSumLaw_map_smul_add [MeasurableAdd₂ α]
    {M : Type*} [DistribSMul M α] [MeasurableConstSMul M α]
    (μ : Measure α) [IsFiniteMeasure μ] (a : M) (b : α) (n : ℕ) :
    iidSumLaw (μ.map fun x ↦ a • x + b) n = (iidSumLaw μ n).map fun x ↦ a • x + n • b := by
  rw [iidSumLaw_eq_convolutionPower, iidSumLaw_eq_convolutionPower,
    Measure.convolutionPower_map_smul_add]

/-- **Additive images of sums.** The law of the sum of `n` independent draws from the image of a
finite measure `μ` under a measurable additive homomorphism `f` is the image of `iidSumLaw μ n`
under `f`. -/
theorem iidSumLaw_map {β : Type*} [MeasurableSpace β] [AddCommMonoid β] [MeasurableAdd₂ β]
    [MeasurableAdd₂ α] (μ : Measure α) [IsFiniteMeasure μ] (f : α →+ β) (hf : Measurable f)
    (n : ℕ) : iidSumLaw (μ.map f) n = (iidSumLaw μ n).map f := by
  rw [iidSumLaw_eq_convolutionPower, iidSumLaw_eq_convolutionPower, μ.map_convolutionPower f hf]

/-- Under the infinite product of copies of a probability measure `μ`, the sum of the first `n`
coordinates has law `iidSumLaw μ n`. -/
theorem hasLaw_sum_range_infinitePi [MeasurableAdd₂ α] (μ : Measure α) [IsProbabilityMeasure μ]
    (n : ℕ) : HasLaw (fun x : ℕ → α ↦ ∑ i ∈ Finset.range n, x i) (iidSumLaw μ n)
      (Measure.infinitePi fun _ ↦ μ) := by
  rw [iidSumLaw_eq_convolutionPower]
  simpa using μ.hasLaw_finset_sum_infinitePi_convolutionPower (Finset.range n)

/-- If every sum of `n` points of `s` lies in `t`, the law of the sum of `n` independent draws
from a σ-finite measure `μ` gives `t` at least the mass `μ s ^ n`. -/
theorem measure_pow_le_iidSumLaw [MeasurableAdd₂ α] (μ : Measure α) [SigmaFinite μ] {n : ℕ}
    {s t : Set α} (h : ∀ x : Fin n → α, (∀ i, x i ∈ s) → ∑ i, x i ∈ t) :
    μ s ^ n ≤ iidSumLaw μ n t := by
  rw [iidSumLaw_def]
  calc μ s ^ n = Measure.pi (fun _ : Fin n ↦ μ) (Set.univ.pi fun _ ↦ s) := by
        rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ Measure.pi (fun _ : Fin n ↦ μ) ((fun x ↦ ∑ i, x i) ⁻¹' t) :=
        measure_mono fun x hx ↦ h x fun i ↦ hx i (Set.mem_univ i)
    _ ≤ _ := Measure.le_map_apply
        (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i).aemeasurable t

end Defs

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]

/-- **Affine images.** The image of an infinitely divisible law under `x ↦ a • x + b` is
infinitely divisible: the image of an `n`-th root under `x ↦ a • x + n⁻¹ • b` is an `n`-th root
of it. -/
theorem IsInfinitelyDivisible.map_smul_add
    {μ : Measure E} (h : IsInfinitelyDivisible μ) (a : ℝ) (b : E) :
    IsInfinitelyDivisible (μ.map fun x ↦ a • x + b) := by
  have := h.1
  refine ⟨inferInstance, fun n hn ↦ ?_⟩
  obtain ⟨ν, hν, rfl⟩ := h.2 n hn
  refine ⟨ν.map fun x ↦ a • x + (n : ℝ)⁻¹ • b, inferInstance, ?_⟩
  rw [iidSumLaw_map_smul_add, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn.ne'), one_smul]

end NormedSpace

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- The characteristic function of `iidSumLaw μ n` for a σ-finite measure `μ` is
`(charFun μ)ⁿ`. For an infinite measure both sides are `0` when `n ≥ 1`. -/
@[simp]
theorem charFun_iidSumLaw [SecondCountableTopology E] (μ : Measure E) [SigmaFinite μ]
    (n : ℕ) (t : E) : charFun (iidSumLaw μ n) t = charFun μ t ^ n := by
  rw [iidSumLaw_def, charFun_map_sum_pi_eq_pow, Fintype.card_fin]

/-- **Symmetrized sums.** Let `x` and `y` be independent, each the sum of `n` independent draws from
a σ-finite measure `μ` on a second-countable real inner product space. The characteristic function
of the law of `r • (x - y)` is the square of `t ↦ ‖charFun μ (r • t)‖ ^ n`. When `μ` is not a
probability law, the image of the product measure takes the place of the law. -/
theorem _root_.MeasureTheory.Measure.charFun_map_smul_sub_prod_iidSumLaw
    [SecondCountableTopology E] (μ : Measure E) [SigmaFinite μ] (n : ℕ) (r : ℝ) (t : E) :
    charFun (((iidSumLaw μ n).prod (iidSumLaw μ n)).map fun p ↦ r • (p.1 - p.2)) t =
      ((‖charFun μ (r • t)‖ ^ n : ℝ) : ℂ) ^ 2 := by
  rw [charFun_map_smul_comp (by fun_prop), Measure.charFun_map_sub_prod_self, charFun_iidSumLaw,
    norm_pow]

/-- For an infinitely divisible law `μ` and every `n`, the function `‖charFun μ‖ ^ (2 / (n + 1))`
is a characteristic function: that of the law of `x - y` under `ν ⊗ ν`, for an `(n + 1)`-st root
`ν` of `μ`. -/
theorem IsInfinitelyDivisible.exists_charFun_eq_norm_rpow [SecondCountableTopology E]
    {μ : Measure E} (h : IsInfinitelyDivisible μ) (n : ℕ) :
    ∃ ρ : ProbabilityMeasure E,
      ∀ t, charFun (ρ : Measure E) t = ((‖charFun μ t‖ ^ (2 / (n + 1 : ℝ)) : ℝ) : ℂ) := by
  obtain ⟨ν, hν, rfl⟩ := h.2 (n + 1) n.succ_pos
  refine ⟨⟨(ν.prod ν).map fun p ↦ p.1 - p.2, inferInstance⟩,
    fun t ↦ ?_⟩
  have hn : ((n + 1 : ℕ) : ℝ) * (2 / (n + 1 : ℝ)) = 2 := by
    push_cast
    field_simp
  rw [ProbabilityMeasure.coe_mk, Measure.charFun_map_sub_prod_self, charFun_iidSumLaw]
  have hpow : ‖charFun ν t ^ (n + 1)‖ ^ (2 / (n + 1 : ℝ)) = ‖charFun ν t‖ ^ 2 := by
    rw [norm_pow, ← Real.rpow_natCast _ (n + 1), ← Real.rpow_mul (norm_nonneg _), hn,
      Real.rpow_two]
  rw [hpow, ofReal_pow]

variable [FiniteDimensional ℝ E]

/-- **Convergence of symmetrized sums.** Let `μ` and `ν` be probability laws on a finite-dimensional
real inner product space, and for each `i` let `x` and `y` be independent, each the sum of `k i`
independent draws from `μ`. Then `r i • (x - y)` converges in distribution to the difference of two
independent draws from `ν` exactly when `‖charFun μ (r i • t)‖ ^ k i → ‖charFun ν t‖` for
every `t`. -/
theorem tendstoInDistribution_smul_sub_prod_iidSumLaw_iff {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {k : ℕ → ℕ} {r : ℕ → ℝ} :
    TendstoInDistribution (fun i (p : E × E) ↦ r i • (p.1 - p.2)) atTop (fun p ↦ p.1 - p.2)
        (fun i ↦ (iidSumLaw μ (k i)).prod (iidSumLaw μ (k i))) (ν.prod ν) ↔
      ∀ t, Tendsto (fun i ↦ ‖charFun μ (r i • t)‖ ^ k i) atTop (𝓝 ‖charFun ν t‖) := by
  rw [tendstoInDistribution_iff_tendsto_charFun (fun _ ↦ by fun_prop) (by fun_prop)]
  refine forall_congr' fun t ↦ ?_
  simp_rw [Measure.charFun_map_smul_sub_prod_iidSumLaw, Measure.charFun_map_sub_prod_self,
    ← ofReal_pow]
  rw [tendsto_ofReal_iff]
  exact ⟨fun h ↦ by simpa [Real.sqrt_sq, pow_nonneg] using h.sqrt, fun h ↦ h.pow 2⟩

/-- **No zeros.** The characteristic function of an infinitely divisible law on a
finite-dimensional real inner product space has no zeros. -/
theorem IsInfinitelyDivisible.charFun_ne_zero {μ : Measure E} (h : IsInfinitelyDivisible μ)
    (t : E) : charFun μ t ≠ 0 :=
  charFun_ne_zero_of_forall_exists_charFun_eq_norm_rpow h.exists_charFun_eq_norm_rpow t

/-- The characteristic function of a weak limit of infinitely divisible laws on a
finite-dimensional real inner product space has no zeros. -/
theorem charFun_ne_zero_of_tendsto {μ : ℕ → ProbabilityMeasure E} {μ₀ : ProbabilityMeasure E}
    (h : Tendsto μ atTop (𝓝 μ₀)) (hμ : ∀ k, IsInfinitelyDivisible (μ k : Measure E)) (t : E) :
    charFun (μ₀ : Measure E) t ≠ 0 := by
  refine charFun_ne_zero_of_forall_exists_charFun_eq_norm_rpow (fun n ↦ ?_) t
  choose ρ hρ using fun k ↦ (hμ k).exists_charFun_eq_norm_rpow n
  have hp : (0 : ℝ) ≤ 2 / (n + 1 : ℝ) := by positivity
  have hc : Continuous fun s ↦ ((‖charFun (μ₀ : Measure E) s‖ ^ (2 / (n + 1 : ℝ)) : ℝ) : ℂ) :=
    continuous_ofReal.comp
      (continuous_charFun_of_opensMeasurableSpace.norm.rpow_const fun _ ↦ Or.inr hp)
  obtain ⟨ρ₀, ⟨hρ₀, -⟩, -⟩ := exists_probabilityMeasure_of_tendsto_charFun (l := atTop)
    hc.continuousAt fun s ↦ by
      refine Tendsto.congr (fun k ↦ (hρ k s).symm) ?_
      exact (continuous_ofReal.tendsto _).comp
        ((((tendstoLocallyUniformly_charFun h).tendstoLocallyUniformlyOn (s := Set.univ)).tendsto_at
          (Set.mem_univ s)).norm.rpow_const (Or.inr hp))
  exact ⟨ρ₀, fun s ↦ congrFun hρ₀ s⟩

end InnerProductSpace

/-- **Roots.** If an infinitely divisible law `μ` on `ℝ` is the law of the sum of `n ≥ 1`
independent draws from a probability law `ν`, then the characteristic function of `ν` is
`exp (distLog (charFun μ) / n)`, where `distLog (charFun μ)` is the continuous logarithm of
`charFun μ` vanishing at `0`. -/
theorem IsInfinitelyDivisible.charFun_root {μ ν : Measure ℝ} (hμ : IsInfinitelyDivisible μ)
    [IsProbabilityMeasure ν] {n : ℕ} (hn : 0 < n) (hν : iidSumLaw ν n = μ) (t : ℝ) :
    charFun ν t = cexp (distLog (charFun μ) t / n) :=
  congrFun (eq_cexp_distLog_div hμ.charFun_ne_zero continuous_charFun_of_opensMeasurableSpace
    (by simp) hn.ne' fun s ↦ by rw [← charFun_iidSumLaw, hν]) t

/-- **Weak limits.** A weak limit of infinitely divisible laws on `ℝ` is infinitely divisible. -/
theorem isInfinitelyDivisible_of_tendsto {μ : ℕ → ProbabilityMeasure ℝ}
    {μ₀ : ProbabilityMeasure ℝ} (h : Tendsto μ atTop (𝓝 μ₀))
    (hμ : ∀ n, IsInfinitelyDivisible (μ n : Measure ℝ)) :
    IsInfinitelyDivisible (μ₀ : Measure ℝ) := by
  refine ⟨inferInstance, fun n hn ↦ ?_⟩
  have hne₀ := charFun_ne_zero_of_tendsto h hμ
  -- The characteristic functions of the `n`-th roots `ν k` of `μ k` are
  -- `exp (distLog (charFun (μ k)) / n)`.
  choose ν hν hνμ using fun k ↦ (hμ k).2 n hn
  have hroot (k : ℕ) :
      charFun (ν k) = fun t ↦ cexp (distLog (charFun (μ k : Measure ℝ)) t / n) :=
    have := hν k -- instance for `charFun_root`
    funext ((hμ k).charFun_root hn (hνμ k))
  have hlog := tendstoLocallyUniformly_distLog
    (fun k ↦ continuous_charFun_of_opensMeasurableSpace) (fun k ↦ by simp)
    (fun k ↦ (hμ k).charFun_ne_zero) hne₀ (tendstoLocallyUniformly_charFun h)
  have hχ : Continuous fun t ↦ cexp (distLog (charFun (μ₀ : Measure ℝ)) t / n) :=
    ((continuous_distLog continuous_charFun_of_opensMeasurableSpace (by simp)
      hne₀).div_const _).cexp
  obtain ⟨ν₀, ⟨hν₀, -⟩, -⟩ := exists_probabilityMeasure_of_tendsto_charFun (l := atTop)
    (μ := fun k ↦ ⟨ν k, hν k⟩) hχ.continuousAt fun t ↦ by
      simp only [ProbabilityMeasure.coe_mk, hroot]
      exact (((hlog.tendstoLocallyUniformlyOn (s := Set.univ)).tendsto_at
        (Set.mem_univ t)).div_const _).cexp
  refine ⟨ν₀, inferInstance, Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
  rw [charFun_iidSumLaw, hν₀]
  exact cexp_distLog_div_pow continuous_charFun_of_opensMeasurableSpace (by simp) hne₀ hn.ne' t

end TauCeti
