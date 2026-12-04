/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.MeasureTheory.Group.Convolution.Power
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.Analysis.Complex.ContinuousLog.DistLog
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.LocallyUniform
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Wiener
import TauCeti.MeasureTheory.Measure.LevyConvergence
import TauCeti.Probability.Independence.ConvolutionPower

/-!
# Infinitely divisible laws

The law of the sum of `n` independent draws from a measure `μ` on an additive monoid is
`TauCeti.iidSumLaw μ n`, the push-forward of the product law `Measure.pi` under the sum map. A
probability law `μ` is *infinitely divisible* (`TauCeti.IsInfinitelyDivisible`) when for every
`n ≥ 1` it is `iidSumLaw ν n` for some probability law `ν` on the same space, an `n`-th root of
`μ`.

On a real inner product space the characteristic function of `iidSumLaw ν n` is `(charFun ν)ⁿ`.
This gives the closure properties below, all through the uniqueness of characteristic functions.

* **No zeros.** If `ν` is an `(n + 1)`-st root of `μ`, the symmetrized law of `x - y` under
  `ν ⊗ ν` has characteristic function `‖charFun μ‖ ^ (2 / (n + 1))`. These functions tend to the
  indicator of `{charFun μ ≠ 0}`, which is equal to `1` near `0`; by Lévy's continuity theorem the
  limit is a characteristic function, hence continuous, and the line or space is connected, so
  `charFun μ` has no zeros.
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

* `TauCeti.iidSumLaw_eq_convolutionPower`, `TauCeti.charFun_iidSumLaw`: for a finite measure,
  `iidSumLaw μ n` is the `n`-th convolution power of `μ`; for a σ-finite measure its
  characteristic function is `(charFun μ)ⁿ`.
* `TauCeti.IsInfinitelyDivisible.charFun_ne_zero`: the characteristic function of an infinitely
  divisible law has no zeros.
* `TauCeti.IsInfinitelyDivisible.conv`, `TauCeti.IsInfinitelyDivisible.map_smul_add`: convolutions
  and affine images of infinitely divisible laws are infinitely divisible.
* `TauCeti.isInfinitelyDivisible_of_tendsto`: a weak limit of infinitely divisible laws on `ℝ` is
  infinitely divisible.

## References

* A. Klenke, *Probability Theory: A Comprehensive Course*, 3rd ed., Universitext, Springer,
  2020, Definition 16.1, Exercise 16.1.2 and Corollary 16.9.
* V. V. Petrov, *Sums of Independent Random Variables*, Springer, 1975, Theorems II.1–II.3.
* O. Kallenberg, *Foundations of Modern Probability*, 2nd ed., Springer, 2002, Theorem 7.7.

The proof that the characteristic function has no zeros follows
`CKMA/Probability/InfinitelyDivisible/CharRoot.lean` (`charFun_ne_zero_of_isInfinitelyDivisible`)
of the CKMA project, https://github.com/bjbraams/lean-CKMA, which defines infinite divisibility
through convolution powers.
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

/-- For a finite measure `μ`, `iidSumLaw μ n` is the `n`-th convolution power of `μ`. -/
theorem iidSumLaw_eq_convolutionPower [MeasurableAdd₂ α] (μ : Measure α) [IsFiniteMeasure μ]
    (n : ℕ) : iidSumLaw μ n = μ.convolutionPower n := by
  -- Write `μ = c • ν` with `ν` a probability law (`ν = δ₀` when `μ = 0`); both sides scale by
  -- `c ^ n`.
  obtain ⟨c, ν, hν, rfl⟩ : ∃ (c : ℝ≥0) (ν : Measure α), IsProbabilityMeasure ν ∧ μ = c • ν := by
    rcases eq_zero_or_neZero μ with rfl | hμ
    · exact ⟨0, Measure.dirac 0, inferInstance, by simp⟩
    refine ⟨(μ Set.univ).toNNReal, (μ Set.univ)⁻¹ • μ, inferInstance, ?_⟩
    rw [ENNReal.smul_def, ENNReal.coe_toNNReal (measure_ne_top μ _), smul_smul,
      ENNReal.mul_inv_cancel (NeZero.ne _) (measure_ne_top μ _), one_smul]
  rw [iidSumLaw_def, Measure.pi_smul, Measure.map_smul, Measure.map_sum_pi_eq_convolutionPower,
    Fintype.card_fin, ENNReal.smul_def, ENNReal.smul_def, Measure.convolutionPower_smul]
  · simp
  · exact (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i).aemeasurable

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

end Defs

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- The characteristic function of `iidSumLaw μ n` for a σ-finite measure `μ` is
`(charFun μ)ⁿ`. For an infinite measure both sides are `0` when `n ≥ 1`. -/
@[simp]
theorem charFun_iidSumLaw [SecondCountableTopology E] (μ : Measure E) [SigmaFinite μ]
    (n : ℕ) (t : E) : charFun (iidSumLaw μ n) t = charFun μ t ^ n := by
  by_cases hμ : IsFiniteMeasure μ
  · rw [iidSumLaw_eq_convolutionPower, Measure.charFun_convolutionPower]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  -- `iidSumLaw μ n` has total mass `(μ univ) ^ n = ∞`, so both characteristic functions are `0`.
  have hlaw : ¬ IsFiniteMeasure (iidSumLaw μ n) := by
    rw [not_isFiniteMeasure_iff, iidSumLaw_def,
      Measure.map_apply (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
        MeasurableSet.univ, Set.preimage_univ, Measure.pi_univ, Finset.prod_const,
      not_isFiniteMeasure_iff.1 hμ, Finset.card_univ, Fintype.card_fin, ENNReal.top_pow hn.ne']
  rw [charFun_of_not_isFiniteMeasure hlaw, charFun_of_not_isFiniteMeasure hμ, Pi.zero_apply,
    zero_pow hn.ne']

/-- **Convolution.** The convolution of two infinitely divisible laws is infinitely divisible:
the convolutions of their `n`-th roots are `n`-th roots of the convolution. -/
theorem IsInfinitelyDivisible.conv [CompleteSpace E] [SecondCountableTopology E]
    {μ ν : Measure E} (hμ : IsInfinitelyDivisible μ) (hν : IsInfinitelyDivisible ν) :
    IsInfinitelyDivisible (μ ∗ ν) := by
  have := hμ.1
  have := hν.1
  refine ⟨inferInstance, fun n hn ↦ ?_⟩
  obtain ⟨μ', hμ', rfl⟩ := hμ.2 n hn
  obtain ⟨ν', hν', rfl⟩ := hν.2 n hn
  refine ⟨μ' ∗ ν', inferInstance, Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
  rw [charFun_iidSumLaw, charFun_conv, charFun_conv, mul_pow, charFun_iidSumLaw,
    charFun_iidSumLaw]

/-- **Affine images.** The image of an infinitely divisible law under `x ↦ a • x + b` is
infinitely divisible: the image of an `n`-th root under `x ↦ a • x + n⁻¹ • b` is an `n`-th root
of it. -/
theorem IsInfinitelyDivisible.map_smul_add [CompleteSpace E] [SecondCountableTopology E]
    {μ : Measure E} (h : IsInfinitelyDivisible μ) (a : ℝ) (b : E) :
    IsInfinitelyDivisible (μ.map fun x ↦ a • x + b) := by
  have := h.1
  -- The characteristic function of an affine image.
  have hmap (ν : Measure E) (c : E) (t : E) :
      charFun (ν.map fun x ↦ a • x + c) t = charFun ν (a • t) * cexp (inner ℝ c t * I) := by
    rw [show (fun x ↦ a • x + c) = (· + c) ∘ (a • ·) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), charFun_map_add_const, charFun_map_smul]
  refine ⟨inferInstance, fun n hn ↦ ?_⟩
  obtain ⟨ν, hν, rfl⟩ := h.2 n hn
  refine ⟨ν.map fun x ↦ a • x + (n : ℝ)⁻¹ • b, inferInstance,
    Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
  rw [charFun_iidSumLaw, hmap, hmap, charFun_iidSumLaw, mul_pow, ← Complex.exp_natCast_mul,
    inner_smul_left]
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  congr 2
  simp only [RCLike.conj_to_real, ofReal_mul, ofReal_inv, ofReal_natCast]
  field_simp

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
  rw [ProbabilityMeasure.coe_mk, charFun_map_sub_prod, mul_conj, normSq_eq_norm_sq,
    charFun_iidSumLaw, norm_pow, ← Real.rpow_natCast _ (n + 1), ← Real.rpow_mul (norm_nonneg _), hn,
    Real.rpow_two]

variable [FiniteDimensional ℝ E]

/-- If for every `n` the function `‖charFun μ‖ ^ (2 / (n + 1))` is the characteristic function of
a probability measure, then `charFun μ` has no zeros. The limit of these functions as `n → ∞` is
the indicator of `{charFun μ ≠ 0}`, which is a characteristic function by Lévy's continuity
theorem, hence continuous. -/
theorem charFun_ne_zero_of_forall_exists_charFun_eq_norm_rpow {μ : Measure E}
    (h : ∀ n : ℕ, ∃ ρ : ProbabilityMeasure E,
      ∀ t, charFun (ρ : Measure E) t = ((‖charFun μ t‖ ^ (2 / (n + 1 : ℝ)) : ℝ) : ℂ)) (t : E) :
    charFun μ t ≠ 0 := by
  choose ρ hρ using h
  have h0 : charFun μ 0 ≠ 0 := fun h0 ↦ by
    simpa [h0] using hρ 0 0
  have hopen : IsOpen {s | charFun μ s ≠ 0} :=
    isOpen_ne_fun continuous_charFun_of_opensMeasurableSpace continuous_const
  set g : E → ℂ := fun s ↦ if charFun μ s = 0 then 0 else 1
  have hg : ContinuousAt g 0 :=
    (continuousAt_const (y := (1 : ℂ))).congr
      (eventually_of_mem (hopen.mem_nhds h0) fun s (hs : charFun μ s ≠ 0) ↦ by simp [g, hs])
  have hexp : Tendsto (fun n : ℕ ↦ 2 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
  have hlim (s : E) : Tendsto (fun n ↦ charFun (ρ n : Measure E) s) atTop (𝓝 (g s)) := by
    simp only [hρ, g]
    split_ifs with hs
    · refine tendsto_const_nhds.congr fun n ↦ ?_
      rw [hs, norm_zero, Real.zero_rpow (by positivity), ofReal_zero]
    · have := (continuous_ofReal.tendsto _).comp
        ((Real.continuousAt_const_rpow (norm_ne_zero_iff.2 hs)).tendsto.comp hexp)
      rwa [Real.rpow_zero, ofReal_one] at this
  obtain ⟨ρ₀, ⟨hρ₀, -⟩, -⟩ := exists_probabilityMeasure_of_tendsto_charFun hg hlim
  -- `{charFun μ ≠ 0} = {g = 1}` is also closed, since `g = charFun ρ₀` is continuous.
  have hclosed : IsClosed {s | charFun μ s ≠ 0} := by
    have hset : {s | charFun μ s ≠ 0} = {s | g s = 1} := by
      ext s
      by_cases hs : charFun μ s = 0 <;> simp [g, hs]
    rw [hset, ← hρ₀]
    exact isClosed_eq continuous_charFun_of_opensMeasurableSpace continuous_const
  have huniv := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, h0⟩
  exact Set.eq_univ_iff_forall.1 huniv t

/-- **No zeros.** The characteristic function of an infinitely divisible law on a
finite-dimensional real inner product space has no zeros. -/
theorem IsInfinitelyDivisible.charFun_ne_zero {μ : Measure E} (h : IsInfinitelyDivisible μ)
    (t : E) : charFun μ t ≠ 0 :=
  charFun_ne_zero_of_forall_exists_charFun_eq_norm_rpow h.exists_charFun_eq_norm_rpow t

/-- The characteristic function of a weak limit of infinitely divisible laws has no zeros. -/
theorem charFun_ne_zero_of_tendsto {μ : ℕ → ProbabilityMeasure E} {μ₀ : ProbabilityMeasure E}
    (h : Tendsto μ atTop (𝓝 μ₀)) (hμ : ∀ k, IsInfinitelyDivisible (μ k : Measure E)) (t : E) :
    charFun (μ₀ : Measure E) t ≠ 0 := by
  refine charFun_ne_zero_of_forall_exists_charFun_eq_norm_rpow (fun n ↦ ?_) t
  choose ρ hρ using fun k ↦ (hμ k).exists_charFun_eq_norm_rpow n
  have hp : (0 : ℝ) ≤ 2 / (n + 1 : ℝ) := by positivity
  have hc : Continuous fun s ↦ ((‖charFun (μ₀ : Measure E) s‖ ^ (2 / (n + 1 : ℝ)) : ℝ) : ℂ) :=
    continuous_ofReal.comp
      (continuous_charFun_of_opensMeasurableSpace.norm.rpow_const fun _ ↦ Or.inr hp)
  obtain ⟨ρ₀, ⟨hρ₀, -⟩, -⟩ := exists_probabilityMeasure_of_tendsto_charFun hc.continuousAt
    fun s ↦ by
      refine Tendsto.congr (fun k ↦ (hρ k s).symm) ?_
      exact (continuous_ofReal.tendsto _).comp
        ((((tendstoLocallyUniformly_charFun h).tendstoLocallyUniformlyOn (s := Set.univ)).tendsto_at
          (Set.mem_univ s)).norm.rpow_const (Or.inr hp))
  exact ⟨ρ₀, fun s ↦ congrFun hρ₀ s⟩

end InnerProductSpace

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
      charFun (ν k) = fun t ↦ cexp (distLog (charFun (μ k : Measure ℝ)) t / n) := by
    have := hν k
    exact eq_cexp_distLog_div (hμ k).charFun_ne_zero continuous_charFun_of_opensMeasurableSpace
      (by simp) hn.ne' fun t ↦ by rw [← charFun_iidSumLaw, hνμ k]
  have hlog := tendstoLocallyUniformly_distLog
    (fun k ↦ continuous_charFun_of_opensMeasurableSpace) (fun k ↦ by simp)
    (fun k ↦ (hμ k).charFun_ne_zero) hne₀ (tendstoLocallyUniformly_charFun h)
  have hχ : Continuous fun t ↦ cexp (distLog (charFun (μ₀ : Measure ℝ)) t / n) :=
    ((continuous_distLog continuous_charFun_of_opensMeasurableSpace (by simp)
      hne₀).div_const _).cexp
  obtain ⟨ν₀, ⟨hν₀, -⟩, -⟩ := exists_probabilityMeasure_of_tendsto_charFun
    (μ := fun k ↦ ⟨ν k, hν k⟩) hχ.continuousAt fun t ↦ by
      simp only [ProbabilityMeasure.coe_mk, hroot]
      exact (((hlog.tendstoLocallyUniformlyOn (s := Set.univ)).tendsto_at
        (Set.mem_univ t)).div_const _).cexp
  refine ⟨ν₀, inferInstance, Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
  rw [charFun_iidSumLaw, hν₀]
  exact cexp_distLog_div_pow continuous_charFun_of_opensMeasurableSpace (by simp) hne₀ hn.ne' t

end TauCeti
