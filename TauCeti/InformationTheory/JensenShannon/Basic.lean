/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Pi
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
import TauCeti.MeasureTheory.Measure.Smul
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# The Jensen–Shannon divergence

For a weight `α ∈ [0, 1]`, the Jensen–Shannon divergence of two measures `μ` and `ν` is the average
Kullback–Leibler divergence from their mixture:
`JS_α(μ, ν) = α KL(μ ‖ α μ + (1 - α) ν) + (1 - α) KL(ν ‖ α μ + (1 - α) ν)`.
For probability measures `μ` and `ν`, it is the information that an observation gives about a bit:
draw a bit which is `false` with probability `α`, and then an observation from `μ` or `ν` according
to the bit.

It is finite for all finite measures, even mutually singular ones, and for `0 < α < 1` it vanishes
only if `μ = ν`. The compensation identity
`α KL(μ ‖ ξ) + (1 - α) KL(ν ‖ ξ) = JS_α(μ, ν) + KL(α μ + (1 - α) ν ‖ ξ)`
shows that the mixture is the unique best common reference measure for `μ` and `ν`. Upper bounds on
the divergence follow by choosing `ξ`: for finite products of probability measures, a product
measure `ξ` gives subadditivity, and for finite measures, `ξ = ν` gives `JS_α(μ, ν) ≤ α KL(μ ‖ ν)`.

## Main definitions

* `TauCeti.jensenShannon α μ ν`: the Jensen–Shannon divergence of weight `α : ℝ≥0`. It is meant for
  `α ≤ 1`; for `α > 1` the truncated subtraction makes the second weight `0`.

## Main results

* `TauCeti.jensenShannon_symm`, `TauCeti.jensenShannon_ne_top`, `TauCeti.jensenShannon_eq_zero_iff`:
  symmetry, finiteness and zeros.
* `TauCeti.jensenShannon_comp_right_le`, `TauCeti.jensenShannon_map_le`: data processing.
* `TauCeti.mul_klDiv_add_mul_klDiv_eq_jensenShannon_add`: the compensation identity.
* `TauCeti.jensenShannon_eq_iInf_klDiv`: the variational formula, and
  `TauCeti.mul_klDiv_add_mul_klDiv_eq_jensenShannon_iff`: the mixture is the only minimizer.
* `TauCeti.jensenShannon_le_mul_klDiv`: `JS_α(μ, ν) ≤ α KL(μ ‖ ν)`.
* `TauCeti.jensenShannon_pi_le`: subadditivity for finite products of probability measures.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
files `Statlib/Divergence/JensenShannon/Basic.lean` and
`Statlib/Divergence/JensenShannon/Variational.lean` by Rémy Degenne.

## References

* J. Lin, *Divergence measures based on the Shannon entropy*, IEEE Transactions on Information
  Theory 37 (1991), 145–151.
-/

public section

open MeasureTheory InformationTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {α : ℝ≥0} {μ ν : Measure X}

/-- The Jensen–Shannon divergence of weight `α` of two measures `μ` and `ν`: the average
`α KL(μ ‖ ξ) + (1 - α) KL(ν ‖ ξ)` of their Kullback–Leibler divergences from the mixture
`ξ = α • μ + (1 - α) • ν`. It is meant for `α ≤ 1`. -/
noncomputable def jensenShannon (α : ℝ≥0) (μ ν : Measure X) : ℝ≥0∞ :=
  α * klDiv μ (α • μ + (1 - α) • ν) + (1 - α : ℝ≥0) * klDiv ν (α • μ + (1 - α) • ν)

/-! ### First properties -/

/-- The defining formula of the Jensen–Shannon divergence. -/
theorem jensenShannon_def (α : ℝ≥0) (μ ν : Measure X) :
    jensenShannon α μ ν =
      α * klDiv μ (α • μ + (1 - α) • ν) + (1 - α : ℝ≥0) * klDiv ν (α • μ + (1 - α) • ν) :=
  (rfl)

/-- Exchanging the measures replaces the weight `α` by `1 - α`. -/
theorem jensenShannon_symm (hα : α ≤ 1) (μ ν : Measure X) :
    jensenShannon α μ ν = jensenShannon (1 - α) ν μ := by
  rw [jensenShannon_def, jensenShannon_def, tsub_tsub_cancel_of_le hα, add_comm (α • μ), add_comm]

/-- With weight `0`, the Jensen–Shannon divergence is `0`. -/
@[simp]
theorem jensenShannon_zero (μ ν : Measure X) [SigmaFinite ν] : jensenShannon 0 μ ν = 0 := by
  simp [jensenShannon_def]

/-- With weight `1`, the Jensen–Shannon divergence is `0`. -/
@[simp]
theorem jensenShannon_one (μ ν : Measure X) [SigmaFinite μ] : jensenShannon 1 μ ν = 0 := by
  simp [jensenShannon_def]

/-- The Jensen–Shannon divergence of a measure from itself is `0`. -/
@[simp]
theorem jensenShannon_self (hα : α ≤ 1) (μ : Measure X) [SigmaFinite μ] :
    jensenShannon α μ μ = 0 := by
  rw [jensenShannon_def, ← add_smul, add_tsub_cancel_of_le hα, one_smul]
  simp

/-- The Jensen–Shannon divergence of finite measures is finite, whether or not one of the measures
is absolutely continuous with respect to the other. -/
@[simp]
theorem jensenShannon_ne_top (α : ℝ≥0) (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    jensenShannon α μ ν ≠ ∞ := by
  -- A measure `ρ` with `c • ρ ≤ ξ` and `c ≠ 0` has a finite divergence from `ξ`.
  have key (c : ℝ≥0) (ρ ξ : Measure X) [IsFiniteMeasure ρ] [IsFiniteMeasure ξ] (h : c • ρ ≤ ξ) :
      c * klDiv ρ ξ ≠ ∞ := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    rw [← Measure.coe_nnreal_smul, Measure.smul_le_iff_le_inv_smul (ENNReal.coe_ne_zero.2 hc)
      ENNReal.coe_ne_top, ← ENNReal.coe_inv hc, Measure.coe_nnreal_smul] at h
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (klDiv_ne_top_of_le_smul h)
  rw [jensenShannon_def]
  exact ENNReal.add_ne_top.2 ⟨key _ _ _ (Measure.le_add_right le_rfl),
    key _ _ _ (Measure.le_add_left le_rfl)⟩

/-- For `0 < α < 1`, the Jensen–Shannon divergence of two finite measures vanishes exactly when the
measures are equal. -/
theorem jensenShannon_eq_zero_iff (hα0 : 0 < α) (hα1 : α < 1) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] : jensenShannon α μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ jensenShannon_self hα1.le μ⟩
  have h1α : 1 - α ≠ 0 := (tsub_pos_of_lt hα1).ne'
  simp only [jensenShannon_def, add_eq_zero, mul_eq_zero, ENNReal.coe_eq_zero, hα0.ne', h1α,
    false_or, klDiv_eq_zero_iff] at h
  exact h.1.trans h.2.symm

/-! ### Data processing -/

/-- **Data processing inequality** for the Jensen–Shannon divergence and a Markov kernel. -/
theorem jensenShannon_comp_right_le (α : ℝ≥0) (μ ν : Measure X) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (κ : Kernel X Y) [IsMarkovKernel κ] :
    jensenShannon α (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ jensenShannon α μ ν := by
  have h : α • (κ ∘ₘ μ) + (1 - α) • (κ ∘ₘ ν) = κ ∘ₘ (α • μ + (1 - α) • ν) := by
    simp_rw [Measure.comp_add, ← Measure.coe_nnreal_smul, Measure.comp_smul]
  rw [jensenShannon_def, jensenShannon_def, h]
  gcongr <;> exact klDiv_comp_right_le _ _ κ

/-- **Data processing inequality** for the Jensen–Shannon divergence and a measurable map. -/
theorem jensenShannon_map_le (α : ℝ≥0) (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {g : X → Y} (hg : Measurable g) :
    jensenShannon α (μ.map g) (ν.map g) ≤ jensenShannon α μ ν := by
  have h := jensenShannon_comp_right_le α μ ν (Kernel.deterministic g hg)
  rwa [Measure.deterministic_comp_eq_map, Measure.deterministic_comp_eq_map] at h

/-! ### The compensation identity and the variational formula -/

/-- **Compensation identity**: for finite measures `μ`, `ν` and `ξ`,
`α KL(μ ‖ ξ) + (1 - α) KL(ν ‖ ξ) = JS_α(μ, ν) + KL(α μ + (1 - α) ν ‖ ξ)`. Both sides may be
infinite. -/
theorem mul_klDiv_add_mul_klDiv_eq_jensenShannon_add (hα : α ≤ 1) (μ ν ξ : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ξ] :
    α * klDiv μ ξ + (1 - α : ℝ≥0) * klDiv ν ξ =
      jensenShannon α μ ν + klDiv (α • μ + (1 - α) • ν) ξ := by
  -- This is the compensation identity for the kernel `boolKernel μ ν` and a Bernoulli prior.
  set p : unitInterval := ⟨α, α.coe_nonneg, by exact_mod_cast hα⟩
  have hp : unitInterval.toNNReal p = α := rfl
  have hp' : unitInterval.toNNReal (unitInterval.symm p) = 1 - α := by
    ext
    simp [p, NNReal.coe_sub hα]
  have hπ (f : Bool → ℝ≥0∞) :
      ∫⁻ b, f b ∂bernoulliMeasure false true p = α * f false + (1 - α : ℝ≥0) * f true := by
    rw [Probability.lintegral_bernoulliMeasure, hp, hp']
    simp only [ENNReal.smul_def, smul_eq_mul]
  have hmix : Kernel.boolKernel μ ν ∘ₘ bernoulliMeasure false true p = α • μ + (1 - α) • ν := by
    rw [boolKernel_comp_measure, bernoulliMeasure_apply_singleton_left p (by simp),
      bernoulliMeasure_apply_singleton_right p (by simp), hp, hp', add_comm]
    simp only [Measure.coe_nnreal_smul]
  have h := lintegral_klDiv_eq_lintegral_klDiv_comp_add (μ := bernoulliMeasure false true p)
    (κ := Kernel.boolKernel μ ν) ξ
  rw [hmix, hπ, hπ] at h
  simpa [jensenShannon_def] using h

/-- The Jensen–Shannon divergence is at most the average Kullback–Leibler divergence of the two
measures from any finite measure `ξ`. -/
theorem jensenShannon_le_mul_klDiv_add_mul_klDiv (hα : α ≤ 1) (μ ν ξ : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ξ] :
    jensenShannon α μ ν ≤ α * klDiv μ ξ + (1 - α : ℝ≥0) * klDiv ν ξ := by
  rw [mul_klDiv_add_mul_klDiv_eq_jensenShannon_add hα]
  exact le_self_add

/-- The mixture `α μ + (1 - α) ν` is the only finite measure `ξ` for which the average divergence
`α KL(μ ‖ ξ) + (1 - α) KL(ν ‖ ξ)` is as small as the Jensen–Shannon divergence. -/
theorem mul_klDiv_add_mul_klDiv_eq_jensenShannon_iff (hα : α ≤ 1) {ξ : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ξ] :
    α * klDiv μ ξ + (1 - α : ℝ≥0) * klDiv ν ξ = jensenShannon α μ ν ↔
      ξ = α • μ + (1 - α) • ν := by
  rw [mul_klDiv_add_mul_klDiv_eq_jensenShannon_add hα]
  nth_rw 2 [← add_zero (jensenShannon α μ ν)]
  rw [ENNReal.add_right_inj (jensenShannon_ne_top α μ ν), klDiv_eq_zero_iff, eq_comm]

/-- **Variational formula**: the Jensen–Shannon divergence of two probability measures is the least
average divergence `α KL(μ ‖ ξ) + (1 - α) KL(ν ‖ ξ)` from a probability measure `ξ`. By
`mul_klDiv_add_mul_klDiv_eq_jensenShannon_iff`, the mixture attains the infimum, and it is the only
measure that does. -/
theorem jensenShannon_eq_iInf_klDiv (hα : α ≤ 1) (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    jensenShannon α μ ν = ⨅ (ξ : Measure X) (_ : IsProbabilityMeasure ξ),
      (α * klDiv μ ξ + (1 - α : ℝ≥0) * klDiv ν ξ) := by
  refine le_antisymm (le_iInf₂ fun ξ _ ↦ jensenShannon_le_mul_klDiv_add_mul_klDiv hα μ ν ξ) ?_
  have hw : (α : ℝ≥0∞) + (1 - α : ℝ≥0) = 1 := by exact_mod_cast add_tsub_cancel_of_le hα
  have hξ := MeasureTheory.isProbabilityMeasure_smul_add_smul hw μ ν
  simp only [Measure.coe_nnreal_smul] at hξ
  rw [jensenShannon_def]
  exact iInf₂_le _ hξ

/-- The Jensen–Shannon divergence of weight `α` is at most `α` times the Kullback–Leibler
divergence. -/
theorem jensenShannon_le_mul_klDiv (hα : α ≤ 1) (μ ν : Measure X) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] : jensenShannon α μ ν ≤ α * klDiv μ ν := by
  simpa using jensenShannon_le_mul_klDiv_add_mul_klDiv hα μ ν ν

/-! ### Products -/

section Pi

variable {ι : Type*} [Fintype ι]

/-- **Subadditivity** of the Jensen–Shannon divergence for finite products of probability measures.
The inequality can be strict: for pairs of mutually singular measures, all the divergences are equal
to the binary entropy of `α`. -/
theorem jensenShannon_pi_le (hα : α ≤ 1) {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ ν : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] :
    jensenShannon α (Measure.pi μ) (Measure.pi ν) ≤ ∑ i, jensenShannon α (μ i) (ν i) := by
  have hw : (α : ℝ≥0∞) + (1 - α : ℝ≥0) = 1 := by exact_mod_cast add_tsub_cancel_of_le hα
  have (i : ι) := MeasureTheory.isProbabilityMeasure_smul_add_smul hw (μ i) (ν i)
  simp only [Measure.coe_nnreal_smul] at this
  refine (jensenShannon_le_mul_klDiv_add_mul_klDiv hα _ _
    (Measure.pi fun i ↦ α • μ i + (1 - α) • ν i)).trans_eq ?_
  simp_rw [klDiv_pi, jensenShannon_def, Finset.mul_sum, ← Finset.sum_add_distrib]

/-- The Jensen–Shannon divergence of finite powers of two probability measures is at most the number
of factors times the divergence of one factor. -/
theorem jensenShannon_pi_const_le (hα : α ≤ 1) (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    jensenShannon α (Measure.pi fun _ : ι ↦ μ) (Measure.pi fun _ : ι ↦ ν) ≤
      Fintype.card ι * jensenShannon α μ ν := by
  simpa [nsmul_eq_mul] using jensenShannon_pi_le hα (fun _ : ι ↦ μ) (fun _ : ι ↦ ν)

end Pi

end TauCeti
