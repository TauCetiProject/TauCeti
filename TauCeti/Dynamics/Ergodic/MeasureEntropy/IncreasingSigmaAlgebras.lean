/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Basic
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.Dynamics.Ergodic.MeasureEntropy.FinitePartition
import TauCeti.InformationTheory.PartitionEntropy.Mismatch
import TauCeti.MeasureTheory.Measure.MonotoneApproximation

/-!
# Approximation of measure entropy by increasing σ-algebras

If increasing sub-σ-algebras generate the ambient σ-algebra modulo null sets, the
Kolmogorov–Sinai entropy is the supremum of the rates of finite labels measurable for
one of the sub-σ-algebras. This also gives the entropy as the supremum of the rates of
any refining sequence of finite labels generating modulo null sets.
-/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace TauCeti

variable {X κ : Type*} {mX : MeasurableSpace X} {μ : Measure X} {T : X → X}

/-- A bound on the rates of finite labels measurable for members of an increasing sequence of
sub-σ-algebras that generate modulo null sets also bounds the rate of any measurable finite
label of the same type. -/
theorem partitionEntropyRate_le_of_monotone [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) {m : ℕ → MeasurableSpace X}
    (hm : Monotone m) (hle : ∀ n, m n ≤ mX)
    (hgen : ∀ s : Set X, MeasurableSet s → ∃ t : Set X, MeasurableSet[⨆ n, m n] t ∧ s =ᵐ[μ] t)
    [Finite κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] {η : X → κ} (hη : Measurable η)
    {c : ℝ≥0∞} (hc : ∀ n (b : X → κ), Measurable[m n] b → partitionEntropyRate μ T b ≤ c) :
    partitionEntropyRate μ T η ≤ c := by
  classical
  have := Fintype.ofFinite κ
  have hε (k : ℕ) : (0 : ℝ≥0∞) < ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _)
  choose N b hfiber happrox using fun k : ℕ ↦
    exists_measure_ne_le_of_monotone hm hle hgen hη (hε k)
  have hb (k : ℕ) : Measurable[m (N k)] (b k) := by
    let := m (N k)
    exact measurable_to_countable' (hfiber k)
  have hb' (k : ℕ) : Measurable (b k) := (hb k).mono (hle _) le_rfl
  have hbound : Tendsto (fun k : ℕ ↦ (Fintype.card κ : ℝ≥0∞) * ((k + 1 : ℕ) : ℝ≥0∞)⁻¹)
      atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1))
      (Or.inr (ENNReal.natCast_ne_top _))
  have hsmall : Tendsto (fun k ↦ μ.real {x | η x ≠ b k x}) atTop (𝓝 0) := by
    have h : Tendsto (fun k ↦ μ {x | η x ≠ b k x}) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound (fun _ ↦ zero_le) happrox
    simpa only [measureReal_def, ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  have hlim := (tendsto_const_nhds (x := c)).add
    (tendsto_countablePartitionEntropy_mismatchLabel hη hb' hsmall)
  rw [add_zero] at hlim
  exact ge_of_tendsto' hlim fun k ↦
    (partitionEntropyRate_le_add_conditionalPartitionEntropy hT hη (hb' k)).trans
      (add_le_add (hc (N k) (b k) (hb k))
        (conditionalPartitionEntropy_le_countablePartitionEntropy_mismatchLabel hη (hb' k)))

/-- **Entropy rates under generating labels.** Let `ζ N` be measurable countable labels whose
σ-algebras increase and generate the σ-algebra of `X` modulo `μ`-null sets, with entropy rates
`h(T, ζ N) ≤ c`. Then every measurable finite label `η` has `h(T, η) ≤ c`. -/
theorem partitionEntropyRate_le_of_monotone_comap [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) {α : ℕ → Type*} [∀ N, MeasurableSpace (α N)]
    [∀ N, Countable (α N)] {ζ : ∀ N, X → α N}
    (hζ : ∀ N, Measurable (ζ N))
    (hmono : Monotone fun N ↦ MeasurableSpace.comap (ζ N) inferInstance)
    (hgen : ∀ s : Set X, MeasurableSet s → ∃ t : Set X,
      MeasurableSet[⨆ N, MeasurableSpace.comap (ζ N) inferInstance] t ∧ s =ᵐ[μ] t)
    {c : ℝ≥0∞} (hc : ∀ N, partitionEntropyRate μ T (ζ N) ≤ c)
    [Finite κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] {η : X → κ}
    (hη : Measurable η) :
    partitionEntropyRate μ T η ≤ c := by
  classical
  refine partitionEntropyRate_le_of_monotone hT hmono (fun N ↦ (hζ N).comap_le)
    hgen hη fun N b hb ↦ ?_
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
  let g := Function.extend (ζ N) b fun _ ↦ η x₀
  have heq : g ∘ ζ N = b := by
    funext x
    exact hb.factorsThrough.extend_apply (fun _ ↦ η x₀) x
  rw [← heq]
  exact (partitionEntropyRate_comp_le T (ζ N) g).trans (hc N)

variable [IsProbabilityMeasure μ]

/-- The entropy of a system is the supremum of the rates of finite labels from an increasing
family of sub-σ-algebras that generates modulo null sets. -/
theorem measureEntropy_eq_iSup_of_monotone (hT : MeasurePreserving T μ μ)
    {m : ℕ → MeasurableSpace X} (hm : Monotone m) (hle : ∀ n, m n ≤ mX)
    (hgen : ∀ s : Set X, MeasurableSet s → ∃ t : Set X, MeasurableSet[⨆ n, m n] t ∧ s =ᵐ[μ] t) :
    measureEntropy μ T =
      ⨆ (n : ℕ) (k : ℕ) (a : X → Fin k) (_ : Measurable[m n] a), partitionEntropyRate μ T a := by
  refine le_antisymm ?_ (iSup₂_le fun n k ↦ iSup₂_le fun a ha ↦
    partitionEntropyRate_le_measureEntropy_of_finite T (ha.mono (hle n) le_rfl))
  rw [measureEntropy_eq_iSup_fin hT]
  exact iSup₂_le fun k a ↦ iSup_le fun ha ↦
    partitionEntropyRate_le_of_monotone hT hm hle hgen ha fun n b hb ↦
      le_iSup_of_le n <| le_iSup_of_le k <| le_iSup_of_le b <|
        le_iSup (fun _ : Measurable[m n] b ↦ partitionEntropyRate μ T b) hb

/-- If the σ-algebras of a sequence of measurable finite labels increase and generate
modulo null sets, their entropy rates have supremum equal to the entropy of the system. -/
theorem measureEntropy_eq_iSup_of_monotone_comap (hT : MeasurePreserving T μ μ)
    {α : ℕ → Type*} [∀ n, Finite (α n)] [∀ n, MeasurableSpace (α n)]
    [∀ n, MeasurableSingletonClass (α n)] {ζ : ∀ n, X → α n} (hζ : ∀ n, Measurable (ζ n))
    (hm : Monotone fun n ↦ MeasurableSpace.comap (ζ n) inferInstance)
    (hgen : ∀ s : Set X, MeasurableSet s → ∃ t : Set X,
      MeasurableSet[⨆ n, MeasurableSpace.comap (ζ n) inferInstance] t ∧ s =ᵐ[μ] t) :
    measureEntropy μ T = ⨆ n, partitionEntropyRate μ T (ζ n) := by
  refine le_antisymm ?_ (iSup_le fun n ↦ partitionEntropyRate_le_measureEntropy_of_finite T (hζ n))
  rw [measureEntropy_eq_iSup_fin hT]
  exact iSup₂_le fun _ _ ↦ iSup_le fun ha ↦
    partitionEntropyRate_le_of_monotone_comap hT hζ hm hgen
      (fun n ↦ le_iSup (fun j ↦ partitionEntropyRate μ T (ζ j)) n) ha

end TauCeti
