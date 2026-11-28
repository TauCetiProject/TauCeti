/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Basic
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Generator

/-!
# Approximation of measure entropy by increasing σ-algebras

If increasing sub-σ-algebras generate the ambient σ-algebra modulo null sets, the
Kolmogorov–Sinai entropy is the supremum of the rates of finite labels measurable for
one of the sub-σ-algebras. This also gives the entropy as the supremum of the rates of
any refining sequence of finite labels generating modulo null sets.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {X : Type*} {mX : MeasurableSpace X} {μ : Measure X} [IsProbabilityMeasure μ]
  {T : X → X}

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
