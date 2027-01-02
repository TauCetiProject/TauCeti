/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import TauCeti.Analysis.Convex.CountableDomination
import TauCeti.MeasureTheory.Order.EssentialSupremum

/-!
# Convex sets of functions closed under lower limits

Let `𝓔` be a convex set of functions with values in `[0, ∞]` which is closed under the pointwise
lower limit of sequences. Every sequence in `𝓔` is dominated, term by term up to finite constants,
by one element of `𝓔`, so there is an element of `𝓔` which is infinite wherever a term of the
sequence is. If moreover `𝓔` is nonempty and its elements are almost everywhere measurable for an
s-finite measure, then, up to a null set, there is a largest set on which an element of `𝓔` is
infinite.

## Main results

* `Convex.exists_forall_eq_top_of_liminf_mem`: for a sequence in `𝓔`, an element of `𝓔` is infinite
  wherever a term of the sequence is.
* `Convex.exists_forall_ae_eq_top_of_liminf_mem`: for an s-finite measure, an element of `𝓔` is
  almost everywhere infinite wherever another one is.

## Provenance

The second result generalizes `IsEVarClass.exists_forall_ae_eq_top` of Statlib
(https://github.com/stat-lib/statlib), commit `8c95743db43600d829d675bf3f8675be65e1ef10`,
Apache 2.0, Copyright (c) 2025 Rémy Degenne: file `Statlib/EValues/EVarClass.lean` by Rémy Degenne.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace Convex

variable {𝓧 : Type*} {𝓔 : Set (𝓧 → ℝ≥0∞)}

/-- For a sequence `X` in a convex set of functions which is closed under the lower limit of
sequences, an element of the set is infinite wherever a term of `X` is. -/
theorem exists_forall_eq_top_of_liminf_mem (h𝓔 : Convex ℝ≥0∞ 𝓔)
    (h_liminf : ∀ X : ℕ → 𝓧 → ℝ≥0∞, (∀ n, X n ∈ 𝓔) → (fun ω ↦ liminf (X · ω) atTop) ∈ 𝓔)
    {X : ℕ → 𝓧 → ℝ≥0∞} (hX : ∀ n, X n ∈ 𝓔) :
    ∃ Z ∈ 𝓔, ∀ n ω, X n ω = ∞ → Z ω = ∞ := by
  obtain ⟨W, hW, hXW⟩ := h𝓔.exists_forall_le_two_pow_mul_of_liminf_mem h_liminf hX
  exact ⟨W, hW, fun n ω hω ↦ by simpa [hω, ENNReal.mul_eq_top] using hXW n ω⟩

/-- For an s-finite measure `P`, a nonempty convex set of `P`-almost everywhere measurable functions
which is closed under the lower limit of sequences has an element `Z` which is infinite wherever
another element `X` is, up to a `P`-null set, which depends on `X`. -/
theorem exists_forall_ae_eq_top_of_liminf_mem {m𝓧 : MeasurableSpace 𝓧} {P : Measure 𝓧}
    [SFinite P] (h𝓔 : Convex ℝ≥0∞ 𝓔)
    (h_liminf : ∀ X : ℕ → 𝓧 → ℝ≥0∞, (∀ n, X n ∈ 𝓔) → (fun ω ↦ liminf (X · ω) atTop) ∈ 𝓔)
    (h_ne : 𝓔.Nonempty) (h_meas : ∀ X ∈ 𝓔, AEMeasurable X P) :
    ∃ Z ∈ 𝓔, ∀ X ∈ 𝓔, ∀ᵐ ω ∂P, X ω = ∞ → Z ω = ∞ := by
  -- the indicators of the sets `{X = ∞}` have an almost everywhere largest element
  let φ : ℝ≥0∞ → ℝ≥0∞ := indicator {∞} 1
  have hφ : Measurable φ := measurable_one.indicator (measurableSet_singleton _)
  have hφ_le {x z : ℝ≥0∞} : φ x ≤ φ z ↔ (x = ∞ → z = ∞) := by
    by_cases hx : x = ∞ <;> by_cases hz : z = ∞ <;> simp [φ, hx, hz]
  obtain ⟨_, ⟨Z, hZ, rfl⟩, hZ_max⟩ :=
    (h_ne.image (φ ∘ ·)).exists_forall_ae_le_of_forall_seq (μ := P)
      (by rintro _ ⟨X, hX, rfl⟩; exact hφ.comp_aemeasurable (h_meas X hX))
      fun f hf ↦ by
        choose X hX hXf using hf
        obtain ⟨Z, hZ, hZ_top⟩ := h𝓔.exists_forall_eq_top_of_liminf_mem h_liminf hX
        refine ⟨_, mem_image_of_mem _ hZ, fun n ↦ ae_of_all _ fun ω ↦ ?_⟩
        rw [← hXf n]
        exact hφ_le.2 (hZ_top n ω)
  exact ⟨Z, hZ, fun X hX ↦ (hZ_max _ (mem_image_of_mem _ hX)).mono fun ω ↦ hφ_le.1⟩

end Convex
