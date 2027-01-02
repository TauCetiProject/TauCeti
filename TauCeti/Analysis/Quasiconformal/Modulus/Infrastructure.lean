/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Quasiconformal.Modulus.Basic

/-!
# Elementary infrastructure for path modulus

This file completes the basic API around `TauCeti.pathModulus` and `TauCeti.joiningPaths`:
monotonicity under inclusion, finite and countable subadditivity, the empty family, the extreme
families of all infinite-length paths (modulus `0`) and all zero-length paths (modulus `∞`), and
monotonicity of the modulus with respect to the domain and end sets of joining paths.

## Main results

* `TauCeti.pathModulus_mono`, `pathModulus_union_le`, `pathModulus_iUnion_le`, `pathModulus_empty`:
  the outer-measure operations on path families.
* `TauCeti.pathModulus_setOf_arcLength_eq_top`: all infinite-length paths have modulus `0`.
* `TauCeti.pathModulus_setOf_arcLength_eq_zero`: all zero-length paths have modulus `∞`.
* `TauCeti.pathModulus_joiningPaths_mono` and `pathModulus_joiningPaths_empty`: monotonicity and
  emptiness for `joiningPaths`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- The path modulus is monotone in the path family: adding paths can only increase the
modulus. -/
theorem pathModulus_mono {Γ₁ Γ₂ : Set (ℝ → ℂ)} (h : Γ₁ ⊆ Γ₂) :
    pathModulus Γ₁ ≤ pathModulus Γ₂ :=
  measure_mono h

/-- The path modulus is finitely subadditive. -/
theorem pathModulus_union_le (Γ₁ Γ₂ : Set (ℝ → ℂ)) :
    pathModulus (Γ₁ ∪ Γ₂) ≤ pathModulus Γ₁ + pathModulus Γ₂ :=
  measure_union_le Γ₁ Γ₂

/-- The path modulus is countably subadditive. -/
theorem pathModulus_iUnion_le {ι : Type*} [Countable ι] (Γ : ι → Set (ℝ → ℂ)) :
    pathModulus (⋃ i, Γ i) ≤ ∑' i, pathModulus (Γ i) :=
  measure_iUnion_le Γ

/-- The empty family of paths has modulus `0`. -/
@[simp]
theorem pathModulus_empty : pathModulus (∅ : Set (ℝ → ℂ)) = 0 :=
  measure_empty

/-- The family of all infinite-length paths has modulus `0`: the zero density is admissible. -/
theorem pathModulus_setOf_arcLength_eq_top :
    pathModulus {γ : ℝ → ℂ | arcLength γ 0 1 = ∞} = 0 := by
  refine le_antisymm ?_ zero_le
  have hle : pathModulus {γ : ℝ → ℂ | arcLength γ 0 1 = ∞} ≤
      ∫⁻ _ : ℂ, (0 : ℝ≥0∞) ^ 2 :=
    pathModulus_le (ρ := 0) measurable_zero fun γ hγ => by
      rw [lineIntegral_of_arcLength_eq_top hγ]
      exact le_top
  simpa using hle

/-- The family of all zero-length paths has modulus `∞`: no density is admissible, since a
zero-length path has line integral zero and `1 ≤ 0` is impossible. -/
theorem pathModulus_setOf_arcLength_eq_zero :
    pathModulus {γ : ℝ → ℂ | arcLength γ 0 1 = 0} = ∞ := by
  refine top_unique ?_
  rw [le_pathModulus_iff]
  intro ρ _hadm hadm
  let γ₀ : ℝ → ℂ := fun _ => 0
  have hγ₀ : γ₀ ∈ {γ : ℝ → ℂ | arcLength γ 0 1 = 0} := by
    simp [γ₀]
  have h := hadm γ₀ hγ₀
  rw [lineIntegral_const_path] at h
  norm_num at h

/-- The modulus of joining paths is monotone in the domain and the two end sets. -/
theorem pathModulus_joiningPaths_mono {D D' α α' β β' : Set ℂ}
    (hD : D ⊆ D') (hα : α ⊆ α') (hβ : β ⊆ β') :
    pathModulus (joiningPaths D α β) ≤ pathModulus (joiningPaths D' α' β') :=
  measure_mono (joiningPaths_mono hD hα hβ)

/-- Joining paths through the empty set form the empty family, of modulus `0`. -/
@[simp]
theorem pathModulus_joiningPaths_empty (α β : Set ℂ) :
    pathModulus (joiningPaths ∅ α β) = 0 := by
  rw [joiningPaths_empty]
  exact pathModulus_empty

end TauCeti

end

end
