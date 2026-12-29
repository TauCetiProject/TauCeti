/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Basis.Filtration
import Mathlib.Tactic.FinCases

/-!
# Adapted bases drawn from a spanning set: an example

In `ℚ²` take the flag `ℚ² ⊇ ℚ (1, 1) ⊇ 0` and the set `S = {(1, 0), (0, 1), (1, 1)}`. Every term
of the flag is spanned by the vectors of `S` it contains, so `S` contains a basis adapted to the
flag (`TauCeti.exists_basis_weight_of_antitone_of_span_inter`). Every such basis contains
`(1, 1)`, and the standard basis, although it is contained in `S`, is adapted to the flag for no
choice of weights.
-/

public section

open Module Submodule

namespace TauCeti.FiltrationSpanningSetExamples

/-- The vector `(1, 1)` of `ℚ²`. -/
abbrev diag : Fin 2 → ℚ := ![1, 1]

/-- The flag `ℚ² ⊇ ℚ (1, 1) ⊇ 0`, indexed by `ℕ`. -/
def flag : ℕ → Submodule ℚ (Fin 2 → ℚ)
  | 0 => ⊤
  | 1 => ℚ ∙ diag
  | _ + 2 => ⊥

/-- The set `{(1, 0), (0, 1), (1, 1)}`. -/
def spanningSet : Set (Fin 2 → ℚ) := {![1, 0], ![0, 1], diag}

/-- The terms of the flag decrease. -/
theorem flag_antitone : Antitone flag := by
  intro a b hab
  rcases b with _ | _ | b
  · obtain rfl : a = 0 := by omega
    exact le_rfl
  · rcases a with _ | _ | a
    · exact le_top
    · exact le_rfl
    · omega
  · exact bot_le

/-- A vector lies on the line `ℚ (1, 1)` exactly when its two coordinates agree. -/
theorem mem_flag_one_iff {x : Fin 2 → ℚ} : x ∈ flag 1 ↔ x 0 = x 1 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ mem_span_singleton.mpr ⟨x 0, ?_⟩⟩
  · obtain ⟨a, rfl⟩ := mem_span_singleton.mp hx
    simp
  · ext i
    fin_cases i <;> simp [hx]

/-- The standard basis of `ℚ²` is contained in `S`. -/
theorem range_basisFun_subset : Set.range (Pi.basisFun ℚ (Fin 2)) ⊆ spanningSet := by
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact Or.inl (funext fun j ↦ by fin_cases j <;> simp)
  · exact Or.inr (Or.inl (funext fun j ↦ by fin_cases j <;> simp))

/-- Every term of the flag is spanned by the vectors of `S` it contains. -/
theorem span_spanningSet_inter_flag (k : ℕ) : span ℚ (spanningSet ∩ flag k) = flag k := by
  refine le_antisymm (span_le.mpr Set.inter_subset_right) ?_
  rcases k with _ | _ | k
  · rw [flag, Submodule.top_coe, Set.inter_univ, ← (Pi.basisFun ℚ (Fin 2)).span_eq]
    exact span_mono range_basisFun_subset
  · refine span_le.mpr (Set.singleton_subset_iff.mpr (subset_span ⟨?_, ?_⟩))
    · exact Or.inr (Or.inr rfl)
    · exact mem_span_singleton_self diag
  · exact bot_le

/-- `S` contains a basis adapted to the flag, with monotone weights in `[1, 2]`. -/
theorem exists_basis_weight_flag :
    ∃ (b : Basis (Fin (finrank ℚ (Fin 2 → ℚ))) ℚ (Fin 2 → ℚ))
      (w : Fin (finrank ℚ (Fin 2 → ℚ)) → ℕ),
      (∀ i, b i ∈ spanningSet) ∧ Monotone w ∧ (∀ i, 0 < w i ∧ w i ≤ 2) ∧
      ∀ k x, x ∈ flag k ↔ ∀ i, w i ≤ k → b.repr x i = 0 :=
  exists_basis_weight_of_antitone_of_span_inter flag flag_antitone rfl 2 rfl spanningSet
    span_spanningSet_inter_flag

/-- Every basis adapted to the flag has a vector on the line `ℚ (1, 1)`. -/
theorem exists_mem_flag_one_of_adapted {ι : Type*} (b : Basis ι ℚ (Fin 2 → ℚ)) (w : ι → ℕ)
    (hb : ∀ k x, x ∈ flag k ↔ ∀ i, w i ≤ k → b.repr x i = 0) : ∃ i, b i ∈ flag 1 := by
  classical
  by_contra! h
  -- No basis vector has weight above `1`, so the line `ℚ (1, 1)` would be zero.
  have hw (i : ι) : w i ≤ 1 := by
    by_contra! hi
    refine h i ((hb 1 (b i)).mpr fun j hj ↦ ?_)
    rw [b.repr_self, Finsupp.single_eq_of_ne]
    rintro rfl
    omega
  have hdiag : b.repr diag = 0 :=
    Finsupp.ext fun i ↦ (hb 1 diag).mp (mem_span_singleton_self diag) i (hw i)
  have h0 : diag 0 = 0 := by simp [b.repr.map_eq_zero_iff.mp hdiag]
  simp at h0

/-- Every basis drawn from `S` and adapted to the flag contains `(1, 1)`. -/
theorem exists_eq_diag_of_adapted {ι : Type*} (b : Basis ι ℚ (Fin 2 → ℚ)) (w : ι → ℕ)
    (hbS : ∀ i, b i ∈ spanningSet) (hb : ∀ k x, x ∈ flag k ↔ ∀ i, w i ≤ k → b.repr x i = 0) :
    ∃ i, b i = diag := by
  obtain ⟨i, hi⟩ := exists_mem_flag_one_of_adapted b w hb
  refine ⟨i, ?_⟩
  rw [mem_flag_one_iff] at hi
  rcases hbS i with h | h | h <;> rw [h] at hi ⊢ <;> simp at hi

/-- The standard basis of `ℚ²`, although it is contained in `S`, is adapted to the flag for no
choice of weights. -/
theorem not_adapted_basisFun (w : Fin 2 → ℕ) :
    ¬∀ k x, x ∈ flag k ↔ ∀ i, w i ≤ k → (Pi.basisFun ℚ (Fin 2)).repr x i = 0 := by
  intro hb
  obtain ⟨i, hi⟩ := exists_mem_flag_one_of_adapted _ w hb
  rw [mem_flag_one_iff] at hi
  fin_cases i <;> simp at hi

end TauCeti.FiltrationSpanningSetExamples
