/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu

Prepared by jcguu95@gmail.com, aided by Muse Spark and Codex.
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Pi.Interval
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Finite catalogues of natural matrix solutions

Filter the canonical finite lower interval of the target vector by the exact matrix
equation, then map a second natural matrix. Positive diagonal entries bound every
natural solution by its target, so this computable finite set contains all output
codes, including dependent columns, repeated codes and empty component families.
-/

public section

open scoped BigOperators Matrix

namespace NatMatrix

variable {m k : ℕ}

/-- Positive diagonal and natural entries bound EVERY representing solution. -/
theorem solution_le (M : Matrix (Fin m) (Fin m) ℕ) (t a : Fin m → ℕ)
    (hdiag : ∀ i, 1 ≤ M i i) (ha : M *ᵥ a = t) (i : Fin m) : a i ≤ t i := by
  calc
    a i ≤ M i i * a i := Nat.le_mul_of_pos_left _ (hdiag i)
    _ ≤ ∑ j, M i j * a j := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (M i j * a j))
      (Finset.mem_univ i)
    _ = t i := congrFun ha i

/-- Distinct codes of bounded solutions, using the canonical finite lower interval. -/
def catalogue (M : Matrix (Fin m) (Fin m) ℕ) (N : Matrix (Fin k) (Fin m) ℕ)
    (t : Fin m → ℕ) : Finset (Fin k → ℕ) :=
  ((Finset.Iic t).filter (fun a ↦ M *ᵥ a = t)).image (N *ᵥ ·)

/-- Without a diagonal hypothesis, membership is exactly existence of a bounded solution. -/
theorem mem_catalogue_iff_bounded (M : Matrix (Fin m) (Fin m) ℕ)
    (N : Matrix (Fin k) (Fin m) ℕ) (t : Fin m → ℕ) (c : Fin k → ℕ) :
    c ∈ catalogue M N t ↔
      ∃ a : Fin m → ℕ, (∀ i, a i ≤ t i) ∧ M *ᵥ a = t ∧ N *ᵥ a = c := by
  simp only [catalogue, Finset.mem_image, Finset.mem_filter, Finset.mem_Iic, Pi.le_def]
  constructor
  · rintro ⟨a, ⟨ha, hM⟩, hN⟩
    exact ⟨a, ha, hM, hN⟩
  · rintro ⟨a, ha, hM, hN⟩
    exact ⟨a, ⟨ha, hM⟩, hN⟩

/-- Positive diagonal makes the finite output complete for ALL natural solutions. -/
theorem mem_catalogue_iff (M : Matrix (Fin m) (Fin m) ℕ) (N : Matrix (Fin k) (Fin m) ℕ)
    (t : Fin m → ℕ) (hdiag : ∀ i, 1 ≤ M i i) (c : Fin k → ℕ) :
    c ∈ catalogue M N t ↔ ∃ a : Fin m → ℕ, M *ᵥ a = t ∧ N *ᵥ a = c := by
  rw [mem_catalogue_iff_bounded]
  constructor
  · rintro ⟨a, _, hM, hN⟩
    exact ⟨a, hM, hN⟩
  · rintro ⟨a, hM, hN⟩
    exact ⟨a, solution_le M t a hdiag hM, hM, hN⟩

/-- Distinct output codes are bounded by the complete finite target product. -/
theorem card_catalogue_le (M : Matrix (Fin m) (Fin m) ℕ)
    (N : Matrix (Fin k) (Fin m) ℕ) (t : Fin m → ℕ) :
    (catalogue M N t).card ≤ ∏ i, (t i + 1) := by
  calc
    (catalogue M N t).card ≤ ((Finset.Iic t).filter (fun a ↦ M *ᵥ a = t)).card :=
      Finset.card_image_le
    _ ≤ (Finset.Iic t).card := Finset.card_filter_le _ _
    _ = ∏ i, (t i + 1) := by simp [Pi.card_Iic]

/-- Zero targets produce exactly the zero code, even with repeated or dependent columns. -/
theorem catalogue_zero (M : Matrix (Fin m) (Fin m) ℕ) (N : Matrix (Fin k) (Fin m) ℕ) :
    catalogue M N (fun _ ↦ 0) = {fun _ ↦ 0} := by
  apply Finset.ext
  intro c
  rw [mem_catalogue_iff_bounded, Finset.mem_singleton]
  constructor
  · rintro ⟨a, ha, _, hc⟩
    have hzero : a = fun _ ↦ 0 := funext (fun i ↦ Nat.eq_zero_of_le_zero (ha i))
    rw [hzero] at hc
    change N *ᵥ (0 : Fin m → ℕ) = c at hc
    rw [Matrix.mulVec_zero] at hc
    exact hc.symm
  · intro hc
    refine ⟨fun _ ↦ 0, fun _ ↦ le_refl _, ?_, ?_⟩
    · exact Matrix.mulVec_zero M
    · exact (Matrix.mulVec_zero N).trans hc.symm

/-- Empty component families retain their unique empty weight and zero code. -/
theorem catalogue_empty (M : Matrix (Fin 0) (Fin 0) ℕ) (N : Matrix (Fin k) (Fin 0) ℕ)
    (t : Fin 0 → ℕ) : catalogue M N t = {fun _ ↦ 0} := by
  have ht : t = fun _ ↦ 0 := funext (fun i ↦ Fin.elim0 i)
  rw [ht]
  exact catalogue_zero M N

/-- Inconsistent targets produce no codes iff there is no natural solution at all. -/
theorem catalogue_eq_empty_iff (M : Matrix (Fin m) (Fin m) ℕ) (N : Matrix (Fin k) (Fin m) ℕ)
    (t : Fin m → ℕ) (hdiag : ∀ i, 1 ≤ M i i) :
    catalogue M N t = ∅ ↔ ¬ ∃ a : Fin m → ℕ, M *ᵥ a = t := by
  constructor
  · intro he ⟨a, ha⟩
    have hmem := (mem_catalogue_iff M N t hdiag (N *ᵥ a)).mpr ⟨a, ha, rfl⟩
    simp [he] at hmem
  · intro hn
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro c hc
    obtain ⟨a, ha, _⟩ := (mem_catalogue_iff M N t hdiag c).mp hc
    exact hn ⟨a, ha⟩

end NatMatrix
