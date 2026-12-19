/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Hamming.Junta
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Module.Pi

/-!
# Cylinder counts and sums of juntas

For words on a finite alphabet, matching a scaled counting measure on cylinders of size `t`
is equivalent to matching it on all functions in the `t`-junta space. This is the
cylinder-indicator step in the characterization of Hamming-scheme designs by orthogonal arrays
(Martin and Tanaka, *Commutative association schemes*, Example 5.2).
-/

public section

open Finset

namespace TauCeti

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- A fixed pattern on `S` leaves exactly the coordinates outside `S` free. -/
theorem card_hamming_cylinder (S : Finset ι) (u : ι → α) :
    #{x : ι → α | ∀ i ∈ S, x i = u i} = Fintype.card α ^ (Fintype.card ι - #S) := by
  let e : {x : ι → α // ∀ i ∈ S, x i = u i} ≃ ({i : ι // i ∉ S} → α) :=
    { toFun := fun x i ↦ x.val i
      invFun := fun f ↦ ⟨fun i ↦ if h : i ∈ S then u i else f ⟨i, h⟩,
        fun _ hi ↦ dite_eq_left hi⟩
      left_inv := by
        intro x
        ext i
        by_cases hi : i ∈ S
        · simpa [hi] using (x.property i hi).symm
        · simp [hi]
      right_inv := by
        intro f
        funext i
        simp [i.property] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun,
    Fintype.card_subtype_compl, Fintype.card_coe]

/-- Matching the full-space sum up to a common factor for all functions in the `t`-junta
space is equivalent to matching the cylinder counts for all patterns on exactly `t` coordinates.
In the orthogonal array application the factor is the fraction of words in `Y`. -/
theorem sum_eq_mul_sum_of_mem_juntaSpan_iff {t : ℕ} (ht : t ≤ Fintype.card ι)
    (Y : Finset (ι → α)) (c : ℝ) :
    (∀ f ∈ juntaSpan ℝ (ι := ι) (α := α) t, ∑ x ∈ Y, f x = c * ∑ x, f x) ↔
      ∀ (S : Finset ι), #S = t → ∀ u : ι → α,
        (#{x ∈ Y | ∀ i ∈ S, x i = u i} : ℝ) =
          c * (Fintype.card α : ℝ) ^ (Fintype.card ι - t) := by
  classical
  let L : ((ι → α) → ℝ) →ₗ[ℝ] ℝ :=
    (∑ x ∈ Y, LinearMap.proj x) - c • (∑ x, LinearMap.proj x)
  have hL (f : (ι → α) → ℝ) : f ∈ LinearMap.ker L ↔ ∑ x ∈ Y, f x = c * ∑ x, f x := by
    simp [L, Finset.sum_apply, sub_eq_zero]
  calc
    _ ↔ juntaSpan ℝ (ι := ι) (α := α) t ≤ LinearMap.ker L := by
      simp only [IsMemLE.le_iff_mem_imp_mem, hL]
    _ ↔ _ := by
      rw [juntaSpan_eq_span_indicator_of_le_card (by simpa using ht), Submodule.span_le]
      constructor
      · intro h S hS u
        simpa [hL, Set.indicator_apply, sum_boole, card_hamming_cylinder, hS]
          using h ⟨S, hS, u, rfl⟩
      · rintro h _ ⟨S, hS, u, rfl⟩
        simpa [hL, Set.indicator_apply, sum_boole, card_hamming_cylinder, hS] using h S hS u

end TauCeti
