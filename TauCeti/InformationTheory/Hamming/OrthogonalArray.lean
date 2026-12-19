/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Hamming.Junta
import Mathlib.Algebra.Module.Submodule.EqLocus
import TauCeti.Data.Fintype.BigOperators

/-!
# Cylinder counts and sums of juntas

For words on a finite alphabet, matching a scaled counting measure on cylinders of size `t`
is equivalent to matching it on all functions in the `t`-junta space. This is the
cylinder-indicator step in the characterization of Hamming-scheme designs by orthogonal arrays
(Martin and Tanaka, *Commutative association schemes*, Example 5.2).
-/

public section

open Finset

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- A fixed pattern on `S` leaves exactly the coordinates outside `S` free. -/
theorem Finset.card_hamming_cylinder (S : Finset ι) (u : ι → α) :
    #{x : ι → α | ∀ i ∈ S, x i = u i} = Fintype.card α ^ (Fintype.card ι - #S) := by
  simpa only [Fintype.piFinset_univ, Finset.card_univ, prod_const, Finset.card_univ_sdiff] using
    Fintype.card_filter_piFinset_forall_eq_of_forall_mem
      (fun _ : ι ↦ (univ : Finset α)) S (a := fun i _ ↦ u i) (fun _ _ ↦ mem_univ _)

namespace TauCeti

/-- Matching the full-space sum up to a common factor for all functions in the `t`-junta
space is equivalent to matching the cylinder counts for all patterns on exactly `t` coordinates.
In the orthogonal array application the factor is the fraction of words in `Y`. -/
theorem sum_eq_mul_sum_of_mem_juntaSpan_iff {R : Type*} [CommSemiring R]
    {t : ℕ} (ht : t ≤ Fintype.card ι) (Y : Finset (ι → α)) (c : R) :
    (∀ f ∈ juntaSpan R (ι := ι) (α := α) t, ∑ x ∈ Y, f x = c * ∑ x, f x) ↔
      ∀ (S : Finset ι), #S = t → ∀ u : ι → α,
        (#{x ∈ Y | ∀ i ∈ S, x i = u i} : R) =
          c * (Fintype.card α : R) ^ (Fintype.card ι - t) := by
  classical
  let L (s : Finset (ι → α)) : ((ι → α) → R) →ₗ[R] R := ∑ x ∈ s, LinearMap.proj x
  have hL (f : (ι → α) → R) :
      f ∈ LinearMap.eqLocus (L Y) (c • L univ) ↔ ∑ x ∈ Y, f x = c * ∑ x, f x := by
    simp [L, Finset.sum_apply]
  calc
    _ ↔ juntaSpan R (ι := ι) (α := α) t ≤ LinearMap.eqLocus (L Y) (c • L univ) := by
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
