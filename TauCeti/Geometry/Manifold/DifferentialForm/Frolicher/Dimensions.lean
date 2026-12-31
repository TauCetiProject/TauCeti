/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Frolicher.FirstPage
public import TauCeti.Geometry.Manifold.DifferentialForm.Frolicher.Convergence

/-!
# Dimensions on the Frölicher pages

Assume only that the Dolbeault groups are finite dimensional. In each total degree we
count dimensions by columns, with the filtration indexed by integers. The first page
gives the sum of the Hodge numbers and a sufficiently late page gives the real Betti
number. The latter follows by adding the dimensions of the successive graded pieces
of the Hodge filtration. The forms themselves need not be finite dimensional.
-/

public noncomputable section

open scoped Manifold ContDiff TauCeti.ComplexManifold
open Submodule Module

namespace TauCeti.Frolicher

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

local notation "𝓕" => filtration E M
local notation "H" => hodgeFiltration E M
open Finset

/-- Only columns from zero to the total degree can contribute to a page. -/
theorem subsingleton_page_of_outside {s : ℤ} {k : ℕ} (h : s < 0 ∨ (k : ℤ) < s) (r : ℤ) :
    Subsingleton ((𝓕).page r s k) := by
  rcases h with h | h
  · exact (𝓕).subsingleton_page_of_F_succ_eq_top
      (filtration_eq_top E M (by omega) k) r
  · exact (𝓕).subsingleton_page_of_F_eq_bot
      (filtration_eq_bot E M (column_eq_bot_of_degree_lt E M h)) r

/-- The sum of the dimensions on the diagonal of total degree `k` of page `r`. -/
abbrev diagonal (r : ℤ) (k : ℕ) : ℕ :=
  ∑ p ∈ range (k + 1), finrank ℂ ((𝓕).page r p k)

/-- The first diagonal is the sum of the Dolbeault dimensions. -/
theorem diagonal_one (k : ℕ) :
    diagonal E M 1 k = ∑ p ∈ range (k + 1), finrank ℂ (dolbeaultCohomology E M ℂ p (k - p)) := by
  refine sum_congr rfl fun p hp ↦ ?_
  have h := mem_range.mp hp
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le (by omega : p ≤ k)
  rw [Nat.add_sub_cancel_left]
  exact (firstPageEquiv E M p q).finrank_eq

/-- The scalar extension from real to complex de Rham cohomology preserves the dimension. -/
theorem finrank_complexDeRhamCohomology (k : ℕ) :
    finrank ℂ (complexDeRhamCohomology 𝓘(ℝ, E) M k) =
      finrank ℝ (deRhamCohomology 𝓘(ℝ, E) M k) := by
  rw [← (complexDeRhamCohomology.complexificationEquiv 𝓘(ℝ, E) (M := M) k).finrank_eq,
    Module.finrank_baseChange]

variable (hfin : ∀ p q, FiniteDimensional ℂ (dolbeaultCohomology E M ℂ p q))

include hfin

private theorem finite_one (s : ℤ) (k : ℕ) : FiniteDimensional ℂ ((𝓕).page 1 s k) := by
  by_cases hs : s < 0 ∨ (k : ℤ) < s
  · have := subsingleton_page_of_outside E M hs 1
    infer_instance
  obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ s)
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le (by omega : p ≤ k)
  have := hfin p q
  exact Module.Finite.equiv (firstPageEquiv E M p q).symm

/-- Finiteness of Dolbeault cohomology propagates to all later pages. -/
theorem finiteDimensional_page {r : ℤ} (hr : 1 ≤ r) (s : ℤ) (k : ℕ) :
    FiniteDimensional ℂ ((𝓕).page r s k) := by
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, r = (i : ℤ) + 1 := ⟨(r - 1).toNat, by omega⟩
  clear hr
  induction i with
  | zero =>
    rw [Nat.cast_zero, zero_add]
    exact finite_one E M hfin s k
  | succ i ih =>
    rw [Nat.cast_succ]
    have : FiniteDimensional ℂ ((𝓕).pageHomology (i + 1) s k) := by
      unfold CochainComplex.SubmoduleFiltration.pageHomology BigradedDifferential.homology
      infer_instance
    exact Module.Finite.equiv ((𝓕).pageSuccEquiv _ _ _).symm

/-- Each step of the Hodge filtration is finite dimensional if all Dolbeault groups are. -/
theorem finiteDimensional_hodgeFiltration (p k : ℕ) :
    FiniteDimensional ℂ (H p k) := by
  by_cases hp : k < p
  · rw [hodgeFiltration_eq_bot_of_degree_lt E M (by omega)]
    infer_instance
  have aux (i : ℕ) : FiniteDimensional ℂ (H ((k : ℤ) + 1 - i) k) := by
    induction i with
    | zero =>
      rw [hodgeFiltration_eq_bot_of_degree_lt E M (by omega)]
      infer_instance
    | succ i ih =>
      let s : ℤ := k + 1 - (i + 1 : ℕ)
      have h : H (s + 1) k ≤ H s k := antitone_hodgeFiltration E M k (by omega)
      have he : s + 1 = k + 1 - (i : ℤ) := by dsimp [s]; omega
      have hf : FiniteDimensional ℂ (H (s + 1) k) := he.symm ▸ ih
      have := Module.Finite.equiv (Submodule.comapSubtypeEquivOfLe h).symm
      let r : ℤ := k + 2 + i
      have := finiteDimensional_page E M hfin (by dsimp [r]; omega : 1 ≤ r) s k
      have ht : (𝓕).F (s + r) (k + 1) = ⊥ :=
        filtration_eq_bot E M (column_eq_bot_of_degree_lt E M (by dsimp [s, r]; omega))
      have : FiniteDimensional ℂ (HodgeGraded E M s k) :=
        Module.Finite.equiv (stableEquiv E M (by dsimp [s, r]; omega : s < r) ht)
      exact Module.Finite.of_submodule_quotient ((H (s + 1) k).comap (H s k).subtype)
  have h := aux (k + 1 - p)
  rw [show (k : ℤ) + 1 - ((k + 1 - p : ℕ) : ℤ) = p by omega] at h
  exact h

/-- The sum of the stable dimensions in total degree `k` is the corresponding Betti number.
The bound `r > k + 1` is uniform in the column and independent of the dimension of the model. -/
theorem diagonal_stable {r : ℤ} (k : ℕ) (hr : (k : ℤ) + 1 < r) :
    diagonal E M r k = finrank ℝ (deRhamCohomology 𝓘(ℝ, E) M k) := by
  have tel (m : ℕ) (hm : m ≤ k + 1) :
      (∑ p ∈ range m, finrank ℂ ((𝓕).page r p k)) + finrank ℂ (H m k) =
        finrank ℂ (H 0 k) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have := finiteDimensional_hodgeFiltration E M hfin m k
      have h : H ((m : ℤ) + 1) k ≤ H m k := antitone_hodgeFiltration E M k (by omega)
      have ht : (𝓕).F ((m : ℤ) + r) (k + 1) = ⊥ :=
        filtration_eq_bot E M (column_eq_bot_of_degree_lt E M (by omega))
      rw [sum_range_succ, Nat.cast_succ, add_assoc,
        (stableEquiv E M (by omega : (m : ℤ) < r) ht).finrank_eq,
        ← (Submodule.comapSubtypeEquivOfLe h).finrank_eq]
      refine (congrArg (fun z ↦ (∑ p ∈ range m, finrank ℂ ((𝓕).page r p k)) + z)
        (Submodule.finrank_quotient_add_finrank ((H ((m : ℤ) + 1) k).comap
          (H m k).subtype))).trans (ih (by omega))
  have ht := tel (k + 1) le_rfl
  rw [hodgeFiltration_eq_bot_of_degree_lt E M (by omega), hodgeFiltration_eq_top E M le_rfl] at ht
  rw [← finrank_complexDeRhamCohomology]
  simpa [diagonal] using ht

end TauCeti.Frolicher
