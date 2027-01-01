/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Frolicher.FirstPage
public import TauCeti.Geometry.Manifold.DifferentialForm.Frolicher.Convergence
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Algebra.Homology.SpectralSequence.Filtered.AlmostCycle.Comparison
import TauCeti.Algebra.Homology.SpectralSequence.ModuleCat
import TauCeti.Algebra.Module.Filtration.Finite
import TauCeti.Algebra.Module.Filtration.Finrank

/-!
# Dimensions on the Frölicher pages

For a fixed total degree only the Dolbeault groups on that diagonal need to be finite
dimensional. Then all later entries on the diagonal are finite dimensional and the sum
of their dimensions stabilizes at the real Betti number. The definition of `diagonal`
uses `Module.finrank`, which returns zero on an infinite-dimensional vector space.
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

/-- The sum of the finranks on the diagonal of total degree `k` of page `r`. -/
abbrev diagonal (r : ℤ) (k : ℕ) : ℕ :=
  ∑ p ∈ range (k + 1), finrank ℂ ((𝓕).page r p k)

/-- The first diagonal is the sum of the corresponding Dolbeault finranks. -/
theorem diagonal_one (k : ℕ) :
    diagonal E M 1 k = ∑ p ∈ range (k + 1), finrank ℂ (dolbeaultCohomology E M ℂ p (k - p)) := by
  refine sum_congr rfl fun p hp ↦ ?_
  have h := mem_range.mp hp
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le (by omega : p ≤ k)
  rw [Nat.add_sub_cancel_left]
  exact (firstPageEquiv E M p q).finrank_eq

variable (k : ℕ)
  (hfin : ∀ p q, p + q = k → FiniteDimensional ℂ (dolbeaultCohomology E M ℂ p q))

include hfin

private theorem finite_one (s : ℤ) : FiniteDimensional ℂ ((𝓕).page 1 s k) := by
  by_cases hs : s < 0 ∨ (k : ℤ) < s
  · have := subsingleton_page_of_outside E M hs 1
    infer_instance
  obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ s)
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le (by omega : p ≤ k)
  have := hfin p q rfl
  exact Module.Finite.equiv (firstPageEquiv E M p q).symm

/-- Finiteness of a Dolbeault diagonal propagates to all later pages in that degree. -/
theorem finiteDimensional_page {r : ℤ} (hr : 1 ≤ r) (s : ℤ) :
    FiniteDimensional ℂ ((𝓕).page r s k) := by
  have hn : s + (k - s) = (k : ℤ) := by omega
  have := finite_one E M k hfin s
  have h₁ := Module.Finite.equiv ((𝓕).spectralSequencePageXIso le_rfl s k _ hn).toLinearEquiv.symm
  have := (𝓕).spectralSequence.finite_page_X_of_le le_rfl h₁ r hr
  exact Module.Finite.equiv ((𝓕).spectralSequencePageXIso hr s k _ hn).toLinearEquiv

/-- Finiteness on one Dolbeault diagonal gives finite-dimensional Hodge filtration
steps at every integer index in that total degree. -/
theorem finiteDimensional_hodgeFiltration (p : ℤ) : FiniteDimensional ℂ (H p k) := by
  have he : H p k = H (max p 0) k := by
    rcases le_total p 0 with hp | hp
    · rw [max_eq_right hp, hodgeFiltration_eq_top E M hp, hodgeFiltration_eq_top E M le_rfl]
    · rw [max_eq_left hp]
  rw [he]
  refine (antitone_hodgeFiltration E M k).finite_of_eq_bot
    (hodgeFiltration_eq_bot_of_degree_lt E M (by omega : (k : ℤ) < k + 1)) ?_
  intro s hs hs'
  have := finiteDimensional_page E M k hfin (by omega : 1 ≤ (k : ℤ) + 2) s
  have ht : (𝓕).F (s + (k + 2)) (k + 1) = ⊥ :=
    filtration_eq_bot E M (column_eq_bot_of_degree_lt E M (by omega))
  exact Module.Finite.equiv (stableEquiv E M (by omega : s < (k : ℤ) + 2) ht)

/-- The sum of the stable dimensions in total degree `k` is the corresponding Betti number.
The bound `r > k + 1` is uniform in the column and independent of the dimension of the model. -/
theorem diagonal_stable {r : ℤ} (hr : (k : ℤ) + 1 < r) :
    diagonal E M r k = finrank ℝ (deRhamCohomology 𝓘(ℝ, E) M k) := by
  have h₀ := hodgeFiltration_eq_top E M le_rfl k
  have hf := finiteDimensional_hodgeFiltration E M k hfin 0
  rw [h₀] at hf
  have := Module.Finite.equiv (Submodule.topEquiv :
    (⊤ : Submodule ℂ (complexDeRhamCohomology 𝓘(ℝ, E) M k)) ≃ₗ[ℂ] _)
  have hb : H (0 + ((k + 1 : ℕ) : ℤ)) k = ⊥ :=
    hodgeFiltration_eq_bot_of_degree_lt E M (by omega)
  rw [← finrank_complexDeRhamCohomology, ← (Submodule.quotEquivOfEqBot _ hb).finrank_eq,
    finrank_quotient_filtration_of_eq_top (antitone_hodgeFiltration E M k) h₀,
    sum_Ico_int_add_eq_sum_range]
  refine sum_congr rfl fun p hp ↦ ?_
  have := mem_range.mp hp
  rw [zero_add]
  have ht : (𝓕).F (p + r) (k + 1) = ⊥ :=
    filtration_eq_bot E M (column_eq_bot_of_degree_lt E M (by omega))
  exact (stableEquiv E M (by omega : (p : ℤ) < r) ht).finrank_eq

end TauCeti.Frolicher
