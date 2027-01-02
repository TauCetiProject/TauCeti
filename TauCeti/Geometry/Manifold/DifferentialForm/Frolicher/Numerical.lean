/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Frolicher.Ranks
import TauCeti.Algebra.Homology.SpectralSequence.DimensionCount
import TauCeti.Algebra.Homology.SpectralSequence.Filtered.AlmostCycle.Comparison

/-!
# The Frölicher inequality, equality criterion and Euler characteristic

For a complex manifold with finite Dolbeault numbers, the defect of the inequality
counts the ranks of the incident differentials. Consequently equality in every degree
is equivalent to vanishing of every differential. In the alternating sum each rank
cancels against its contribution in the next total degree.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, VI, (11.2)–(11.3), (11.7).
-/

public noncomputable section

open scoped Manifold ContDiff TauCeti.ComplexManifold
open Submodule Module

namespace TauCeti.Frolicher

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

local notation "K" => complexDeRhamComplex 𝓘(ℝ, E) M
local notation "𝓕" => filtration E M

open Finset

section Diagonal

variable (k : ℕ)
  (hfin : ∀ p q, p + q = k → FiniteDimensional ℂ (dolbeaultCohomology E M ℂ p q))
include hfin

/-- On later pages, the dimension in any fixed finite total degree can only decrease. -/
theorem diagonal_le {r t : ℤ} (hr : 1 ≤ r) (ht : r ≤ t) :
    diagonal E M t k ≤ diagonal E M r k := by
  refine sum_le_sum fun p _ ↦ ?_
  have hn : (p : ℤ) + (k - (p : ℤ)) = k := by omega
  have := finiteDimensional_page E M k hfin hr p
  have := Module.Finite.equiv ((𝓕).spectralSequencePageXIso hr p k _ hn).toLinearEquiv.symm
  rw [← ((𝓕).spectralSequencePageXIso (hr.trans ht) p k _ hn).toLinearEquiv.finrank_eq,
    ← ((𝓕).spectralSequencePageXIso hr p k _ hn).toLinearEquiv.finrank_eq]
  exact (𝓕).spectralSequence.finrank_page_X_le_of_le hr _ t ht

/-- The real Betti number is bounded by the dimension of any Frölicher diagonal. -/
theorem betti_le_diagonal {r : ℤ} (hr : 1 ≤ r) :
    finrank ℝ (deRhamCohomology 𝓘(ℝ, E) M k) ≤ diagonal E M r k := by
  rw [← diagonal_stable E M k hfin (by omega : (k : ℤ) + 1 < r + k + 1)]
  exact diagonal_le E M k hfin hr (by omega)

end Diagonal

variable (hfin : ∀ p q, FiniteDimensional ℂ (dolbeaultCohomology E M ℂ p q))
include hfin

/-- Equality in all degrees is equivalent to vanishing of the differentials on the
representative pages. -/
theorem diagonal_eq_iff :
    (∀ k, finrank ℝ (deRhamCohomology 𝓘(ℝ, E) M k) = diagonal E M 1 k) ↔
      ∀ r : ℤ, 1 ≤ r → ∀ (k : ℕ) (s : ℤ), (𝓕).pageD r s (s + r) rfl k = 0 := by
  constructor
  · intro h r hr k
    apply (outgoing_eq_zero_iff E M k (fun p q _ ↦ hfin p q) hr).mp
    have hu := diagonal_le E M k (fun p q _ ↦ hfin p q) le_rfl hr
    have hl := betti_le_diagonal E M k (fun p q _ ↦ hfin p q) (by omega : 1 ≤ r + 1)
    have he := diagonal_succ_add_ranks E M k (fun p q _ ↦ hfin p q) hr
    rw [h] at hl
    omega
  · intro h k
    have ho (r : ℤ) (hr : 1 ≤ r) (m : ℕ) :=
      (outgoing_eq_zero_iff E M m (fun p q _ ↦ hfin p q) hr).mpr (h r hr m)
    have hi (r : ℤ) (hr : 1 ≤ r) : incoming E M r k = 0 := by
      cases k with
      | zero => exact incoming_zero E M r
      | succ k => rw [incoming_succ E M r, ho r hr]
    have aux (i : ℕ) : diagonal E M ((i : ℤ) + 1) k = diagonal E M 1 k := by
      induction i with
      | zero => simp
      | succ i ih =>
        have hr : 1 ≤ (i : ℤ) + 1 := by omega
        have he := diagonal_succ_add_ranks E M k (fun p q _ ↦ hfin p q) hr
        rw [hi _ hr, ho _ hr, add_zero, add_zero] at he
        rw [Nat.cast_succ, he, ih]
    rw [← diagonal_stable E M k (fun p q _ ↦ hfin p q)
    (by omega : (k : ℤ) + 1 < ↑(k + 1 : ℕ) + 1)]
    exact aux (k + 1)

/-- The alternating sum up through degree `m` changes by just the outgoing rank at `m`,
with the sign of that degree. -/
theorem alternating_diagonal_succ {r : ℤ} (hr : 1 ≤ r) (m : ℕ) :
    (∑ k ∈ range (m + 1), (-1 : ℤ) ^ k * diagonal E M r k) =
      (∑ k ∈ range (m + 1), (-1 : ℤ) ^ k * diagonal E M (r + 1) k) +
        (-1 : ℤ) ^ m * outgoing E M r m := by
  induction m with
  | zero =>
    have he := diagonal_succ_add_ranks E M 0 (fun p q _ ↦ hfin p q) hr
    rw [incoming_zero, add_zero] at he
    simpa using congrArg (fun n : ℕ ↦ (n : ℤ)) he.symm
  | succ m ih =>
    have he := diagonal_succ_add_ranks E M (m + 1) (fun p q _ ↦ hfin p q) hr
    rw [incoming_succ E M r] at he
    rw [sum_range_succ, sum_range_succ (n := m + 1) (f := fun k ↦
      (-1 : ℤ) ^ k * diagonal E M (r + 1) k), ih, ← he, Nat.cast_add, Nat.cast_add, pow_succ]
    ring

/-- The alternating sum of the Betti numbers agrees with the alternating sum on the
first page up to any degree followed by a zero term of the total complex. -/
theorem alternating_betti_eq_diagonal (m : ℕ) [Subsingleton ((K).X (m + 1))] :
    (∑ k ∈ range (m + 1), (-1 : ℤ) ^ k * finrank ℝ (deRhamCohomology 𝓘(ℝ, E) M k)) =
    ∑ k ∈ range (m + 1), (-1 : ℤ) ^ k * diagonal E M 1 k := by
  have aux (i : ℕ) : (∑ k ∈ range (m + 1), (-1 : ℤ) ^ k * diagonal E M (i + 1) k) =
      ∑ k ∈ range (m + 1), (-1 : ℤ) ^ k * diagonal E M 1 k := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hr : 1 ≤ (i : ℤ) + 1 := by omega
      have he := alternating_diagonal_succ E M hfin hr m
      rw [outgoing_eq_zero_of_subsingleton E M _ m, Nat.cast_zero, mul_zero, add_zero] at he
      simp only [Nat.cast_succ]
      exact he.symm.trans ih
  refine Eq.trans ?_ (aux (m + 1))
  refine sum_congr rfl fun k hk ↦ ?_
  have := mem_range.mp hk
  rw [diagonal_stable E M k (fun p q _ ↦ hfin p q)
    (by omega : (k : ℤ) + 1 < ↑(m + 1 : ℕ) + 1)]

end TauCeti.Frolicher
