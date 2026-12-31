/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Frolicher.Dimensions

/-!
# Ranks of the Frölicher differentials

Passing from one page to the next removes both the outgoing and the incoming ranks
from each total degree. We sum the columnwise formula, keeping the shift by the page
number in the reindexing. There is no incoming term in total degree zero.
-/

public noncomputable section

open scoped Manifold ContDiff TauCeti.ComplexManifold
open Submodule Module

namespace TauCeti.Frolicher

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

local notation "𝓕" => filtration E M

open Finset BigradedDifferential

/-- Rank of the outgoing differential on page `r`, in column `s` and total degree `k`. -/
def differentialRank (r s : ℤ) (k : ℕ) : ℕ :=
  finrank ℂ (LinearMap.range ((𝓕).pageD r s (s + r) rfl k))

/-- Rank lost to outgoing differentials along one total degree. -/
def outgoing (r : ℤ) (k : ℕ) : ℕ :=
  ∑ p ∈ range (k + 1), differentialRank E M r p k

/-- Rank lost to incoming differentials along one total degree. -/
def incoming (r : ℤ) (k : ℕ) : ℕ :=
  ∑ p ∈ range (k + 1), finrank ℂ (boundaries ((𝓕).pageD r) p k)

/-- There are no incoming differentials in degree zero. -/
theorem incoming_zero (r : ℤ) : incoming E M r 0 = 0 := by
  unfold incoming
  refine sum_eq_zero fun p _ ↦ ?_
  rw [BigradedDifferential.boundaries_zero ((𝓕).pageD r), finrank_bot]

private theorem boundary_rank (r s t : ℤ) (k : ℕ) (h : s + r = t) :
    finrank ℂ (boundaries ((𝓕).pageD r) t (k + 1)) = differentialRank E M r s k := by
  have he : boundaries ((𝓕).pageD r) t (k + 1) =
      LinearMap.range ((𝓕).pageD r s t h k) := by
    obtain rfl : s = t - r := by omega
    ext x
    exact mem_boundaries_succ_iff ((𝓕).pageD r) x
  subst t
  rw [he]
  rfl

private theorem rank_zero_of_source {s : ℤ} {k : ℕ} (h : s < 0 ∨ (k : ℤ) < s) (r : ℤ) :
    differentialRank E M r s k = 0 := by
  have := subsingleton_page_of_outside E M h r
  have hd : (𝓕).pageD r s (s + r) rfl k = 0 := Subsingleton.elim _ _
  rw [differentialRank, hd, LinearMap.range_zero, finrank_bot]

private theorem rank_zero_of_target {r s : ℤ} {k : ℕ}
    (h : s + r < 0 ∨ (k : ℤ) + 1 < s + r) :
    differentialRank E M r s k = 0 := by
  have := subsingleton_page_of_outside E M (s := s + r) (k := k + 1) (by omega) r
  have hd : (𝓕).pageD r s (s + r) rfl k = 0 := Subsingleton.elim _ _
  rw [differentialRank, hd, LinearMap.range_zero, finrank_bot]

/-- Every outgoing rank occurs once as an incoming rank in the next total degree. -/
theorem incoming_succ (r : ℤ) (k : ℕ) :
    incoming E M r (k + 1) = outgoing E M r k := by
  symm
  unfold outgoing incoming
  have nonneg (p : ℕ) (hn : differentialRank E M r p k ≠ 0) : 0 ≤ (p : ℤ) + r :=
    le_of_not_gt fun h ↦ hn (rank_zero_of_target E M (.inl h))
  refine sum_bij_ne_zero (fun p _ _ ↦ ((p : ℤ) + r).toNat) ?_ ?_ ?_ ?_
  · intro p _ hn
    rw [mem_range]
    by_contra h
    exact hn (rank_zero_of_target E M (by omega))
  · intro p _ hp q _ hq hpq
    have := nonneg p hp
    have := nonneg q hq
    omega
  · intro q hq hn
    rw [mem_range] at hq
    rw [boundary_rank E M r (q - r) q k (by omega)] at hn
    have h : ¬((q : ℤ) - r < 0 ∨ (k : ℤ) < q - r) :=
      fun h ↦ hn (rank_zero_of_source E M h r)
    refine ⟨((q : ℤ) - r).toNat, mem_range.mpr (by omega), ?_, by omega⟩
    rwa [Int.toNat_of_nonneg (by omega : 0 ≤ (q : ℤ) - r)]
  · intro p _ hp
    have := nonneg p hp
    exact (boundary_rank E M _ _ _ _ (by omega)).symm

/-- No differential can have nonzero rank if the next term of the total complex is zero. -/
theorem outgoing_eq_zero_of_subsingleton (r : ℤ) (m : ℕ)
    [Subsingleton ((complexDeRhamComplex 𝓘(ℝ, E) M).X (m + 1))] : outgoing E M r m = 0 := by
  unfold outgoing
  refine sum_eq_zero fun p _ ↦ ?_
  have : Subsingleton ((𝓕).page r (p + r) (m + 1)) := by
    unfold CochainComplex.SubmoduleFiltration.page
    infer_instance
  have hd : (𝓕).pageD r p (p + r) rfl m = 0 := Subsingleton.elim _ _
  rw [differentialRank, hd, LinearMap.range_zero, finrank_bot]

variable (hfin : ∀ p q, FiniteDimensional ℂ (dolbeaultCohomology E M ℂ p q))
include hfin

/-- Page-by-page rank-nullity for one Frölicher entry. -/
theorem finrank_page_succ_add_ranks {r : ℤ} (hr : 1 ≤ r) (s : ℤ) (k : ℕ) :
    finrank ℂ ((𝓕).page (r + 1) s k) +
      finrank ℂ (boundaries ((𝓕).pageD r) s k) + differentialRank E M r s k =
        finrank ℂ ((𝓕).page r s k) := by
  have := finiteDimensional_page E M hfin hr s k
  have h := boundaries_le_cycles ((𝓕).pageD r) ((𝓕).pageD_pageD_apply r) s k
  rw [((𝓕).pageSuccEquiv r s k).finrank_eq, ← (comapSubtypeEquivOfLe h).finrank_eq]
  have he := finrank_quotient_add_finrank
    ((boundaries ((𝓕).pageD r) s k).comap (cycles ((𝓕).pageD r) s k).subtype)
  have hc : cycles ((𝓕).pageD r) s k =
      LinearMap.ker ((𝓕).pageD r s (s + r) rfl k) := by
    ext x
    exact mem_cycles_iff ((𝓕).pageD r) x
  refine (congrArg (· + differentialRank E M r s k) he).trans ?_
  rw [hc, add_comm]
  exact ((𝓕).pageD r s (s + r) rfl k).finrank_range_add_finrank_ker

/-- The diagonal decreases by precisely the two incident ranks. -/
theorem diagonal_succ_add_ranks {r : ℤ} (hr : 1 ≤ r) (k : ℕ) :
    diagonal E M (r + 1) k + incoming E M r k + outgoing E M r k = diagonal E M r k := by
  unfold diagonal incoming outgoing
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun p _ ↦ finrank_page_succ_add_ranks E M hfin hr p k

/-- The outgoing rank vanishes precisely when every differential in this degree is zero. -/
theorem outgoing_eq_zero_iff {r : ℤ} (hr : 1 ≤ r) (k : ℕ) :
    outgoing E M r k = 0 ↔ ∀ s, (𝓕).pageD r s (s + r) rfl k = 0 := by
  rw [outgoing, sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)]
  have he (s : ℤ) : differentialRank E M r s k = 0 ↔ (𝓕).pageD r s (s + r) rfl k = 0 := by
    have := finiteDimensional_page E M hfin hr s k
    rw [differentialRank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
  refine ⟨fun h s ↦ (he s).mp ?_, fun h p _ ↦ (he p).mpr (h p)⟩
  by_cases hs : s < 0 ∨ (k : ℤ) < s
  · exact rank_zero_of_source E M hs r
  obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ s)
  exact h p (mem_range.mpr (by omega))

end TauCeti.Frolicher
