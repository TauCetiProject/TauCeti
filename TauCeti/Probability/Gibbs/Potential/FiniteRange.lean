/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Gibbs.Potential

/-!
# Finite-range potentials on the integer line

Finite range gives absolute summability because only finitely many interactions contribute
at each site. For uniformly bounded interactions, changing spins outside an interval changes
its Hamiltonian by a bounded amount independent of the interval. This estimate supplies the
boundary bound for one-dimensional Gibbs uniqueness in
`TauCeti.Probability.Gibbs.Potential.Boundary`.

## References

* S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems* (2017),
  Corollary 6.41, p. 295.
-/

public section

open Set

namespace TauCeti.Potential

variable {S : Type*} {Ψ : Potential ℤ S} {R : ℕ}

/-- An interaction of range `R` on the line has only finitely many nonzero terms at each site.
Consequently the series of sup norms is summable. -/
theorem isAbsSummable_of_finiteRange_int
    (hR : ∀ B ω, (∃ i ∈ B, ∃ j ∈ B, (R : ℤ) < |i - j|) → Ψ B ω = 0) :
    Ψ.IsAbsSummable := by
  rw [isAbsSummable_iff]
  intro i
  refine summable_of_hasFiniteSupport
    (((Finset.Icc (i - R) (i + R)).powerset.finite_toSet.preimage
      Subtype.val_injective.injOn).subset fun B hB ↦ ?_)
  simp only [Set.mem_preimage, Finset.mem_coe, Finset.mem_powerset]
  intro j hj
  rw [Finset.mem_Icc]
  by_contra h
  have hz : Ψ B.val = 0 :=
    funext fun ω ↦ hR _ ω ⟨i, B.property, j, hj, by rw [← not_le, abs_le]; omega⟩
  exact hB (by simp [supNorm_def, hz])

/-- Terms meeting the interval but outside both endpoint families have unchanged energy. -/
private theorem eq_of_notMem_boundary_powersets
    (hR : ∀ B ω, (∃ i ∈ B, ∃ j ∈ B, (R : ℤ) < |i - j|) → Ψ B ω = 0)
    {a b : ℤ} {ω η : ℤ → S} (h : ∀ i ∈ Finset.Icc a b, ω i = η i)
    {B : Finset ℤ} (hi : ¬Disjoint B (Finset.Icc a b))
    (hB : B ∉ (Finset.Icc (a - R) (a + R)).powerset ∪ (Finset.Icc (b - R) (b + R)).powerset) :
    Ψ B ω = Ψ B η := by
  by_cases ho : B ⊆ Finset.Icc a b
  · exact Ψ.dependsOn B fun i hi ↦ h i (ho hi)
  suffices ∃ i ∈ B, ∃ j ∈ B, (R : ℤ) < |i - j| by rw [hR B ω this, hR B η this]
  by_contra! hd
  apply hB
  obtain ⟨i, hiB, hi⟩ := Finset.not_disjoint_iff.mp hi
  obtain ⟨j, hjB, hj⟩ := Finset.not_subset.mp ho
  rw [Finset.mem_Icc] at hi hj
  rw [Finset.mem_union, Finset.mem_powerset, Finset.mem_powerset]
  by_cases hj' : j < a
  · left
    intro k hk
    rw [Finset.mem_Icc]
    have hki := abs_le.mp (hd k hk i hiB)
    have hkj := abs_le.mp (hd k hk j hjB)
    omega
  · right
    intro k hk
    rw [Finset.mem_Icc]
    have hki := abs_le.mp (hd k hk i hiB)
    have hkj := abs_le.mp (hd k hk j hjB)
    omega

/-- Uniform boundary estimate for bounded finite-range interactions on the line. There are
at most `2 ^ (2 * R + 1)` contributing subsets per endpoint, each changing by at most `2 * M`. -/
theorem abs_hamiltonian_sub_le_of_finiteRange_int
    (hR : ∀ B ω, (∃ i ∈ B, ∃ j ∈ B, (R : ℤ) < |i - j|) → Ψ B ω = 0)
    {M : ℝ} (hM : ∀ B ω, |Ψ B ω| ≤ M) {a b : ℤ} {ω η : ℤ → S}
    (h : ∀ i ∈ Finset.Icc a b, ω i = η i) :
    |Ψ.hamiltonian (Finset.Icc a b) ω - Ψ.hamiltonian (Finset.Icc a b) η| ≤
      (2 ^ (2 * R + 1) + 2 ^ (2 * R + 1) : ℝ) * (2 * M) := by
  let Λ := Finset.Icc a b
  let W (i : ℤ) := (Finset.Icc (i - R) (i + R)).powerset
  have hc (i : ℤ) : (W i).card = 2 ^ (2 * R + 1) := by
    rw [Finset.card_powerset, Int.card_Icc]
    congr 1
    omega
  have hm := (abs_nonneg _).trans (hM ∅ ω)
  have hs := (isAbsSummable_of_finiteRange_int hR).hasSum_hamiltonian Λ
    (fun B _ ↦ ⟨M, forall_mem_range.2 (hM B)⟩)
  let T := {B : Finset ℤ | ¬Disjoint B Λ}
  have hsum := (hasSum_subtype_iff_indicator (s := T) (f := fun B ↦ Ψ B ω - Ψ B η)).mp
    ((hs ω).sub (hs η))
  rw [← hsum.tsum_eq, tsum_eq_sum (s := W a ∪ W b)]
  · refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    have hcard := Finset.card_union_le (W a) (W b)
    rw [hc, hc] at hcard
    calc
      _ ≤ ∑ _B ∈ W a ∪ W b, 2 * M := by
        refine Finset.sum_le_sum fun B _ ↦ ?_
        rw [indicator_apply]
        split
        · exact (abs_sub _ _).trans (by linarith [hM B ω, hM B η])
        · simp [hm]
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  intro B hB
  by_cases hi : B ∈ T
  · rw [indicator_of_mem hi, sub_eq_zero]
    exact eq_of_notMem_boundary_powersets hR h hi hB
  exact indicator_of_notMem hi _

end TauCeti.Potential
