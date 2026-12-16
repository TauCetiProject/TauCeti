/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Ising.Basic
import TauCeti.Probability.Gibbs.Potential.Boundary

/-!
# Uniqueness of the Ising Gibbs measure in one dimension

The spins outside a finite volume `Λ ⊆ ℤ^d` enter the Ising energy in `Λ` only through the
nearest-neighbour pairs with exactly one site in `Λ`. So two configurations that agree on `Λ` have
energies that differ by at most `2 |β|` times the number of these boundary pairs.

In one dimension an interval has two boundary pairs, whatever its length. The energies therefore
differ by at most `4 |β|`, uniformly over the intervals, and the general uniqueness theorem for
bounded boundary interactions, `TauCeti.Potential.existsUnique_isGibbs_of_boundary_bounded`, gives
exactly one Gibbs measure: the one-dimensional Ising model has no phase transition at any inverse
temperature `β`, of either sign, and any field `h`.

## Main results

* `TauCeti.abs_hamiltonian_isingPotential_sub_le`: the bound of the boundary effect in a finite
  volume, in every dimension.
* `TauCeti.existsUnique_isIsingGibbs_one`: the one-dimensional Ising model has exactly one Gibbs
  measure.

## References

* S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University
  Press, 2017, Theorem 3.25, p. 110, and Corollary 6.41, p. 295.
-/

public section

open Finset

namespace TauCeti

variable {d : ℕ} {β h : ℝ}

/-- **The boundary effect for the Ising energy.** If two configurations agree on the finite volume
`Λ`, their Ising energies in `Λ` differ by at most `2 |β|` times the number of nearest-neighbour
pairs with one site in `Λ` and the other outside `Λ`. -/
theorem abs_hamiltonian_isingPotential_sub_le {Λ : Finset (Site d)} {ω η : Site d → Bool}
    (hωη : ∀ i ∈ Λ, ω i = η i) :
    |(isingPotential d β h).hamiltonian Λ ω - (isingPotential d β h).hamiltonian Λ η| ≤
      (∑ i ∈ Λ, #((latticeGraph d).neighborFinset i \ Λ) : ℕ) * (2 * |β|) := by
  set T : Set (Finset (Site d)) := {B | ¬Disjoint B Λ}
  -- The sets whose energy can change: the pairs that cross the boundary of `Λ`.
  let S : Finset (Finset (Site d)) :=
    Λ.biUnion fun i ↦ ((latticeGraph d).neighborFinset i \ Λ).image fun j ↦ {i, j}
  have hcard : #S ≤ ∑ i ∈ Λ, #((latticeGraph d).neighborFinset i \ Λ) :=
    card_biUnion_le.trans (sum_le_sum fun _ _ ↦ card_image_le)
  have hs (ζ : Site d → Bool) := (isAbsSummable_isingPotential d β h).hasSum_hamiltonian Λ
    (fun B _ ↦ (isingPotential d β h).bddAbove_range_abs_apply B) ζ
  have hsum := (hasSum_subtype_iff_indicator (s := T)
    (f := fun B ↦ isingPotential d β h B ω - isingPotential d β h B η)).1 ((hs ω).sub (hs η))
  have hzero (B : Finset (Site d)) (hB : B ∉ S) : T.indicator
      (fun B ↦ isingPotential d β h B ω - isingPotential d β h B η) B = 0 := by
    refine Set.indicator_apply_eq_zero.2 fun hBT ↦ sub_eq_zero.2 ?_
    obtain ⟨i, hiB, hi⟩ := not_disjoint_iff.1 hBT
    by_cases hsub : B ⊆ Λ
    · exact (isingPotential d β h).dependsOn B fun j hj ↦ hωη j (hsub hj)
    obtain ⟨j, hjB, hj⟩ := not_subset.1 hsub
    by_contra hne
    have h₀ : isingPotential d β h B ≠ 0 := fun h₀ ↦ hne (by simp [h₀])
    obtain ⟨hadj, rfl⟩ :=
      adj_and_eq_pair_of_isingPotential_ne_zero h₀ (ne_of_mem_of_not_mem hi hj) hiB hjB
    exact hB (mem_biUnion.2 ⟨i, hi, mem_image_of_mem _ (by simpa [hj] using hadj)⟩)
  have hle (B : Finset (Site d)) (hB : B ∈ S) : |T.indicator
      (fun B ↦ isingPotential d β h B ω - isingPotential d β h B η) B| ≤ 2 * |β| := by
    obtain ⟨i, -, hB⟩ := mem_biUnion.1 hB
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hB
    rw [mem_sdiff, SimpleGraph.mem_neighborFinset] at hj
    rw [← Real.norm_eq_abs]
    refine (norm_indicator_le_norm_self _ _).trans ((abs_sub _ _).trans_eq ?_)
    simp [isingPotential_pair hj.1, abs_mul, abs_spin, two_mul]
  rw [← hsum.tsum_eq, tsum_eq_sum hzero]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ hle).trans ?_)
  rw [nsmul_eq_mul]
  gcongr

/-- A site of `ℤ^1` lies in an interval if and only if its coordinate does. -/
private theorem mem_piFinset_Icc_iff {a b : ℤ} {i : Site 1} :
    i ∈ Fintype.piFinset (fun _ : Fin 1 ↦ Icc a b) ↔ a ≤ i 0 ∧ i 0 ≤ b := by
  simp [Fintype.mem_piFinset, Unique.forall_iff]

/-- An interval of `ℤ` has at most two boundary pairs. -/
private theorem sum_card_neighborFinset_sdiff_le_two (a b : ℤ) :
    ∑ i ∈ Fintype.piFinset fun _ : Fin 1 ↦ Icc a b,
      #((latticeGraph 1).neighborFinset i \ Fintype.piFinset fun _ : Fin 1 ↦ Icc a b) ≤ 2 := by
  have key {i j : Site 1} (hi : i ∈ Fintype.piFinset fun _ : Fin 1 ↦ Icc a b)
      (hj : j ∈ (latticeGraph 1).neighborFinset i \ Fintype.piFinset fun _ : Fin 1 ↦ Icc a b) :
      j 0 = a - 1 ∧ i 0 = a ∨ j 0 = b + 1 ∧ i 0 = b := by
    rw [mem_sdiff, SimpleGraph.mem_neighborFinset, latticeGraph_adj, Fin.sum_univ_one,
      abs_eq zero_le_one, mem_piFinset_Icc_iff] at hj
    rw [mem_piFinset_Icc_iff] at hi
    omega
  have hext {i j : Site 1} (hij : i 0 = j 0) : i = j :=
    funext fun k ↦ by rwa [Subsingleton.elim k 0]
  rw [← card_sigma]
  refine (card_le_card_of_injOn (t := {a - 1, b + 1}) (fun p ↦ p.2 0) ?_ ?_).trans card_le_two
  · intro p hp
    rw [mem_coe, mem_sigma] at hp
    rw [mem_coe, mem_insert, mem_singleton]
    exact (key hp.1 hp.2).imp And.left And.left
  · rintro ⟨i, j⟩ hij ⟨k, l⟩ hkl (hjl : j 0 = l 0)
    rw [mem_coe, mem_sigma] at hij hkl
    have hi := key (i := i) (j := j) hij.1 hij.2
    have hk := key (i := k) (j := l) hkl.1 hkl.2
    have hab := mem_piFinset_Icc_iff.1 hij.1
    obtain rfl : i = k := hext (by omega)
    obtain rfl : j = l := hext hjl
    rfl

/-- **Uniqueness in one dimension.** The one-dimensional Ising model has exactly one Gibbs
probability measure, at every real inverse temperature `β` and every field `h`. -/
theorem existsUnique_isIsingGibbs_one (β h : ℝ) : ∃! ν, IsIsingGibbs 1 β h ν := by
  simp only [isIsingGibbs_def]
  refine Potential.existsUnique_isGibbs_of_boundary_bounded _ (isAbsSummable_isingPotential 1 β h)
    (D := 2 * (2 * |β|)) fun s ↦ ?_
  let n := s.sup fun i ↦ (i 0).natAbs
  refine ⟨Fintype.piFinset fun _ ↦ Icc (-(n : ℤ)) n, fun i hi ↦ ?_, fun ω η hωη ↦ ?_⟩
  · have hle : (i 0).natAbs ≤ n := le_sup (f := fun i : Site 1 ↦ (i 0).natAbs) hi
    rw [mem_piFinset_Icc_iff]
    omega
  · refine (abs_hamiltonian_isingPotential_sub_le hωη).trans ?_
    gcongr
    exact_mod_cast sum_card_neighborFinset_sdiff_le_two (-(n : ℤ)) n

end TauCeti
