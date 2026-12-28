/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import TauCeti.Probability.Gibbs.Potential
import TauCeti.Data.Finset.Update

/-!
# Nearest-neighbour potentials

A potential is *nearest-neighbour* for a graph `G` (`TauCeti.Potential.IsNearestNeighbour`) when
the energy of every set that is not a clique of `G` vanishes. A clique that meets a volume `Λ`
lies in `Λ` and its neighbours, so the Hamiltonian in `Λ` only sees the spins there
(`TauCeti.Potential.IsNearestNeighbour.hamiltonian_eq`).

A clique meets an independent set of `G` in at most one site. So for an independent `Λ`, every
set with nonzero energy that meets `Λ` meets it in exactly one site, and the Hamiltonian in `Λ`
is the sum of the single-site Hamiltonians wherever their series converge
(`TauCeti.Potential.IsNearestNeighbour.hamiltonian_eq_sum_hamiltonian_singleton`). Evaluated at
the configuration `ζ ω_{Λᶜ}` equal to `ζ` on `Λ` and to `ω` off `Λ`, the summand at `i` sees only
the spin `ζ i` among those in `Λ`
(`TauCeti.Potential.IsNearestNeighbour.hamiltonian_singleton_updateFinset`,
`TauCeti.Potential.IsNearestNeighbour.hamiltonian_updateFinset_eq_sum`); this is the
factorisation behind the coding method.

## References

* H.-O. Georgii, *Gibbs Measures and Phase Transitions*, 2nd ed., de Gruyter (2011), (2.17),
  p. 30.
* J. Besag, Spatial interaction and the statistical analysis of lattice systems, *J. Roy.
  Statist. Soc. Ser. B* 36 (1974), 192–236, §6.1.
-/

public section

open Set Function

namespace TauCeti.Potential

variable {I E : Type*} (Φ : Potential I E)

/-- A nearest-neighbour (Markov) potential for the graph `G`: the energy of every set that is
not a clique of `G` vanishes. -/
def IsNearestNeighbour (G : SimpleGraph I) : Prop :=
  ∀ (B : Finset I) (ω : I → E), ¬G.IsClique (B : Set I) → Φ B ω = 0

theorem isNearestNeighbour_iff (G : SimpleGraph I) :
    Φ.IsNearestNeighbour G ↔ ∀ (B : Finset I) (ω : I → E), ¬G.IsClique (B : Set I) → Φ B ω = 0 :=
  by rfl

variable {Φ} in
/-- **Locality of the Hamiltonian.** The Hamiltonian in `Λ` of a nearest-neighbour potential
depends on the configuration only through the spins in `Λ` and at the neighbours of `Λ`. -/
theorem IsNearestNeighbour.hamiltonian_eq {G : SimpleGraph I} (hΦ : Φ.IsNearestNeighbour G)
    {Λ : Finset I} {ω η : I → E} (h : ∀ j ∈ Λ, ω j = η j)
    (h' : ∀ i ∈ Λ, ∀ j, G.Adj i j → ω j = η j) :
    Φ.hamiltonian Λ ω = Φ.hamiltonian Λ η := by
  rw [hamiltonian_def, hamiltonian_def]
  refine tsum_congr fun ⟨B, hB⟩ ↦ ?_
  by_cases hc : G.IsClique (B : Set I)
  · -- a clique meeting `Λ` at `i` lies in `Λ` and the neighbours of `i`
    obtain ⟨i, hiB, hiΛ⟩ := Finset.not_disjoint_iff.mp hB
    refine Φ.dependsOn B fun j hj ↦ ?_
    rcases eq_or_ne i j with rfl | hij
    · exact h i hiΛ
    · exact h' i hiΛ j (hc hiB hj hij)
  · rw [hΦ B ω hc, hΦ B η hc]

variable {Φ}

/-- **The Hamiltonian of an independent set splits.** For a nearest-neighbour potential and an
independent set `Λ` of the graph, the Hamiltonian in `Λ` is the sum of the single-site
Hamiltonians `H_{{i}}`, `i ∈ Λ`, wherever their series converge: a set with nonzero energy is a
clique, and meets `Λ` in at most one site. -/
theorem IsNearestNeighbour.hamiltonian_eq_sum_hamiltonian_singleton {G : SimpleGraph I}
    (hΦ : Φ.IsNearestNeighbour G) {Λ : Finset I} (hΛ : G.IsIndepSet (Λ : Set I)) {ω : I → E}
    (h : ∀ i ∈ Λ, Summable fun B : {B : Finset I | ¬Disjoint B {i}} ↦ Φ B ω) :
    Φ.hamiltonian Λ ω = ∑ i ∈ Λ, Φ.hamiltonian {i} ω := by
  simp only [hamiltonian_def]
  rw [tsum_subtype {B : Finset I | ¬Disjoint B Λ} (fun B ↦ Φ B ω),
    Finset.sum_congr rfl fun i _ ↦ tsum_subtype {B : Finset I | ¬Disjoint B {i}} (fun B ↦ Φ B ω)]
  rw [← Summable.tsum_finsetSum fun i hi ↦ summable_subtype_iff_indicator.mp (h i hi)]
  refine tsum_congr fun B ↦ ?_
  by_cases hc : G.IsClique (B : Set I)
  swap
  · have h0 : Φ B ω = 0 := hΦ B ω hc
    have h0' (s : Set (Finset I)) : s.indicator (fun B ↦ Φ B ω) B = 0 :=
      indicator_apply_eq_zero.2 fun _ ↦ h0
    rw [h0', Finset.sum_eq_zero fun i _ ↦ h0' _]
  by_cases hB : Disjoint B Λ
  · rw [indicator_of_notMem (by simpa using hB)]
    refine (Finset.sum_eq_zero fun i hi ↦ indicator_of_notMem ?_ _).symm
    simpa using Finset.disjoint_right.mp hB hi
  -- `B` meets `Λ` in a single site `i`, which carries the whole energy of `B`
  obtain ⟨i, hiB, hiΛ⟩ := Finset.not_disjoint_iff.mp hB
  rw [indicator_of_mem (show B ∈ {B : Finset I | ¬Disjoint B Λ} from hB),
    Finset.sum_eq_single_of_mem i hiΛ fun j hjΛ hji ↦ indicator_of_notMem ?_ _,
    indicator_of_mem (by simpa using hiB)]
  simp only [mem_ofPred_eq, Finset.disjoint_singleton_right, not_not]
  exact fun hjB ↦ hΛ hjΛ hiΛ hji (hc hjB hiB hji)

variable [DecidableEq I]

/-- For a nearest-neighbour potential and an independent set `Λ` containing `i`, the single-site
Hamiltonian `H_{{i}}` at `ζ ω_{Λᶜ}` sees only the spin `ζ i` among the spins in `Λ`: the
neighbours of `i` lie outside `Λ`. -/
theorem IsNearestNeighbour.hamiltonian_singleton_updateFinset {G : SimpleGraph I}
    (hΦ : Φ.IsNearestNeighbour G) {Λ : Finset I} (hΛ : G.IsIndepSet (Λ : Set I)) {i : I}
    (hi : i ∈ Λ) (ω : I → E) (ζ : Λ → E) :
    Φ.hamiltonian {i} (updateFinset ω Λ ζ) = Φ.hamiltonian {i} (update ω i (ζ ⟨i, hi⟩)) := by
  refine hΦ.hamiltonian_eq (fun j hj ↦ ?_) fun k hk j hj ↦ ?_
  · rw [Finset.mem_singleton.mp hj, updateFinset_apply_of_mem hi, update_self]
  · rw [Finset.mem_singleton.mp hk] at hj
    rw [updateFinset_apply_of_notMem fun hjΛ ↦ hΛ hi hjΛ hj.ne hj, update_of_ne hj.ne']

/-- **The coding identity for the Hamiltonian.** For a nearest-neighbour potential and an
independent set `Λ` of the graph, `H_Λ(ζ ω_{Λᶜ}) = ∑_{i ∈ Λ} H_{{i}}(ζ_i ω_{-i})`, where
`ζ_i ω_{-i}` is `Function.update ω i (ζ i)`, wherever the single-site series converge. -/
theorem IsNearestNeighbour.hamiltonian_updateFinset_eq_sum {G : SimpleGraph I}
    (hΦ : Φ.IsNearestNeighbour G) {Λ : Finset I} (hΛ : G.IsIndepSet (Λ : Set I)) {ω : I → E}
    {ζ : Λ → E}
    (h : ∀ i ∈ Λ, Summable fun B : {B : Finset I | ¬Disjoint B {i}} ↦ Φ B (updateFinset ω Λ ζ)) :
    Φ.hamiltonian Λ (updateFinset ω Λ ζ) = ∑ i : Λ, Φ.hamiltonian {i.val} (update ω i (ζ i)) := by
  rw [hΦ.hamiltonian_eq_sum_hamiltonian_singleton hΛ h, ← Finset.sum_coe_sort Λ]
  exact Finset.sum_congr rfl fun i _ ↦ hΦ.hamiltonian_singleton_updateFinset hΛ i.property ω ζ

end TauCeti.Potential
