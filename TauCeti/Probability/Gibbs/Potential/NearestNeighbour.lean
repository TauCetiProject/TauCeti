/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import TauCeti.Probability.Gibbs.Potential

/-!
# Nearest-neighbour potentials

A potential is *nearest-neighbour* for a graph `G` (`TauCeti.Potential.IsNearestNeighbour`) when
the energy of every set that is not a clique of `G` vanishes. A clique that meets a volume `Λ`
lies in `Λ` and its neighbours, so the Hamiltonian in `Λ` only sees the spins there
(`TauCeti.Potential.IsNearestNeighbour.hamiltonian_eq`).

## References

* H.-O. Georgii, *Gibbs Measures and Phase Transitions*, 2nd ed., de Gruyter (2011), (2.17),
  p. 30.
-/

public section

open Set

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


end TauCeti.Potential
