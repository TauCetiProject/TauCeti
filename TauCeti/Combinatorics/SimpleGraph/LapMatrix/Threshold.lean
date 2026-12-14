/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Degree
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Eigenvalues
public import TauCeti.Combinatorics.SimpleGraph.Threshold
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Complement
import TauCeti.Combinatorics.SimpleGraph.Spectrum.Sum
import TauCeti.Data.Fintype.Fin

/-!
# The Laplacian spectrum of a threshold graph

The Laplacian eigenvalues `ν₁ ≥ ⋯ ≥ νₙ` of a threshold graph are its conjugate degrees:
`νⱼ = d*ⱼ`, the number of vertices of degree at least `j` (Merris). In the indexing of
`SimpleGraph.lapEigenvalues`, which starts at `0`, this reads
`G.lapEigenvalues j = G.conjDegree (j + 1)`.

The proof is by induction on the number of vertices. A threshold graph has a vertex `x` that is
isolated or dominating (`SimpleGraph.IsThreshold.exists_isolated_or_universal`), and deleting it
leaves a threshold graph. If `x` is isolated, both the Laplacian spectrum
(`SimpleGraph.lapSpectrum_eq_cons_of_forall_not_adj`) and the list of conjugate degrees
(`SimpleGraph.conjDegree_induce_compl_singleton_of_forall_not_adj`) gain a final `0`, and the sorted
eigenvalues are read off the spectrum (`SimpleGraph.lapEigenvalues_eq_of_lapSpectrum_eq`). If `x`
is dominating, it is isolated in the complement, which is again a threshold graph; the Laplacian
eigenvalues (`SimpleGraph.lapEigenvalues_compl`) and the conjugate degrees
(`SimpleGraph.conjDegree_compl_add`) of the complement are obtained from those of `G` by the same
rule `k ↦ n - k` with the order reversed.

## Main results

* `SimpleGraph.IsThreshold.lapEigenvalues_eq`: `νⱼ = d*ⱼ` for a threshold graph.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext, 2012,
  Proposition 3.11.1, p. 53.
* R. Merris, *Degree maximal graphs are Laplacian integral*, Linear Algebra Appl. 199 (1994),
  381–389.

The proofs were written with AI assistance (Claude).
-/

public section

open Finset

namespace SimpleGraph

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Adding an isolated vertex `x` to a graph whose Laplacian eigenvalues are its conjugate
degrees gives a graph with the same property: both lists gain a final `0`. -/
private theorem lapEigenvalues_eq_conjDegree_of_forall_not_adj {x : V} (hx : ∀ y, ¬G.Adj x y)
    (h : ∀ j, (G.induce {x}ᶜ).lapEigenvalues j = (G.induce {x}ᶜ).conjDegree (j + 1))
    (j : Fin (Fintype.card V)) : G.lapEigenvalues j = G.conjDegree (j + 1) := by
  have hcard : Fintype.card ({x}ᶜ : Set V) + 1 = Fintype.card V := by
    rw [Fintype.card_compl_set, Set.card_singleton]
    have := Fintype.card_pos_iff.2 ⟨x⟩
    omega
  refine G.lapEigenvalues_eq_of_lapSpectrum_eq (f := fun k ↦ (G.conjDegree (k + 1) : ℝ))
    (fun a b hab ↦ Nat.cast_le.2 (G.conjDegree_antitone (by omega))) ?_ j
  rw [G.lapSpectrum_eq_cons_of_forall_not_adj hx, lapSpectrum_eq_map_lapEigenvalues,
    ← hcard, Multiset.range_succ, Multiset.map_cons, Nat.cast_eq_zero.2
      (G.conjDegree_eq_zero_of_card_le (by omega)), ← Fin.univ_val_map_eq_map_range]
  congr 1
  refine Multiset.map_congr rfl fun k _ ↦ ?_
  rw [h, G.conjDegree_induce_compl_singleton_of_forall_not_adj hx]

/-- If the Laplacian eigenvalues of `Gᶜ` are its conjugate degrees, so are those of `G`: both lists
transform by `k ↦ n - k` with the order reversed. -/
private theorem lapEigenvalues_eq_conjDegree_of_compl
    (h : ∀ i, Gᶜ.lapEigenvalues i = Gᶜ.conjDegree (i + 1)) (j : Fin (Fintype.card V)) :
    G.lapEigenvalues j = G.conjDegree (j + 1) := by
  rcases Nat.lt_or_ge ((j : ℕ) + 1) (Fintype.card V) with hj | hj
  · have hij : (Fintype.card V - 2 - j) + j + 2 = Fintype.card V := by omega
    have h1 := G.lapEigenvalues_compl (i := ⟨Fintype.card V - 2 - j, by omega⟩) (j := j) hij
    rw [h, Fin.val_mk] at h1
    have h2 : (Gᶜ.conjDegree (Fintype.card V - 2 - j + 1) : ℝ) + G.conjDegree (j + 1) =
        Fintype.card V := by
      exact_mod_cast G.conjDegree_compl_add (by omega)
    linarith
  · rw [G.lapEigenvalues_eq_zero_of_add_one_eq (by omega),
      G.conjDegree_eq_zero_of_card_le (by omega), Nat.cast_zero]

/-- The theorem `SimpleGraph.IsThreshold.lapEigenvalues_eq`, by induction on the number `n` of
vertices: a threshold graph has an isolated vertex, or a dominating vertex, which is isolated in
the complement. -/
private theorem lapEigenvalues_eq_conjDegree_of_card_eq (n : ℕ) :
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → G.IsThreshold →
        ∀ j : Fin (Fintype.card V), G.lapEigenvalues j = G.conjDegree (j + 1) := by
  induction n with
  | zero =>
    intro V _ _ G _ hn _ j
    exact absurd j.isLt (by omega)
  | succ n ih =>
    intro V _ _ G _ hn hG
    have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨x, -, hx⟩ := hG.exists_isolated_or_universal univ_nonempty
    have hcard : Fintype.card ({x}ᶜ : Set V) = n := by
      rw [Fintype.card_compl_set, Set.card_singleton]
      omega
    rcases hx with hx | hx
    · exact G.lapEigenvalues_eq_conjDegree_of_forall_not_adj
        (fun y hxy ↦ hx y (mem_univ y) (G.ne_of_adj hxy).symm hxy) (ih _ hcard (hG.induce _))
    · refine G.lapEigenvalues_eq_conjDegree_of_compl
        (Gᶜ.lapEigenvalues_eq_conjDegree_of_forall_not_adj (x := x) (fun y hxy ↦ ?_)
          (ih _ hcard (hG.compl.induce _)))
      rw [compl_adj] at hxy
      exact hxy.2 (hx y (mem_univ y) hxy.1.symm)

/-- **Merris's theorem.** The Laplacian eigenvalues of a threshold graph are its conjugate degrees:
`νⱼ = d*ⱼ` for every `j`, where `ν₁ ≥ ⋯ ≥ νₙ` and `d*ⱼ` is the number of vertices of degree at
least `j` (here at the index `j - 1`). -/
theorem IsThreshold.lapEigenvalues_eq (hG : G.IsThreshold) (j : Fin (Fintype.card V)) :
    G.lapEigenvalues j = G.conjDegree (j.val + 1) :=
  lapEigenvalues_eq_conjDegree_of_card_eq _ G rfl hG j

end SimpleGraph
