/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Spectrum
import TauCeti.Combinatorics.SimpleGraph.Degree
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Complement

/-!
# The adjacency spectrum of the complement of a regular graph

Let `G` be a `k`-regular graph on `n` vertices, with adjacency eigenvalues
`k = θ₁ ≥ θ₂ ≥ ⋯ ≥ θₙ`. Its complement `Gᶜ` is `(n - 1 - k)`-regular, and its adjacency
eigenvalues are `n - 1 - k ≥ -1 - θₙ ≥ ⋯ ≥ -1 - θ₂`. As a multiset, the adjacency spectrum of
`Gᶜ` is `n - k - 1` together with `-1 - θ` for `θ` in the adjacency spectrum of `G` with one copy
of `k` removed.

The proof reads this off the Laplacian spectra. For a `k`-regular graph `L = k I - A`, which
reverses the order of the eigenvalues (`SimpleGraph.IsRegularOfDegree.lapEigenvalues_eq`), and
the Laplacian eigenvalues of the complement are those of `G`, reversed and subtracted from `n`,
apart from the final zero (`SimpleGraph.lapEigenvalues_compl`). Since `Gᶜ` is again regular,
both reversals compose to the pairing of the index `p ≥ 1` of `Gᶜ` with the index `n - p` of `G`.

Regularity is needed: the complement of the path `0 ~ 1 ~ 2` is `K₂` plus an isolated vertex,
with adjacency spectrum `1, 0, -1`. The path has adjacency spectrum `√2, 0, -√2`, and `-1 - θ`
for its two smaller eigenvalues `θ` gives `-1` and `-1 + √2`, which are not two of `1, 0, -1`.

## Main results

* `SimpleGraph.IsRegularOfDegree.adjEigenvalues_compl`: for a regular graph and indices
  `p + q = n`, the eigenvalue of `Gᶜ` at `p` is `-1` minus the eigenvalue of `G` at `q`.
* `SimpleGraph.IsRegularOfDegree.adjSpectrum_compl`: the adjacency spectrum of the complement of
  a `k`-regular graph is `n - k - 1` together with `-1 - θ` for the other eigenvalues `θ` of `G`.

* `SimpleGraph.adjSpectrum_top`: the complete graph on `n ≥ 1` vertices has spectrum
  `n - 1` together with `n - 1` copies of `-1`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012), §1.3.2,
  p. 4, and §1.4.1, p. 8.
* N. Biggs, *Algebraic Graph Theory*, 2nd ed., Cambridge University Press (1993), Additional
  result 3a, p. 20.
* The complete graph result is adapted from B. Braams, lean-ASGT,
  `ASGT/GraphSpectra/Families.lean`.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- For a regular graph `G` on `n` vertices and indices `p, q` with `p + q = n` (so that both are
positive), the adjacency eigenvalue of the complement at index `p` is `-1` minus the adjacency
eigenvalue of `G` at index `q`: `θ_{p+1}(Gᶜ) = -1 - θ_{n-p+1}(G)`. -/
theorem IsRegularOfDegree.adjEigenvalues_compl {k : ℕ} (hG : G.IsRegularOfDegree k)
    {p q : Fin (Fintype.card V)} (h : (p : ℕ) + q = Fintype.card V) :
    Gᶜ.adjEigenvalues p = -1 - G.adjEigenvalues q := by
  obtain ⟨v⟩ := Fintype.card_pos_iff.1 (p.pos)
  have hk := hG.succ_le_card v
  have hij : (p.rev : ℕ) + q.rev + 2 = Fintype.card V := by simp only [Fin.val_rev]; omega
  have hc := (hG.compl.lapEigenvalues_eq _ p.rev).1
  rw [Fin.rev_rev, G.lapEigenvalues_compl hij, (hG.lapEigenvalues_eq _ q.rev).1, Fin.rev_rev,
    Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hc
  push_cast at hc
  linarith

/-- **The adjacency spectrum of the complement of a regular graph.** If `G` is `k`-regular on
`n ≥ 1` vertices, the adjacency spectrum of `Gᶜ` is `n - k - 1` together with `-1 - θ` for `θ`
in the adjacency spectrum of `G` with one copy of `k` removed. -/
theorem IsRegularOfDegree.adjSpectrum_compl [Nonempty V] {k : ℕ} (hG : G.IsRegularOfDegree k) :
    Gᶜ.adjSpectrum = ((Fintype.card V : ℝ) - k - 1) ::ₘ
      (G.adjSpectrum.erase k).map (fun θ ↦ -1 - θ) := by
  let z : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  have hsplit (H : SimpleGraph V) [DecidableRel H.Adj] :
      H.adjSpectrum = H.adjEigenvalues z ::ₘ (univ.erase z).val.map H.adjEigenvalues := by
    rw [adjSpectrum_def, ← Multiset.map_cons, Finset.erase_val, Multiset.cons_erase (mem_univ z)]
  obtain ⟨v⟩ := ‹Nonempty V›
  have hk := hG.succ_le_card v
  have hz : Gᶜ.adjEigenvalues z = Fintype.card V - k - 1 := by
    rw [← largestEigenvalue_def, hG.compl.largestEigenvalue_eq, Nat.cast_sub (by omega),
      Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hsplit Gᶜ, hsplit G, hz, ← largestEigenvalue_def, hG.largestEigenvalue_eq,
    Multiset.erase_cons_head, Multiset.map_map]
  congr 1
  have hmem (p : Fin (Fintype.card V)) : p ∈ (univ.erase z).val ↔ (p : ℕ) ≠ 0 := by
    simp only [Finset.mem_val, Finset.mem_erase, mem_univ, and_true, ne_eq, Fin.ext_iff, z]
  -- the remaining indices `p ≠ 0` of `Gᶜ` and `n - p ≠ 0` of `G` are paired by
  -- `IsRegularOfDegree.adjEigenvalues_compl`
  refine Multiset.map_eq_map_of_bij_of_nodup _ _ (univ.erase z).nodup (univ.erase z).nodup
    (fun p hp ↦ ⟨Fintype.card V - p, by have := (hmem p).1 hp; omega⟩) (fun p hp ↦ ?_)
    (fun p hp q hq hpq ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_)
  · rw [hmem] at hp ⊢
    dsimp only
    omega
  · rw [hmem] at hp hq
    rw [Fin.mk.injEq] at hpq
    exact Fin.ext (by omega)
  · rw [hmem] at hq
    exact ⟨⟨Fintype.card V - q, by omega⟩, (hmem _).2 (by dsimp only; omega),
      Fin.ext (by dsimp only; omega)⟩
  · rw [hmem] at hp
    exact hG.adjEigenvalues_compl (by dsimp only; omega)

/-- **The complete graph.** On `n ≥ 1` vertices, the complete graph `Kₙ` has adjacency spectrum
`n - 1` together with `-1` with multiplicity `n - 1` (Brouwer–Haemers, §1.4.1). -/
@[simp]
theorem adjSpectrum_top [Nonempty V] :
    (⊤ : SimpleGraph V).adjSpectrum =
      ((Fintype.card V : ℝ) - 1) ::ₘ Multiset.replicate (Fintype.card V - 1) (-1) := by
  have h := IsRegularOfDegree.bot.adjSpectrum_compl (G := (⊥ : SimpleGraph V))
  simp only [compl_bot, adjSpectrum_bot] at h
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := V))
  rw [h, hm, Multiset.replicate_succ, Nat.cast_zero, Multiset.erase_cons_head,
    Multiset.map_replicate]
  simp

end SimpleGraph
