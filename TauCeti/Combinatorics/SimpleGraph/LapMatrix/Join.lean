/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Join
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Eigenvalues
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Complement
import TauCeti.Combinatorics.SimpleGraph.Spectrum.Sum
import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# The Laplacian spectrum of a join

For graphs `G` and `H` on `n₁ ≥ 1` and `n₂ ≥ 1` vertices, the Laplacian spectrum of the join
`join G H` consists of `0`, `n₁ + n₂`, the Laplacian eigenvalues of `G` with one `0` removed, each
shifted by `n₂`, and those of `H` with one `0` removed, each shifted by `n₁`.

The proof writes the join as the complement of `Gᶜ ⊕g Hᶜ` (`SimpleGraph.compl_join`) and applies
the complement formula `SimpleGraph.lapSpectrum_compl` three times, with the Laplacian spectrum
of a disjoint union (`SimpleGraph.lapSpectrum_sum`) in between.

## Main results

* `SimpleGraph.lapSpectrum_join`: the Laplacian spectrum of `join G H`.

## References

* D. Cvetković, P. Rowlinson and S. Simić, *An Introduction to the Theory of Graph Spectra*,
  LMS Student Texts 75, Cambridge University Press, 2010, Theorem 7.1.9, p. 188 (the printed
  formula lacks the factor `x` of the eigenvalue `0`).

The statement is that of B. Braams, `lean-ASGT` (<https://github.com/bjbraams/lean-ASGT>),
file `ASGT/GraphSpectra/Families.lean` (`lapSpectrum_join`), where it is not proved.
-/

public section

namespace SimpleGraph

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]

/-- **The Laplacian spectrum of a join.** For `n₁, n₂ ≥ 1` vertices, the Laplacian spectrum of
`join G H` is `0`, `n₁ + n₂`, and every Laplacian eigenvalue of each side but one `0`, shifted by
the number of vertices of the other side. -/
theorem lapSpectrum_join [Nonempty V] [Nonempty W] :
    (join G H).lapSpectrum =
      0 ::ₘ ((Fintype.card V + Fintype.card W : ℕ) : ℝ) ::ₘ
        ((G.lapSpectrum.erase 0).map (fun ν : ℝ ↦ ν + Fintype.card W) +
          (H.lapSpectrum.erase 0).map (fun ν : ℝ ↦ ν + Fintype.card V)) := by
  have hJ : (join G H).lapSpectrum = (Gᶜ ⊕g Hᶜ)ᶜ.lapSpectrum := by
    congr!
    rw [← compl_join, compl_compl]
  -- The spectral step: three complements around a disjoint union.
  rw [hJ, lapSpectrum_compl, lapSpectrum_sum, lapSpectrum_compl, lapSpectrum_compl]
  -- Bring the multiset to the form `0 ::ₘ (n₁ + n₂) ::ₘ (_ + _)`, then compare the entries.
  simp only [Multiset.cons_add, Multiset.add_cons, Multiset.erase_cons_head, Multiset.map_cons,
    Multiset.map_add, Multiset.map_map, Fintype.card_sum, sub_zero]
  congr 3 <;> refine Multiset.map_congr rfl fun ν _ ↦ ?_ <;>
    simp only [Function.comp_apply, Nat.cast_add] <;> ring

end SimpleGraph
