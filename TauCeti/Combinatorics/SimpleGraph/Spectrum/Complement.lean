/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Spectrum
import TauCeti.LinearAlgebra.Matrix.Charpoly.RankOne
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots

/-!
# Adjacency spectra of complements of regular graphs

If `G` is `k`-regular on `n ≥ 1` vertices, the adjacency matrix of its complement is
`J - I - A`, and `J = 𝟙 𝟙ᵀ` is a rank-one perturbation along the eigenvector `𝟙` of `A`.
Hence the adjacency spectrum of `Gᶜ` is `n - k - 1` together with `-1 - θ` for `θ` running over
the spectrum of `G` with one copy of `k` removed. The regularity hypothesis cannot be dropped:
the path `P₃` has spectrum `√2, 0, -√2`, while its complement `K₂ ⊕ K₁` has spectrum `1, 0, -1`.

Applied to the empty graph, which is `0`-regular with spectrum `0ⁿ`, this gives the spectrum
`n - 1, (-1)ⁿ⁻¹` of the complete graph `Kₙ`.

## Main results

* `SimpleGraph.adjSpectrum_bot`: the empty graph has adjacency spectrum `0ⁿ`.
* `SimpleGraph.IsRegularOfDegree.adjSpectrum_compl`: the adjacency spectrum of the complement of
  a `k`-regular graph.
* `SimpleGraph.adjSpectrum_top`: the complete graph `Kₙ`, `n ≥ 1`, has adjacency spectrum
  `n - 1, (-1)ⁿ⁻¹`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012), §1.3.2,
  p. 4, and §1.4.1, p. 8.

The proofs follow B. Braams, `lean-ASGT`, `ASGT/GraphSpectra/Index.lean` and
`ASGT/GraphSpectra/Families.lean` (<https://github.com/bjbraams/lean-ASGT>).
-/

public section

open Matrix Polynomial

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The empty graph on `n` vertices has adjacency spectrum `0` with multiplicity `n`. -/
@[simp]
theorem adjSpectrum_bot :
    (⊥ : SimpleGraph V).adjSpectrum = Multiset.replicate (Fintype.card V) 0 := by
  rw [adjSpectrum_eq_roots_charpoly, adjMatrix_bot, charpoly_zero, roots_X_pow,
    Multiset.nsmul_singleton]

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Adjacency spectrum of the complement of a regular graph.** If `G` is `k`-regular on a
nonempty vertex type with `n` elements, the adjacency spectrum of `Gᶜ` is `n - k - 1` together
with `-1 - θ` for `θ` in the adjacency spectrum of `G` with one copy of `k` removed
(Brouwer–Haemers, §1.3.2). -/
theorem IsRegularOfDegree.adjSpectrum_compl [Nonempty V] {k : ℕ} (hG : G.IsRegularOfDegree k) :
    Gᶜ.adjSpectrum = ((Fintype.card V : ℝ) - k - 1) ::ₘ
      (G.adjSpectrum.erase k).map (fun θ ↦ -1 - θ) := by
  let B : Matrix V V ℝ := -1 - G.adjMatrix ℝ
  -- Spectral mapping for the polynomial `-1 - X`: the characteristic roots of `B` are `-1 - θ`.
  have hroots : B.charpoly.roots = G.adjSpectrum.map (fun θ ↦ -1 - θ) := by
    have h := charpoly_aeval_eq_prod_roots_charpoly_of_splits
      (G.isHermitian_adjMatrix ℝ).splits_charpoly (-1 - X)
    rw [map_sub, map_neg, map_one, aeval_X] at h
    simp only [eval_sub, eval_neg, eval_one, eval_X] at h
    have hm := roots_multiset_prod_X_sub_C (G.adjSpectrum.map fun θ ↦ -1 - θ)
    rw [Multiset.map_map, Function.comp_def] at hm
    rw [h, ← adjSpectrum_eq_roots_charpoly, hm]
  have hu : B *ᵥ 1 = (-1 - k : ℝ) • 1 := by
    funext v
    simp [B, sub_mulVec, neg_mulVec, adjMatrix_mulVec_apply, hG.degree_eq]
  have hcompl : Gᶜ.adjMatrix ℝ = B + vecMulVec 1 1 := by
    have h := eq_sub_of_add_eq' (G.one_add_adjMatrix_add_compl_adjMatrix_eq_of_one ℝ)
    rw [compl_adjMatrix_eq_adjMatrix_compl] at h
    have hJ : vecMulVec (1 : V → ℝ) (1 : V → ℝ) = of 1 := by
      ext i j
      simp [vecMulVec_apply]
    rw [h, hJ]
    simp only [B]
    abel
  rw [adjSpectrum_eq_roots_charpoly, hcompl,
    roots_charpoly_add_vecMulVec_of_mulVec_eq_smul hu one_ne_zero, hroots,
    Multiset.map_erase _ (fun x y h ↦ by simpa using h), one_dotProduct_one]
  congr 1
  ring

/-- **The complete graph.** On `n ≥ 1` vertices, the complete graph `Kₙ` has adjacency spectrum
`n - 1` together with `-1` with multiplicity `n - 1` (Brouwer–Haemers, §1.4.1). -/
theorem adjSpectrum_top [Nonempty V] :
    (⊤ : SimpleGraph V).adjSpectrum =
      ((Fintype.card V : ℝ) - 1) ::ₘ Multiset.replicate (Fintype.card V - 1) (-1) := by
  have h := IsRegularOfDegree.bot.adjSpectrum_compl (⊥ : SimpleGraph V)
  simp only [compl_bot, adjSpectrum_bot] at h
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := V))
  rw [h, hm, Multiset.replicate_succ, Nat.cast_zero, Multiset.erase_cons_head,
    Multiset.map_replicate]
  simp

end SimpleGraph
