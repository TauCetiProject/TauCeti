/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Combinatorics.SimpleGraph.Bipartite.Basic
import TauCeti.Combinatorics.SimpleGraph.Degree
import TauCeti.Combinatorics.SimpleGraph.Ihara.FunctionalEquation
import TauCeti.Combinatorics.SimpleGraph.Ihara.Regular
import TauCeti.Combinatorics.SimpleGraph.Spectrum.Complement
import TauCeti.Combinatorics.SimpleGraph.Spectrum.CompleteMultipartite
import TauCeti.Combinatorics.SimpleGraph.Spectrum.Petersen

/-!
# The Hashimoto matrix of concrete regular graphs

For a `(q + 1)`-regular graph with `q ≥ 1`, `n` vertices and `e` edges, the characteristic
polynomial of the Hashimoto matrix `B` is `(X² - 1) ^ (e - n) ∏_θ (X² - θ X + q)` over the
adjacency spectrum
(`SimpleGraph.charpoly_hashimotoMatrix_eq_prod_adjSpectrum_of_isRegularOfDegree`). This file
evaluates it on three cubic graphs (`q = 2`) whose adjacency spectra are known, and shows on `K₂`
(`q = 0`) that the hypothesis `q ≥ 1` of this formula and of the functional equation
(`SimpleGraph.det_one_sub_smul_hashimotoMatrix_functional_equation_of_isRegularOfDegree`) cannot
be dropped.

* `K₄`, with spectrum `3, -1, -1, -1` and `e - n = 2`:
  `det (X - B) = (X² - 1)² (X - 1) (X - 2) (X² + X + 2)³`.
* `K₃,₃`, with spectrum `3, -3, 0, 0, 0, 0` and `e - n = 3`:
  `det (X - B) = (X² - 1)³ (X - 1) (X - 2) (X + 1) (X + 2) (X² + 2)⁴`.
* The Petersen graph, with spectrum `3`, `1` five times and `-2` four times, and `e - n = 5`:
  `det (X - B) = (X² - 1)⁵ (X - 1) (X - 2) (X² - X + 2)⁵ (X² + 2 X + 2)⁴`.
* `K₂`, a perfect matching: `B = 0`, so `det (X - B) = X²`, while the right side of the formula
  with `q = 0` and `e - n = 1 - 2` truncated to `0` is `(X² - X) (X² + X) = X² (X² - 1)`. At
  `u = 2` the two sides of the functional equation with `q = 0` are `-1` and `1 / 4`.

## References

* A. Terras, *A Stroll Through the Garden of Graph Zeta Functions*, draft of 29 December 2009:
  the proof of Theorem 3 and Proposition 3 in §7, pp. 27–29.
-/

open Finset Matrix Polynomial SimpleGraph TauCeti

-- `K₄` is `3`-regular with `6` edges and adjacency spectrum `3, -1, -1, -1`
-- (`SimpleGraph.adjSpectrum_top`), so `3` contributes `X² - 3 X + 2 = (X - 1) (X - 2)` and each
-- `-1` contributes `X² + X + 2`.
example : ((⊤ : SimpleGraph (Fin 4)).hashimotoMatrix ℝ).charpoly =
    (X ^ 2 - 1) ^ 2 * ((X - 1) * (X - 2) * (X ^ 2 + X + 2) ^ 3) := by
  have hG : (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree (2 + 1) := IsRegularOfDegree.top
  have he : #(⊤ : SimpleGraph (Fin 4)).edgeFinset = 6 := by
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    rfl
  rw [charpoly_hashimotoMatrix_eq_prod_adjSpectrum_of_isRegularOfDegree hG one_le_two,
    adjSpectrum_top, he, Fintype.card_fin]
  simp only [Multiset.map_cons, Multiset.map_replicate, Multiset.prod_cons,
    Multiset.prod_replicate, map_sub, map_neg, map_one, Nat.cast_ofNat, map_ofNat]
  ring

-- `K₃,₃` is `3`-regular with `9` edges and adjacency spectrum `3, -3, 0, 0, 0, 0`
-- (`SimpleGraph.adjSpectrum_completeBipartiteGraph`): `±3` contribute `(X ∓ 1) (X ∓ 2)` and each
-- `0` contributes `X² + 2`.
example : ((completeBipartiteGraph (Fin 3) (Fin 3)).hashimotoMatrix ℝ).charpoly =
    (X ^ 2 - 1) ^ 3 * ((X - 1) * (X - 2) * (X + 1) * (X + 2) * (X ^ 2 + 2) ^ 4) := by
  have hG : (completeBipartiteGraph (Fin 3) (Fin 3)).IsRegularOfDegree (2 + 1) :=
    isRegularOfDegree_completeBipartiteGraph rfl
  have he := hG.two_mul_card_edgeFinset
  rw [Fintype.card_sum, Fintype.card_fin] at he
  have h3 : √((Fintype.card (Fin 3) : ℝ) * Fintype.card (Fin 3)) = 3 := by
    rw [Real.sqrt_mul_self (by positivity), Fintype.card_fin, Nat.cast_ofNat]
  rw [charpoly_hashimotoMatrix_eq_prod_adjSpectrum_of_isRegularOfDegree hG one_le_two,
    adjSpectrum_completeBipartiteGraph, h3, Fintype.card_sum, Fintype.card_fin,
    show #(completeBipartiteGraph (Fin 3) (Fin 3)).edgeFinset = 9 by omega]
  simp only [Multiset.map_cons, Multiset.map_replicate, Multiset.prod_cons,
    Multiset.prod_replicate, map_neg, map_zero, Nat.cast_ofNat, map_ofNat]
  ring

-- The Petersen graph is `3`-regular with `10` vertices and `15` edges, and its sorted adjacency
-- spectrum is `3`, then `1` five times, then `-2` four times
-- (`TauCeti.adjEigenvalues_petersenGraph`): `1` contributes `X² - X + 2` and `-2` contributes
-- `X² + 2 X + 2`.
example : (petersenGraph.hashimotoMatrix ℝ).charpoly =
    (X ^ 2 - 1) ^ 5 * ((X - 1) * (X - 2) * (X ^ 2 - X + 2) ^ 5 * (X ^ 2 + 2 * X + 2) ^ 4) := by
  obtain ⟨hn, hG, he⟩ := petersenGraph_card
  rw [charpoly_hashimotoMatrix_eq_prod_adjSpectrum_of_isRegularOfDegree (q := 2) hG one_le_two,
    he, hn, adjSpectrum_def, Multiset.map_map, ← prod_eq_multiset_prod,
    ← (finCongr hn.symm).prod_comp]
  simp only [Function.comp_apply, adjEigenvalues_petersenGraph, finCongr_apply, Fin.val_cast,
    Fin.prod_univ_succ, Fin.prod_univ_zero]
  congr 1
  norm_num [map_ofNat]
  ring

-- `K₂` is `1`-regular, so `q = 0`: its Hashimoto matrix is zero, on its `2` darts.
example : ((⊤ : SimpleGraph (Fin 2)).hashimotoMatrix ℝ).charpoly = X ^ 2 := by
  rw [hashimotoMatrix_eq_zero_of_forall_degree_le_one fun v ↦ (IsRegularOfDegree.top v).le,
    charpoly_zero, dart_card_eq_twice_card_edges, card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin]
  rfl

-- `q ≥ 1` is needed for the characteristic polynomial: for `K₂` the right side of the formula
-- with `q = 0` is `X² (X² - 1)`, whose value at `2` is `12`, while `det (2 - B) = 4`.
example : ((⊤ : SimpleGraph (Fin 2)).hashimotoMatrix ℝ).charpoly ≠
    (X ^ 2 - 1) ^ (#(⊤ : SimpleGraph (Fin 2)).edgeFinset - Fintype.card (Fin 2)) *
      ((⊤ : SimpleGraph (Fin 2)).adjSpectrum.map
        fun θ ↦ X ^ 2 - C θ * X + C ((0 : ℕ) : ℝ)).prod := by
  rw [hashimotoMatrix_eq_zero_of_forall_degree_le_one fun v ↦ (IsRegularOfDegree.top v).le,
    charpoly_zero, dart_card_eq_twice_card_edges, card_edgeFinset_top_eq_card_choose_two,
    adjSpectrum_top, Fintype.card_fin]
  intro h
  have h2 := congrArg (eval 2) h
  norm_num at h2

-- `q ≥ 1` is needed for the functional equation: for `K₂` with `q = 0` (so `w = (0 · 2)⁻¹ = 0`)
-- at `u = 2`, both determinants are `1`, the left side is `(1 - 2)¹ = -1` and the right side is
-- `(1 - 1 / 2)² = 1 / 4`.
example :
    (1 + (2 : ℂ)) ^ (#(⊤ : SimpleGraph (Fin 2)).edgeFinset - Fintype.card (Fin 2)) *
        (1 - 2) ^ #(⊤ : SimpleGraph (Fin 2)).edgeFinset *
        (1 - ((0 : ℕ) : ℂ) * 2) ^ Fintype.card (Fin 2) *
        (1 - (((0 : ℕ) : ℂ) * 2)⁻¹ • (⊤ : SimpleGraph (Fin 2)).hashimotoMatrix ℂ).det ≠
      (1 + (((0 : ℕ) : ℂ) * 2)⁻¹) ^ (#(⊤ : SimpleGraph (Fin 2)).edgeFinset - Fintype.card (Fin 2)) *
        (1 - (((0 : ℕ) : ℂ) * 2)⁻¹) ^ #(⊤ : SimpleGraph (Fin 2)).edgeFinset *
        (1 - (2 : ℂ)⁻¹) ^ Fintype.card (Fin 2) *
        (1 - (2 : ℂ) • (⊤ : SimpleGraph (Fin 2)).hashimotoMatrix ℂ).det := by
  rw [hashimotoMatrix_eq_zero_of_forall_degree_le_one fun v ↦ (IsRegularOfDegree.top v).le,
    card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  norm_num
