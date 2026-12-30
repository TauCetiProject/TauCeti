/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import TauCeti.Combinatorics.SimpleGraph.Paley.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.IndepNum
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.Combinatorics.SimpleGraph.Paley.Spectrum
import TauCeti.Data.Nat.Cast.Field
import TauCeti.FieldTheory.Finite.Card
import TauCeti.FieldTheory.Finite.RootsOfUnity
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Cliques and independent sets of the Paley graph

For a finite field `F` with `q ≡ 1 (mod 4)` elements, the clique number `ω` and the independence
number `α` of the Paley graph are at most `√q`, with equality when `q` is a square.

Multiplication by a non-square is an isomorphism from the Paley graph onto its complement
(`TauCeti.exists_iso_compl_mul`), so `ω = α`. The graph is `(q - 1)/2`-regular with smallest
adjacency eigenvalue `-(√q + 1)/2` (`TauCeti.adjEigenvalues_paleyGraph`), and Hoffman's ratio bound
`SimpleGraph.indepNum_mul_le` reads `α √q (√q + 1)/2 ≤ q (√q + 1)/2`, that is `α ≤ √q`.

When `q = m²`, the integer `m` is a power of the characteristic, so `x ↦ x ^ m` is additive. Its
fixed points, `0` and the `m - 1` roots of unity of order dividing `m - 1`, form the subfield with
`m` elements. A nonzero difference `d` of two of them satisfies `d ^ (m - 1) = 1`, and `m - 1`
divides `(q - 1)/2 = (m - 1)(m + 1)/2`, so `d` is a square by Euler's criterion. This subfield is
therefore a clique with `m` elements, and the bound `√q = m` is attained.

## Main results

* `TauCeti.cliqueNum_paleyGraph_eq_indepNum`: for `q ≡ 1 (mod 4)`, `ω = α`.
* `TauCeti.indepNum_le_sqrt_and_cliqueNum_le_sqrt`: for `q ≡ 1 (mod 4)`, `α ≤ √q` and `ω ≤ √q`.
* `TauCeti.indepNum_eq_and_cliqueNum_eq_of_sq`: for `q ≡ 1 (mod 4)` and `q = m²`, `α = ω = m`.
* `TauCeti.isClique_paleyGraph_iff`: a set is a clique when one of the differences of any two
  distinct elements is a square.
* `TauCeti.indepNum_eq_and_cliqueNum_eq_of_isClique`: for `q ≡ 1 (mod 4)`, a clique with `m`
  vertices and `√q < m + 1` give `α = ω = m`.
* `TauCeti.cliqueFree_paleyGraph_iff`: it suffices to search for cliques through `0` and `1`.

## References

* D. A. Spielman, *Spectral and Algebraic Graph Theory*, draft, 2019, §19.4, pp. 166–167.
* Y. Zhao, *Graph Theory and Additive Combinatorics*, Cambridge University Press, 2023,
  Exercise 3.3.17, p. 111.
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012,
  Theorem 3.5.2, p. 39, and §9.1, pp. 113–114.
-/

public section

open Finset SimpleGraph

namespace TauCeti

/-- A set of vertices is a clique of the Paley graph exactly when, for any two distinct elements,
one of their differences is a square. -/
theorem isClique_paleyGraph_iff {F : Type*} [Field F] {s : Set F} :
    (paleyGraph F).IsClique s ↔ s.Pairwise fun x y ↦ IsSquare (x - y) ∨ IsSquare (y - x) :=
  forall₅_congr fun _ _ _ _ hxy ↦ paleyGraph_adj.trans (and_iff_right hxy)

variable {F : Type*} [Field F] [Finite F]

attribute [local instance] Fintype.ofFinite

/-- For a finite field with `q ≡ 1 (mod 4)` elements, the clique number of the Paley graph equals
its independence number, since multiplication by a non-square is an isomorphism onto the
complement. -/
theorem cliqueNum_paleyGraph_eq_indepNum (hF : Nat.card F % 4 = 1) :
    (paleyGraph F).cliqueNum = (paleyGraph F).indepNum := by
  obtain ⟨c, hc⟩ := FiniteField.exists_nonsquare
    (FiniteField.ringChar_ne_two_of_odd_card (Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_one hF)))
  obtain ⟨e, -⟩ := exists_iso_compl_mul hF hc
  rw [cliqueNum_congr e, cliqueNum_compl]

/-- **The square-root bound.** For a finite field with `q ≡ 1 (mod 4)` elements, the independence
number and the clique number of the Paley graph are at most `√q`. -/
theorem indepNum_le_sqrt_and_cliqueNum_le_sqrt (hF : Nat.card F % 4 = 1) :
    ((paleyGraph F).indepNum : ℝ) ≤ √(Nat.card F) ∧
      ((paleyGraph F).cliqueNum : ℝ) ≤ √(Nat.card F) := by
  classical
  rw [cliqueNum_paleyGraph_eq_indepNum hF, and_self]
  have h := indepNum_mul_le (paleyGraph_isSRGWith hF).regular
  rw [smallestEigenvalue_paleyGraph hF, ← Nat.card_eq_fintype_card,
    Nat.cast_sub_one_div_two (by omega)] at h
  set q := Nat.card F
  -- Hoffman's bound reads `α · √q (√q + 1)/2 ≤ √q · √q (√q + 1)/2`.
  have hs : √(q : ℝ) * √(q : ℝ) = q := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hpos : 0 < √(q : ℝ) * (√(q : ℝ) + 1) / 2 := by
    have : 0 < √(q : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 Finite.card_pos)
    positivity
  refine le_of_mul_le_mul_right ?_ hpos
  linear_combination h + (((paleyGraph F).indepNum : ℝ) - √(q : ℝ) - 1) / 2 * hs

/-- In a finite field with `q = m²` elements, `m` odd, the fixed points of `x ↦ x ^ m` form a
clique of the Paley graph. Since `m` divides `q`, it is a power of the characteristic, so a
difference `d` of two fixed points is fixed too; when `d ≠ 0` this gives `d ^ (m - 1) = 1`, and
`m - 1` divides `q / 2 = (m - 1)(m + 1)/2`, so `d` is a square by Euler's criterion. -/
private theorem isClique_paleyGraph_setOf_pow_eq_self {t : ℕ}
    (hm : Nat.card F = (2 * t + 1) ^ 2) :
    (paleyGraph F).IsClique {x : F | x ^ (2 * t + 1) = x} := by
  have hF2 : ringChar F ≠ 2 :=
    FiniteField.ringChar_ne_two_of_odd_card (hm ▸ (odd_two_mul_add_one t).pow)
  have hexp : Fintype.card F / 2 = 2 * t * (t + 1) := by
    rw [Fintype.card_eq_nat_card, hm, show (2 * t + 1) ^ 2 = 2 * (2 * t * (t + 1)) + 1 by ring]
    omega
  have hsq : IsSquare (-1 : F) :=
    (FiniteField.isSquare_neg_one_iff_natCard (K := F)).mpr <| by
      rw [hm, show (2 * t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 by ring]
      omega
  -- `m` divides `q = p ^ e`, so it is a power of the characteristic `p`.
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  have : Fact (ringChar F).Prime := ⟨hp⟩
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).1
    (FiniteField.natCard_eq_ringChar_pow_log F ▸ hm ▸ dvd_pow_self (2 * t + 1) two_ne_zero)
  intro x (hx : x ^ (2 * t + 1) = x) y (hy : y ^ (2 * t + 1) = y) hxy
  rw [paleyGraph_adj_iff_of_isSquare_neg_one hsq]
  refine ⟨hxy, ?_⟩
  have hd : x - y ≠ 0 := sub_ne_zero.2 hxy
  have hdm : (x - y) ^ (2 * t) * (x - y) = x - y := by
    rw [← pow_succ, hk, sub_pow_char_pow, ← hk, hx, hy]
  rw [FiniteField.isSquare_iff hF2 hd, hexp, pow_mul, (mul_eq_right₀ hd).1 hdm, one_pow]

/-- In a finite field with `q = m²` elements and `q ≡ 1 (mod 4)`, the Paley graph has a clique
with `m` elements: `0` and the `m - 1` roots of unity of order dividing `m - 1 ∣ q - 1` are fixed
by `x ↦ x ^ m`. -/
private theorem exists_isClique_paleyGraph_card_eq (hF : Nat.card F % 4 = 1) {m : ℕ}
    (hm : Nat.card F = m ^ 2) : ∃ s : Finset F, (paleyGraph F).IsClique (s : Set F) ∧ #s = m := by
  classical
  have hq1 : 1 < Nat.card F := Finite.one_lt_card
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at hm
    omega
  -- Write `m = j + 1` with `j > 0`; then `j` is even, since `m² = q` is odd.
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have hj : 0 < j := by
    rcases j with _ | j
    · rw [zero_add, one_pow] at hm
      omega
    · omega
  obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' j
  swap
  · rw [show (2 * t + 1 + 1) ^ 2 = 4 * (t + 1) ^ 2 by ring] at hm
    omega
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_dvd_natCard_sub_one (F := F) (d := 2 * t)
    ⟨2 * t + 2, by rw [hm]; exact Nat.sub_eq_of_eq_add (by ring)⟩
  refine ⟨insert 0 (Polynomial.nthRootsFinset (2 * t) (1 : F)),
    (isClique_paleyGraph_setOf_pow_eq_self hm).subset fun x hx ↦ ?_, ?_⟩
  · rcases mem_insert.1 hx with rfl | hx
    · simp
    · rw [Set.mem_ofPred_eq, pow_succ, (Polynomial.mem_nthRootsFinset hj (1 : F)).1 hx, one_mul]
  · rw [card_insert_of_notMem (by simp [Polynomial.mem_nthRootsFinset hj, hj.ne']),
      hζ.card_nthRootsFinset]

/-- **Square orders.** For a finite field with `q ≡ 1 (mod 4)` elements and `q = m²`, the
independence number and the clique number of the Paley graph are both `m`: the subfield with `m`
elements is a clique, and the square-root bound is attained. -/
theorem indepNum_eq_and_cliqueNum_eq_of_sq (hF : Nat.card F % 4 = 1) {m : ℕ}
    (hm : m ^ 2 = Nat.card F) :
    (paleyGraph F).indepNum = m ∧ (paleyGraph F).cliqueNum = m := by
  rw [← cliqueNum_paleyGraph_eq_indepNum hF, and_self]
  refine le_antisymm ?_ ?_
  · have h := (indepNum_le_sqrt_and_cliqueNum_le_sqrt hF).2
    rw [← hm, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _)] at h
    exact_mod_cast h
  · obtain ⟨s, hs, hcard⟩ := exists_isClique_paleyGraph_card_eq hF hm.symm
    exact hcard ▸ hs.card_le_cliqueNum

/-- For a finite field with `q ≡ 1 (mod 4)` elements, if the square-root bound gives `ω ≤ m`,
that is `√q < m + 1`, and the Paley graph has a clique with `m` vertices, then `α = ω = m`. -/
theorem indepNum_eq_and_cliqueNum_eq_of_isClique (hF : Nat.card F % 4 = 1) {m : ℕ}
    (hq : √(Nat.card F) < m + 1) {s : Finset F} (hs : (paleyGraph F).IsClique (s : Set F))
    (hsm : #s = m) : (paleyGraph F).indepNum = m ∧ (paleyGraph F).cliqueNum = m := by
  rw [← cliqueNum_paleyGraph_eq_indepNum hF, and_self]
  refine le_antisymm ?_ (hsm ▸ hs.card_le_cliqueNum)
  have h := (indepNum_le_sqrt_and_cliqueNum_le_sqrt hF).2
  exact Nat.lt_succ_iff.mp (by exact_mod_cast h.trans_lt hq)

/-- The Paley graph has no clique of size `n + 2` exactly when the common neighbours of
`0` and `1` contain no clique of size `n`. Arc-transitivity lets us fix this edge even when
the Paley graph is complete. -/
theorem cliqueFree_paleyGraph_iff {n : ℕ} :
    (paleyGraph F).CliqueFree (n + 2) ↔
      (paleyGraph F).CliqueFreeOn ((paleyGraph F).commonNeighbors 0 1) n := by
  classical
  have h01 : (paleyGraph F).Adj 0 1 :=
    paleyGraph_adj.mpr ⟨zero_ne_one, .inr (by simp)⟩
  constructor
  · intro h
    have h₀ := (h.cliqueFreeOn _ (s := Set.univ)).of_succ _ (Set.mem_univ (0 : F))
    rw [Set.univ_inter] at h₀
    exact h₀.of_succ _ (a := 1) h01
  intro h s hs
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (show 1 < #s by rw [hs.card_eq]; omega)
  obtain ⟨e, heu, hev⟩ := exists_iso_apply_eq_apply_eq (hs.isClique hu hv huv) h01
  let t := s.image e.toHom
  have ht : (paleyGraph F).IsNClique (n + 2) t := e.toHom.isNClique_image hs
  have h₀ : (0 : F) ∈ t := mem_image.mpr ⟨u, hu, heu⟩
  have h₁ : (1 : F) ∈ t := mem_image.mpr ⟨v, hv, hev⟩
  have hsub : ({0, 1} : Finset F) ⊆ t :=
    Finset.insert_subset_iff.mpr ⟨h₀, singleton_subset_iff.mpr h₁⟩
  apply h (t := t \ {0, 1})
  · intro x hx
    obtain ⟨hxt, hx⟩ := mem_sdiff.mp hx
    simp only [mem_insert, mem_singleton, not_or] at hx
    exact (mem_commonNeighbors _).mpr
      ⟨ht.isClique h₀ hxt (Ne.symm hx.1), ht.isClique h₁ hxt (Ne.symm hx.2)⟩
  · refine ⟨ht.isClique.subset (by exact_mod_cast sdiff_subset), ?_⟩
    rw [card_sdiff_of_subset hsub, ht.card_eq, card_pair zero_ne_one, Nat.add_sub_cancel]

end TauCeti
