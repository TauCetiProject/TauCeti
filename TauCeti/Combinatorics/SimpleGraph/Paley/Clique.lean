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
* `TauCeti.cliqueNum_paleyGraph_le_three`: when `-1` is a square, `ω ≤ 3` follows from the absence
  of cliques `{0, 1, c, d}`.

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
  rw [smallestEigenvalue_paleyGraph hF, ← Nat.card_eq_fintype_card] at h
  set q := Nat.card F
  have hk : (((q - 1) / 2 : ℕ) : ℝ) = ((q : ℝ) - 1) / 2 := by
    rw [Nat.cast_div (by omega) two_ne_zero,
      Nat.cast_sub Finite.one_lt_card.le, Nat.cast_one, Nat.cast_ofNat]
  rw [hk] at h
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

/-- In a finite field in which `-1` is a square, if there are no distinct `c`, `d` outside
`{0, 1}` with `c`, `d`, `c - 1`, `d - 1` and `c - d` all squares, that is, no clique `{0, 1, c, d}`
of the Paley graph, then the Paley graph has no clique with `4` vertices: by arc-transitivity, an
edge of such a clique can be moved to `{0, 1}`. -/
theorem cliqueNum_paleyGraph_le_three (hsq : IsSquare (-1 : F))
    (h : ∀ c d : F, c ≠ 0 → d ≠ 0 → c ≠ 1 → d ≠ 1 → c ≠ d → IsSquare c → IsSquare d →
      IsSquare (c - 1) → IsSquare (d - 1) → ¬IsSquare (c - d)) :
    (paleyGraph F).cliqueNum ≤ 3 := by
  classical
  by_contra! h4
  obtain ⟨s, hs⟩ := (paleyGraph F).exists_isNClique_cliqueNum
  obtain ⟨t, hts, ht⟩ := exists_subset_card_eq (hs.card_eq ▸ h4 : 4 ≤ #s)
  obtain ⟨u, v, w, x, huv, huw, hux, hvw, hvx, hwx, rfl⟩ := card_eq_four.1 ht
  have hc := hs.isClique.subset (by exact_mod_cast hts)
  have h01 : (paleyGraph F).Adj 0 1 := by
    rw [paleyGraph_adj]
    exact ⟨zero_ne_one, .inr (by simp)⟩
  obtain ⟨e, heu, hev⟩ := exists_iso_apply_eq_apply_eq (hc (by simp) (by simp) huv) h01
  -- The images of `w` and `x` are adjacent to each other and to `e u = 0` and `e v = 1`.
  have he {a b : F} (ha : a ∈ ({u, v, w, x} : Finset F)) (hb : b ∈ ({u, v, w, x} : Finset F))
      (hab : a ≠ b) : e a ≠ e b ∧ IsSquare (e a - e b) :=
    (paleyGraph_adj_iff_of_isSquare_neg_one hsq).1
      (e.map_adj_iff.2 (hc (by exact_mod_cast ha) (by exact_mod_cast hb) hab))
  obtain ⟨hw0, hw0'⟩ := heu ▸ he (b := u) (by simp) (by simp) huw.symm
  obtain ⟨hx0, hx0'⟩ := heu ▸ he (b := u) (by simp) (by simp) hux.symm
  obtain ⟨hw1, hw1'⟩ := hev ▸ he (b := v) (by simp) (by simp) hvw.symm
  obtain ⟨hx1, hx1'⟩ := hev ▸ he (b := v) (by simp) (by simp) hvx.symm
  obtain ⟨hwx', hwx''⟩ := he (by simp) (by simp) hwx
  rw [sub_zero] at hw0' hx0'
  exact h (e w) (e x) hw0 hx0 hw1 hx1 hwx' hw0' hx0' hw1' hx1' hwx''

end TauCeti
