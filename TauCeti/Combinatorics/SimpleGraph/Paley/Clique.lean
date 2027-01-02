/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import TauCeti.Combinatorics.SimpleGraph.Paley.Basic
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.IndepNum
import TauCeti.Combinatorics.SimpleGraph.Clique.Transitive
import TauCeti.Combinatorics.SimpleGraph.Paley.Spectrum
import TauCeti.Data.Nat.Cast.Field
import TauCeti.FieldTheory.Finite.Card
import TauCeti.FieldTheory.Finite.EulerCriterion
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Cliques and independent sets of the Paley graph

For a finite field `F` with `q ≡ 1 (mod 4)` elements, the clique number `ω` and the independence
number `α` of the Paley graph are at most `√q`, with equality when `q` is a square.

Multiplication by a non-square is an isomorphism from the Paley graph onto its complement
(`TauCeti.exists_iso_compl_mul`), so `ω = α`. The graph is `(q - 1)/2`-regular with smallest
adjacency eigenvalue `-(√q + 1)/2` (`TauCeti.adjEigenvalues_paleyGraph`), and Hoffman's ratio bound
`SimpleGraph.indepNum_mul_le` reads `α √q (√q + 1)/2 ≤ q (√q + 1)/2`, that is `α ≤ √q`.

When `F` has even degree over a subfield `K`, every element of `K` is a square in `F`
(`TauCeti.FiniteField.isSquare_algebraMap_iff`), so `K` is a clique. When `q = m²`, the field `F`
has degree `2` over its subfield with `m` elements, and the bound `√q = m` is attained.

## Main results

* `TauCeti.cliqueNum_paleyGraph_eq_indepNum`: for `q ≡ 1 (mod 4)`, `ω = α`.
* `TauCeti.indepNum_le_sqrt_and_cliqueNum_le_sqrt`: for `q ≡ 1 (mod 4)`, `α ≤ √q` and `ω ≤ √q`.
* `TauCeti.isClique_paleyGraph_range_algebraMap`: a subfield over which `F` has even degree is a
  clique.
* `TauCeti.indepNum_eq_and_cliqueNum_eq_of_sq`: for `q ≡ 1 (mod 4)` and `q = m²`, `α = ω = m`.
* `TauCeti.isClique_paleyGraph_iff`: a set is a clique when one of the differences of any two
  distinct elements is a square.
* `TauCeti.indepNum_eq_and_cliqueNum_eq_of_isClique`: for `q ≡ 1 (mod 4)`, a clique with `m`
  vertices and `√q < m + 1` give `α = ω = m`.
* `TauCeti.cliqueFree_paleyGraph_iff`: it suffices to search for cliques through `0` and `1`.
* `TauCeti.noSquareClique` and `TauCeti.noSquareClique_eq_true_iff`: a recursive
  square-difference test and its correctness when `-1` is a square.
* `TauCeti.indepNum_eq_and_cliqueNum_eq_of_noSquareClique`: combine the test on a cover of the
  common neighbours with a witness clique to determine both numbers.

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

/-- **Subfields are cliques.** If `F / K` is an extension of finite fields of even degree, every
element of `K` is a square in `F`, so `K` is a clique of the Paley graph of `F`. -/
theorem isClique_paleyGraph_range_algebraMap {K : Type*} [Field K] [Algebra K F]
    (h : Even (Module.finrank K F)) :
    (paleyGraph F).IsClique (Set.range (algebraMap K F)) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
  exact paleyGraph_adj.2 ⟨hab, .inl (map_sub (algebraMap K F) a b ▸
    FiniteField.isSquare_algebraMap_iff.2 (.inr h))⟩

omit [Finite F] in
/-- In a finite field with `q = m²` elements, the Paley graph has a clique with `m` elements,
namely the subfield over which `F` has degree `2`. For infinite `F` the hypothesis reads `m = 0`,
and the empty set is such a clique. -/
private theorem exists_isClique_paleyGraph_card_eq {m : ℕ} (hm : m ^ 2 = Nat.card F) :
    ∃ s : Finset F, (paleyGraph F).IsClique (s : Set F) ∧ #s = m := by
  cases finite_or_infinite F
  swap
  · exact ⟨∅, by simp, by simpa [eq_comm] using hm⟩
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  let := ZMod.algebra F (ringChar F)
  have hf := FiniteField.pow_finrank_eq_natCard (ringChar F) F
  -- `m` divides `q = p ^ f`, so `m = p ^ k` with `f = 2 k`.
  obtain ⟨k, -, rfl⟩ := (Nat.dvd_prime_pow Fact.out).1 (hf ▸ hm ▸ dvd_pow_self m two_ne_zero)
  rw [← hf, ← pow_mul] at hm
  have hk := Nat.pow_right_injective (Fact.out : (ringChar F).Prime).two_le hm
  have hk0 : k ≠ 0 := by
    have := Module.finrank_pos (R := ZMod (ringChar F)) (M := F)
    omega
  -- So `F` contains a field with `m` elements, and has degree `2` over it.
  have hK := GaloisField.finrank (ringChar F) hk0
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod (ringChar F))
    (K := GaloisField (ringChar F) k) (L := F) (by rw [hK]; exact Dvd.intro _ hk)
  algebraize [φ.toRingHom]
  have h2 : Module.finrank (GaloisField (ringChar F) k) F = 2 := by
    refine Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk0) ?_
    rw [hk, ← Module.finrank_mul_finrank (ZMod (ringChar F)) (GaloisField (ringChar F) k) F, hK]
  refine ⟨univ.map ⟨_, (algebraMap (GaloisField (ringChar F) k) F).injective⟩, ?_, ?_⟩
  · simpa using isClique_paleyGraph_range_algebraMap (F := F) (h2 ▸ even_two)
  · rw [card_map, card_univ, ← Nat.card_eq_fintype_card, GaloisField.card _ _ hk0]

omit [Finite F] in
/-- **Square orders.** For a finite field with `q ≡ 1 (mod 4)` elements and `q = m²`, the
independence number and the clique number of the Paley graph are both `m`: the subfield with `m`
elements is a clique, and the square-root bound is attained. -/
theorem indepNum_eq_and_cliqueNum_eq_of_sq (hF : Nat.card F % 4 = 1) {m : ℕ}
    (hm : m ^ 2 = Nat.card F) :
    (paleyGraph F).indepNum = m ∧ (paleyGraph F).cliqueNum = m := by
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  rw [← cliqueNum_paleyGraph_eq_indepNum hF, and_self]
  refine le_antisymm ?_ ?_
  · have h := (indepNum_le_sqrt_and_cliqueNum_le_sqrt hF).2
    rw [← hm, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _)] at h
    exact_mod_cast h
  · obtain ⟨s, hs, hcard⟩ := exists_isClique_paleyGraph_card_eq hm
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
  have h : (paleyGraph F).IsArcTransitive :=
    isArcTransitive_iff.mpr fun _ _ _ _ ↦ exists_iso_apply_eq_apply_eq
  exact h.isEdgeTransitive.cliqueFree_iff (paleyGraph_adj.mpr ⟨zero_ne_one, .inr (by simp)⟩)

/-- Recursively test for absence of an `n`-clique by restricting to distinct vertices
whose difference from the chosen vertex is a square. For Paley graphs this tests adjacency
when `-1` is a square. The empty clique is always present. -/
@[expose] def noSquareClique {F : Type*} [Sub F] [Mul F] [DecidableEq F]
    [DecidablePred (IsSquare : F → Prop)] : ℕ → Finset F → Bool
  | 0, _ => false
  | n + 1, t => decide (∀ x ∈ t,
      noSquareClique n {y ∈ t | x ≠ y ∧ IsSquare (x - y)} = true)

/-- The empty clique is present in every candidate set. -/
@[simp] theorem noSquareClique_zero {F : Type*} [Sub F] [Mul F] [DecidableEq F]
    [DecidablePred (IsSquare : F → Prop)] (t : Finset F) :
    noSquareClique 0 t = false := by
  rw [noSquareClique]

/-- The empty candidate set has no clique of positive size. -/
@[simp] theorem noSquareClique_succ_empty {F : Type*} [Sub F] [Mul F] [DecidableEq F]
    [DecidablePred (IsSquare : F → Prop)] (n : ℕ) :
    noSquareClique (n + 1) (∅ : Finset F) = true := by
  simp [noSquareClique]

/-- When `-1` is a square, the search succeeds exactly when the candidate set contains
no Paley clique of the tested size. -/
theorem noSquareClique_eq_true_iff {F : Type*} [Field F] [DecidableEq F]
    [DecidablePred (IsSquare : F → Prop)] (hsq : IsSquare (-1 : F))
    {n : ℕ} {t : Finset F} :
    noSquareClique n t = true ↔ (paleyGraph F).CliqueFreeOn t n := by
  induction n generalizing t with
  | zero =>
    simp only [noSquareClique_zero, Bool.false_eq_true, false_iff]
    intro h
    exact h (t := ∅) (by simp) (by simp)
  | succ n ih =>
    rw [noSquareClique, decide_eq_true_eq]
    constructor
    · intro h u hu hc
      obtain ⟨x, hx⟩ := card_pos.mp (hc.card_eq.symm ▸ Nat.succ_pos n : 0 < #u)
      refine (ih.mp (h x (hu hx))) ?_ (hc.erase_of_mem hx)
      intro y hy
      obtain ⟨hyx, hy⟩ := mem_erase.mp hy
      exact mem_filter.mpr ⟨hu hy, (paleyGraph_adj_iff_of_isSquare_neg_one hsq).mp
        (hc.isClique hx hy hyx.symm)⟩
    · intro h x hx
      apply ih.mpr
      apply (h.of_succ _ (a := x) hx).subset _
      intro y hy
      obtain ⟨hy, hxy⟩ := mem_filter.mp hy
      exact ⟨hy, ((paleyGraph F).mem_neighborSet x y).mpr
        ((paleyGraph_adj_iff_of_isSquare_neg_one hsq).mpr hxy)⟩

/-- A clique of size `n + 1` and a successful search excluding `n`-cliques in a cover of the
common neighbours of `0` and `1` determine both Paley graph invariants for `q ≡ 1 (mod 4)`. -/
theorem indepNum_eq_and_cliqueNum_eq_of_noSquareClique
    {F : Type*} [Field F] [DecidableEq F]
    [DecidablePred (IsSquare : F → Prop)] (hq : Nat.card F % 4 = 1) {n : ℕ} (s t : Finset F)
    (hs : #s = n + 1) (hc : (s : Set F).Pairwise fun x y ↦ IsSquare (x - y) ∨ IsSquare (y - x))
    (ht : ∀ x : F, x ≠ 0 → x ≠ 1 → IsSquare x → IsSquare (x - 1) → x ∈ t)
    (hn : noSquareClique n t = true) :
    (paleyGraph F).indepNum = n + 1 ∧ (paleyGraph F).cliqueNum = n + 1 := by
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  rw [← cliqueNum_paleyGraph_eq_indepNum hq, and_self]
  refine le_antisymm ?_ (hs ▸ (isClique_paleyGraph_iff.mpr hc).card_le_cliqueNum)
  apply Nat.le_of_lt_succ
  apply CliqueFree.cliqueNum_lt
  apply cliqueFree_paleyGraph_iff.mpr
  have hsq := (FiniteField.isSquare_neg_one_iff_natCard (K := F)).mpr (by omega)
  apply ((noSquareClique_eq_true_iff hsq).mp hn).subset _
  intro x hx
  obtain ⟨h₀, h₁⟩ := (mem_commonNeighbors _).mp hx
  obtain ⟨hx₀, hx⟩ := (paleyGraph_adj_iff_of_isSquare_neg_one hsq).mp h₀.symm
  obtain ⟨hx₁, hx'⟩ := (paleyGraph_adj_iff_of_isSquare_neg_one hsq).mp h₁.symm
  exact ht x hx₀ hx₁ (by simpa using hx) hx'

end TauCeti
