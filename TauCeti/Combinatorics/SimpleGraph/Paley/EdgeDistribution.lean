/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Density
public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues
public import TauCeti.Combinatorics.SimpleGraph.Paley.Basic
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.ExpanderMixing
import TauCeti.Combinatorics.SimpleGraph.Paley.Spectrum

/-!
# Edge distribution in the Paley graph

For a finite field `F` with `q ≡ 1 (mod 4)` elements, the Paley graph distributes its edges
between any two sets of vertices almost as a random graph of edge density `1/2` does. For sets
`S`, `T` of `s` and `t` vertices, the number `e(S, T)` of ordered adjacent pairs in `S × T` (the
cardinality of `SimpleGraph.interedges`, so that pairs in `S ∩ T` are counted in both orders)
satisfies

  `|e(S, T) - s t / 2| ≤ (√q + 2) √(s t) / 2`.

Since `√(s t) ≤ q`, the discrepancy is at most a fraction `(√q + 2) / (2 q)` of `q²`, which tends
to `0`: the Paley graphs are quasirandom of density `1/2`.

The Paley graph is `(q - 1)/2`-regular and every adjacency eigenvalue after the first has absolute
value at most `(√q + 1)/2` (`TauCeti.adjEigenvalues_paleyGraph`), so the expander mixing lemma
`SimpleGraph.abs_card_interedges_sub_le` gives the sharper bound
`|e(S, T) - (q - 1) s t / (2 q)| ≤ (√q + 1)/2 · √(s t (1 - s/q) (1 - t/q))`. Moving the centre to
`s t / 2` costs `s t / (2 q) ≤ √(s t) / 2`.

The hypothesis `q ≡ 1 (mod 4)` is needed: for any other odd `q` the Paley graph is complete, and
over `𝔽₇` with `S = T = 𝔽₇` one has `e(S, T) = 42`, while `|42 - 49/2| = 35/2` exceeds
`(√7 + 2) · 7/2`.

## Main results

* `TauCeti.nontrivialSpectralRadius_paleyGraph`: for `q ≡ 1 (mod 4)`, the nontrivial spectral
  radius of the Paley graph is `(√q + 1)/2`.
* `TauCeti.abs_card_interedges_paleyGraph_sub_le'`: the expander mixing lemma for the Paley
  graph, `|e(S, T) - (q - 1) s t / (2 q)| ≤ (√q + 1)/2 · √(s t (1 - s/q) (1 - t/q))`.
* `TauCeti.abs_card_interedges_paleyGraph_sub_le`: `|e(S, T) - s t / 2| ≤ (√q + 2) √(s t) / 2`.

## References

* Y. Zhao, *Graph Theory and Additive Combinatorics*, Cambridge University Press, 2023,
  Theorem 3.3.12 and Example 3.1.10.
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012,
  Proposition 4.3.2 and Proposition 9.1.1.
-/

public section

open Finset SimpleGraph

namespace TauCeti

variable {F : Type*} [Field F] [Finite F] [DecidableEq F]

attribute [local instance] Fintype.ofFinite

/-- For a finite field with `q ≡ 1 (mod 4)` elements, the nontrivial spectral radius of the Paley
graph, the largest absolute value of an adjacency eigenvalue after the first, is `(√q + 1)/2`. -/
theorem nontrivialSpectralRadius_paleyGraph (hF : Nat.card F % 4 = 1) :
    (paleyGraph F).nontrivialSpectralRadius = (√(Nat.card F) + 1) / 2 := by
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hcard : Fintype.card F = Nat.card F := Nat.card_eq_fintype_card.symm
  have hs : 0 ≤ √(Nat.card F : ℝ) := Real.sqrt_nonneg _
  refine le_antisymm (((paleyGraph F).nontrivialSpectralRadius_le_iff (by positivity)).2
    fun i hi ↦ ?_) ?_
  · rw [adjEigenvalues_paleyGraph hF, ite_eq_right hi]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  · -- The last index `q - 1` carries the smallest eigenvalue `-(√q + 1)/2`.
    have h := (paleyGraph F).abs_adjEigenvalues_le_nontrivialSpectralRadius
      (i := ⟨Fintype.card F - 1, by omega⟩) (by rw [Fin.val_mk]; omega)
    rwa [adjEigenvalues_paleyGraph hF, Fin.val_mk, hcard, ite_eq_right (by omega),
      ite_eq_right (by omega), abs_of_nonpos (by linarith), neg_div, neg_neg] at h

/-- **The expander mixing lemma for the Paley graph.** For a finite field with `q ≡ 1 (mod 4)`
elements and sets `S`, `T` of `s` and `t` vertices, the number `e(S, T)` of ordered adjacent
pairs in `S × T` satisfies `|e(S, T) - (q - 1) s t / (2 q)| ≤ (√q + 1)/2 · √(s t (1 - s/q)
(1 - t/q))`. -/
theorem abs_card_interedges_paleyGraph_sub_le' (hF : Nat.card F % 4 = 1) (S T : Finset F) :
    |(#((paleyGraph F).interedges S T) : ℝ) - ((Nat.card F : ℝ) - 1) / 2 * #S * #T / Nat.card F|
      ≤ (√(Nat.card F) + 1) / 2 *
        √(#S * #T * (1 - #S / Nat.card F) * (1 - #T / Nat.card F)) := by
  have h := abs_card_interedges_sub_le (paleyGraph_isSRGWith hF).regular
    (fun _ hi ↦ (nontrivialSpectralRadius_paleyGraph hF).symm ▸
      (paleyGraph F).abs_adjEigenvalues_le_nontrivialSpectralRadius hi) S T
  have hk : (((Nat.card F - 1) / 2 : ℕ) : ℝ) = ((Nat.card F : ℝ) - 1) / 2 := by
    rw [Nat.cast_div (by omega) two_ne_zero, Nat.cast_sub Finite.one_lt_card.le, Nat.cast_one,
      Nat.cast_ofNat]
  rwa [← Nat.card_eq_fintype_card, hk] at h

/-- **Edge distribution in the Paley graph.** For a finite field with `q ≡ 1 (mod 4)` elements
and sets `S`, `T` of vertices, the number `e(S, T)` of ordered adjacent pairs in `S × T` differs
from `|S| |T| / 2` by at most `(√q + 2) √(|S| |T|) / 2`. -/
theorem abs_card_interedges_paleyGraph_sub_le (hF : Nat.card F % 4 = 1) (S T : Finset F) :
    |(#((paleyGraph F).interedges S T) : ℝ) - #S * #T / 2| ≤
      (√(Nat.card F) + 2) * √(#S * #T) / 2 := by
  have h := abs_card_interedges_paleyGraph_sub_le' hF S T
  have hsq : (#S : ℝ) ≤ Nat.card F := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast card_le_univ S
  have htq : (#T : ℝ) ≤ Nat.card F := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast card_le_univ T
  set q : ℝ := (Nat.card F : ℝ)
  set s : ℝ := (#S : ℝ)
  set t : ℝ := (#T : ℝ)
  have hq0 : 0 < q := Nat.cast_pos.2 Nat.card_pos
  have hs0 : 0 ≤ s := Nat.cast_nonneg _
  have ht0 : 0 ≤ t := Nat.cast_nonneg _
  set r := √(s * t) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrr : r * r = s * t := Real.mul_self_sqrt (mul_nonneg hs0 ht0)
  -- `√(s t (1 - s/q) (1 - t/q)) ≤ √(s t)`, as `1 - s/q`, `1 - t/q` lie in `[0, 1]`.
  have hm : √(s * t * (1 - s / q) * (1 - t / q)) ≤ r := by
    refine Real.sqrt_le_sqrt ?_
    have h2 : 0 ≤ 1 - t / q := sub_nonneg.2 ((div_le_one hq0).2 htq)
    have h3 : 1 - s / q ≤ 1 := sub_le_self _ (div_nonneg hs0 hq0.le)
    have h4 : 1 - t / q ≤ 1 := sub_le_self _ (div_nonneg ht0 hq0.le)
    calc s * t * (1 - s / q) * (1 - t / q) ≤ s * t * 1 * 1 := by gcongr
      _ = s * t := by ring
  -- `s t / (2 q) ≤ √(s t) / 2`, since `√(s t) ≤ √(q q) = q`.
  have hrq : r ≤ q := by
    rw [hr, ← Real.sqrt_mul_self hq0.le]
    exact Real.sqrt_le_sqrt (mul_le_mul hsq htq ht0 hq0.le)
  have hshift : s * t / (2 * q) ≤ r / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos, ← hrr]
    nlinarith
  have hsqrt : 0 ≤ √q := Real.sqrt_nonneg _
  have hmix : (√q + 1) / 2 * √(s * t * (1 - s / q) * (1 - t / q)) ≤ (√q + 1) / 2 * r :=
    mul_le_mul_of_nonneg_left hm (by positivity)
  have hcentre : (q - 1) / 2 * s * t / q = s * t / 2 - s * t / (2 * q) := by
    field_simp
  rw [hcentre] at h
  have hst : 0 ≤ s * t / (2 * q) := by positivity
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

end TauCeti
