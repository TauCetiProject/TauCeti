/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Coloring.Fractional.Clique
public import TauCeti.Combinatorics.SimpleGraph.Join
public import TauCeti.Combinatorics.SimpleGraph.StrongProduct
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Combinatorics.SimpleGraph.Coloring.Fractional.Attainment
import TauCeti.Combinatorics.SimpleGraph.Maps

/-!
# The fractional chromatic number of joins and of complements of strong products

The fractional chromatic number is additive under joins. For complements this says that the
fractional clique cover number `G ↦ χ_f(Gᶜ)` is additive under disjoint unions, and it is also
multiplicative under strong products.

In each case the upper bound combines optimal fractional colourings of the two graphs, and the
lower bound combines optimal fractional cliques, which have the same total weights by linear
programming duality.

## Main results

* `SimpleGraph.fractionalChromaticNumber_join`: `χ_f(join G H) = χ_f(G) + χ_f(H)`.
* `SimpleGraph.fractionalChromaticNumber_compl_sum`: `χ_f((G ⊕g H)ᶜ) = χ_f(Gᶜ) + χ_f(Hᶜ)`.
* `SimpleGraph.fractionalChromaticNumber_compl_strongProd`:
  `χ_f((G ⊠ H)ᶜ) = χ_f(Gᶜ) χ_f(Hᶜ)`.
* `SimpleGraph.fractionalChromaticNumber_compl_strongPow`:
  `χ_f((G^⊠k)ᶜ) = χ_f(Gᶜ)^k`.
* `SimpleGraph.IsFractionalClique.sumElim`: fractional cliques of `G` and `H` side by side form
  a fractional clique of `join G H`.
* `SimpleGraph.IsFractionalClique.mul_compl_strongProd`: fractional cliques of `Gᶜ` and `Hᶜ`,
  that is, vertex weights under which every clique of `G`, respectively `H`, has weight at most
  `1`, multiply to a fractional clique of `(G ⊠ H)ᶜ`.

## References

* R. J. McEliece and E. C. Posner, *Hide and seek, data storage, and entropy*, Ann. Math. Statist.
  42 (1971), 1706–1716.
-/

public section

open Finset

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {y : V → ℝ} {z : W → ℝ}

/-- Fractional cliques of `G` and `H` side by side form a fractional clique of the join. -/
theorem IsFractionalClique.sumElim (hy : G.IsFractionalClique y)
    (hz : H.IsFractionalClique z) : (join G H).IsFractionalClique (Sum.elim y z) where
  nonneg := by
    rintro (v | w)
    exacts [hy.nonneg v, hz.nonneg w]
  sum_le_one {s} hs := by
    rw [← s.toLeft_disjSum_toRight, sum_disjSum]
    -- Vertices on different sides are adjacent, so one side does not meet `s`.
    rcases s.toLeft.eq_empty_or_nonempty with h | ⟨a, ha⟩
    · simpa [h] using hz.sum_le_one hs.toRight_of_join
    · rcases s.toRight.eq_empty_or_nonempty with h | ⟨b, hb⟩
      · simpa [h] using hy.sum_le_one hs.toLeft_of_join
      · exact (hs (mem_toLeft.1 ha) (mem_toRight.1 hb) Sum.inl_ne_inr join_adj_inl_inr).elim

/-- The product of nonnegative vertex weights of `G` and `H` under which cliques have total weight
at most `1` is such a weight for the strong product `G ⊠ H`. -/
theorem IsFractionalClique.mul_compl_strongProd (hy : Gᶜ.IsFractionalClique y)
    (hz : Hᶜ.IsFractionalClique z) : (G ⊠ H)ᶜ.IsFractionalClique fun x ↦ y x.1 * z x.2 := by
  classical
  refine isFractionalClique_compl_iff.2
    ⟨fun x ↦ mul_nonneg (hy.nonneg x.1) (hz.nonneg x.2), fun s hs ↦ ?_⟩
  rw [isFractionalClique_compl_iff] at hy hz
  have h1 : G.IsClique (s.image Prod.fst : Set V) := by
    simpa only [coe_image] using hs.image_fst_of_strongProd
  have h2 : H.IsClique (s.image Prod.snd : Set W) := by
    simpa only [coe_image] using hs.image_snd_of_strongProd
  calc
    _ ≤ ∑ x ∈ s.image Prod.fst ×ˢ s.image Prod.snd, y x.1 * z x.2 :=
      sum_le_sum_of_subset_of_nonneg subset_product fun x _ _ ↦
        mul_nonneg (hy.1 x.1) (hz.1 x.2)
    _ = (∑ v ∈ s.image Prod.fst, y v) * ∑ w ∈ s.image Prod.snd, z w := by
      rw [sum_product, sum_mul_sum]
    _ ≤ 1 := (mul_le_of_le_one_left (sum_nonneg fun w _ ↦ hz.1 w) (hy.2 _ h1)).trans (hz.2 _ h2)

variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] (G H)

/-- **The fractional chromatic number is additive under joins**:
`χ_f(join G H) = χ_f(G) + χ_f(H)`. -/
@[simp]
theorem fractionalChromaticNumber_join :
    (join G H).fractionalChromaticNumber =
      G.fractionalChromaticNumber + H.fractionalChromaticNumber := by
  apply le_antisymm
  · obtain ⟨u, hu, -, hsu⟩ := G.exists_isFractionalColoring_sum_eq
    obtain ⟨w, hw, -, hsw⟩ := H.exists_isFractionalColoring_sum_eq
    obtain ⟨x, hx, hsum⟩ := exists_isFractionalColoring_sum_eq_of_cover (G := join G H)
      (Sum.elim (fun s ↦ s.map .inl) fun t ↦ t.map .inr) (Sum.elim u w)
      (by rintro (s | t); exacts [hu.nonneg s, hw.nonneg t])
      (by
        rintro (s | t) h
        · rw [Sum.elim_inl, coe_map]
          exact isIndepSet_join_image_inl.2 (hu.isIndepSet h)
        · rw [Sum.elim_inr, coe_map]
          exact isIndepSet_join_image_inr.2 (hw.isIndepSet h))
      (by
        rintro (v | v)
        · simpa [sum_filter] using hu.one_le_sum v
        · simpa [sum_filter] using hw.one_le_sum v)
    rw [Fintype.sum_sum_type] at hsum
    simpa [hsum, hsu, hsw] using fractionalChromaticNumber_le_sum hx
  · obtain ⟨y, hy, hsy⟩ := G.exists_isFractionalClique_sum_eq
    obtain ⟨z, hz, hsz⟩ := H.exists_isFractionalClique_sum_eq
    simpa [hsy, hsz] using (hy.sumElim hz).sum_le_fractionalChromaticNumber

/-- The fractional clique cover number is additive under disjoint unions:
`χ_f((G ⊕g H)ᶜ) = χ_f(Gᶜ) + χ_f(Hᶜ)`. -/
@[simp]
theorem fractionalChromaticNumber_compl_sum :
    (G ⊕g H)ᶜ.fractionalChromaticNumber =
      Gᶜ.fractionalChromaticNumber + Hᶜ.fractionalChromaticNumber := by
  rw [← fractionalChromaticNumber_join, ← compl_compl (join Gᶜ Hᶜ), compl_join, compl_compl,
    compl_compl]

/-- **The fractional clique cover number is multiplicative under strong products**:
`χ_f((G ⊠ H)ᶜ) = χ_f(Gᶜ) χ_f(Hᶜ)`. -/
@[simp]
theorem fractionalChromaticNumber_compl_strongProd :
    (G ⊠ H)ᶜ.fractionalChromaticNumber =
      Gᶜ.fractionalChromaticNumber * Hᶜ.fractionalChromaticNumber := by
  apply le_antisymm
  · obtain ⟨u, hu, -, hsu⟩ := Gᶜ.exists_isFractionalColoring_sum_eq
    obtain ⟨w, hw, -, hsw⟩ := Hᶜ.exists_isFractionalColoring_sum_eq
    obtain ⟨x, hx, hsum⟩ := exists_isFractionalColoring_sum_eq_of_cover (G := (G ⊠ H)ᶜ)
      (fun p : Finset V × Finset W ↦ p.1 ×ˢ p.2) (fun p ↦ u p.1 * w p.2)
      (fun p ↦ mul_nonneg (hu.nonneg p.1) (hw.nonneg p.2))
      (fun p hp ↦ by
        rw [coe_product, isIndepSet_compl]
        exact ((isIndepSet_compl G).1 (hu.isIndepSet (left_ne_zero_of_mul hp))).strongProd
          ((isIndepSet_compl H).1 (hw.isIndepSet (right_ne_zero_of_mul hp))))
      (fun v ↦ by
        have h : ({p : Finset V × Finset W | v ∈ p.1 ×ˢ p.2} : Finset _) =
            ({s | v.1 ∈ s} : Finset (Finset V)) ×ˢ ({t | v.2 ∈ t} : Finset (Finset W)) := by
          ext; simp
        rw [h, sum_product, ← sum_mul_sum]
        exact one_le_mul_of_one_le_of_one_le (hu.one_le_sum v.1) (hw.one_le_sum v.2))
    rw [Fintype.sum_prod_type, ← Fintype.sum_mul_sum, hsu, hsw] at hsum
    exact hsum ▸ fractionalChromaticNumber_le_sum hx
  · obtain ⟨y, hy, hsy⟩ := Gᶜ.exists_isFractionalClique_sum_eq
    obtain ⟨z, hz, hsz⟩ := Hᶜ.exists_isFractionalClique_sum_eq
    have h := (hy.mul_compl_strongProd hz).sum_le_fractionalChromaticNumber
    rwa [Fintype.sum_prod_type, ← Fintype.sum_mul_sum, hsy, hsz] at h

/-- **The fractional clique cover number is multiplicative under strong powers**: for every
natural number `k`, the strong power `G^⊠k` on `k`-tuples of vertices of `G` satisfies
`χ_f((G^⊠k)ᶜ) = χ_f(Gᶜ)^k`. For `k = 0` the strong power is a single vertex and both sides are `1`,
also when `G` is empty. -/
@[simp]
theorem fractionalChromaticNumber_compl_strongPow (k : ℕ) :
    (G.strongPow k)ᶜ.fractionalChromaticNumber = Gᶜ.fractionalChromaticNumber ^ k := by
  induction k with
  | zero =>
    rw [strongPow_zero, compl_bot, fractionalChromaticNumber_top, Fintype.card_unique,
      Nat.cast_one, pow_zero]
  | succ k ih =>
    rw [fractionalChromaticNumber_congr (G.strongPowSuccIso k).compl,
      fractionalChromaticNumber_compl_strongProd, ih, pow_succ]

end SimpleGraph
