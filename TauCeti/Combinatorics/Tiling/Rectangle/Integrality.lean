/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.SpanningTree
public import TauCeti.Combinatorics.Tiling.Rectangle.SmithNetwork
import TauCeti.Combinatorics.Tiling.Rectangle.Commensurable
import TauCeti.Combinatorics.Tiling.Rectangle.Connected
import TauCeti.Combinatorics.Tiling.Rectangle.Resistance

/-!
# Integrality of squared rectangles

Let a rectangle of width `W` and height `H` be tiled by finitely many rectangles, and let `Z` be
the total weight `∑_T ∏_{e ∈ T} c e` of the spanning trees of its Smith network. Write `a` and
`z` for the top and the bottom edge of the rectangle. Since the level of every segment is `W`
times its voltage for the unit current from `a` to `z`, the forest formula for voltages gives

`level p * Z = W * F_p`,

where `F_p` is the total weight of the spanning forests rooted at `{a, z}` in which `p` is joined
to `a`. For a tiling by squares every conductance is the number of squares between two segments,
so `Z` and all the `F_p` are natural numbers. Scaled to width `Z`, the rectangle therefore has an
integer height `F_a` and every square has the integer side `F_{top} - F_{bottom}`. This is the
integrality theorem of Brooks, Smith, Stone and Tutte. (For a tiling by squares, `Z` counts the
spanning trees of the Smith multigraph, in which parallel wires are kept apart; this file does
not formalize that count.)

The same argument applies to tiles whose ratio of width to height is a natural number, since
their conductances are again natural numbers.

## Main results

* `TauCeti.RectTiling.level_mul_sum_spanningTrees_eq_W_mul_sum_rootedForests`: the level of a
  segment times `Z` is `W` times the weight of the forests rooted at the two poles that join the
  segment to the top edge.
* `TauCeti.RectTiling.exists_nat_mul_eq_of_forall_exists_nat`: if the ratio of width to height of
  every tile is a natural number, then `Z` is a positive natural number `C`, and `H * C`, all
  `a i * C` and all `b i * C` are natural multiples of `W`.
* `TauCeti.RectTiling.exists_nat_mul_eq_of_squares`: **the integrality theorem** for tilings by
  squares.

## References

* R. L. Brooks, C. A. B. Smith, A. H. Stone and W. T. Tutte, *The dissection of rectangles
  into squares*, Duke Math. J. 7 (1940), 312–340, (2.13) and (2.14), p. 316, for the full flow of
  total current `C`, and (3.13), p. 318, where `C` is the number of spanning trees.
* G. Kirchhoff, *Ueber die Auflösung der Gleichungen, auf welche man bei der Untersuchung der
  linearen Vertheilung galvanischer Ströme geführt wird*, Ann. Phys. Chem. 72 (1847), 497–508,
  for the expression of currents through spanning trees.
-/

public section

noncomputable section

open Finset SimpleGraph

namespace TauCeti

namespace RectTiling

variable {ι : Type*} (D : RectTiling ι) [Fintype ι]

open Classical in
/-- **Levels through two-component forests.** For pole tiles `i₀` at the top and `j₀` at the
bottom, the level of a segment `p` times the total weight of the spanning trees of the Smith
network is `W` times the total weight of the spanning forests rooted at the top and the bottom
edge in which `p` is joined to the top edge, the weight of a forest being the product of the
conductances of its edges. -/
theorem level_mul_sum_spanningTrees_eq_W_mul_sum_rootedForests {i₀ j₀ : ι}
    (hi₀ : D.y i₀ + D.b i₀ = D.H) (hj₀ : D.y j₀ = 0) (p : D.SmithVertex) :
    D.level p * ∑ T ∈ D.smithNetwork.graph.spanningTrees, ∏ e ∈ T, D.smithNetwork.edgeCond e =
      D.W * ∑ F ∈ D.smithNetwork.graph.rootedForests {D.topOf i₀, D.bottomOf j₀} with
          (fromEdgeSet ((F : Finset (Sym2 D.SmithVertex)) : Set (Sym2 D.SmithVertex))).Reachable
            p (D.topOf i₀),
          ∏ e ∈ F, D.smithNetwork.edgeCond e := by
  have hZ := (D.smithNetwork.sum_prod_edgeCond_pos_iff.2 D.smithNetwork_connected).ne'
  have haz : D.topOf i₀ ≠ D.bottomOf j₀ := fun h => D.H_pos.ne' <| by
    simpa [hi₀, hj₀] using congrArg D.level h
  rw [D.level_eq_mul_voltage hi₀ hj₀, D.smithNetwork.voltage_eq_sum_rootedForests_div haz,
    mul_div_assoc', div_mul_cancel₀ _ hZ]

/-- If the ratio of width to height of every tile is a natural number, then so is the conductance
of every pair of segments of the Smith network. -/
private theorem edgeCond_smithNetwork_mem_rangeS (h : ∀ i, ∃ k : ℕ, D.a i / D.b i = k)
    (e : Sym2 D.SmithVertex) : D.smithNetwork.edgeCond e ∈ (Nat.castRingHom ℝ).rangeS := by
  have hmem (i : ι) : D.aspectRatio i ∈ (Nat.castRingHom ℝ).rangeS := by
    obtain ⟨k, hk⟩ := h i
    exact ⟨k, by simp [hk]⟩
  induction e with
  | _ p q =>
    rw [ElectricalNetwork.edgeCond_mk, smithNetwork_cond, smithCond_def, downwardCond_def,
      downwardCond_def]
    exact add_mem (sum_mem fun i _ => hmem i) (sum_mem fun i _ => hmem i)

open Classical in
/-- **Integrality for tiles of natural aspect ratio.** In a finite tiling in which the ratio of
width to height of every tile is a natural number, the total weight `C` of the spanning trees of
the Smith network is a positive natural number, and the height of the rectangle and the width and
the height of every tile, multiplied by `C`, are natural multiples of the width of the
rectangle. -/
theorem exists_nat_mul_eq_of_forall_exists_nat (h : ∀ i, ∃ k : ℕ, D.a i / D.b i = k) :
    ∃ C : ℕ, 0 < C ∧
      ∑ T ∈ D.smithNetwork.graph.spanningTrees, ∏ e ∈ T, D.smithNetwork.edgeCond e = C ∧
      (∃ n : ℕ, D.H * C = n * D.W) ∧
      ∀ i, (∃ m : ℕ, D.a i * C = m * D.W) ∧ ∃ m : ℕ, D.b i * C = m * D.W := by
  -- Every forest weight is a natural number, as a sum of products of natural conductances.
  have hw (s : Finset (Finset (Sym2 D.SmithVertex))) :
      ∃ n : ℕ, (n : ℝ) = ∑ F ∈ s, ∏ e ∈ F, D.smithNetwork.edgeCond e :=
    RingHom.mem_rangeS.1 <|
      sum_mem fun F _ => prod_mem fun e _ => D.edgeCond_smithNetwork_mem_rangeS h e
  obtain ⟨i₀, hi₀⟩ := D.exists_y_add_b_eq_H
  obtain ⟨j₀, hj₀⟩ := D.exists_y_eq_zero
  obtain ⟨C, hC⟩ := hw D.smithNetwork.graph.spanningTrees
  have hCpos : 0 < C := by
    exact_mod_cast hC ▸ D.smithNetwork.sum_prod_edgeCond_pos_iff.2 D.smithNetwork_connected
  choose f hf using fun p => hw {F ∈ D.smithNetwork.graph.rootedForests
    {D.topOf i₀, D.bottomOf j₀} |
      (fromEdgeSet ((F : Finset (Sym2 D.SmithVertex)) : Set (Sym2 D.SmithVertex))).Reachable
        p (D.topOf i₀)}
  -- Multiplied by `C`, the level of a segment is a natural multiple of `W`.
  have hlevel (p : D.SmithVertex) : D.level p * C = f p * D.W := by
    rw [hC, hf, mul_comm _ D.W]
    exact D.level_mul_sum_spanningTrees_eq_W_mul_sum_rootedForests hi₀ hj₀ p
  -- Multiplied by `C`, the height of a tile is the difference of the multiples at its two sides,
  -- which is positive.
  have hb (i : ι) : ∃ m : ℕ, D.b i * C = m * D.W := by
    have hsub : D.b i * C = ((f (D.topOf i) : ℝ) - f (D.bottomOf i)) * D.W := by
      rw [sub_mul, ← hlevel, ← hlevel, ← sub_mul, level_topOf, level_bottomOf,
        add_sub_cancel_left]
    have hlt : f (D.bottomOf i) < f (D.topOf i) := by
      have hpos : 0 < ((f (D.topOf i) : ℝ) - f (D.bottomOf i)) * D.W :=
        hsub ▸ mul_pos (D.b_pos i) (Nat.cast_pos.2 hCpos)
      exact_mod_cast sub_pos.1 (pos_of_mul_pos_left hpos D.W_pos.le)
    exact ⟨f (D.topOf i) - f (D.bottomOf i), by rw [hsub, Nat.cast_sub hlt.le]⟩
  refine ⟨C, hCpos, hC.symm, ⟨f (D.topOf i₀), by rw [← hlevel, level_topOf, hi₀]⟩,
    fun i => ⟨?_, hb i⟩⟩
  obtain ⟨k, hk⟩ := h i
  obtain ⟨m, hm⟩ := hb i
  refine ⟨k * m, ?_⟩
  rw [← div_mul_cancel₀ (D.a i) (D.b_pos i).ne', hk, mul_assoc, hm]
  push_cast
  ring

open Classical in
/-- **The integrality theorem** (Brooks, Smith, Stone and Tutte). In a finite tiling of a
rectangle by squares, the total weight `C` of the spanning trees of the Smith network is a positive
natural number, and scaled to width `C` the rectangle has an integer height and every square has
an integer side. -/
theorem exists_nat_mul_eq_of_squares (hsq : ∀ i, D.a i = D.b i) :
    ∃ C : ℕ, 0 < C ∧
      ∑ T ∈ D.smithNetwork.graph.spanningTrees, ∏ e ∈ T, D.smithNetwork.edgeCond e = C ∧
      (∃ n : ℕ, D.H * C = n * D.W) ∧ ∀ i, ∃ m : ℕ, D.a i * C = m * D.W := by
  obtain ⟨C, hC, hZ, hH, hside⟩ := D.exists_nat_mul_eq_of_forall_exists_nat fun i =>
    ⟨1, by rw [hsq, div_self (D.b_pos i).ne', Nat.cast_one]⟩
  exact ⟨C, hC, hZ, hH, fun i => (hside i).1⟩

open Classical in
/-- The hypothesis of `exists_nat_mul_eq_of_squares` is needed: the rectangle `[0, 1) × [0, 2)`,
tiled by itself, has a Smith network of two segments joined by conductance `1 / 2`, whose spanning
trees have total weight `1 / 2`. -/
example : ∃ D : RectTiling (Fin 1), D.W = 1 ∧ D.H = 2 ∧
    ∑ T ∈ D.smithNetwork.graph.spanningTrees, ∏ e ∈ T, D.smithNetwork.edgeCond e = 1 / 2 := by
  obtain ⟨D, hW, hH, -⟩ : ∃ D : RectTiling (Fin 1), D.W = (1 : ℕ) * 1 ∧ D.H = (1 : ℕ) * 2 ∧
      ∀ i, D.a i = 1 ∧ D.b i = 2 :=
    exists_grid one_pos one_pos one_pos two_pos
  simp only [Nat.cast_one, one_mul] at hW hH
  refine ⟨D, hW, hH, ?_⟩
  obtain ⟨i₀, hi₀⟩ := D.exists_y_add_b_eq_H
  obtain ⟨j₀, hj₀⟩ := D.exists_y_eq_zero
  have haz : D.topOf i₀ ≠ D.bottomOf j₀ := fun h => D.H_pos.ne' <| by
    simpa [hi₀, hj₀] using congrArg D.level h
  -- The only segments are the top and the bottom edge, so the only forest rooted at both is `∅`.
  have huniv : ({D.topOf i₀, D.bottomOf j₀} : Finset D.SmithVertex) = univ := by
    refine eq_univ_of_forall fun p => ?_
    obtain ⟨⟨β, i⟩, rfl⟩ := D.segment_surjective p
    obtain rfl := Subsingleton.elim i i₀
    obtain rfl := Subsingleton.elim i j₀
    cases β <;> simp
  have hR := D.smithNetwork.effResistance_eq_sum_rootedForests_div haz
  rw [D.effResistance_smithNetwork hi₀ hj₀, huniv, rootedForests_univ, sum_singleton,
    prod_empty, hW, hH, div_one] at hR
  rw [hR, one_div_one_div]

end RectTiling

end TauCeti
