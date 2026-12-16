/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.Combinatorics.SimpleGraph.Quasirandom.Basic
import TauCeti.Combinatorics.DenseGraphLimits.Counting
import TauCeti.Combinatorics.DenseGraphLimits.StepGraphon.FiniteGraph.Basic
import TauCeti.Combinatorics.SimpleGraph.Density

/-!
# Discrepancy controls the homomorphism densities

If a finite graph `G` on a nonempty vertex type satisfies DISC with density `p` and tolerance `δ`
(`SimpleGraph.IsDisc`), then every finite graph `F` with `e(F)` edges occurs in `G` with
homomorphism density close to its density `p ^ e(F)` in the binomial random graph `G(n, p)`:

`|t(F, G) - p ^ e(F)| ≤ e(F) δ` (`SimpleGraph.IsDisc.abs_homDensityFin_sub_pow_le`).

This is the implication DISC ⇒ COUNT of the theorem of Chung, Graham and Wilson. The density is the
homomorphism density `TauCeti.DenseGraphLimits.homDensityFin`, so the bound is exact, with no error
term of order `1 / n` from non-injective maps. Its case `F = C₄` bounds the `4`-cycle density by
`p ^ 4 + 4δ` (`SimpleGraph.IsDisc.homDensityFin_cycleGraph_four_le`), the hypothesis C4 of the
equivalence.

The bound is the counting lemma `TauCeti.DenseGraphLimits.counting_lemma` applied on the uniform
probability space of the vertices to the adjacency indicator of `G` and the constant graphon `p`:
there the integral of their difference over a rectangle `X × Y` is
`(e(X, Y) - p |X| |Y|) / n²`, so DISC says exactly that the cut norm of the difference is at
most `δ`.

## References

* F. R. K. Chung, R. L. Graham and R. M. Wilson, *Quasi-random graphs*, Combinatorica **9**
  (1989), 345–362.
* Y. Zhao, *Graph Theory and Additive Combinatorics: Exploring Structure and Randomness*,
  Cambridge University Press, 2023, Theorem 3.1.1 (DISC ⇒ COUNT) and Theorem 4.5.1.
-/

public section

open Finset MeasureTheory ProbabilityTheory TauCeti.DenseGraphLimits
open scoped unitInterval

namespace SimpleGraph

variable {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {p : I}
  {δ : ℝ}

/-- **DISC implies COUNT.** If `G` satisfies DISC with density `p` and tolerance `δ` on a nonempty
vertex type, then every finite graph `F` with `e(F)` edges has homomorphism density
`t(F, G) = homDensityFin F G` within `e(F) δ` of `p ^ e(F)`. -/
theorem IsDisc.abs_homDensityFin_sub_pow_le (h : G.IsDisc p δ) {U : Type*} [Fintype U]
    (F : SimpleGraph U) [DecidableRel F.Adj] :
    |homDensityFin F G - (p : ℝ) ^ #F.edgeFinset| ≤ #F.edgeFinset * δ := by
  classical
  -- the vertices as a discrete probability space with the uniform measure
  let _ : MeasurableSpace V := ⊤
  have : DiscreteMeasurableSpace V := ⟨fun _ ↦ trivial⟩
  let W : Graphon V (uniformOn Set.univ) := Graphon.ofMatrix _
    (fun x y ↦ if G.Adj x y then 1 else 0) fun x y ↦ by simp only [G.adj_comm]
  have hW (x y : V) : W x y = if G.Adj x y then 1 else 0 := by
    simp [W, apply_ite Subtype.val]
  -- DISC is the bound `δ` on the cut norm of `W` minus the constant graphon `p`
  have hcut : cutNorm (uniformOn Set.univ)
      (W.toSymmKernel - (Graphon.const (uniformOn Set.univ) p).toSymmKernel) ≤ δ := by
    refine (cutNorm_le_iff _).2 fun S _ T _ ↦ ?_
    have hn : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := by positivity
    rw [← S.toFinite.coe_toFinset, ← T.toFinite.coe_toFinset,
      SymmKernel.rectIntegral_uniformOn_univ]
    simp only [SymmKernel.coe_sub, Pi.sub_apply, Graphon.coe_toSymmKernel, hW,
      Graphon.const_apply]
    rw [← card_interedges_sub_mul_card_mul_card, abs_div, abs_of_pos hn, div_le_iff₀ hn]
    exact isDisc_iff.1 h _ _
  have hcount := counting_lemma F W (Graphon.const (uniformOn Set.univ) p)
  rw [homDensity_eq_homDensityFin_of_apply_eq_ite F hW, homDensity_const] at hcount
  exact hcount.trans (mul_le_mul_of_nonneg_left hcut (Nat.cast_nonneg _))

/-- **DISC implies C4.** If `G` satisfies DISC with density `p` and tolerance `δ` on a nonempty
vertex type, then its `4`-cycle homomorphism density is at most `p ^ 4 + 4δ`. -/
theorem IsDisc.homDensityFin_cycleGraph_four_le (h : G.IsDisc p δ) :
    homDensityFin (cycleGraph 4) G ≤ (p : ℝ) ^ 4 + 4 * δ := by
  have hcard : #(cycleGraph 4).edgeFinset = 4 := by decide
  have hle := h.abs_homDensityFin_sub_pow_le (cycleGraph 4)
  rw [hcard] at hle
  push_cast at hle
  linarith [le_abs_self (homDensityFin (cycleGraph 4) G - (p : ℝ) ^ 4)]

end SimpleGraph
