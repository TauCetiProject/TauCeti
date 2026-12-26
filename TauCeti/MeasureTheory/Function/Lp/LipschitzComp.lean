/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Composition of `Lᵖ` classes with a convergent family of Lipschitz functions

A Lipschitz function `g` with `g 0 = 0` acts on `Lᵖ(μ)` by `u ↦ g ∘ u` (`LipschitzWith.compLp`).
For fixed `g` this map is Lipschitz. For fixed `u` and `p < ∞`, this file proves that `g ∘ u`
depends continuously on `g`: if the functions `gᵢ` have a common Lipschitz constant and `gᵢ → g`
pointwise on the values of `u`, then `gᵢ ∘ u → g ∘ u` in `Lᵖ(μ)` (`LipschitzWith.tendsto_compLp`).
This allows a Lipschitz function to be replaced by smooth ones with the same Lipschitz constant,
also when `μ` is infinite and uniform convergence of the `gᵢ` says nothing about the `Lᵖ` norm.
-/

public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

/-- **Composition with a convergent family of Lipschitz functions converges in `Lᵖ`**, `p < ∞`. If
the functions `g i` are `K`-Lipschitz, `g₀` is Lipschitz, all of them vanish at `0`, and
`g i (u x) → g₀ (u x)` for almost every `x`, then `g i ∘ u → g₀ ∘ u` in `Lᵖ`. -/
theorem LipschitzWith.tendsto_compLp {α E F ι : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {p : ℝ≥0∞} [Fact (1 ≤ p)] {K₀ K : ℝ≥0}
    {g₀ : E → F} {g : ι → E → F} {l : Filter ι} [l.IsCountablyGenerated]
    (hg₀ : LipschitzWith K₀ g₀) (h₀ : g₀ 0 = 0) (hg : ∀ i, LipschitzWith K (g i))
    (h : ∀ i, g i 0 = 0) (hp : p ≠ ∞) (u : Lp E p μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ g i (u x)) l (𝓝 (g₀ (u x)))) :
    Tendsto (fun i ↦ (hg i).compLp (h i) u) l (𝓝 (hg₀.compLp h₀ u)) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine (TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (C := K + K₀) (f := fun i ↦ g i ∘ u)
    (g := g₀ ∘ u) hp
    (.of_forall fun i ↦ (hg i).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))
    (Lp.memLp u) (.of_forall fun i ↦ .of_forall fun x ↦ ?_) hlim).congr fun i ↦
      eLpNorm_congr_ae (((hg i).coeFn_compLp (h i) u).sub (hg₀.coeFn_compLp h₀ u)).symm
  -- All the functions vanish at `0`, so the error is at most `(K + K₀) ‖u x‖`.
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (by positivity), NNReal.coe_add, add_mul]
  exact ENNReal.ofReal_le_ofReal ((_root_.norm_sub_le _ _).trans
    (add_le_add ((hg i).norm_le_mul (h i) (u x)) (hg₀.norm_le_mul h₀ (u x))))
