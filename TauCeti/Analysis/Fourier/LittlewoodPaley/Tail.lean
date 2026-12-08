/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.LittlewoodPaley

/-!
# Blocks of the tails of a Littlewood–Paley decomposition

Let `Pⱼ`, `j ∈ ℤ`, be the `L²` Fourier multipliers whose symbols are the homogeneous
Littlewood–Paley cutoffs `ψⱼ` built from a bump function `φ`, and let the cutoffs whose indices
differ by at least `L` have disjoint supports. For `f ∈ L²` with blocks `y j = Pⱼ f` and a finite
set `s` of scales, the block `Pₖ` of the tail `f - ∑_{j ∈ s} y j` sees only the blocks `y j` with
`j ∉ s` and `|k - j| < L`:

`Pₖ (f - ∑_{j ∈ s} y j) = ∑_{|k - j| < L, j ∉ s} Pₖ (y j)`

(`ContDiffBump.fourierMultiplierCLM_sub_sum_eq_sum_sdiff`). Indeed `Pₖ f` is the sum of
`Pⱼ Pₖ f = Pₖ (y j)` over `|k - j| < L`
(`ContDiffBump.sum_fourierMultiplierCLM_fourierMultiplierCLM_littlewoodPaley`), and the other
`Pₖ (y j)` vanish
(`ContDiffBump.fourierMultiplierCLM_fourierMultiplierCLM_littlewoodPaley_eq_zero`). This is how the
tails of a dyadic series are controlled by the tails of the dyadic norms of the blocks.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ContDiffBump

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (φ : ContDiffBump (0 : V))
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **Tails of the blocks of an `L²` function.** Let `y j = Pⱼ f` be the `L²` blocks of `f`, and let
the cutoffs whose indices differ by at least `L` have disjoint supports. Then
`Pₖ (f - ∑_{j ∈ s} y j)` is the sum of `Pₖ (y j)` over the scales `j ∉ s` with `|k - j| < L`. -/
theorem fourierMultiplierCLM_sub_sum_eq_sum_sdiff {m : ℤ → Lp ℂ ∞ (volume : Measure V)}
    (hm : ∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) {L : ℕ}
    (hL : ∀ j k : ℤ, j + L ≤ k → ∀ ξ : V, φ.littlewoodPaley j ξ * φ.littlewoodPaley k ξ = 0)
    {f : Lp F 2 (volume : Measure V)} {y : ℤ → Lp F 2 (volume : Measure V)}
    (hy : ∀ j, y j = Lp.fourierMultiplierCLM F (m j) f) (k : ℤ) (s : Finset ℤ) :
    Lp.fourierMultiplierCLM F (m k) (f - ∑ j ∈ s, y j) =
      ∑ j ∈ Finset.Ioo (k - L) (k + L) \ s, Lp.fourierMultiplierCLM F (m k) (y j) := by
  set W := Finset.Ioo (k - L) (k + L)
  -- `Pₖ f` is the sum of `Pⱼ Pₖ f = Pₖ (y j)` over the scales `j ∈ W`, and the other blocks
  -- `Pₖ (y j)` vanish.
  have hrep : Lp.fourierMultiplierCLM F (m k) f =
      ∑ j ∈ W, Lp.fourierMultiplierCLM F (m k) (y j) := by
    rw [← φ.sum_fourierMultiplierCLM_fourierMultiplierCLM_littlewoodPaley hL hm k f]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hy j, Lp.fourierMultiplierCLM_fourierMultiplierCLM_comm]
  have hs : ∑ j ∈ s, Lp.fourierMultiplierCLM F (m k) (y j) =
      ∑ j ∈ W ∩ s, Lp.fourierMultiplierCLM F (m k) (y j) := by
    refine (Finset.sum_subset Finset.inter_subset_right fun j hjs hj ↦ ?_).symm
    rw [hy j]
    refine φ.fourierMultiplierCLM_fourierMultiplierCLM_littlewoodPaley_eq_zero hL hm ?_ f
    simp only [W, Finset.mem_inter, Finset.mem_Ioo] at hj
    rw [le_abs']
    by_contra h
    exact hj ⟨⟨by omega, by omega⟩, hjs⟩
  rw [map_sub, map_sum, hrep, hs, ← Finset.sum_sdiff_eq_sub Finset.inter_subset_left,
    Finset.sdiff_inter_self_left]

end ContDiffBump
