/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.LeafDistribution

/-!
# The jump factor two in the Davis decomposition is sharp

The Davis decomposition splits a Banach-valued martingale `f = g + h` so that the jumps of `g`
are bounded by twice the previous running maximum of `‖f‖`, while `h` has controlled
variation. This file shows that the factor two cannot be lowered, even for martingales all of
whose levels have norm one: for every `c < 2`, any split whose `g`-jumps are bounded by `c`
can be forced to put an arbitrarily large expected variation into `h`.

The witness is the leaf distribution martingale `TauCeti.leafDistribution` of the uniform
`b`-ary tree of depth `n`: an `ℓ¹`-valued martingale on `Fin (b ^ n)` with the uniform
probability measure whose levels have norm one and whose jumps have norm `2 * (1 - 1 / b)`.
Choosing `b` with `2 * (1 - 1 / b) > c` forces each generation to contribute at least
`2 * (1 - 1 / b) - c` to the variation of `h`, and taking `n` large gives the result.

## Main result

* `TauCeti.davis_jump_factor_sharp`: for every `c < 2` and every bound `A`, there is an
  `ℓ¹`-valued martingale on a finite probability space with all levels of norm one such that
  every split `f = g + h` with `g`-jumps bounded by `c` gives `h` expected variation above `A`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I:
  Martingales and Littlewood–Paley Theory*, Springer, 2016, §3.4, pp. 218–220 (the Davis
  decomposition).
* P. Friz and P. Zorin-Kranich, *Rough semimartingales and p-variation estimates for martingale
  transforms*, Ann. Probab. 51 (2023), 397–441, Theorem 2.1 (the decomposition with jump
  factor two).
-/

public section

noncomputable section

open MeasureTheory Filter Finset ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti

/-- **Sharpness of the jump factor in the Davis decomposition.** For every `c < 2` and every
`A`, there is an `ℓ¹`-valued martingale on a finite probability space whose levels up to the
horizon `n` all have norm one, such that every split `f = g + h` whose `g`-jumps are bounded
by `c` gives `h` expected variation larger than `A` up to time `n`. Thus no jump bound
`‖dgⱼ‖ ≤ c · f★ⱼ₋₁` with `c < 2` is compatible with a horizon-independent variation estimate
for `h`. -/
theorem davis_jump_factor_sharp (c A : ℝ≥0) (hc : c < 2) :
    ∃ (N n : ℕ) (μ : Measure (Fin N))
      (F : Filtration ℕ (inferInstance : MeasurableSpace (Fin N)))
      (f : ℕ → Fin N → lp (fun _ : ℕ => ℝ) 1),
        IsProbabilityMeasure μ ∧ Martingale f F μ ∧ (∀ j ≤ n, ∀ ω, ‖f j ω‖ = 1) ∧
        ∀ g h : ℕ → Fin N → lp (fun _ : ℕ => ℝ) 1, (∀ j ≤ n, f j =ᵐ[μ] g j + h j) →
          (∀ j < n, ∀ᵐ ω ∂μ, ‖g (j + 1) ω - g j ω‖ ≤ (c : ℝ)) →
          (A : ℝ≥0∞) < ∫⁻ ω, ∑ j ∈ range n, ‖h (j + 1) ω - h j ω‖ₑ ∂μ := by
  have hc' : (c : ℝ) < 2 := by exact_mod_cast hc
  -- Choose the branching `b` so that each jump `2 - 2 / b` of the tree martingale exceeds `c`.
  obtain ⟨b, hb⟩ := exists_nat_gt (2 / (2 - (c : ℝ)))
  have hb0 : (0 : ℝ) < b := lt_of_le_of_lt (by have := c.coe_nonneg; positivity) hb
  have hbpos : 0 < b := by exact_mod_cast hb0
  set δ : ℝ := 2 - 2 / b - c
  have hδpos : 0 < δ := by
    have : 2 / (b : ℝ) < 2 - c := by
      rw [div_lt_iff₀ hb0]
      rw [div_lt_iff₀ (by linarith)] at hb
      linarith
    linarith
  -- Choose the depth `n` so that `n` generations of variation `δ` exceed `A`.
  obtain ⟨n, hn⟩ := exists_nat_gt ((A : ℝ) / δ)
  have : NeZero (b ^ n) := ⟨by positivity⟩
  refine ⟨b ^ n, n, uniformOn Set.univ, treeFiltration b n, leafDistribution b n,
    inferInstance, martingale_leafDistribution hbpos n,
    fun j _ x => norm_leafDistribution hbpos n j x, fun g h hfgh hg => ?_⟩
  -- Almost surely every generation puts at least `δ` of variation into `h`.
  have hjump : ∀ᵐ ω ∂(uniformOn Set.univ), ∀ j ∈ range n,
      ENNReal.ofReal δ ≤ ‖h (j + 1) ω - h j ω‖ₑ := by
    rw [eventually_all_finset]
    intro j hj
    have hj' : j < n := mem_range.1 hj
    filter_upwards [hfgh j hj'.le, hfgh (j + 1) hj', hg j hj'] with ω h0 h1 hgj
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsplit : leafDistribution b n (j + 1) ω - leafDistribution b n j ω =
        (g (j + 1) ω - g j ω) + (h (j + 1) ω - h j ω) := by
      rw [h0, h1]
      simp only [Pi.add_apply]
      abel
    have htri := norm_add_le (g (j + 1) ω - g j ω) (h (j + 1) ω - h j ω)
    rw [← hsplit, norm_leafDistribution_succ_sub hbpos hj'] at htri
    linarith
  calc (A : ℝ≥0∞) < ENNReal.ofReal (n * δ) := by
        have hnA : (A : ℝ) < n * δ := (div_lt_iff₀ hδpos).1 hn
        rw [← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff (A.coe_nonneg.trans_lt hnA)).2 hnA
    _ = ∫⁻ _, ∑ _ ∈ range n, ENNReal.ofReal δ ∂(uniformOn Set.univ) := by
        rw [lintegral_const, measure_univ, mul_one, sum_const, card_range, nsmul_eq_mul,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    _ ≤ ∫⁻ ω, ∑ j ∈ range n, ‖h (j + 1) ω - h j ω‖ₑ ∂(uniformOn Set.univ) :=
        lintegral_mono_ae (hjump.mono fun ω hω => sum_le_sum hω)

end TauCeti
