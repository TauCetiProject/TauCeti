/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.PaleyWalsh.JumpNorm
public import TauCeti.Probability.Martingale.Transform.Maximal.PredictableJumps

/-!
# Maximal transform bounds on finite binary filtrations

On a finite fair-bit filtration the jump norms of every Banach-valued martingale are
predictable, including on levels where the filtration stays flat. Applying the maximal
estimate for predictable jump norms gives the binary extrapolation constant without
requiring an infinite independent bit sequence on the probability space.

The estimate includes a transformed initial value and applies on any integer window ending
at the binary horizon. Both exponents may be any positive finite extended real numbers.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, proof of Theorem 3.5.4 and Lemma 3.5.15, pp. 223–234.
-/

public section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace TauCeti.BinaryFiltrationThrough

variable {Ω 𝕜 E Y : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [Semiring 𝕜] [Module 𝕜 E] [Module 𝕜 Y]
  {F : Filtration ℤ m} {v : ℤ → Ω → E →L[𝕜] Y}
  {p q : ℝ≥0∞} {K L : ℝ≥0} {a b : ℤ}

/-- A weak Hardy bound at one positive finite exponent controls the maximal transform on
a finite binary filtration at every positive finite exponent, with the binary constant.
The initial value may be nonzero. The filtration may stay flat after its last split, and
the integer window may start before time zero. -/
theorem eLpNorm_iSup_transform_le (hF : BinaryFiltrationThrough μ F b)
    (hq₀ : q ≠ 0) (hq : q ≠ ∞) (hp₀ : p ≠ 0) (hp : p ≠ ∞)
    (hK : ∀ ⦃c d : ℤ⦄, c ≤ d → ∀ ⦃u : ℤ → Ω → E⦄, MartingaleOnCover u F μ →
      (∀ j ≤ c, u j = 0) → (∀ j, d ≤ j → u j = u d) → MemLp (u d) q μ →
      eLorentzNorm (fun ω ↦ ∑ j ∈ Ioc c d, v j ω (u j ω - u (j - 1) ω)) q ∞ μ ≤
        K * eLpNorm (runningMax u d) q μ)
    (hLK : (L : ℝ) ≤ 2 ^ q.toReal⁻¹ * K)
    {f : ℤ → Ω → E} (hf : Martingale f F μ) {g : ℤ → Ω → Y}
    (hg : ∀ j ∈ Icc a b, StronglyMeasurable[F j] (g j))
    (hga : ∀ᵐ ω ∂μ, ‖g a ω‖ ≤ L * ‖f a ω‖)
    (hgv : ∀ j ∈ Ioc a b, ∀ᵐ ω ∂μ,
      g j ω - g (j - 1) ω = v j ω (f j ω - f (j - 1) ω))
    (hvL : ∀ j ∈ Ioc a b, ∀ᵐ ω ∂μ,
      ‖v j ω (f j ω - f (j - 1) ω)‖ ≤ L * ‖f j ω - f (j - 1) ω‖) :
    eLpNorm (fun ω ↦ ⨆ j ∈ Icc a b, ‖g j ω‖ₑ) p μ ≤
      ENNReal.ofReal (2 ^ (p.toReal⁻¹ + q.toReal⁻¹ + 1) * (3 * Real.exp 1 + 1) *
        (1 + p.toReal / q.toReal)) * K *
          eLpNorm (fun ω ↦ ⨆ j ∈ Icc a b, ‖f j ω‖ₑ) p μ := by
  have := hF.isProbabilityMeasure
  exact hf.martingaleOnCover.eLpNorm_iSup_transform_le_of_predictable_norm
    hq₀ hq hp₀ hp hK hLK hg hga hgv hvL
    (fun _ hj ↦ hF.aestronglyMeasurable_norm_sub hf (mem_Ioc.mp hj).2)

end TauCeti.BinaryFiltrationThrough
