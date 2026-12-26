/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomWalk.Group.AvezEntropy
public import TauCeti.Probability.RandomWalk.Group.Basic
import TauCeti.InformationTheory.PartitionEntropy.Collision
import TauCeti.MeasureTheory.Measure.Real

/-!
# Avez's lower bound on the entropy of a symmetric random walk

Let `μ` be a probability measure on a countable group `Γ` with measurable singletons, the step law
of the random walk that multiplies its position on the right by independent steps of law `μ`.
Started at the identity, its position at time `n` has law the convolution power
`μ^{*n} = μ.mconvolutionPower n`. The Avez entropy `h(μ) = inf_{n ≥ 1} H(μ^{*n}) / n`
(`MeasureTheory.Measure.avezEntropy`) measures how fast the walk spreads out, and the spectral
radius `ρ = limsup_n pₙ(1)^(1/n)` (`TauCeti.walkSpectralRadius`) of the mass function
`g ↦ μ {g}` measures how fast it leaves the identity. Avez's inequality says that for a symmetric
step law, `μ {g⁻¹} = μ {g}`, the two are related by `h(μ) ≥ 2 log (1/ρ)`.

The mass function of `μ^{*n}` is the `n`-th convolution power of the mass function of `μ`, in the
sense of `TauCeti.convPow` (`MeasureTheory.Measure.measureReal_mconvolutionPower_singleton`). By
symmetry, the collision probability `∑_g pₙ(g)²` of the law at time `n` is the return probability
`p_{2n}(1)` (`TauCeti.returnProb_two_mul`), and the Shannon entropy dominates the collision
entropy (`TauCeti.ofReal_neg_log_tsum_sq_le_countablePartitionEntropy`), so
`H(μ^{*n}) ≥ -log p_{2n}(1)`. Since `p_{2n}(1) ≤ ρ^{2n}`
(`TauCeti.returnProb_le_walkSpectralRadius_pow`), this gives `H(μ^{*n}) / n ≥ 2 log (1/ρ)` for
every `n ≥ 1`, and hence the bound on the infimum `h(μ)`.

In particular a symmetric walk with `ρ < 1`, for instance the simple random walk on a free group of
rank at least `2`, has positive Avez entropy.

## Main results

* `MeasureTheory.Measure.measureReal_mconvolutionPower_singleton`: the mass of `{g}` under `μ^{*n}`
  is `convPow (fun a ↦ μ.real {a}) n g`.
* `MeasureTheory.Measure.two_mul_log_inv_walkSpectralRadius_le_avezEntropy`: **Avez's lower
  bound** `2 log (1/ρ) ≤ h(μ)` for a symmetric step law.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Proposition 14.6 and its proof, p. 473.
* A. Avez, Croissance des groupes de type fini et fonctions harmoniques, in *Théorie ergodique*,
  Lecture Notes in Math. 532, Springer, 1976, 35–49, cited through Lyons and Peres.
-/

public section

open TauCeti Filter
open scoped ENNReal DiscreteConvolution

namespace MeasureTheory.Measure

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableSingletonClass G] [Countable G]

/-- On a countable group with measurable singletons, the real mass of `{g}` under the `n`-th
convolution power of a finite measure `μ` is the value at `g` of the `n`-th convolution power
`TauCeti.convPow` of the mass function `a ↦ μ.real {a}`. -/
theorem measureReal_mconvolutionPower_singleton (μ : Measure G) [IsFiniteMeasure μ] (n : ℕ)
    (g : G) : (μ.mconvolutionPower n).real {g} = convPow (fun a ↦ μ.real {a}) n g := by
  induction n generalizing g with
  | zero =>
    classical
    by_cases hg : g = 1 <;> simp [hg, measureReal_def]
  | succ n ih =>
    rw [convPow_succ', DiscreteConvolution.ringConvolution_eq_tsum_inv_mul,
      mconvolutionPower_succ', measureReal_def, mconv_apply_singleton,
      ENNReal.tsum_toReal_eq fun x ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
    simp only [ENNReal.toReal_mul, ← measureReal_def, ih]

/-- **Avez's lower bound.** For a probability (or zero) measure `μ` on a countable group with
measurable singletons whose masses are symmetric, `μ {g⁻¹} = μ {g}`, the Avez entropy is at least
`2 log (1/ρ)`, where `ρ` is the spectral radius of the mass function `g ↦ μ {g}`. -/
theorem two_mul_log_inv_walkSpectralRadius_le_avezEntropy (μ : Measure G)
    [IsZeroOrProbabilityMeasure μ] (hsymm : ∀ g, μ {g⁻¹} = μ {g}) :
    ENNReal.ofReal (2 * Real.log (walkSpectralRadius fun g ↦ μ.real {g})⁻¹) ≤
      μ.avezEntropy := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | hμ
  · -- the zero measure has spectral radius `0`, and `log 0 = 0`
    have hρ : walkSpectralRadius (fun _ : G ↦ (0 : ℝ)) = 0 :=
      le_antisymm (walkSpectralRadius_le (fun _ ↦ le_rfl) hasSum_zero)
        (walkSpectralRadius_nonneg fun _ ↦ le_rfl)
    simp [hρ]
  set f : G → ℝ := fun g ↦ μ.real {g}
  have h0 (g : G) : 0 ≤ f g := measureReal_nonneg
  have hf : HasSum f 1 := by simpa [f] using hasSum_measureReal_singleton μ
  have hs (g : G) : f g⁻¹ = f g := by simp only [f, measureReal_def, hsymm]
  have hf0 : f ≠ 0 := fun h ↦ one_ne_zero (hf.unique (h ▸ hasSum_zero))
  set ρ := walkSpectralRadius f
  refine le_avezEntropy_iff.2 fun n hn ↦ ?_
  rw [ENNReal.le_div_iff_mul_le (.inl (Nat.cast_ne_zero.2 hn.ne'))
    (.inl (ENNReal.natCast_ne_top n))]
  have hp := returnProb_two_mul_pos h0 hf.summable hs hf0 n
  -- `n (2 log (1/ρ)) ≤ -log p_{2n}(1) = -log ∑_g pₙ(g)² ≤ H(μ^{*n})`
  calc ENNReal.ofReal (2 * Real.log ρ⁻¹) * n
      = ENNReal.ofReal (-Real.log (ρ ^ (2 * n))) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul' (Nat.cast_nonneg n), Real.log_pow,
          Real.log_inv]
        push_cast
        ring_nf
    _ ≤ ENNReal.ofReal (-Real.log (returnProb f (2 * n))) :=
        ENNReal.ofReal_le_ofReal (neg_le_neg (Real.log_le_log hp
          (returnProb_le_walkSpectralRadius_pow h0 hf.summable _)))
    _ = ENNReal.ofReal (-Real.log (∑' g, (μ.mconvolutionPower n).real (id ⁻¹' {g}) ^ 2)) := by
        simp only [returnProb_two_mul hf.summable hs, Set.preimage_id,
          measureReal_mconvolutionPower_singleton, f]
    _ ≤ countablePartitionEntropy (μ.mconvolutionPower n) id :=
        ofReal_neg_log_tsum_sq_le_countablePartitionEntropy measurable_id

end MeasureTheory.Measure
