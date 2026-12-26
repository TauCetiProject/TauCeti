/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.PartitionEntropy.Collision
public import TauCeti.Probability.RandomWalk.Group.AvezEntropy
public import TauCeti.Probability.RandomWalk.Group.Measure
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.RandomWalk.Group.SpectralRadius
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# Avez's lower bound for the entropy of a symmetric walk

For a symmetric random walk on a countable discrete group, two independent copies agree at
time `n` with the same probability that one walk returns to the identity at time `2n`.
The collision entropy bound therefore gives `-log p_{2n}(1) ≤ H(μ^{*n})`. Dividing by `n`
and passing to the limit yields Avez's inequality `2 log (1 / ρ) ≤ h` relating the spectral
radius to the asymptotic entropy. In particular, a spectral radius strictly between zero and
one implies positive entropy.

We use `TauCeti.returnProb_two_mul` and `TauCeti.tendsto_returnProb_two_mul_rpow` for the
mass function of the walk. Using `TauCeti.atomInformation` lets us take the limit in the
extended nonnegative reals even for walks with infinite entropy.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press,
  2016, Proposition 14.6 and its proof, p. 473.
* A. Avez, Croissance des groupes de type fini et fonctions harmoniques, Lecture Notes in
  Math. 532, Springer, 1976, 35–49, cited through Lyons and Peres.
-/

public section

open TauCeti Filter Topology
open scoped ENNReal

namespace MeasureTheory.Measure

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableSingletonClass G] [Countable G]

variable (μ : Measure G) [IsProbabilityMeasure μ]

/-- For a symmetric walk, the information of a return after `2n` steps is bounded by the
entropy of the position after `n` steps. -/
theorem atomInformation_returnProb_two_mul_le_countablePartitionEntropy
    (hsymm : ∀ g : G, μ {g⁻¹} = μ {g}) (n : ℕ) :
    atomInformation (ENNReal.ofReal (returnProb (fun g ↦ μ.real {g}) (2 * n))) ≤
      countablePartitionEntropy (μ.mconvolutionPower n) id := by
  have hs : Summable (fun g ↦ μ.real {g}) := summable_measureReal_singleton
  have hi : ∀ g : G, μ.real {g⁻¹} = μ.real {g} := fun g ↦ congrArg ENNReal.toReal (hsymm g)
  have hcollision : ENNReal.ofReal (returnProb (fun g ↦ μ.real {g}) (2 * n)) =
      ∑' g, μ.mconvolutionPower n {g} ^ 2 := by
    rw [returnProb_two_mul hs hi,
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (hs.convPow n).sq]
    refine tsum_congr fun g ↦ ?_
    rw [← measureReal_mconvolutionPower_singleton, ENNReal.ofReal_pow measureReal_nonneg,
      ofReal_measureReal]
  rw [hcollision]
  exact atomInformation_tsum_sq_le_countablePartitionEntropy measurable_id

/-- **Avez's lower bound.** For a symmetric probability measure on a countable discrete group,
twice the logarithm of the inverse spectral radius is at most the Avez entropy. -/
theorem two_mul_log_inv_walkSpectralRadius_le_avezEntropy
    (hsymm : ∀ g : G, μ {g⁻¹} = μ {g}) :
    ENNReal.ofReal (2 * Real.log (walkSpectralRadius fun g ↦ μ.real {g})⁻¹) ≤ μ.avezEntropy := by
  let p := fun g : G ↦ μ.real {g}
  have h0 : ∀ g, 0 ≤ p g := fun _ ↦ measureReal_nonneg
  have hs : Summable p := summable_measureReal_singleton
  have hi : ∀ g : G, p g⁻¹ = p g := fun g ↦ congrArg ENNReal.toReal (hsymm g)
  have hlim := continuous_atomInformation_ofReal.continuousAt.tendsto.comp
    (tendsto_returnProb_two_mul_rpow p h0 hs hi)
  calc
    _ ≤ atomInformation (ENNReal.ofReal (walkSpectralRadius p)) * 2 := by
      rcases (walkSpectralRadius_nonneg h0).eq_or_lt with h | h
      · simp [← h]
      rw [atomInformation_ofReal_of_pos h, Real.log_inv, ENNReal.ofReal_mul (by norm_num)]
      simp [p, mul_comm]
    _ ≤ μ.avezEntropy := by
      refine le_of_tendsto_of_tendsto (ENNReal.Tendsto.mul_const hlim
        (.inr ENNReal.ofNat_ne_top)) μ.tendsto_avezEntropy ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      -- Multiplying by n recovers the information of returning at time 2n.
      rw [ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl (by finiteness))]
      have hr := returnProb_nonneg h0 (2 * n)
      have hcast : (2 : ℝ≥0∞) * n = ↑(2 * n : ℕ) := by simp
      rw [Function.comp_apply, mul_assoc, hcast,
        ← atomInformation_pow, ← ENNReal.ofReal_pow (Real.rpow_nonneg hr _),
        Real.rpow_inv_natCast_pow hr (by omega : 2 * n ≠ 0)]
      exact μ.atomInformation_returnProb_two_mul_le_countablePartitionEntropy hsymm n

end MeasureTheory.Measure
