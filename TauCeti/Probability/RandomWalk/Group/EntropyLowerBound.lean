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
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# Avez's lower bound for the entropy of a symmetric walk

For a symmetric random walk on a countable discrete group, two independent copies agree at
time `n` with the same probability that one walk returns to the identity at time `2n`.
The collision entropy bound therefore gives `-log p_{2n}(1) ≤ H(μ^{*n})`. Since
`p_{2n}(1) ≤ ρ^{2n}`, dividing by `n` gives `2 log (1 / ρ) ≤ H(μ^{*n}) / n` for every `n ≥ 1`,
and hence Avez's inequality `2 log (1 / ρ) ≤ h` relating the spectral radius to the asymptotic
entropy. In particular, a spectral radius strictly between zero and
one implies positive entropy.

We use `TauCeti.returnProb_two_mul` and `TauCeti.returnProb_le_walkSpectralRadius_pow` for the
mass function of the walk. Using `TauCeti.atomInformation` lets us compare in the extended
nonnegative reals even for walks with infinite entropy.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press,
  2016, Proposition 14.6 and its proof, p. 473.
* A. Avez, Croissance des groupes de type fini et fonctions harmoniques, Lecture Notes in
  Math. 532, Springer, 1976, 35–49, cited through Lyons and Peres.
-/

public section

open TauCeti
open scoped ENNReal

namespace MeasureTheory.Measure

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableSingletonClass G] [Countable G]

variable (μ : Measure G)

/-- For a symmetric walk, the information of a return after `2n` steps is bounded by the
entropy of the position after `n` steps. -/
theorem atomInformation_returnProb_two_mul_le_countablePartitionEntropy [IsProbabilityMeasure μ]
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

/-- **Avez's lower bound.** For a symmetric probability (or zero) measure on a countable discrete
group, twice the logarithm of the inverse spectral radius is at most the Avez entropy. -/
theorem two_mul_log_inv_walkSpectralRadius_le_avezEntropy [IsZeroOrProbabilityMeasure μ]
    (hsymm : ∀ g : G, μ {g⁻¹} = μ {g}) :
    ENNReal.ofReal (2 * Real.log (walkSpectralRadius fun g ↦ μ.real {g})⁻¹) ≤ μ.avezEntropy := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | hμ
  · -- the zero measure has spectral radius `0`, and `log 0 = 0`
    have hρ : walkSpectralRadius (fun _ : G ↦ (0 : ℝ)) = 0 :=
      le_antisymm (walkSpectralRadius_le (fun _ ↦ le_rfl) hasSum_zero)
        (walkSpectralRadius_nonneg fun _ ↦ le_rfl)
    simp [hρ]
  let p := fun g : G ↦ μ.real {g}
  have h0 : ∀ g, 0 ≤ p g := fun _ ↦ measureReal_nonneg
  have hs : Summable p := summable_measureReal_singleton
  have hρ := walkSpectralRadius_nonneg h0
  refine le_avezEntropy_iff.2 fun n hn ↦ ?_
  rw [ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl (by finiteness))]
  calc
    _ ≤ atomInformation (ENNReal.ofReal (walkSpectralRadius p)) * 2 * n := by
      gcongr
      rcases hρ.eq_or_lt with h | h
      · simp [← h]
      rw [atomInformation_ofReal_of_pos h, Real.log_inv, ENNReal.ofReal_mul (by norm_num)]
      simp [p, mul_comm]
    _ = atomInformation (ENNReal.ofReal (walkSpectralRadius p ^ (2 * n))) := by
      rw [ENNReal.ofReal_pow hρ, atomInformation_pow, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
    _ ≤ atomInformation (ENNReal.ofReal (returnProb p (2 * n))) :=
      atomInformation_antitone (ENNReal.ofReal_le_ofReal
        (returnProb_le_walkSpectralRadius_pow h0 hs _))
    _ ≤ countablePartitionEntropy (μ.mconvolutionPower n) id :=
      μ.atomInformation_returnProb_two_mul_le_countablePartitionEntropy hsymm n

end MeasureTheory.Measure
