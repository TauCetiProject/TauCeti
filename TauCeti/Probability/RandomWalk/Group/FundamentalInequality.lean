/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Group.WordMetric.Growth
public import TauCeti.Probability.RandomWalk.Group.AvezEntropy
public import TauCeti.Probability.RandomWalk.Group.Speed
import TauCeti.GroupTheory.Finiteness
import TauCeti.InformationTheory.PartitionEntropy.WordLength
import TauCeti.MeasureTheory.Group.Convolution.Integrable

/-!
# The fundamental inequality between entropy, speed and growth

Let `P` be a finite generating family of a group `G`, with word length `|·|` and volume growth
exponent `v = P.growthExponent = lim log |B(n)| / n`, and let `μ` be a probability measure on `G`
with finite first moment `∫ |g| dμ < ∞`, the step law of a random walk `(Xₙ)` on `G` started at
`1`. Let `h = μ.avezEntropy = lim H(Xₙ) / n` be its Avez entropy and
`l = μ.walkSpeed |·| = lim E|Xₙ| / n` its speed. The **fundamental inequality** (Guivarc'h) is

`h ≤ l v`.

At time `n` the walk is mostly within distance `(l + ε) n` of its start, a ball with about
`exp (l v n)` elements, and the entropy of a law is at most the logarithm of the number of points
that carry it. The proof makes this quantitative through the bound
`H(ν) ≤ (v + ε) ∫ |g| dν + C_ε`, whose constant does not depend on the probability measure `ν`
(`Group.Generators.exists_countablePartitionEntropy_le_mul_lintegral_wordLength_add`), applied to
the laws `ν = μ^{*n}` of the positions.

In particular `h = 0` as soon as `l = 0` or `v = 0`. The second case covers every step law with
finite first moment on a finitely generated commutative group, whether or not the walk drifts
away from its start.

## Main results

* `Group.Generators.avezEntropy_le_walkSpeed_mul_growthExponent`: `h ≤ l v`.
* `Group.Generators.avezEntropy_eq_zero_of_walkSpeed_eq_zero`: speed zero gives `h = 0`.
* `Group.Generators.avezEntropy_eq_zero_of_growthExponent_eq_zero`: growth exponent zero gives
  `h = 0`.
* `Group.Generators.avezEntropy_eq_zero`: on a commutative group `h = 0`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §14.1, Theorem 14.9(i) and its proof, p. 475.
* Y. Guivarc'h, Sur la loi des grands nombres et le rayon spectral d'une marche aléatoire,
  *Astérisque* 74 (1980), 47–98, cited through Lyons and Peres.
-/

public section

open MeasureTheory Filter Topology TauCeti
open scoped ENNReal

namespace Group.Generators

variable {G ι : Type*} [Group G] [Finite ι] (P : Group.Generators G ι)
  [MeasurableSpace G] [MeasurableSingletonClass G] (μ : Measure G) [IsZeroOrProbabilityMeasure μ]

/-- The fundamental inequality with an error `ε` in the growth exponent: `h ≤ l (v + ε)`. -/
private theorem avezEntropy_le_walkSpeed_mul_growthExponent_add
    (hint : Integrable (fun g ↦ (P.wordLength g : ℝ)) μ) {ε : ℝ} (hε : 0 < ε) :
    μ.avezEntropy ≤
      ENNReal.ofReal (μ.walkSpeed (fun g ↦ (P.wordLength g : ℝ)) * (P.growthExponent + ε)) := by
  have : IsMulFG G := P.fg
  have : Countable G := IsMulFG.countable G
  have : MeasurableMul₂ G := ⟨measurable_of_countable _⟩
  set ℓ : G → ℝ := fun g ↦ (P.wordLength g : ℝ)
  have hℓm : Measurable ℓ := measurable_of_countable _
  have hℓ0 (g : G) : 0 ≤ ℓ g := Nat.cast_nonneg _
  have hℓ (g h : G) : ℓ (g * h) ≤ ℓ g + ℓ h := by
    simp only [ℓ]
    exact_mod_cast P.wordLength_mul_le g h
  have hv := P.growthExponent_nonneg
  obtain ⟨C, hC⟩ := P.exists_countablePartitionEntropy_le_mul_lintegral_wordLength_add hε
  -- Divide `H(μ^{*n}) ≤ (v + ε) E|Xₙ| + C` by `n` and let `n → ∞`.
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal
      ((∫ g, ℓ g ∂μ.mconvolutionPower n) / n * (P.growthExponent + ε) + C / n)) atTop
      (𝓝 (ENNReal.ofReal (μ.walkSpeed ℓ * (P.growthExponent + ε)))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    simpa using ((Measure.tendsto_integral_div_walkSpeed hℓm hℓ0 hℓ hint).mul_const
      (P.growthExponent + ε)).add (tendsto_const_div_atTop_nhds_zero_nat (C : ℝ))
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hlen : ∫⁻ g, (P.wordLength g : ℝ≥0∞) ∂μ.mconvolutionPower n =
      ENNReal.ofReal (∫ g, ℓ g ∂μ.mconvolutionPower n) := by
    rw [ofReal_integral_eq_lintegral_ofReal
      (Measure.integrable_mconvolutionPower_of_le_add hℓm hℓ0 hℓ hint n) (.of_forall hℓ0)]
    simp only [ℓ, ENNReal.ofReal_natCast]
  calc μ.avezEntropy ≤ countablePartitionEntropy (μ.mconvolutionPower n) id / n :=
        μ.avezEntropy_le_div hn
    _ ≤ (ENNReal.ofReal (P.growthExponent + ε) *
          ENNReal.ofReal (∫ g, ℓ g ∂μ.mconvolutionPower n) + C) / n := by
        gcongr
        exact hlen ▸ hC (μ.mconvolutionPower n)
    _ = ENNReal.ofReal
          ((∫ g, ℓ g ∂μ.mconvolutionPower n) / n * (P.growthExponent + ε) + C / n) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_add (by positivity) C.coe_nonneg, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_div_of_pos hn']
        congr 1
        ring

/-- **The fundamental inequality.** For a finite generating family with volume growth exponent `v`
and a step law `μ` whose word length is integrable, the Avez entropy of the random walk is at most
its speed for the word length times `v`: `h ≤ l v`. -/
theorem avezEntropy_le_walkSpeed_mul_growthExponent
    (hint : Integrable (fun g ↦ (P.wordLength g : ℝ)) μ) :
    μ.avezEntropy ≤
      ENNReal.ofReal (μ.walkSpeed (fun g ↦ (P.wordLength g : ℝ)) * P.growthExponent) := by
  -- Let `ε → 0` from above in `h ≤ l (v + ε)`.
  have hcont : Continuous fun ε : ℝ ↦ ENNReal.ofReal
      (μ.walkSpeed (fun g ↦ (P.wordLength g : ℝ)) * (P.growthExponent + ε)) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rw [add_zero] at hlim
  exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun _ hε ↦
    P.avezEntropy_le_walkSpeed_mul_growthExponent_add μ hint hε)

/-- **Speed zero gives entropy zero.** For a finite generating family and a step law whose word
length is integrable, if the walk has speed `0` then its Avez entropy is `0`. -/
theorem avezEntropy_eq_zero_of_walkSpeed_eq_zero
    (hint : Integrable (fun g ↦ (P.wordLength g : ℝ)) μ)
    (hl : μ.walkSpeed (fun g ↦ (P.wordLength g : ℝ)) = 0) : μ.avezEntropy = 0 := by
  simpa [hl] using P.avezEntropy_le_walkSpeed_mul_growthExponent μ hint

/-- **Subexponential growth gives entropy zero.** For a finite generating family with volume growth
exponent `0`, every step law whose word length is integrable has Avez entropy `0`. -/
theorem avezEntropy_eq_zero_of_growthExponent_eq_zero
    (hint : Integrable (fun g ↦ (P.wordLength g : ℝ)) μ) (hv : P.growthExponent = 0) :
    μ.avezEntropy = 0 := by
  simpa [hv] using P.avezEntropy_le_walkSpeed_mul_growthExponent μ hint

/-- **Random walks on commutative groups have entropy zero.** For a finite generating family of a
commutative group, every step law whose word length is integrable has Avez entropy `0`, even if
the walk has positive speed. -/
theorem avezEntropy_eq_zero {A : Type*} [CommGroup A] (Q : Group.Generators A ι)
    [MeasurableSpace A] [MeasurableSingletonClass A] (ν : Measure A)
    [IsZeroOrProbabilityMeasure ν] (hint : Integrable (fun a ↦ (Q.wordLength a : ℝ)) ν) :
    ν.avezEntropy = 0 :=
  Q.avezEntropy_eq_zero_of_growthExponent_eq_zero ν hint Q.growthExponent_eq_zero

end Group.Generators
