/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Group.WordMetric.Growth
public import TauCeti.InformationTheory.PartitionEntropy.Code
import TauCeti.Geometry.Group.WordMetric.Basic
import TauCeti.GroupTheory.Finiteness

/-!
# Entropy of a measure on a finitely generated group and its mean word length

Let `P` be a finite generating family of a group `G`, with word length `|·|`, growth function
`|B(n)| = P.growth n` and volume growth exponent `v = P.growthExponent`. Write
`H(μ) = TauCeti.countablePartitionEntropy μ id` for the Shannon entropy of a probability measure
`μ` on `G`, in natural units. An element of length `k` can be described by its length together
with its position in the ball `B(k)`, so `H(μ)` is at most the mean of `log |B(|g|)|` plus the cost
of describing the length. Since `log |B(k)|` is at most `(v + ε) k` up to a constant, this gives

  `H(μ) ≤ (v + ε) ∫ |g| dμ + C_ε`

with a constant `C_ε` that does not depend on `μ`. In particular a probability measure with
finite first moment for the word length has finite entropy. Applied to the convolution powers of
a step law, the uniformity of `C_ε` in `μ` is what bounds the Avez entropy of the random walk by
`v` times its speed (the fundamental inequality `h ≤ l v`).

The results also hold for additive groups (`AddGroup.Generators`), under the same names.

## Main results

* `Group.Generators.countablePartitionEntropy_le_lintegral_atomInformation_add_log_growth`: for
  weights `a k` with `∑ a k ≤ 1`, `H(μ) ≤ ∫ (-log a (|g|) + log |B(|g|)|) dμ`.
* `Group.Generators.exists_countablePartitionEntropy_le_mul_lintegral_wordLength_add`: for every
  `ε > 0` there is `C` with `H(μ) ≤ (v + ε) ∫ |g| dμ + C` for every probability measure `μ`.
* `Group.Generators.countablePartitionEntropy_ne_top_of_integrable_wordLength`: a probability
  measure with integrable word length has finite entropy.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §14.1, Theorem 14.9 and its proof, p. 475.
* Y. Guivarc'h, Sur la loi des grands nombres et le rayon spectral d'une marche aléatoire,
  *Astérisque* 74 (1980), 47–98, cited through Lyons and Peres.
-/

public section

open MeasureTheory TauCeti
open scoped ENNReal NNReal

namespace Group.Generators

variable {G ι : Type*} [Group G] [Finite ι] (P : Group.Generators G ι)

/-- The weight `a (|g|) / |B(|g|)|` spreads the weight `a k` of each radius uniformly over the
ball `B(k)`; its total mass is at most that of `a`. -/
@[to_additive tsum_div_growth_le]
private theorem tsum_div_growth_le {a : ℕ → ℝ≥0∞} :
    ∑' g : G, a (P.wordLength g) / P.growth (P.wordLength g) ≤ ∑' k, a k := by
  rw [← tsum_fiberwise _ P.wordLength]
  refine tsum_le_tsum fun k ↦ ?_
  have hS : ∀ g : P.wordLength ⁻¹' {k}, P.wordLength g = k := fun g ↦ g.property
  simp only [hS, ENNReal.tsum_set_const]
  -- The sphere of radius `k` lies in the ball of radius `k`, which has `growth k ≥ 1` elements.
  have hfin := P.finite_setOf_wordLength_le k
  have hsub : P.wordLength ⁻¹' {k} ⊆ {g : G | P.wordLength g ≤ k} := fun g hg ↦ le_of_eq hg
  have hcard : (P.wordLength ⁻¹' {k}).encard ≤ P.growth k := by
    rw [growth_def, hfin.cast_ncard_eq]
    exact Set.encard_le_encard hsub
  have hpos : (P.growth k : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 (P.one_le_growth k))
  calc ((P.wordLength ⁻¹' {k}).encard : ℝ≥0∞) * (a k / P.growth k)
      ≤ (P.growth k : ℝ≥0∞) * (a k / P.growth k) := by gcongr; exact_mod_cast hcard
    _ = a k := ENNReal.mul_div_cancel hpos (ENNReal.natCast_ne_top _)

/-- **Entropy bound by word length and ball counting.** For weights `a k` on the radii with total
mass at most one, the entropy of a probability measure `μ` on `G` is at most the mean of
`-log a (|g|) + log |B(|g|)|`: an element is described by its length, at cost `-log a (|g|)`, and
by its position in the ball of that radius. -/
@[to_additive /-- **Entropy bound by word length and ball counting.** For weights `a k` on the
radii with total mass at most one, the entropy of a probability measure `μ` on an additive group
`G` is at most the mean of `-log a (|g|) + log |B(|g|)|`: an element is described by its length,
at cost `-log a (|g|)`, and by its position in the ball of that radius. -/]
theorem countablePartitionEntropy_le_lintegral_atomInformation_add_log_growth
    [MeasurableSpace G] [MeasurableSingletonClass G] (μ : Measure G)
    [IsZeroOrProbabilityMeasure μ] {a : ℕ → ℝ≥0∞} (ha : ∑' k, a k ≤ 1) :
    countablePartitionEntropy μ id ≤ ∫⁻ g, atomInformation (a (P.wordLength g)) +
      ENNReal.ofReal (Real.log (P.growth (P.wordLength g))) ∂μ := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | _
  · simp [countablePartitionEntropy_zero_measure]
  have : IsMulFG G := P.fg
  have : Countable G := IsMulFG.countable G
  refine (countablePartitionEntropy_le_lintegral_atomInformation measurable_id
    ((P.tsum_div_growth_le).trans ha)).trans (le_of_eq (lintegral_congr fun g ↦ ?_))
  -- Split the information of the weight into those of `a (|g|)` and of `1 / |B(|g|)|`.
  have hN : (1 : ℝ) ≤ P.growth (P.wordLength g) := by exact_mod_cast P.one_le_growth _
  have hNinv : ((P.growth (P.wordLength g) : ℝ≥0∞))⁻¹ ≤ 1 :=
    ENNReal.inv_le_one.2 (by exact_mod_cast P.one_le_growth _)
  rw [id, div_eq_mul_inv, atomInformation_mul ((le_tsum _ _).trans ha) hNinv,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (by linarith),
    atomInformation_ofReal_of_pos (by positivity), Real.log_inv, neg_neg]

omit [Finite ι] in
/-- The cost of describing an element of length `k` with the geometric weights `(1 - r) r ^ k`,
`r = exp (-δ)`, when `log |B(k)| ≤ (v + δ) k + C₀` for every `k`: it is at most
`(v + 2 δ) k + (-log (1 - r) + C₀)`. -/
@[to_additive]
private theorem atomInformation_geometric_add_log_growth_le {δ C₀ : ℝ} (hδ : 0 < δ)
    (hC₀ : ∀ n : ℕ, Real.log (P.growth n) ≤ (P.growthExponent + δ) * n + C₀) (k : ℕ) :
    atomInformation ((1 - ENNReal.ofReal (Real.exp (-δ))) * ENNReal.ofReal (Real.exp (-δ)) ^ k) +
        ENNReal.ofReal (Real.log (P.growth k)) ≤
      ENNReal.ofReal (P.growthExponent + 2 * δ) * k +
        (atomInformation (1 - ENNReal.ofReal (Real.exp (-δ))) + ENNReal.ofReal C₀) := by
  set r : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-δ))
  have hv := P.growthExponent_nonneg
  have hr1 : r ≤ 1 := ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (by linarith))
  have hinfo : atomInformation r = ENNReal.ofReal δ := by
    rw [atomInformation_ofReal_of_pos (Real.exp_pos _), Real.log_exp, neg_neg]
  rw [atomInformation_mul tsub_le_self (pow_le_one₀ zero_le hr1), atomInformation_pow, hinfo]
  have hlog : ENNReal.ofReal (Real.log (P.growth k)) ≤
      ENNReal.ofReal (P.growthExponent + δ) * k + ENNReal.ofReal C₀ := by
    refine (ENNReal.ofReal_le_ofReal (hC₀ k)).trans (ENNReal.ofReal_add_le.trans ?_)
    rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_natCast]
  have hsplit : ENNReal.ofReal (P.growthExponent + 2 * δ) * k =
      ENNReal.ofReal δ * k + ENNReal.ofReal (P.growthExponent + δ) * k := by
    rw [← add_mul, ← ENNReal.ofReal_add hδ.le (by linarith)]
    ring_nf
  calc atomInformation (1 - r) + ENNReal.ofReal δ * k + ENNReal.ofReal (Real.log (P.growth k))
      ≤ atomInformation (1 - r) + ENNReal.ofReal δ * k +
          (ENNReal.ofReal (P.growthExponent + δ) * k + ENNReal.ofReal C₀) := by gcongr
    _ = ENNReal.ofReal (P.growthExponent + 2 * δ) * k +
          (atomInformation (1 - r) + ENNReal.ofReal C₀) := by rw [hsplit]; ring

/-- **Entropy and mean word length.** For a finite generating family with growth exponent `v` and
every `ε > 0`, there is a constant `C` such that every probability measure `μ` on `G` has entropy
`H(μ) ≤ (v + ε) ∫ |g| dμ + C`. -/
@[to_additive exists_countablePartitionEntropy_le_mul_lintegral_wordLength_add
/-- **Entropy and mean word length.** For a finite additive generating family with growth
exponent `v` and every `ε > 0`, there is a constant `C` such that every probability measure `μ` on
`G` has entropy `H(μ) ≤ (v + ε) ∫ |g| dμ + C`. -/]
theorem exists_countablePartitionEntropy_le_mul_lintegral_wordLength_add
    [MeasurableSpace G] [MeasurableSingletonClass G] {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0, ∀ (μ : Measure G) [IsZeroOrProbabilityMeasure μ],
      countablePartitionEntropy μ id ≤
        ENNReal.ofReal (P.growthExponent + ε) * ∫⁻ g, (P.wordLength g : ℝ≥0∞) ∂μ + C := by
  have : IsMulFG G := P.fg
  have : Countable G := IsMulFG.countable G
  obtain ⟨C₀, hC₀⟩ := P.exists_log_growth_le_mul_add (half_pos hε)
  -- Geometric weights `(1 - r) r ^ k` on the radii, with `-log r = ε / 2`.
  set r : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(ε / 2)))
  have hr0 : 1 - r ≠ 0 := by
    refine (tsub_pos_of_lt ?_).ne'
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (Real.exp_lt_one_iff.2 (by linarith))
  have hsum : ∑' k, (1 - r) * r ^ k ≤ 1 := by
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
      ENNReal.mul_inv_cancel hr0 (ENNReal.sub_ne_top ENNReal.one_ne_top)]
  refine ⟨(atomInformation (1 - r) + ENNReal.ofReal C₀).toNNReal, fun μ _ ↦ ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.add_ne_top.2
    ⟨mt atomInformation_eq_top_iff.1 hr0, ENNReal.ofReal_ne_top⟩)]
  refine (P.countablePartitionEntropy_le_lintegral_atomInformation_add_log_growth μ hsum).trans
    ((lintegral_mono fun g ↦
      P.atomInformation_geometric_add_log_growth_le (half_pos hε) hC₀ (P.wordLength g)).trans ?_)
  rw [mul_div_cancel₀ ε two_ne_zero, lintegral_add_right _ measurable_const,
    lintegral_const_mul _ (measurable_of_countable _), lintegral_const]
  gcongr
  exact mul_le_of_le_one_right' prob_le_one

/-- **Finite first moment gives finite entropy.** For a finite generating family, a probability
measure on `G` whose word length is integrable has finite entropy. -/
@[to_additive /-- **Finite first moment gives finite entropy.** For a finite additive generating
family, a probability measure on `G` whose word length is integrable has finite entropy. -/]
theorem countablePartitionEntropy_ne_top_of_integrable_wordLength
    [MeasurableSpace G] [MeasurableSingletonClass G] (μ : Measure G)
    [IsZeroOrProbabilityMeasure μ] (hint : Integrable (fun g ↦ (P.wordLength g : ℝ)) μ) :
    countablePartitionEntropy μ id ≠ ∞ := by
  obtain ⟨C, hC⟩ := P.exists_countablePartitionEntropy_le_mul_lintegral_wordLength_add one_pos
  have hfin : ∫⁻ g, (P.wordLength g : ℝ≥0∞) ∂μ ≠ ∞ := by
    simpa only [ENNReal.ofReal_natCast] using hint.lintegral_lt_top.ne
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin,
    ENNReal.coe_ne_top⟩) (hC μ)

end Group.Generators
