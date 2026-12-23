/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.WeakConvergence
public import TauCeti.Probability.GaltonWatson.KestenTree
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.GaltonWatson.GenerationSize
import TauCeti.Probability.GaltonWatson.SubtreeIndependence
import TauCeti.Probability.GaltonWatson.Survival.Ratio

/-!
# Kesten's theorem: the BGW tree conditioned to survive

Let `ν` be an offspring law of mean `m ≤ 1`, and let `T` be the
Bienaymé–Galton–Watson (BGW) tree of law `MeasureTheory.Measure.bgwLaw ν`. Conditioned on
reaching generation `n`, that is on `{Z_n ≠ 0}`, the tree converges in distribution, for the local
topology, to Kesten's tree `MeasureTheory.Measure.kestenLaw ν` as `n → ∞`. No moment beyond the
mean is assumed.

The proof goes through the truncation cylinders. Let `m > 0` and write `q n = P(Z_n > 0)`, which
is then positive. By the branching property at generation `h`, for a finite tree `t` with `Z_h(t)`
vertices at depth `h`,
`P(truncate h T = t | Z_{h+n} ≠ 0) = P(truncate h T = t) (1 - (1 - q n)^{Z_h(t)}) / q (h + n)`.
Unless `ν` is the point mass at `1`, the tree dies out almost surely and `q n → 0`, so that
`(1 - (1 - q n)^z) / q n → z`; and `q n / q (h + n) → m^(-h)`. The limit
`Z_h(t) m^(-h) P(truncate h T = t)` is the probability of the same cylinder under Kesten's tree,
and convergence of every cylinder probability is convergence in distribution. For the point mass
at `1` both trees are the ray and the conditioning event is almost sure. For `m = 0` the statements
hold through junk values: generation `n ≥ 1` is empty, so the conditioned laws are eventually the
zero measure, and so is `kestenLaw ν`.

The hypothesis `m ≤ 1` cannot be dropped: for the supercritical law `½ δ_1 + ½ δ_2` the tree never
dies out, so the conditioned law is the BGW law itself, whose root has one child with probability
`1/2`, while the root of Kesten's tree has one child with probability `1/3`.

## Main statements

* `MeasureTheory.Measure.tendsto_cond_generationSize_ne_zero_bgwLaw_truncate`: the cylinder form,
  `P(truncate h T = t | Z_n ≠ 0) → P(truncate h T* = t)`, with `T*` Kesten's tree.
* `MeasureTheory.Measure.cond_generationSize_ne_zero_bgwLaw_eq_self`: if no individual is
  childless, conditioning on `{Z_n ≠ 0}` does not change the BGW law.
* `MeasureTheory.Measure.tendsto_integral_cond_survival`: **Kesten's theorem**, the convergence in
  distribution of the BGW tree conditioned on `{Z_n ≠ 0}` to Kesten's tree, for critical and
  subcritical offspring laws.

## References

* H. Kesten, *Subdiffusive behavior of random walk on a random cluster*, Ann. Inst. H. Poincaré
  Probab. Statist. 22 (1986), 425–487, (1.13) and Lemma (1.14) with (1.15), pp. 429–430.
* R. Abraham, J.-F. Delmas, *An introduction to Galton–Watson trees and their local limits*,
  arXiv:1506.05571, §3.1, Theorem 3.1, p. 15, and its proof in §3.3.1, pp. 20–21.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Topology BoundedContinuousFunction

namespace MeasureTheory.Measure

open TauCeti TauCeti.LocallyFiniteTree

variable {ν : Measure ℕ} [IsProbabilityMeasure ν]

/-- The BGW tree reaches generation `n` with probability `1 - f^[n] 0`, where `f` is the generating
function of the offspring law. -/
private theorem bgwLaw_setOf_generationSize_ne_zero (n : ℕ) :
    bgwLaw ν {T : LocallyFiniteTree | T.generationSize n ≠ 0} =
      ENNReal.ofReal (1 - (pgf id ν)^[n] 0) := by
  simpa only [Nat.pos_iff_ne_zero] using (isGaltonWatson_generationSize ν).measure_pos n

/-- If no individual is childless, the BGW tree reaches every generation, so conditioning it to
reach generation `n` does not change its law. -/
theorem cond_generationSize_ne_zero_bgwLaw_eq_self (h0 : ν {0} = 0) (n : ℕ) :
    (bgwLaw ν)[|{T : LocallyFiniteTree | T.generationSize n ≠ 0}] = bgwLaw ν := by
  have hf : pgf id ν 0 = 0 := by simp [pgf_zero, measureReal_def, h0]
  have hS : bgwLaw ν {T : LocallyFiniteTree | T.generationSize n ≠ 0} = 1 := by
    simp [bgwLaw_setOf_generationSize_ne_zero, Function.iterate_fixed hf]
  have hae : {T : LocallyFiniteTree | T.generationSize n ≠ 0} =ᵐ[bgwLaw ν] Set.univ :=
    ae_eq_univ.2 ((prob_compl_eq_zero_iff
      (measurable_generationSize n (measurableSet_singleton 0)).compl).2 hS)
  rw [cond_congr_ae hae, cond_univ]

/-- When the offspring mean is `0`, no individual has children, every generation `n ≥ 1` is empty,
and conditioning on reaching it gives the zero measure, which is also `kestenLaw ν`. -/
private theorem cond_generationSize_ne_zero_bgwLaw_eq_zero (hm0 : offspringMean ν = 0) {n : ℕ}
    (hn : n ≠ 0) : (bgwLaw ν)[|{T : LocallyFiniteTree | T.generationSize n ≠ 0}] = 0 := by
  have hf : pgf id ν = fun _ ↦ 1 := by
    rw [eq_dirac_zero_of_offspringMean_eq_zero hm0]
    funext z
    simp
  refine cond_eq_zero_of_meas_eq_zero ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [bgwLaw_setOf_generationSize_ne_zero, Function.iterate_succ_apply', hf]
  simp

/-- The analytic step of Kesten's theorem. Let `s n = f^[n] 0` be the probability that generation
`n` is empty. For an offspring law of mean `0 < m ≤ 1` other than the point mass at `1`,
`(1 - s n ^ z) / (1 - s (h + n)) → z m^(-h)`: since `s n → 1`, the numerator is `(1 - s n) z` to
first order, and `(1 - s n) / (1 - s (h + n)) → m^(-h)`. -/
private theorem tendsto_one_sub_iterate_pgf_zero_pow_div (hm0 : offspringMean ν ≠ 0)
    (hm : offspringMean ν ≤ 1) (h1 : ν {1} ≠ 1) (h z : ℕ) :
    Tendsto (fun n ↦ (1 - ((pgf id ν)^[n] 0) ^ z) / (1 - (pgf id ν)^[h + n] 0)) atTop
      (𝓝 (z * ((offspringMean ν).toReal ^ h)⁻¹)) := by
  have hs : Tendsto (fun n ↦ (pgf id ν)^[n] 0) atTop (𝓝 1) :=
    tendsto_nhds_of_tendsto_nhdsWithin (tendsto_iterate_pgf_zero_nhdsLT_one hm0 hm h1)
  have hratio : Tendsto (fun n ↦ (1 - (pgf id ν)^[n] 0) / (1 - (pgf id ν)^[h + n] 0)) atTop
      (𝓝 ((offspringMean ν).toReal ^ h)⁻¹) := by
    have hpos : (offspringMean ν).toReal ^ h ≠ 0 := pow_ne_zero h
      (ENNReal.toReal_pos hm0 (ne_top_of_le_ne_top ENNReal.one_ne_top hm)).ne'
    simpa [inv_div, add_comm h] using
      (tendsto_one_sub_iterate_pgf_zero_add_div hm0 hm h).inv₀ hpos
  -- `1 - s^z = (1 - s) ∑_{i < z} s^i`, and each `s n ^ i` tends to `1`.
  have hsum : Tendsto (fun n ↦ ∑ i ∈ Finset.range z, ((pgf id ν)^[n] 0) ^ i) atTop (𝓝 z) := by
    simpa using tendsto_finsetSum (Finset.range z) fun i _ ↦ hs.pow i
  exact (hsum.mul hratio).congr fun n ↦ by rw [← mul_div_assoc, geom_sum_mul_neg]

/-- **Kesten's theorem, cylinder form** (Kesten, (1.13) and Lemma (1.14)). For an offspring law of
mean `m ≤ 1`, the probability that the BGW tree truncated at height `h` is `t`, given that
generation `n` is not empty, tends as `n → ∞` to the probability that Kesten's tree truncated at
height `h` is `t`, which is `Z_h(t) m^(-h) P(truncate h T = t)` when `m > 0`. When `m = 0`, both
sides are eventually `0`: generation `n ≥ 1` is empty and `kestenLaw ν` is the zero measure. -/
theorem tendsto_cond_generationSize_ne_zero_bgwLaw_truncate (hm : offspringMean ν ≤ 1) (h : ℕ)
    (t : PlaneTree Unit) :
    Tendsto (fun n : ℕ ↦ (bgwLaw ν)[{T : LocallyFiniteTree | T.truncate h = t} |
        {T : LocallyFiniteTree | T.generationSize n ≠ 0}]) atTop
      (𝓝 (kestenLaw ν {T : LocallyFiniteTree | T.truncate h = t})) := by
  by_cases hm0 : offspringMean ν = 0
  · rw [kestenLaw_eq_zero_iff.2 (.inl hm0)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    simp [cond_generationSize_ne_zero_bgwLaw_eq_zero hm0 hn]
  by_cases h1 : ν {1} = 1
  · -- For the point mass at `1`, both trees are the ray, and the conditioning is trivial.
    have hν := eq_dirac_of_measure_singleton_eq_one h1
    simp only [cond_generationSize_ne_zero_bgwLaw_eq_self (by simp [hν] : ν {0} = 0)]
    rw [hν, bgwLaw_dirac, kestenLaw_dirac one_ne_zero]
    exact tendsto_const_nhds
  have hm_top : offspringMean ν ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hm
  set s : ℕ → ℝ := fun n ↦ (pgf id ν)^[n] 0
  have hs0 (n : ℕ) : 0 ≤ s n := (iterate_pgf_zero_mem_Icc ν n).1
  have hs1 (n : ℕ) : s n ≤ 1 := (iterate_pgf_zero_mem_Icc ν n).2
  -- Read the conditioned cylinder probabilities through the real survival probabilities.
  refine (tendsto_add_atTop_iff_nat h).1 ?_
  have hform (n : ℕ) : (bgwLaw ν)[{T : LocallyFiniteTree | T.truncate h = t} |
      {T : LocallyFiniteTree | T.generationSize (n + h) ≠ 0}] =
      bgwLaw ν {T : LocallyFiniteTree | T.truncate h = t} *
        ENNReal.ofReal ((1 - s n ^ t.generationSize h) / (1 - s (h + n))) := by
    rw [add_comm n h, cond_generationSize_ne_zero_bgwLaw_truncate,
      bgwLaw_setOf_generationSize_ne_zero, bgwLaw_setOf_generationSize_ne_zero, mul_div_assoc,
      ENNReal.ofReal_div_of_pos (one_sub_iterate_pgf_zero_pos hm0 (h + n)),
      ENNReal.ofReal_sub _ (pow_nonneg (hs0 n) _), ENNReal.ofReal_one, ENNReal.ofReal_pow (hs0 n),
      ENNReal.ofReal_sub _ (hs0 n), ENNReal.ofReal_one,
      ENNReal.sub_sub_cancel ENNReal.one_ne_top (ENNReal.ofReal_le_one.2 (hs1 n))]
  have hlim : ENNReal.ofReal (t.generationSize h * ((offspringMean ν).toReal ^ h)⁻¹) =
      t.generationSize h / offspringMean ν ^ h := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_inv_of_pos (pow_pos (ENNReal.toReal_pos hm0 hm_top) h),
      ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hm_top, div_eq_mul_inv]
  simp_rw [hform, kestenLaw_truncate hm0 hm_top, ← hlim, mul_comm _ (bgwLaw ν _)]
  exact ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal
    (tendsto_one_sub_iterate_pgf_zero_pow_div hm0 hm h1 h _)) (.inr (measure_ne_top _ _))

/-- **Kesten's theorem** (Kesten, Lemma (1.14); Abraham–Delmas, Theorem 3.1). For an offspring law
of mean `m ≤ 1`, the BGW tree conditioned on reaching generation `n` converges in distribution, for
the local topology, to Kesten's tree as `n → ∞`. No moment beyond the mean is assumed. This covers
critical laws, including the point mass at `1` for which both trees are the ray, and subcritical
laws. For `m = 0` the statement holds through junk values: the conditioned laws are eventually `0`,
and so is `kestenLaw ν`. -/
theorem tendsto_integral_cond_survival (hm : offspringMean ν ≤ 1) (g : LocallyFiniteTree →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦
        ∫ T, g T ∂((bgwLaw ν)[|{T : LocallyFiniteTree | T.generationSize n ≠ 0}])) atTop
      (𝓝 (∫ T, g T ∂(kestenLaw ν))) := by
  by_cases hm0 : offspringMean ν = 0
  · rw [kestenLaw_eq_zero_iff.2 (.inl hm0), integral_zero_measure]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    rw [cond_generationSize_ne_zero_bgwLaw_eq_zero hm0 hn, integral_zero_measure]
  have : ∀ n : ℕ,
      IsProbabilityMeasure ((bgwLaw ν)[|{T : LocallyFiniteTree | T.generationSize n ≠ 0}]) :=
    fun n ↦ cond_isProbabilityMeasure <| by
      rw [bgwLaw_setOf_generationSize_ne_zero]
      exact (ENNReal.ofReal_pos.2 (one_sub_iterate_pgf_zero_pos hm0 n)).ne'
  have := isProbabilityMeasure_kestenLaw_iff.2
    ⟨hm0, ne_top_of_le_ne_top ENNReal.one_ne_top hm⟩
  revert g
  rw [tendsto_integral_iff_truncate]
  intro h t
  exact tendsto_cond_generationSize_ne_zero_bgwLaw_truncate hm h t

end MeasureTheory.Measure
