/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.WeakConvergence
public import TauCeti.Probability.GaltonWatson.KestenTree.Basic
import TauCeti.MeasureTheory.Measure.Dirac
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
  have hs (n : ℕ) := iterate_pgf_zero_mem_Icc ν n
  -- Read the conditioned cylinder probabilities through the real survival probabilities.
  refine (tendsto_add_atTop_iff_nat h).1 ?_
  -- The complement of the survival probability is the extinction probability.
  have hcompl (n : ℕ) :
      1 - ENNReal.ofReal (1 - (pgf id ν)^[n] 0) = ENNReal.ofReal ((pgf id ν)^[n] 0) := by
    rw [ENNReal.ofReal_sub _ (hs n).1, ENNReal.ofReal_one,
      ENNReal.sub_sub_cancel ENNReal.one_ne_top (ENNReal.ofReal_le_one.2 (hs n).2)]
  have hform (n : ℕ) : (bgwLaw ν)[{T : LocallyFiniteTree | T.truncate h = t} |
      {T : LocallyFiniteTree | T.generationSize (n + h) ≠ 0}] =
      bgwLaw ν {T : LocallyFiniteTree | T.truncate h = t} * ENNReal.ofReal
        ((1 - ((pgf id ν)^[n] 0) ^ t.generationSize h) / (1 - (pgf id ν)^[h + n] 0)) := by
    rw [add_comm n h, cond_generationSize_ne_zero_bgwLaw_truncate,
      bgwLaw_setOf_generationSize_ne_zero, bgwLaw_setOf_generationSize_ne_zero, hcompl]
    simp [mul_div_assoc, ENNReal.ofReal_div_of_pos (one_sub_iterate_pgf_zero_pos hm0 (h + n)),
      ENNReal.ofReal_sub _ (pow_nonneg (hs n).1 _), ENNReal.ofReal_pow (hs n).1]
  have hlim : ENNReal.ofReal (t.generationSize h * ((offspringMean ν).toReal ^ h)⁻¹) =
      t.generationSize h / offspringMean ν ^ h := by
    have hpos : 0 < (offspringMean ν).toReal ^ h := pow_pos (ENNReal.toReal_pos hm0 hm_top) h
    simp [ENNReal.ofReal_mul, ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_pow, hm_top,
      div_eq_mul_inv]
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
