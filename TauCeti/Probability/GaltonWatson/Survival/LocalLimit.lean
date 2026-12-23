/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.KestenTree
import TauCeti.Analysis.SpecificLimits.OneSubPow
import TauCeti.Combinatorics.Tree.Plane.WeakConvergence
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.GaltonWatson.GenerationSize
import TauCeti.Probability.GaltonWatson.SubtreeIndependence
import TauCeti.Probability.GaltonWatson.Survival.Ratio

/-!
# Kesten's theorem: the local limit of a tree conditioned to survive

Let `ν` be an offspring law on `ℕ` with mean `m ≤ 1`, and let `T` be the Bienaymé–Galton–Watson
(BGW) tree of law `MeasureTheory.Measure.bgwLaw ν`, with `Z n` vertices at depth `n`. This file
proves that `T` conditioned on `Z n ≠ 0` converges in distribution, for the local topology, to
Kesten's tree, of law `MeasureTheory.Measure.kestenLaw ν`, as `n → ∞`. No moment of `ν` beyond the
mean is assumed.

The law of the truncation of `T` at height `h` given survival up to generation `n + h` is explicit
in terms of the survival probabilities `q n = P(Z n ≠ 0)`. It converges because, for `0 < m ≤ 1`
and `ν ≠ δ₁`, one has `q n → 0` and `q n / q (n + h) → m ^ (-h)`.

Two laws with `m ≤ 1` are degenerate. For `ν = δ₁` the tree is an infinite path, conditioning has no
effect, and Kesten's tree is the same path. For `ν = δ₀`, the only law with `m = 0`, the tree has
one vertex: conditioning on `Z n ≠ 0` gives the zero measure for `n ≠ 0`, `kestenLaw ν` is the zero
measure, and the statements hold with limit `0`.

The hypothesis `m ≤ 1` cannot be dropped: for `ν = ½ δ₁ + ½ δ₂` the tree always survives, so
conditioning has no effect, while Kesten's tree has another law.

## Main statements

* `MeasureTheory.Measure.tendsto_integral_cond_survival`: **Kesten's theorem**, for critical and
  subcritical offspring laws.
* `MeasureTheory.Measure.tendsto_cond_generationSize_ne_zero_bgwLaw_truncate`: the convergence of
  the law of each truncation, which is the form in which Kesten states it for critical laws.
* `MeasureTheory.Measure.cond_generationSize_ne_zero_bgwLaw_eq_self`: conditioning on survival has
  no effect when every individual has a child.

## References

* H. Kesten, *Subdiffusive behavior of random walk on a random cluster*, Ann. Inst. H. Poincaré
  Probab. Statist. 22 (1986), 425–487, (1.13), p. 429, and Lemma (1.14), p. 430.
* R. Abraham, J.-F. Delmas, *An introduction to Bienaymé–Galton–Watson trees and their local
  limits*, arXiv:1506.05571v3, Theorem 3.1, p. 15.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.LocallyFiniteTree TauCeti.Probability
open scoped BoundedContinuousFunction ENNReal Topology

namespace MeasureTheory.Measure

variable {ν : Measure ℕ} [IsProbabilityMeasure ν]

/-- If every individual has at least one child, the BGW tree survives almost surely, and
conditioning on survival has no effect. -/
theorem cond_generationSize_ne_zero_bgwLaw_eq_self (h0 : ν {0} = 0) (n : ℕ) :
    (bgwLaw ν)[|{T : LocallyFiniteTree | T.generationSize n ≠ 0}] = bgwLaw ν := by
  have hpgf : pgf id ν 0 = 0 := by simp [pgf_zero, measureReal_def, h0]
  have h : (bgwLaw ν).real {T : LocallyFiniteTree | T.generationSize n = 0} = 0 := by
    rw [(isGaltonWatson_generationSize ν).measureReal_eq_zero, Function.iterate_fixed hpgf]
  have hae : {T : LocallyFiniteTree | T.generationSize n ≠ 0} =ᵐ[bgwLaw ν] Set.univ :=
    eventuallyEqSet_univ.2 (measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 h))
  rw [cond_congr_ae hae, cond_univ]

/-- With offspring mean zero, the BGW tree conditioned to survive has the zero measure as its law
from generation `1` on, like Kesten's tree. -/
private theorem eventually_cond_generationSize_ne_zero_bgwLaw_eq_kestenLaw
    (hm : offspringMean ν = 0) :
    ∀ᶠ n in atTop,
      (bgwLaw ν)[|{T : LocallyFiniteTree | T.generationSize n ≠ 0}] = kestenLaw ν := by
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [kestenLaw_eq_zero_iff.2 (.inl hm), cond_eq_zero_of_meas_eq_zero
    ((bgwLaw_generationSize_ne_zero_eq_zero_iff ν).2 ⟨hn, hm⟩)]

/-- **Kesten's theorem on truncations** (Kesten, Lemma (1.14), for critical laws; Abraham–Delmas,
Theorem 3.1, for critical and subcritical laws). If the offspring mean `m` is at most `1`, the
probability that the BGW tree has truncation `t` at height `h`, given that generation `n` is not
empty, converges as `n → ∞` to the probability that Kesten's tree has this truncation. When `m ≠ 0`,
the limit is `Z_h(t) m ^ (-h) P(truncate h T = t)` by `MeasureTheory.Measure.kestenLaw_truncate`,
where `Z_h(t)` is the number of vertices of `t` at depth `h`. -/
theorem tendsto_cond_generationSize_ne_zero_bgwLaw_truncate (hm : offspringMean ν ≤ 1) (h : ℕ)
    (t : PlaneTree Unit) :
    Tendsto (fun n ↦ (bgwLaw ν)[{T : LocallyFiniteTree | T.truncate h = t} |
      {T : LocallyFiniteTree | T.generationSize n ≠ 0}]) atTop
      (𝓝 (kestenLaw ν {T : LocallyFiniteTree | T.truncate h = t})) := by
  by_cases hm0 : offspringMean ν = 0
  · exact tendsto_nhds_of_eventually_eq
      ((eventually_cond_generationSize_ne_zero_bgwLaw_eq_kestenLaw hm0).mono fun n hn ↦ by rw [hn])
  by_cases h1 : ν {1} = 1
  · obtain rfl := eq_dirac_of_measure_singleton_eq_one h1
    simp_rw [cond_generationSize_ne_zero_bgwLaw_eq_self (ν := dirac 1) (by simp)]
    rw [kestenLaw_dirac one_ne_zero, bgwLaw_dirac]
    exact tendsto_const_nhds
  let q (n : ℕ) : ℝ≥0∞ := bgwLaw ν {T : LocallyFiniteTree | T.generationSize n ≠ 0}
  have hZ := isGaltonWatson_generationSize ν
  have hq (n : ℕ) : bgwLaw ν {T : LocallyFiniteTree | 0 < T.generationSize n} = q n := by
    simp only [q, Nat.pos_iff_ne_zero]
  have hq0 (n : ℕ) : q n ≠ 0 := by simp [q, bgwLaw_generationSize_ne_zero_eq_zero_iff, hm0]
  have hlim : Tendsto q atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall hq0⟩
    simpa [hq, extinctionProb_eq_one_iff.2 ⟨hm, h1⟩] using hZ.tendsto_measure_pos
  have hratio : Tendsto (fun n ↦ q n / q (n + h)) atTop (𝓝 (offspringMean ν ^ h)⁻¹) := by
    simpa only [hq] using hZ.tendsto_measure_pos_div_add hm0 hm h
  have hcopies : Tendsto (fun n ↦ (1 - (1 - q n) ^ t.generationSize h) / q n) atTop
      (𝓝 (t.generationSize h)) :=
    (ENNReal.tendsto_one_sub_one_sub_pow_div (t.generationSize h)).comp hlim
  have hprod : Tendsto (fun n ↦ (1 - (1 - q n) ^ t.generationSize h) / q n * (q n / q (n + h)) *
        bgwLaw ν {T : LocallyFiniteTree | T.truncate h = t}) atTop
      (𝓝 (t.generationSize h / offspringMean ν ^ h *
        bgwLaw ν {T : LocallyFiniteTree | T.truncate h = t})) :=
    ENNReal.Tendsto.mul_const
      (ENNReal.Tendsto.mul hcopies (.inr (by simp [hm0])) hratio (.inr (by simp)))
      (.inr (measure_ne_top _ _))
  have hcond (n : ℕ) :
      (bgwLaw ν)[{T : LocallyFiniteTree | T.truncate h = t} |
          {T : LocallyFiniteTree | T.generationSize (n + h) ≠ 0}] =
        (1 - (1 - q n) ^ t.generationSize h) / q n * (q n / q (n + h)) *
          bgwLaw ν {T : LocallyFiniteTree | T.truncate h = t} := by
    rw [ENNReal.div_mul_div_cancel (hq0 n) (measure_ne_top _ _), Nat.add_comm n h,
      cond_generationSize_ne_zero_bgwLaw_truncate, mul_comm (bgwLaw ν _),
      ENNReal.mul_div_right_comm]
  rw [← tendsto_add_atTop_iff_nat h, kestenLaw_truncate hm0 (hm.trans_lt ENNReal.one_lt_top).ne]
  simpa only [hcond] using hprod

/-- **Kesten's theorem** (Kesten, Lemma (1.14), for critical laws; Abraham–Delmas, Theorem 3.1, for
critical and subcritical laws). If the offspring mean is at most `1`, the BGW tree conditioned on
having a nonempty generation `n` converges in distribution, for the local topology, to Kesten's
tree as `n → ∞`.

No moment beyond the mean is assumed. The degenerate laws are included: for `ν = δ₁` all the laws
are that of the infinite path, and for `ν = δ₀` the conditioned laws with `n ≠ 0` and `kestenLaw ν`
are the zero measure. -/
theorem tendsto_integral_cond_survival (hm : offspringMean ν ≤ 1) (g : LocallyFiniteTree →ᵇ ℝ) :
    Tendsto (fun n ↦ ∫ T, g T ∂(bgwLaw ν)[|{T : LocallyFiniteTree | T.generationSize n ≠ 0}])
      atTop (𝓝 (∫ T, g T ∂kestenLaw ν)) := by
  by_cases hm0 : offspringMean ν = 0
  · exact tendsto_nhds_of_eventually_eq
      ((eventually_cond_generationSize_ne_zero_bgwLaw_eq_kestenLaw hm0).mono fun n hn ↦ by rw [hn])
  have (n : ℕ) :
      IsProbabilityMeasure (bgwLaw ν)[|{T : LocallyFiniteTree | T.generationSize n ≠ 0}] :=
    cond_isProbabilityMeasure (by simp [bgwLaw_generationSize_ne_zero_eq_zero_iff, hm0])
  have := isProbabilityMeasure_kestenLaw_iff.2 ⟨hm0, (hm.trans_lt ENNReal.one_lt_top).ne⟩
  exact (tendsto_integral_iff_truncate _ _).2
    (tendsto_cond_generationSize_ne_zero_bgwLaw_truncate hm) g

end MeasureTheory.Measure
