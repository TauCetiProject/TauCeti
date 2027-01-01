/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Probability.Distributions.Gaussian.Decomposition
import TauCeti.Probability.Distributions.Gaussian.Support
import TauCeti.Probability.Distributions.Poisson.Support
import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Probability.Distributions.Uniform.Support

/-!
# Examples for Cramér's decomposition theorem

By Cramér's theorem (`ProbabilityTheory.IndepFun.hasGaussianLaw_left_of_hasGaussianLaw_add`),
an independent summand of a real Gaussian is Gaussian. Its support is therefore either a
singleton or the whole line. This rules out both a Poisson law of positive rate and the
uniform law on a nondegenerate interval.

Independence is essential. On the product of the Rademacher and standard Gaussian laws, the
coordinate variables `ε` and `Z` are independent, but the summands `ε` and `Z - ε` of `Z` are
dependent and neither is Gaussian.
-/

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped NNReal

namespace TauCeti.Examples.GaussianDecomposition

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ}

/-- A Poisson variable of positive rate cannot be an independent summand of a Gaussian. -/
example {r : ℝ≥0} (hr : 0 < r) (hX : HasLaw X Po(ℝ, r) P) (hXY : X ⟂ᵢ[P] Y) :
    ¬ HasGaussianLaw (X + Y) P := by
  intro h
  have hs := (hXY.hasGaussianLaw_left_of_hasGaussianLaw_add hX.aemeasurable h).isGaussian_map
    |>.support_eq_univ_iff
  rw [hX.map_eq, support_map_cast_poissonMeasure, ite_eq_right hr.ne'] at hs
  have hfull := hs.mpr ⟨0, ⟨0, Nat.cast_zero⟩, 1, ⟨1, Nat.cast_one⟩, zero_ne_one⟩
  obtain ⟨n, hn⟩ := range_eq_univ.mp hfull (-1)
  exact (Nat.cast_nonneg n : (0 : ℝ) ≤ n).not_gt (by rw [hn]; norm_num)

/-- A uniform variable on a nondegenerate interval cannot be an independent summand of a
Gaussian. -/
example {a b : ℝ} (hX : HasLaw X (uniformMeasure a b) P) (hXY : X ⟂ᵢ[P] Y) :
    ¬ HasGaussianLaw (X + Y) P := by
  intro h
  have hs := (hXY.hasGaussianLaw_left_of_hasGaussianLaw_add hX.aemeasurable h).isGaussian_map
    |>.support_eq_univ_iff
  have := h.isProbabilityMeasure
  have hab := lt_of_hasLaw_uniformMeasure hX
  rw [hX.map_eq, support_uniformMeasure hab] at hs
  have hfull := hs.mpr ⟨a, left_mem_Icc.mpr hab.le, b, right_mem_Icc.mpr hab.le, hab.ne⟩
  exact not_bddAbove_univ (α := ℝ) (hfull ▸ bddAbove_Icc)

/-- A standard normal sum with two dependent, non-Gaussian summands. The first is a fair
random sign independent of the sum. -/
example :
    let P := rademacherMeasure.prod (gaussianReal 0 1)
    ∃ X Y : ℝ × ℝ → ℝ, Measurable X ∧ Measurable Y ∧
      HasLaw X rademacherMeasure P ∧ HasLaw (X + Y) (gaussianReal 0 1) P ∧
      X ⟂ᵢ[P] (X + Y) ∧ ¬ X ⟂ᵢ[P] Y ∧ ¬ HasGaussianLaw X P ∧ ¬ HasGaussianLaw Y P := by
  intro P
  let ε : ℝ × ℝ → ℝ := Prod.fst
  let Z : ℝ × ℝ → ℝ := Prod.snd
  have hε : HasLaw ε rademacherMeasure P := measurePreserving_fst.hasLaw
  have hZ : HasLaw Z (gaussianReal 0 1) P := measurePreserving_snd.hasLaw
  have hi : ε ⟂ᵢ[P] Z := indepFun_prod measurable_id measurable_id
  have hn : ¬ HasGaussianLaw ε P := by
    intro h
    have hs := h.isGaussian_map.support_eq_univ_iff
    rw [hε.map_eq, support_rademacherMeasure] at hs
    have hfull := hs.mpr (nontrivial_pair (by norm_num))
    have : (0 : ℝ) ∈ ({-1, 1} : Set ℝ) := hfull.symm ▸ mem_univ 0
    norm_num at this
  refine ⟨ε, Z - ε, measurable_fst, measurable_snd.sub measurable_fst, hε, ?_⟩
  rw [add_sub_cancel]
  refine ⟨hZ, hi, fun hind ↦ hn (hind.hasGaussianLaw_left_of_hasGaussianLaw_add
    hε.aemeasurable (by rw [add_sub_cancel]; exact hZ.hasGaussianLaw)), hn, ?_⟩
  intro h
  rw [sub_eq_add_neg] at h
  have hneg := hi.symm.neg_right.hasGaussianLaw_right_of_hasGaussianLaw_add hε.aemeasurable.neg h
  exact hn (by simpa using hneg.neg)

end TauCeti.Examples.GaussianDecomposition
