/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import TauCeti.Probability.Condensation.SwapDrop
import TauCeti.MeasureTheory.Integral.Bochner.Convergence
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# A criterion for deleting the largest letter in total variation

Take a word of `n` independent letters of law `μ` on `ℕ`, conditioned on its sum `s`, and delete its
largest letter with `swapDrop`. This file gives a sufficient condition for the residual word to be
close in total variation to a word of `n - 1` independent letters of law `μ`, with no conditioning
left, and for the largest letter to be unique with probability tending to one.

The condition bears only on the independent word of length `n - 1`: its residual weight
`residualWeight μ s u` must be at least `1 - ε` with probability tending to one, for each `ε > 0`.
No assumption on the tail of `μ` is made. For `0 < n`, the residual weight is exactly the density,
with respect to the law of the independent word, of the law of the residual word on the event of a
unique maximum. So its integral is the conditioned probability of that event, and the measure of
density `min 1 (residualWeight μ s u)` lies below both laws to be compared.

The limits are taken along an arbitrary filter, with the length `n i` and the sum `s i` both
depending on the index and `n i` eventually positive. Taking `n = id` and `atTop` gives a sequence
of sums. A filter on pairs of a length and a sum gives statements that are uniform over a range of
sums.

## Main statements

* `TauCeti.Condensation.map_swapDrop_restrict_sumCond`: for `0 < n`, the law of the residual word on
  the event of a unique maximum has density `residualWeight μ s` with respect to the independent
  word.
* `TauCeti.Condensation.sumCond_real_existsUnique`: for `0 < n`, the conditioned probability that
  the maximum is unique is the integral of the residual weight.
* `TauCeti.Condensation.tvDist_map_swapDrop_sumCond_le`: for `0 < n`, the total variation distance
  between the law of the residual word and the independent word is at most
  `2 * (1 - ∫ u, min 1 (residualWeight μ s u) ∂wordLaw μ (n - 1))`.
* `TauCeti.Condensation.eventually_sumMass_pos_of_tendsto_residualWeight`,
  `TauCeti.Condensation.tendsto_tvDist_map_swapDrop_sumCond`,
  `TauCeti.Condensation.tendsto_sumCond_real_existsUnique`: under the condition above, if `n i` is
  eventually positive, the conditioning event eventually has positive probability, the distance
  tends to zero, and the probability of a unique maximum tends to one.

## References

* I. Armendáriz and M. Loulakis, *Conditional distribution of heavy tailed random variables on
  large deviations of their sum*, arXiv:0912.1516v4 (2011), Theorem 1, pp. 3 and 6-7. The criterion
  isolates the part of their argument that does not depend on the tail of the law of the letters.
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace TauCeti.Condensation

variable {μ : Measure ℕ}

/-! ### The residual weight as a density -/

section SigmaFinite

variable [SigmaFinite μ]

/-- For `0 < n`, the law of the residual word `swapDrop w` on the event that the maximum of `w` is
attained only once, for a word `w` of `n` letters of law `μ` conditioned on the sum `k`, has density
`residualWeight μ k` with respect to `wordLaw μ (n - 1)`. When `sumMass μ n k = 0` both sides are
the zero measure. -/
theorem map_swapDrop_restrict_sumCond {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ((sumCond μ n k).restrict {w | ∃! i, ∀ j, w j ≤ w i}).map swapDrop =
      (wordLaw μ (n - 1)).withDensity fun u ↦ ENNReal.ofReal (residualWeight μ k u) := by
  refine Measure.ext_of_measureReal_singleton fun u ↦ ?_
  have hleft : (((sumCond μ n k).restrict {w | ∃! i, ∀ j, w j ≤ w i}).map swapDrop).real {u} =
      residualWeight μ k u * (wordLaw μ (n - 1)).real {u} := by
    rw [map_measureReal_apply measurable_swapDrop (measurableSet_singleton u),
      measureReal_restrict_apply (measurable_swapDrop (measurableSet_singleton u)),
      Set.preimage_singleton, ← Set.ofPred_and]
    exact sumCond_real_swapDrop_unique hn k u
  have hright : ((wordLaw μ (n - 1)).withDensity
      fun u ↦ ENNReal.ofReal (residualWeight μ k u)).real {u} =
      (wordLaw μ (n - 1)).real {u} * residualWeight μ k u := by
    simp only [TauCeti.MeasureTheory.measureReal_withDensity_ofReal (s := {u})
      (ae_restrict_of_ae (ae_of_all _ fun u ↦ residualWeight_nonneg μ k u))
      (measurableSet_singleton u).nullMeasurableSet (measurable_of_countable _).aemeasurable,
      integral_singleton, smul_eq_mul]
  rw [hleft, hright, mul_comm]

/-- The residual weight is integrable with respect to the law of the independent word. -/
theorem integrable_residualWeight (r k : ℕ) :
    Integrable (fun u : Fin r → ℕ ↦ residualWeight μ k u) (wordLaw μ r) := by
  -- The ascription identifies `r + 1 - 1` with `r`.
  have h : Measure.map swapDrop
      ((sumCond μ (r + 1) k).restrict {w | ∃! i, ∀ j, w j ≤ w i}) =
      (wordLaw μ r).withDensity fun u ↦ ENNReal.ofReal (residualWeight μ k u) :=
    map_swapDrop_restrict_sumCond (Nat.succ_pos r) k
  exact TauCeti.MeasureTheory.integrable_of_eq_withDensity h
    (measurable_of_countable _).aemeasurable (ae_of_all _ fun u ↦ residualWeight_nonneg μ k u)

/-- For `0 < n`, the probability under `sumCond μ n k` that the maximum is attained only once is
the integral of the residual weight with respect to `wordLaw μ (n - 1)`. When `sumMass μ n k = 0`
both sides are `0`. -/
theorem sumCond_real_existsUnique {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (sumCond μ n k).real {w | ∃! i, ∀ j, w j ≤ w i} =
      ∫ u, residualWeight μ k u ∂wordLaw μ (n - 1) := by
  have h := congrArg (fun ν : Measure (Fin (n - 1) → ℕ) ↦ ν.real Set.univ)
    (map_swapDrop_restrict_sumCond (μ := μ) hn k)
  simpa only [map_measureReal_apply measurable_swapDrop MeasurableSet.univ,
    Set.preimage_univ, measureReal_restrict_apply_univ, Measure.restrict_univ,
    TauCeti.MeasureTheory.measureReal_withDensity_ofReal
      (ae_of_all _ fun u ↦ residualWeight_nonneg μ k u) MeasurableSet.univ.nullMeasurableSet
      (measurable_of_countable _).aemeasurable] using h

end SigmaFinite

/-! ### Comparison with the independent word -/

variable [IsProbabilityMeasure μ]

/-- For `0 < n`, the total variation distance between the law of the residual word under
`sumCond μ n k` and the law of `n - 1` independent letters is at most
`2 * (1 - ∫ u, min 1 (residualWeight μ k u) ∂wordLaw μ (n - 1))`. This includes the case
`sumMass μ n k = 0`, where the first law is the zero measure, the distance is `1` and the bound
is `2`. -/
theorem tvDist_map_swapDrop_sumCond_le {n : ℕ} (hn : 0 < n) (k : ℕ) :
    tvDist ((sumCond μ n k).map swapDrop) (wordLaw μ (n - 1)) ≤
      2 * (1 - ∫ u, min 1 (residualWeight μ k u) ∂wordLaw μ (n - 1)) := by
  set P := wordLaw μ (n - 1)
  set g : (Fin (n - 1) → ℕ) → ℝ := fun u ↦ min 1 (residualWeight μ k u)
  set ρ : Measure (Fin (n - 1) → ℕ) := P.withDensity fun u ↦ ENNReal.ofReal (g u)
  have hg_nn : 0 ≤ᵐ[P] g :=
    ae_of_all _ fun u ↦ le_min zero_le_one (residualWeight_nonneg μ k u)
  have hρP : ρ ≤ P := by
    rw [← withDensity_one (μ := P)]
    refine withDensity_mono (ae_of_all _ fun u ↦ ?_)
    simpa only [Pi.one_apply, ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (min_le_left (1 : ℝ) (residualWeight μ k u))
  have hρQ : ρ ≤ (sumCond μ n k).map swapDrop := by
    have h1 : ρ ≤ P.withDensity (fun u ↦ ENNReal.ofReal (residualWeight μ k u)) := by
      refine withDensity_mono (ae_of_all _ fun u ↦ ?_)
      exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
    rw [← map_swapDrop_restrict_sumCond (μ := μ) hn k] at h1
    refine h1.trans (Measure.map_mono Measure.restrict_le_self measurable_swapDrop)
  have hbound := tvDist_le_of_le_of_le hρQ hρP
  have hρreal : ρ.real Set.univ = ∫ u, g u ∂P := by
    simpa using TauCeti.MeasureTheory.measureReal_withDensity_ofReal (s := Set.univ)
      (ae_restrict_of_ae hg_nn) MeasurableSet.univ.nullMeasurableSet
      (measurable_of_countable g).aemeasurable
  have hQmap : ((sumCond μ n k).map swapDrop).real Set.univ ≤ 1 := measureReal_le_one
  rw [hρreal, probReal_univ (μ := P)] at hbound
  linarith

variable {ι : Type*} {l : Filter ι} {n s : ι → ℕ}

/-- Suppose that `n i` is eventually positive and that, for some `c > 0`, the residual weight of an
independent word of length `n i - 1` is at least `c` with probability tending to one. Then the
event that `n i` independent letters have sum `s i` eventually has positive probability. -/
theorem eventually_sumMass_pos_of_tendsto_residualWeight (hn : ∀ᶠ i in l, 0 < n i) {c : ℝ}
    (hc : 0 < c)
    (hw : Tendsto (fun i ↦ (wordLaw μ (n i - 1)).real {u | residualWeight μ (s i) u < c})
      l (𝓝 0)) :
    ∀ᶠ i in l, 0 < sumMass μ (n i) (s i) := by
  filter_upwards [hn, hw.eventually_lt_const one_pos] with i hni hmi
  obtain ⟨u, hu⟩ : ∃ u : Fin (n i - 1) → ℕ, c ≤ residualWeight μ (s i) u := by
    by_contra! hlt
    simp [hlt] at hmi
  simpa only [Nat.sub_add_cancel hni] using
    sumMass_pos_of_residualWeight_pos (hc.trans_le hu)

/-- **Deletion of the largest letter in total variation.** Suppose that `n i` is eventually positive
and that, for each `ε > 0`, the residual weight of an independent word of length `n i - 1` is at
least `1 - ε` with probability tending to one. Then the total variation distance between the law of
the residual word, for `n i` letters conditioned on the sum `s i`, and the law of `n i - 1`
independent letters tends to zero. -/
theorem tendsto_tvDist_map_swapDrop_sumCond (hn : ∀ᶠ i in l, 0 < n i)
    (hw : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦
      (wordLaw μ (n i - 1)).real {u | residualWeight μ (s i) u < 1 - ε}) l (𝓝 0)) :
    Tendsto (fun i ↦ tvDist ((sumCond μ (n i) (s i)).map swapDrop) (wordLaw μ (n i - 1)))
      l (𝓝 0) := by
  have hint (i : ι) :
      Integrable (fun u ↦ min 1 (residualWeight μ (s i) u)) (wordLaw μ (n i - 1)) :=
    (integrable_const 1).inf (integrable_residualWeight (n i - 1) (s i))
  have hlim : Tendsto (fun i ↦ ∫ u, min 1 (residualWeight μ (s i) u) ∂wordLaw μ (n i - 1))
      l (𝓝 1) := by
    refine TauCeti.MeasureTheory.tendsto_integral_of_tendsto_measureReal_lt
      (P := fun i ↦ wordLaw μ (n i - 1))
      (f := fun i u ↦ min 1 (residualWeight μ (s i) u))
      (Eventually.of_forall fun i ↦ ae_of_all _ fun u ↦
        le_min zero_le_one (residualWeight_nonneg μ (s i) u))
      (Eventually.of_forall hint)
      (Eventually.of_forall fun i ↦ ?_) ?_
    · simpa using integral_mono (hint i) (integrable_const (1 : ℝ)) (fun u ↦ min_le_left _ _)
    · intro ε hε
      refine (hw ε hε).congr fun i ↦ ?_
      congr 1
      ext u
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, min_lt_iff,
        or_iff_right (not_lt.2 (by linarith : 1 - ε ≤ 1))]
  have hupper : ∀ᶠ i in l, tvDist ((sumCond μ (n i) (s i)).map swapDrop)
      (wordLaw μ (n i - 1)) ≤
        2 * (1 - ∫ u, min 1 (residualWeight μ (s i) u) ∂wordLaw μ (n i - 1)) := by
    filter_upwards [hn] with i hni
    exact tvDist_map_swapDrop_sumCond_le hni (s i)
  have hbound : Tendsto (fun i ↦
      2 * (1 - ∫ u, min 1 (residualWeight μ (s i) u) ∂wordLaw μ (n i - 1))) l (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hlim).const_mul 2
    simpa using h
  exact squeeze_zero' (.of_forall fun _ ↦ tvDist_nonneg) hupper hbound

/-- **Uniqueness of the largest letter.** Suppose that `n i` is eventually positive and that, for
each `ε > 0`, the residual weight of an independent word of length `n i - 1` is at least `1 - ε`
with probability tending to one. Then the maximum of a word of `n i` letters conditioned on the sum
`s i` is attained only once with probability tending to one. The empty word has no largest letter,
so the lengths have to be positive. -/
theorem tendsto_sumCond_real_existsUnique (hn : ∀ᶠ i in l, 0 < n i)
    (hw : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦
      (wordLaw μ (n i - 1)).real {u | residualWeight μ (s i) u < 1 - ε}) l (𝓝 0)) :
    Tendsto (fun i ↦ (sumCond μ (n i) (s i)).real {w | ∃! j, ∀ k, w k ≤ w j}) l (𝓝 1) := by
  have hlim : Tendsto (fun i ↦ ∫ u, residualWeight μ (s i) u ∂wordLaw μ (n i - 1)) l (𝓝 1) := by
    refine TauCeti.MeasureTheory.tendsto_integral_of_tendsto_measureReal_lt
      (P := fun i ↦ wordLaw μ (n i - 1))
      (f := fun i u ↦ residualWeight μ (s i) u)
      (Eventually.of_forall fun i ↦ ae_of_all _ fun u ↦ residualWeight_nonneg μ (s i) u)
      (Eventually.of_forall fun i ↦ integrable_residualWeight (μ := μ) (n i - 1) (s i)) ?_ hw
    filter_upwards [hn] with i hni
    rw [← sumCond_real_existsUnique (μ := μ) hni (s i)]
    exact measureReal_le_one
  exact hlim.congr' (hn.mono fun i hi ↦ (sumCond_real_existsUnique hi (s i)).symm)

end TauCeti.Condensation
