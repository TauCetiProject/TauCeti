/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul
import TauCeti.MeasureTheory.Measure.Tilted
import TauCeti.Probability.Moments.Determinacy
import TauCeti.Probability.Moments.Tilted.Basic

/-!
# Determinacy from the moment-generating function away from the origin

A measure `μ` on `ℝ` whose exponential moments are finite near the origin is determined by its
moment-generating function near the origin (`TauCeti.Measure.ext_of_mgf`). This file removes the
condition at the origin: if `c` is an interior point of the exponential-integrability domain of a
nonzero measure `μ`, then `μ` is determined by its moment-generating function near `c`
(`TauCeti.Measure.ext_of_mgf_of_mem_interior`). Neither measure needs to be finite.

This is the form needed for laws whose exponential moments are finite only on a half-line. The law
of a Lévy process without negative jumps integrates `e^{t x}` for every `t ≤ 0`, but in general
for no `t > 0`; such a law is determined by its Laplace transform `s ↦ ∫ e^{-s x} dμ` on `(0, ∞)`.

## Main results

* `TauCeti.Measure.ext_of_mgf_of_mem_interior`: a nonzero measure on `ℝ` is determined by its
  moment-generating function near any interior point of its exponential-integrability domain.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace TauCeti

/-- **A measure on `ℝ` is determined by its moment-generating function near any interior point of
its exponential-integrability domain.** Let `μ` be a nonzero measure on `ℝ` and `c` a point such
that `e^{t x}` is `μ`-integrable for every `t` near `c`. If the moment-generating functions of `μ`
and `ν` agree near `c`, then `μ = ν`. Neither measure is assumed finite. -/
theorem Measure.ext_of_mgf_of_mem_interior {μ ν : Measure ℝ} [NeZero μ] {c : ℝ}
    (hc : c ∈ interior (integrableExpSet id μ)) (h : mgf id μ =ᶠ[𝓝 c] mgf id ν) : μ = ν := by
  have hμ : Integrable (fun x ↦ Real.exp (c * id x)) μ := interior_subset hc
  have hK : mgf id μ c = mgf id ν c := h.self_of_nhds
  have hKpos : 0 < mgf id μ c := mgf_pos' (NeZero.ne μ) hμ
  have : NeZero ν := ⟨by rintro rfl; rw [hK] at hKpos; simp at hKpos⟩
  have hν : Integrable (fun x ↦ Real.exp (c * id x)) ν := mgf_pos_iff.1 (hK ▸ hKpos)
  -- Tilting both measures by `e^{c x}` moves `c` to the origin, where `Measure.ext_of_mgf` applies.
  have htilt : μ.tilted (c * id ·) = ν.tilted (c * id ·) := by
    have := isProbabilityMeasure_tilted hμ
    have := isProbabilityMeasure_tilted hν
    refine Measure.ext_of_mgf ?_ ?_
    · rw [integrableExpSet_tilted_mul hμ]
      exact preimage_interior_subset_interior_preimage (continuous_const_add c) (by simpa)
    · have hs : Tendsto (c + ·) (𝓝 0) (𝓝 c) := by
        simpa using (continuous_const_add c).tendsto 0
      filter_upwards [hs.eventually h] with s hs
      rw [mgf_tilted_mul, mgf_tilted_mul, hs, hK]
  -- The two tilts weight `μ` and `ν` by the same positive density; undo the weighting.
  calc μ = (μ.tilted (c * id ·)).withDensity
        (fun x ↦ ENNReal.ofReal (Real.exp (-(c * id x)) * ∫ y, Real.exp (c * id y) ∂μ)) :=
        (Measure.withDensity_tilted_exp_neg hμ).symm
    _ = (ν.tilted (c * id ·)).withDensity
        (fun x ↦ ENNReal.ofReal (Real.exp (-(c * id x)) * ∫ y, Real.exp (c * id y) ∂ν)) := by
        rw [htilt, show ∫ y, Real.exp (c * id y) ∂μ = ∫ y, Real.exp (c * id y) ∂ν from hK]
    _ = ν := Measure.withDensity_tilted_exp_neg hν

end TauCeti
