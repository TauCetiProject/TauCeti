/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# The logarithm of a function with zeros is subharmonic

Let `f` be a continuous real function on an open set of a finite-dimensional real inner product
space, of class `C²` with `Δ log f ≥ 0` where it is positive. Nothing is assumed where `f ≤ 0`. With
the value `-∞` there, that is, as the extended-real function `x ↦ log (f x)⁺` (`ENNReal.log`), the
logarithm of `f` is subharmonic in the sense of `TauCeti.ESubharmonicOn`: the sub-mean-value
inequality holds on small spheres about the points where `f > 0`, and it is trivial at the points
where the value is `-∞`.

The logarithm of the norm, with its explicit sphere integrals, is treated in
`TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic.Log.Norm`.

## Main results

* `TauCeti.eSubharmonicOn_log_ofReal`: `log f` is subharmonic, with the value `-∞` where `f ≤ 0`, if
  `Δ log f ≥ 0` where `f > 0`.
-/

public section

namespace TauCeti

open InnerProductSpace Laplacian MeasureTheory Set Filter Topology Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {f : E → ℝ} {U : Set E}

/-- **The logarithm of a function with zeros is subharmonic.** Let `f` be continuous on the open set
`U`, and at the points of `U` where `f > 0` let `f` be `C²` with `Δ log f ≥ 0`. Then `log f`, with
the value `-∞` where `f ≤ 0`, is subharmonic on `U` in the sense of functions with values in
`[-∞, ∞)`. -/
theorem eSubharmonicOn_log_ofReal (hU : IsOpen U) (hf : ContinuousOn f U)
    (hf₂ : ∀ x ∈ U, 0 < f x → ContDiffAt ℝ 2 f x)
    (hΔ : ∀ x ∈ U, 0 < f x → 0 ≤ Δ (fun y ↦ log (f y)) x) :
    ESubharmonicOn (fun x ↦ ENNReal.log (ENNReal.ofReal (f x))) U := by
  -- Where `f > 0`, the function is the continuous subharmonic function `log f`.
  have hV : IsOpen (U ∩ f ⁻¹' Ioi 0) := hf.isOpen_inter_preimage hU isOpen_Ioi
  have hlog : SubharmonicOn (fun y ↦ log (f y)) (U ∩ f ⁻¹' Ioi 0) :=
    ContDiffOn.subharmonicOn_of_laplacian_nonneg
      (fun y hy ↦ ((hf₂ y hy.1 hy.2).log (ne_of_gt hy.2)).contDiffWithinAt) hV
      fun y hy ↦ hΔ y hy.1 hy.2
  have hpos : ESubharmonicOn (fun x ↦ ENNReal.log (ENNReal.ofReal (f x))) (U ∩ f ⁻¹' Ioi 0) :=
    hlog.eSubharmonicOn.congr fun y hy ↦ (ENNReal.log_ofReal_of_pos hy.2).symm
  have hcont : ContinuousOn (fun x ↦ ENNReal.log (ENNReal.ofReal (f x))) U :=
    ENNReal.continuous_log.comp_continuousOn (ENNReal.continuous_ofReal.comp_continuousOn hf)
  refine hcont.upperSemicontinuousOn.eSubharmonicOn_of_frequently_mul_le_erealIntegral_toSphere
    (fun x _ ↦ ENNReal.log_eq_top_iff.not.2 ENNReal.ofReal_ne_top) fun x hx ↦ ?_
  rcases lt_or_ge 0 (f x) with hfx | hfx
  · exact (hpos.eventually_mul_le_erealIntegral_toSphere
      (hV.mem_nhds ⟨interior_subset hx, hfx⟩)).frequently
  · -- Where `f ≤ 0` the value is `-∞`, below every sphere integral.
    refine Frequently.of_forall fun r ↦ ?_
    rcases subsingleton_or_nontrivial E with hE | hE
    · simp [Measure.eq_zero_of_isEmpty]
    · rw [ENNReal.ofReal_of_nonpos hfx, ENNReal.log_zero,
        EReal.coe_mul_bot_of_pos (volume : Measure E).toSphere_real_univ_pos]
      exact bot_le

end TauCeti
