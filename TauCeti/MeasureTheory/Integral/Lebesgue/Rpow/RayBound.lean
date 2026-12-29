/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import TauCeti.Analysis.Normed.MulAction

/-!
# Uniform bounds for power-weighted integrals along rays

For a continuous compactly supported function `g` on a real normed space and `p > 0`, the
power-weighted ray integrals `∫_{(0, ∞)} ‖g(r ω)‖^p r^a dr` are bounded by one finite constant for
all unit vectors `ω`, provided that `a > -1` or that `g` vanishes near the origin. In polar
coordinates these are the radial integrals of `‖g‖^p` against a power weight, so the bound supplies
the finiteness needed to integrate strict or limiting radial estimates over the sphere.

## Main statements

* `TauCeti.exists_forall_lintegral_Ioi_enorm_smul_rpow_le`: the uniform bound along rays.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal

namespace TauCeti

/-- Along the rays from the origin, the power-weighted integrals of `‖g‖^p`, for `p > 0`, are
bounded uniformly in the direction, when `g` is continuous with compact support and either the
radial exponent `a` is greater than `-1` or `g` vanishes near the origin. -/
theorem exists_forall_lintegral_Ioi_enorm_smul_rpow_le {E F : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddGroup F] {g : E → F} {p a : ℝ} (hp : 0 < p)
    (hg : Continuous g) (hc : HasCompactSupport g) (h : -1 < a ∨ (0 : E) ∉ tsupport g) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ ω : sphere (0 : E) 1,
      ∫⁻ r in Ioi (0 : ℝ), ‖g (r • (ω : E))‖ₑ ^ p * ENNReal.ofReal (r ^ a) ≤ K := by
  obtain ⟨M, hM⟩ := hg.bounded_above_of_compact_support hc
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  -- the radii at which `g` may be nonzero lie in `(0, R] ∩ [δ, ∞)`, where `r ^ a` is integrable
  obtain ⟨δ, hδ, hint⟩ : ∃ δ : ℝ, (∀ x : E, ‖x‖ < δ → x ∉ tsupport g) ∧
      IntegrableOn (fun r : ℝ ↦ r ^ a) (Ioc 0 R ∩ Ici δ) := by
    rcases h with ha | h0
    · exact ⟨0, fun x hx ↦ absurd hx (norm_nonneg x).not_gt,
        (intervalIntegral.intervalIntegrable_rpow' ha).1.mono_set inter_subset_left⟩
    · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isClosed_tsupport g).isOpen_compl 0 h0
      have hcont : ContinuousOn (fun r : ℝ ↦ r ^ a) (Icc δ R) :=
        continuousOn_id.rpow_const fun r hr ↦ Or.inl (hδ.trans_le hr.1).ne'
      exact ⟨δ, fun x hx ↦ hball (mem_ball_zero_iff.2 hx),
        hcont.integrableOn_Icc.mono_set fun r hr ↦ ⟨hr.2, hr.1.2⟩⟩
  have hMp : ENNReal.ofReal M ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top
  refine ⟨ENNReal.ofReal M ^ p * ∫⁻ r in Ioc 0 R ∩ Ici δ, ENNReal.ofReal (r ^ a),
    ENNReal.mul_ne_top hMp hint.setLIntegral_lt_top.ne, fun ω ↦ ?_⟩
  rw [← lintegral_const_mul' _ _ hMp, ← lintegral_indicator (measurableSet_Ioc.inter
    measurableSet_Ici)]
  refine (setLIntegral_mono' measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_).trans
    (setLIntegral_le_lintegral _ _)
  have hnorm := norm_smul_of_mem_sphere hr.le ω
  by_cases hrs : r ∈ Ioc 0 R ∩ Ici δ
  · rw [indicator_of_mem hrs]
    gcongr
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hM _)
  · have hzero : g (r • (ω : E)) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hrs
      ⟨⟨hr, by simpa [hnorm] using hR hm⟩, not_lt.1 fun hlt ↦ hδ _ (hnorm.trans_lt hlt) hm⟩
    simp [hzero, hp]

end TauCeti
