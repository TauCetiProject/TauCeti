/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Integrability.Rpow

/-!
# Möbius energy at a polygon corner

On two adjacent straight edges, let `s` and `t` be distances from the vertex and
`c` the angle between the outgoing rays. Near the vertex the shorter
arc has length `s + t`. The contribution of this pair of edges alone is infinite
for every angle strictly between zero and π, including the square case `c = π / 2`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.MobiusEnergy

/-- The inverse squared chord length minus the inverse squared length via the vertex. -/
noncomputable def cornerKernel (c s t : ℝ) : ℝ :=
  (s ^ 2 + t ^ 2 - 2 * s * t * Real.cos c)⁻¹ - ((s + t) ^ 2)⁻¹

/-- Express the corner kernel in edge distances using the law of cosines. -/
theorem cornerKernel_def (c s t : ℝ) :
    cornerKernel c s t =
      (s ^ 2 + t ^ 2 - 2 * s * t * Real.cos c)⁻¹ - ((s + t) ^ 2)⁻¹ := (rfl)

/-- On a strip of comparable edge distances the kernel dominates an inverse square. -/
theorem le_cornerKernel {c s t : ℝ} (ht : s / 4 ≤ t) (ht' : t ≤ s / 2) :
    (1 + Real.cos c) / (32 * s ^ 2) ≤ cornerKernel c s t := by
  rw [cornerKernel_def]
  rcases eq_or_lt_of_le (show 0 ≤ s by linarith) with hs | hs
  · have ht0 : t = 0 := by linarith
    simp [← hs, ht0]
  set d := s ^ 2 + t ^ 2 - 2 * s * t * Real.cos c
  have ht0 : 0 < t := by linarith
  have h : 0 ≤ 1 + Real.cos c := by linarith [Real.neg_one_le_cos c]
  have hd : 0 < d := by
    dsimp [d]
    nlinarith [sq_pos_of_ne_zero (show s - t ≠ 0 by linarith),
      mul_nonneg (mul_pos hs ht0).le (sub_nonneg.mpr (Real.cos_le_one c))]
  have hb : (s + t) ^ 2 ≤ 4 * s ^ 2 := by nlinarith
  have hn : s ^ 2 / 2 * (1 + Real.cos c) ≤ (s + t) ^ 2 - d := by
    dsimp [d]
    nlinarith [mul_nonneg (show 0 ≤ 2 * s * t - s ^ 2 / 2 by nlinarith) h]
  have hd' : d ≤ 4 * s ^ 2 := by linarith [mul_nonneg (sq_nonneg s) h]
  rw [inv_sub_inv hd.ne' (by positivity)]
  calc
    _ = s ^ 2 / 2 * (1 + Real.cos c) / (4 * s ^ 2 * (4 * s ^ 2)) := by field_simp; ring
    _ ≤ _ := by
      have : 0 ≤ (s + t) ^ 2 - d := le_trans (by positivity) hn
      gcongr

/-- The two-edge contribution to Möbius energy diverges in every vertex neighbourhood.
The strip `s / 4 < t ≤ s / 2` already gives a multiple of the logarithmically divergent
integral of `1 / s`. -/
theorem lintegral_cornerKernel_eq_top {c r : ℝ} (hc : -1 < Real.cos c) (hr : 0 < r) :
    (∫⁻ s in Ioc 0 r, ∫⁻ t in Ioc 0 r, ENNReal.ofReal (cornerKernel c s t)) = ∞ := by
  have hinv : (∫⁻ s in Ioc 0 r, ENNReal.ofReal s⁻¹) = ∞ := by
    simpa only [pow_one, restrict_Ioo_eq_restrict_Ioc] using
      TauCeti.lintegral_Ioo_inv_pow_eq_top (k := 1) le_rfl hr
  let k := (1 + Real.cos c) / 128
  have hk : 0 < k := by dsimp [k]; linarith
  apply top_unique
  calc
    ∞ = ∫⁻ s in Ioc 0 r, ENNReal.ofReal k * ENNReal.ofReal s⁻¹ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hinv,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr hk).ne']
    _ ≤ _ := by
      refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
      have hs0 := hs.1
      calc
        _ = ∫⁻ _t in Ioc (s / 4) (s / 2), ENNReal.ofReal ((1 + Real.cos c) / (32 * s ^ 2)) := by
          rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul hk.le,
            ← ENNReal.ofReal_mul (by
              have : 0 < 1 + Real.cos c := by linarith
              positivity)]
          congr 1
          dsimp [k]
          field_simp
          ring
        _ ≤ ∫⁻ t in Ioc (s / 4) (s / 2), ENNReal.ofReal (cornerKernel c s t) :=
          setLIntegral_mono' measurableSet_Ioc fun t ht =>
            ENNReal.ofReal_le_ofReal (le_cornerKernel ht.1.le ht.2)
        _ ≤ _ := lintegral_mono_set (Ioc_subset_Ioc (by positivity) (by linarith [hs.2]))

end TauCeti.MobiusEnergy
