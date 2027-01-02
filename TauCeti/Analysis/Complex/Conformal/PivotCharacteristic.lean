/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ValueDistribution.Disc.Characteristic

/-!
# Equivalence of the three pullback characteristics

Let `w : ℂ → ℂ` be analytic on `ball 0 R`, with `w 0 = 0`, and suppose `w z ≠ 1` on
`closedBall 0 r` for `0 < r < R` (the relevant case is `w = F_N^N`). This file proves the
disc-local characteristic equivalences of `ConformalMappingPartII` §9.12:

* `|discCharacteristic w r - discCharacteristic (fun z => 1 / (w z - 1)) r| ≤ log 2`;
* `|discCharacteristic (fun z => 1 / (w z - 1)) r -
    discCharacteristic (fun z => w z / (w z - 1)) r| ≤ log 2`;
* `|discCharacteristic w r - discCharacteristic (fun z => w z / (w z - 1)) r| ≤ log 4`.

The first bound is the translated local First Main Theorem with `a = 1`; since `w 0 = 0`, the
trailing coefficient of `w - 1` at `0` is `-1`, of modulus one, so its logarithm vanishes. The
second is the shift bound for `(w - 1)⁻¹` with shift `-1`, together with the algebraic identity
`(w - 1)⁻¹ + 1 = w/(w - 1)` on the closed disc. The third combines the two by the triangle
inequality.

## Main results

* `TauCeti.abs_discCharacteristic_sub_discCharacteristic_one_div_sub_le`
* `TauCeti.abs_discCharacteristic_sub_discCharacteristic_pivot_sub_le`
* `TauCeti.abs_discCharacteristic_sub_discCharacteristic_pivot_le`
-/

public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped Topology

namespace TauCeti

/-- **Translated First Main Theorem form with `w 0 = 0`.** For `w` analytic on `ball 0 R`,
`w 0 = 0`, and `w z ≠ 1` on `closedBall 0 r`, the characteristics of `w` and
`1/(w - 1)` differ by at most `log 2`. -/
theorem abs_discCharacteristic_sub_discCharacteristic_one_div_sub_le {w : ℂ → ℂ} {R r : ℝ}
    (hw : AnalyticOnNhd ℂ w (ball 0 R)) (h0 : w 0 = 0)
    (hr0 : 0 < r) (hrR : r < R) :
    |discCharacteristic w r - discCharacteristic (fun z => 1 / (w z - 1)) r| ≤ Real.log 2 := by
  have hRpos : 0 < R := hr0.trans hrR
  have hwM : MeromorphicOn w (ball 0 R) := hw.meromorphicOn
  have hfmt := hwM.abs_discCharacteristic_sub_discCharacteristic_one_div_sub_sub_log_le
    (a := 1) hr0 hrR
  have h0mem : (0 : ℂ) ∈ ball 0 R := by
    rw [mem_ball_zero_iff]
    simpa using hRpos
  have hw0 : AnalyticAt ℂ w 0 := hw 0 h0mem
  have hsub : AnalyticAt ℂ (fun z => w z - 1) 0 := hw0.sub analyticAt_const
  have hsub_ne : w 0 - 1 ≠ 0 := by
    rw [h0]
    norm_num
  have htrail : meromorphicTrailingCoeffAt (fun z => w z - 1) 0 = -1 := by
    rw [hsub.meromorphicTrailingCoeffAt_of_ne_zero hsub_ne, h0]
    norm_num
  rw [htrail] at hfmt
  simpa using hfmt

/-- **Shift form for the pivot characteristic.** For `w` analytic on `ball 0 R`, `w 0 = 0`,
and `w z ≠ 1` on `closedBall 0 r`, the characteristics of `1/(w - 1)` and `w/(w - 1)` differ by
at most `log 2`. -/
theorem abs_discCharacteristic_sub_discCharacteristic_pivot_sub_le {w : ℂ → ℂ} {R r : ℝ}
    (hw : AnalyticOnNhd ℂ w (ball 0 R))
    (hne : ∀ z ∈ closedBall 0 r, w z ≠ 1) (hr0 : 0 < r) (hrR : r < R) :
    |discCharacteristic (fun z => 1 / (w z - 1)) r -
        discCharacteristic (fun z => w z / (w z - 1)) r| ≤ Real.log 2 := by
  have hball : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball hrR
  have hwClosed : AnalyticOnNhd ℂ w (closedBall 0 r) := hw.mono hball
  have hinvClosed : MeromorphicOn (fun z => (w z - 1)⁻¹) (closedBall 0 r) :=
    (hwClosed.sub analyticOnNhd_const).meromorphicOn.inv
  have hmobClosed : MeromorphicOn (fun z => w z / (w z - 1)) (closedBall 0 r) := by
    have hden : MeromorphicOn (fun z => w z - 1) (closedBall 0 r) :=
      (hwClosed.sub analyticOnNhd_const).meromorphicOn
    have hmul := hwClosed.meromorphicOn.mul hden.inv
    convert hmul using 2
    simp [Pi.mul_apply, div_eq_mul_inv]
  have hsphere : sphere (0 : ℂ) |r| ⊆ ball 0 R := by
    rw [abs_of_pos hr0]
    exact sphere_subset_ball hrR
  have hwSphere : MeromorphicOn w (sphere 0 |r|) := (hw.mono hsphere).meromorphicOn
  have hinvSphere : MeromorphicOn (fun z => (w z - 1)⁻¹) (sphere 0 |r|) :=
    (hwSphere.sub (MeromorphicOn.const 1)).inv
  have hshift := hinvSphere.abs_discCharacteristic_sub_discCharacteristic_shift_le (-1)
  have hcongr : (fun z => (w z - 1)⁻¹ - (-1)) =ᶠ[codiscreteWithin (closedBall 0 r)]
      fun z => w z / (w z - 1) := by
    refine Filter.mem_of_superset (Filter.self_mem_codiscreteWithin _) ?_
    intro z hz
    have hz1 : w z - 1 ≠ 0 := sub_ne_zero.mpr (hne z hz)
    change (w z - 1)⁻¹ - (-1) = w z / (w z - 1)
    field_simp [hz1]
    ring
  have hdisc := MeromorphicOn.discCharacteristic_congr_codiscreteWithin hr0
    (hinvClosed.sub (MeromorphicOn.const (-1))) hmobClosed hcongr
  -- Rewrite the shifted characteristic in `hshift` to the pivot one.
  have hshift' : |discCharacteristic (fun z => (w z - 1)⁻¹) r -
      discCharacteristic (fun z => w z / (w z - 1)) r| ≤ Real.log 2 := by
    have hneg : (fun z : ℂ => (w z - 1)⁻¹ - (-1)) = fun z => (w z - 1)⁻¹ + 1 := by
      funext z
      ring
    rw [hneg] at hshift
    have hdisc' : discCharacteristic (fun z => (w z - 1)⁻¹ + 1) r =
        discCharacteristic (fun z => w z / (w z - 1)) r := by
      convert hdisc using 2
      funext z
      simp [sub_eq_add_neg]
    rw [hdisc'] at hshift
    simpa using hshift
  simpa [one_div] using hshift'

/-- **The §9.12 characteristic equivalence.** For `w` analytic on `ball 0 R` with `w 0 = 0` and
`w z ≠ 1` on `closedBall 0 r` (`0 < r < R`), the characteristics of `w` and `w/(w - 1)` differ
by at most `log 4`. -/
theorem abs_discCharacteristic_sub_discCharacteristic_pivot_le {w : ℂ → ℂ} {R r : ℝ}
    (hw : AnalyticOnNhd ℂ w (ball 0 R)) (h0 : w 0 = 0)
    (hne : ∀ z ∈ closedBall 0 r, w z ≠ 1) (hr0 : 0 < r) (hrR : r < R) :
    |discCharacteristic w r - discCharacteristic (fun z => w z / (w z - 1)) r| ≤
      Real.log 4 := by
  have h1 := abs_discCharacteristic_sub_discCharacteristic_one_div_sub_le
    (w := w) hw h0 hr0 hrR
  have h2 := abs_discCharacteristic_sub_discCharacteristic_pivot_sub_le
    (w := w) hw hne hr0 hrR
  have htri : |discCharacteristic w r - discCharacteristic (fun z => w z / (w z - 1)) r| ≤
      |discCharacteristic w r - discCharacteristic (fun z => 1 / (w z - 1)) r| +
        |discCharacteristic (fun z => 1 / (w z - 1)) r -
          discCharacteristic (fun z => w z / (w z - 1)) r| := by
    have := abs_add_le
      (discCharacteristic w r - discCharacteristic (fun z => 1 / (w z - 1)) r)
      (discCharacteristic (fun z => 1 / (w z - 1)) r -
        discCharacteristic (fun z => w z / (w z - 1)) r)
    calc |discCharacteristic w r - discCharacteristic (fun z => w z / (w z - 1)) r|
        = |(discCharacteristic w r - discCharacteristic (fun z => 1 / (w z - 1)) r) +
            (discCharacteristic (fun z => 1 / (w z - 1)) r -
              discCharacteristic (fun z => w z / (w z - 1)) r)| := by ring_nf
      _ ≤ _ := this
  have hlog4 : Real.log 4 = Real.log 2 + Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith

end TauCeti
