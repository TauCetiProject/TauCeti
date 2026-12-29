/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Pow.Sector

/-!
# The real part on a closed sector about the positive real axis

On the closed sector `|arg z| ≤ θ`, with `0 ≤ θ ≤ π`, the real part is at least `‖z‖ cos θ`
(`TauCeti.arg_mem_Icc_iff_norm_mul_cos_le_re`). For `θ < π / 2` the constant `cos θ` is
positive, so on the sector the real part and the norm are comparable, and the real part tends to
`+∞` as `z → ∞` in the sector. This is how a Laplace integral `∫ e^{-zt} q(t) dt`,
whose estimates are in terms of `re z`, is controlled in a sector.

For `θ = π / 4` the closed and open sectors are `|Im z| ≤ Re z` and `|Im z| < Re z`. Since
`Re z² = (Re z)² − (Im z)²`, squaring maps them to the closed and open right half-planes.

## Main results

* `TauCeti.isTheta_re_norm_principal_abs_arg_le`: for `θ < π / 2`, `re z = Θ(‖z‖)` on the sector
  `|arg z| ≤ θ`.
* `TauCeti.tendsto_re_cobounded_inf_principal_abs_arg_le`: for `θ < π / 2`, `re z → +∞` as
  `z → ∞` in the sector `|arg z| ≤ θ`.
* `Complex.sq_re_nonneg_iff`, `Complex.sq_re_pos_iff`: for `Re z ≥ 0`, the sign of `Re z²`
  decides membership in the closed and open sectors `|Im z| ≤ Re z` and `|Im z| < Re z`.
* `Complex.re_pos_of_abs_im_le_re`: a nonzero point of the closed sector has positive real part.
* `TauCeti.re_add_sq_pos`: the open sector `|Im z| < Re z`, written `0 < Re z²` and `0 < Re z`,
  is closed under addition.
* `TauCeti.abs_im_lt_re_iff`: the same sector is `|arg z| < π / 4`, without the origin.

The comparison is adapted from the lean-DLMF project (<https://github.com/bjbraams/lean-DLMF>),
file `DLMFMathlib/Analysis/Asymptotics/WatsonSector.lean`, where the sector is written
`δ ‖z‖ ≤ re z` (`Asymptotics.sectorAtTop`).
-/

public section

open Filter Asymptotics Bornology Real Complex

namespace Complex

variable {z : ℂ}

/-- In the closed right half-plane, `Re z² ≥ 0` exactly on the sector `|Im z| ≤ Re z`. -/
theorem sq_re_nonneg_iff (hz : 0 ≤ z.re) : 0 ≤ (z ^ 2).re ↔ |z.im| ≤ z.re := by
  rw [show (z ^ 2).re = z.re ^ 2 - z.im ^ 2 by simp [sq], sub_nonneg, sq_le_sq, abs_of_nonneg hz]

/-- In the closed right half-plane, `Re z² > 0` exactly on the sector `|Im z| < Re z`. -/
theorem sq_re_pos_iff (hz : 0 ≤ z.re) : 0 < (z ^ 2).re ↔ |z.im| < z.re := by
  rw [show (z ^ 2).re = z.re ^ 2 - z.im ^ 2 by simp [sq], sub_pos, sq_lt_sq, abs_of_nonneg hz]

/-- A nonzero point of the sector `|Im z| ≤ Re z` has positive real part. -/
theorem re_pos_of_abs_im_le_re (hz : |z.im| ≤ z.re) (h0 : z ≠ 0) : 0 < z.re := by
  refine ((abs_nonneg _).trans hz).lt_of_ne' fun h ↦ h0 (Complex.ext h ?_)
  rwa [h, abs_nonpos_iff] at hz

end Complex

namespace TauCeti

/-- On the closed sector `|arg z| ≤ θ` with `θ < π / 2`, the real part is comparable to the
norm: `re z = Θ(‖z‖)`. -/
theorem isTheta_re_norm_principal_abs_arg_le {θ : ℝ} (hθ : θ < π / 2) :
    (fun z : ℂ => z.re) =Θ[𝓟 {z | |arg z| ≤ θ}] fun z => ‖z‖ := by
  -- on the sector, `|arg z| ≤ max θ 0` and `cos (max θ 0) > 0`
  have hθ' : max θ 0 < π / 2 := max_lt hθ (by positivity)
  have hcos : 0 < Real.cos (max θ 0) :=
    cos_pos_of_mem_Ioo ⟨by linarith [le_max_right θ 0, pi_pos], hθ'⟩
  have hre (z : ℂ) (hz : |arg z| ≤ θ) : ‖z‖ * Real.cos (max θ 0) ≤ z.re :=
    (arg_mem_Icc_iff_norm_mul_cos_le_re ⟨le_max_right θ 0, by linarith [pi_pos]⟩).mp
      (abs_le.mp (hz.trans (le_max_left θ 0)))
  refine ⟨IsBigO.of_bound 1 (Eventually.of_forall fun z => ?_),
    IsBigO.of_bound (Real.cos (max θ 0))⁻¹ (eventually_principal.mpr fun z hz => ?_)⟩
  · simpa using abs_re_le_norm z
  · have h := hre z hz
    rw [norm_norm, Real.norm_of_nonneg ((mul_nonneg (norm_nonneg z) hcos.le).trans h),
      inv_mul_eq_div, le_div_iff₀ hcos]
    exact h

/-- For `θ < π / 2`, the real part tends to `+∞` as `z → ∞` in the closed sector `|arg z| ≤ θ`. -/
theorem tendsto_re_cobounded_inf_principal_abs_arg_le {θ : ℝ} (hθ : θ < π / 2) :
    Tendsto re (cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ θ}) atTop := by
  have h := ((isTheta_re_norm_principal_abs_arg_le hθ).mono inf_le_right).tendsto_norm_atTop_iff.mpr
    (by simpa [Function.comp_def] using tendsto_norm_cobounded_atTop.mono_left inf_le_left)
  refine h.congr' (eventually_inf_principal.mpr (Eventually.of_forall fun z hz => ?_))
  -- on the sector the real part is nonnegative, so it is its own norm
  exact Real.norm_of_nonneg (abs_arg_le_pi_div_two_iff.mp (hz.trans hθ.le))

/-- The open sector `|Im z| < Re z`, written `0 < Re z²` and `0 < Re z`, is closed under
addition. -/
theorem re_add_sq_pos {a b : ℂ} (ha : 0 < (a ^ 2).re) (ha' : 0 < a.re) (hb : 0 < (b ^ 2).re)
    (hb' : 0 < b.re) : 0 < ((a + b) ^ 2).re := by
  rw [sq_re_pos_iff ha'.le] at ha
  rw [sq_re_pos_iff hb'.le] at hb
  rw [sq_re_pos_iff (add_pos ha' hb').le]
  exact (abs_add_le _ _).trans_lt (add_lt_add ha hb)

/-- The open sector `|Im z| < Re z` consists of the nonzero `z` with `|arg z| < π / 4`. -/
theorem abs_im_lt_re_iff {z : ℂ} : |z.im| < z.re ↔ z ≠ 0 ∧ |arg z| < π / 4 := by
  have key (hre : 0 < z.re) : |z.im| < z.re ↔ |arg z| < π / 4 := by
    rw [arg_eq_arctan_of_re_pos hre, ← arctan_one, abs_lt (b := arctan 1), ← arctan_neg,
      arctan_strictMono.lt_iff_lt, arctan_strictMono.lt_iff_lt, ← abs_lt, abs_div,
      abs_of_pos hre, div_lt_one hre]
  refine ⟨fun h => ?_, fun ⟨h0, h⟩ => ?_⟩
  · have hre : 0 < z.re := (abs_nonneg _).trans_lt h
    exact ⟨ne_zero_of_re_pos hre, (key hre).1 h⟩
  · exact (key ((abs_arg_lt_pi_div_two_iff.1 (by linarith [pi_pos])).resolve_right h0)).2 h

end TauCeti
