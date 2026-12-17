/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic
import TauCeti.Algebra.Field.LinearFractional
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Abel
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.ClosedDisc
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Inversion
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Landen

/-!
# The dilogarithm identity on the Kashaev–Mangazeev–Stroganov hypersurface

On the surface `(1 - Y) Z = 1 - X` in `ℂ³`, the principal dilogarithm satisfies the eight-term
identity

`-Li₂(X / (YZ)) + Li₂(YZ) + Li₂(1 / (YZ)) + Li₂(X / Y) + Li₂(1) - Li₂(X) - Li₂(1 / Y) - Li₂(Z) = 0`

wherever the two Abel coordinates `x = Z / (Z - 1)` and `y = X / (1 - Z)` satisfy
`‖x‖ + ‖y‖ < 1`. This is the identity that cancels the exponential factors `exp(Li₂(·) / ε)` in
the radial asymptotics of the infinite Pochhammer products behind the cyclic quantum dilogarithm
identity of Kashaev, Mangazeev and Stroganov, as in Garoufalidis and Zagier, Appendix A.

The point `X = 1/5`, `Y = 2`, `Z = -4/5` lies on the surface, with `x = 4/9` and `y = 1/9`, so the
identity holds on a neighbourhood of it in the surface. The logarithmic terms of inversion and
Landen's identity do not cancel termwise: at that point
`Li₂(1/10) - Li₂(-1/8) - Li₂(1/5) - Li₂(1/2) - Li₂(-4/5) = (log (8/5))² / 2`, which is not zero.

## Main results

* `TauCeti.Polylog.polylog_two_kms`: the eight-term identity on the hypersurface where
  `‖Z / (Z - 1)‖ + ‖X / (1 - Z)‖ < 1`.
* `TauCeti.Polylog.eventually_polylog_two_kms`: the identity holds at every point of the
  hypersurface near `(1/5, 2, -4/5)`.

## Implementation notes

On the slice `Z = 1` the surface forces `X = Y`, and the eight terms cancel directly. Off it,
the surface gives `X - YZ = 1 - Z`, so Abel's five-term identity at `(x, y)` has the remaining
arguments `x / (1 - y) = 1 / Y`, `y / (1 - x) = X` and `x y / ((1 - x)(1 - y)) = X / Y`. Landen's
identity at `w = Z` and at `w = X / (YZ)` rewrites `Li₂(x)` and `Li₂(y)`, since
`x = Z / (Z - 1)` and `y = w / (w - 1)` for the second `w`. Inversion at `YZ` together with
`Li₂(1) = π² / 6` accounts for the remaining three terms. Writing `Lx = Log(1 - x)` and
`Ly = Log(1 - y)`, the logarithms produced are `Log(1 - Z) = -Lx`, `Log(1 - X / (YZ)) = -Ly` and
`Log(-YZ) = Ly - Lx`, without multiples of `2πi`, because `1 - x` and `1 - y` have positive real
part and `-YZ = (1 - y) / (1 - x)`. They then cancel.

## References

* Stavros Garoufalidis and Don Zagier, *Asymptotics of Nahm sums at roots of unity*, The
  Ramanujan Journal 55 (2021), Appendix A, (57)–(60), pp. 235–237.
* R. M. Kashaev, V. V. Mangazeev and Yu. G. Stroganov, *Star-square and tetrahedron equations in
  the Baxter–Bazhanov model*, International Journal of Modern Physics A 8 (1993), 1399–1409.
-/

public section

open Filter
open Complex (slitPlane)
open scoped Topology

namespace TauCeti.Polylog

/-- The Abel coordinates `x = Z / (Z - 1)` and `y = X / (1 - Z)` of a point of the surface
`(1 - Y) Z = 1 - X` with `Z ≠ 1` and `y ≠ 1`: the arguments of Abel's identity at `(x, y)` are
`1 / Y`, `X` and `X / Y`, Landen's involution `w ↦ w / (w - 1)` sends `Z` to `x` and `X / (YZ)` to
`y`, and `-YZ = (1 - y) / (1 - x)`. -/
private lemma kms_abel_coordinates {X Y Z x y : ℂ} (hrel : (1 - Y) * Z = 1 - X) (hZ1 : Z ≠ 1)
    (hx_def : Z / (Z - 1) = x) (hy_def : X / (1 - Z) = y) (hy0 : 1 - y ≠ 0) :
    1 - Z = (1 - x)⁻¹ ∧ 1 - X / (Y * Z) = (1 - y)⁻¹ ∧ -(Y * Z) = (1 - y) / (1 - x) ∧
      X / (Y * Z) / (X / (Y * Z) - 1) = y ∧
      x * y / ((1 - x) * (1 - y)) = X / Y ∧ x / (1 - y) = Y⁻¹ ∧ y / (1 - x) = X := by
  have hZ1' : 1 - Z ≠ 0 := sub_ne_zero.mpr hZ1.symm
  have hZ1'' : Z - 1 ≠ 0 := sub_ne_zero.mpr hZ1
  have h1x : 1 - x = (1 - Z)⁻¹ := by
    rw [← hx_def, ← neg_sub 1 Z, div_neg, sub_neg_eq_add, TauCeti.one_add_div_one_sub hZ1']
  have h1y : 1 - y = -(Y * Z) / (1 - Z) := by
    rw [← hy_def]; field_simp; linear_combination -hrel
  have hYZ0 : Y * Z ≠ 0 := fun h ↦ hy0 (by rw [h1y, h, neg_zero, zero_div])
  have hY0 : Y ≠ 0 := left_ne_zero_of_mul hYZ0
  have hZ0 : Z ≠ 0 := right_ne_zero_of_mul hYZ0
  have ha : x / (1 - y) = Y⁻¹ := by
    rw [h1y, ← hx_def]; field_simp; ring
  have hb : y / (1 - x) = X := by
    rw [h1x, div_inv_eq_mul, ← hy_def, div_mul_cancel₀ _ hZ1']
  refine ⟨by rw [h1x, inv_inv], ?_, ?_, ?_, ?_, ha, hb⟩
  · rw [h1y, inv_div]; field_simp; linear_combination -hrel
  · rw [h1x, h1y, div_inv_eq_mul, div_mul_cancel₀ _ hZ1']
  · rw [div_sub_one hYZ0, div_div_div_cancel_right₀ hYZ0,
      show X - Y * Z = 1 - Z by linear_combination hrel, hy_def]
  · rw [mul_comm (1 - x), ← div_mul_div_comm, ha, hb]; ring

/-- **The dilogarithm identity of the Kashaev–Mangazeev–Stroganov hypersurface.** If
`(1 - Y) Z = 1 - X` and the Abel coordinates `x = Z / (Z - 1)` and `y = X / (1 - Z)` satisfy
`‖x‖ + ‖y‖ < 1`, then
`-Li₂(X / (YZ)) + Li₂(YZ) + Li₂(1 / (YZ)) + Li₂(X / Y) + Li₂(1) - Li₂(X) - Li₂(1 / Y) - Li₂(Z)`
vanishes, with principal branches throughout. -/
theorem polylog_two_kms {X Y Z : ℂ} (hrel : (1 - Y) * Z = 1 - X)
    (habel : ‖Z / (Z - 1)‖ + ‖X / (1 - Z)‖ < 1) :
    -polylog 2 (X / (Y * Z)) + polylog 2 (Y * Z) + polylog 2 (Y * Z)⁻¹ + polylog 2 (X / Y) +
      polylog 2 1 - polylog 2 X - polylog 2 Y⁻¹ - polylog 2 Z = 0 := by
  -- On `Z = 1` the surface forces `X = Y` and the identity is trivial.
  rcases eq_or_ne Z 1 with rfl | hZ1
  · obtain rfl : X = Y := by linear_combination hrel
    simp only [mul_one]
    ring
  -- Abel's identity at the Abel coordinates `x = Z / (Z - 1)` and `y = X / (1 - Z)`, whose
  -- `1 - x` and `1 - y` lie in the right half-plane.
  have habel' := polylog_abel habel
  generalize hx_def : Z / (Z - 1) = x at habel habel'
  generalize hy_def : X / (1 - Z) = y at habel habel'
  have hre : ∀ w : ℂ, ‖w‖ < 1 → 0 < (1 - w).re := fun w hw ↦
    Complex.re_one_sub_pos hw.le fun h ↦ by simp [h] at hw
  have hx : 0 < (1 - x).re := hre x (by linarith [norm_nonneg y])
  have hy : 0 < (1 - y).re := hre y (by linarith [norm_nonneg x])
  have hxs : 1 - x ∈ slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hx)
  have hys : 1 - y ∈ slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hy)
  obtain ⟨h1Z, h1w, hYZ, hwy, hc, ha, hb⟩ :=
    kms_abel_coordinates hrel hZ1 hx_def hy_def (Complex.slitPlane_ne_zero hys)
  rw [hc, ha, hb] at habel'
  -- Landen's identity at `Z` and at `X / (YZ)`, with `Log(1 - Z) = -Log(1 - x)` and
  -- `Log(1 - X / (YZ)) = -Log(1 - y)`.
  have hlandenZ := polylog_two_add_polylog_two_div_sub_one (w := Z)
    (by rw [h1Z]; exact Complex.inv_mem_slitPlane_iff.mpr hxs)
  rw [hx_def, h1Z, Complex.log_inv _ (Complex.slitPlane_arg_ne_pi hxs)] at hlandenZ
  have hlandenw := polylog_two_add_polylog_two_div_sub_one (w := X / (Y * Z))
    (by rw [h1w]; exact Complex.inv_mem_slitPlane_iff.mpr hys)
  rw [hwy, h1w, Complex.log_inv _ (Complex.slitPlane_arg_ne_pi hys)] at hlandenw
  -- Inversion at `YZ`, which lies off `[0, ∞)` since `-YZ = (1 - y) / (1 - x)`.
  have hmem : -(Y * Z) ∈ slitPlane := by
    rw [hYZ]; exact TauCeti.div_mem_slitPlane_of_re_pos hx hy
  have hinv := polylog_two_add_polylog_two_inv (z := Y * Z) fun h ↦ by
    rw [Complex.mem_slitPlane_iff, Complex.neg_re, Complex.neg_im] at hmem
    rcases hmem with h' | h'
    · linarith [h.2.1]
    · exact h' (by rw [h.1, neg_zero])
  rw [hYZ, Complex.log_div_of_re_pos hy hx] at hinv
  linear_combination hinv + habel' - hlandenZ - hlandenw + polylog_two_one

/-- At the point `(X, Y, Z) = (1/5, 2, -4/5)` of the surface `(1 - Y) Z = 1 - X`, the norms of
the Abel coordinates `Z / (Z - 1) = 4/9` and `X / (1 - Z) = 1/9` sum to `5/9`. -/
private lemma norm_abel_center :
    ‖(-4 / 5 : ℂ) / (-4 / 5 - 1)‖ + ‖(1 / 5 : ℂ) / (1 - -4 / 5)‖ = 5 / 9 := by
  have h1 : (-4 / 5 : ℂ) / (-4 / 5 - 1) = ((4 / 9 : ℝ) : ℂ) := by push_cast; norm_num
  have h2 : (1 / 5 : ℂ) / (1 - -4 / 5) = ((1 / 9 : ℝ) : ℂ) := by push_cast; norm_num
  rw [h1, h2, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
    Real.norm_of_nonneg (by norm_num)]
  norm_num

/-- **The dilogarithm identity near the analytic center.** Every point `(X, Y, Z)` of the surface
`(1 - Y) Z = 1 - X` close enough to `(1/5, 2, -4/5)` satisfies
`-Li₂(X / (YZ)) + Li₂(YZ) + Li₂(1 / (YZ)) + Li₂(X / Y) + Li₂(1) - Li₂(X) - Li₂(1 / Y) - Li₂(Z) = 0`
with principal branches. -/
theorem eventually_polylog_two_kms :
    ∀ᶠ p : ℂ × ℂ × ℂ in 𝓝 (1 / 5, 2, -4 / 5), (1 - p.2.1) * p.2.2 = 1 - p.1 →
      -polylog 2 (p.1 / (p.2.1 * p.2.2)) + polylog 2 (p.2.1 * p.2.2) +
        polylog 2 (p.2.1 * p.2.2)⁻¹ + polylog 2 (p.1 / p.2.1) + polylog 2 1 - polylog 2 p.1 -
        polylog 2 p.2.1⁻¹ - polylog 2 p.2.2 = 0 := by
  have hcont : ContinuousAt (fun p : ℂ × ℂ × ℂ ↦
      ‖p.2.2 / (p.2.2 - 1)‖ + ‖p.1 / (1 - p.2.2)‖) (1 / 5, 2, -4 / 5) := by
    refine ((continuousAt_snd.snd.div (continuousAt_snd.snd.sub continuousAt_const)
      ?_).norm).add ((continuousAt_fst.div (continuousAt_const.sub continuousAt_snd.snd)
      ?_).norm) <;> norm_num
  have hlt : ‖(-4 / 5 : ℂ) / (-4 / 5 - 1)‖ + ‖(1 / 5 : ℂ) / (1 - -4 / 5)‖ < 1 := by
    rw [norm_abel_center]; norm_num
  filter_upwards [hcont.eventually (gt_mem_nhds hlt)] with p hp hrel
  exact polylog_two_kms hrel hp

/-- At the center `(1/5, 2, -4/5)` the logarithmic terms do not cancel termwise:
`Li₂(1/10) - Li₂(-1/8) - Li₂(1/5) - Li₂(1/2) - Li₂(-4/5) = (log (8/5))² / 2`. -/
example : polylog 2 (1 / 10) - polylog 2 (-1 / 8) - polylog 2 (1 / 5) - polylog 2 (1 / 2) -
    polylog 2 (-4 / 5) = (Real.log (8 / 5) : ℂ) ^ 2 / 2 := by
  have hkms := polylog_two_kms (X := 1 / 5) (Y := 2) (Z := -4 / 5) (by norm_num)
    (by rw [norm_abel_center]; norm_num)
  have hinv := polylog_two_add_polylog_two_inv (z := (2 : ℂ) * (-4 / 5)) (by norm_num)
  have hlog : Complex.log (-((2 : ℂ) * (-4 / 5))) = (Real.log (8 / 5) : ℂ) := by
    rw [show -((2 : ℂ) * (-4 / 5)) = ((8 / 5 : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_log (by norm_num)]
  rw [hlog] at hinv
  norm_num at hkms hinv ⊢
  linear_combination hkms - hinv - polylog_two_one

end TauCeti.Polylog
