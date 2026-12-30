/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RealChart
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Complex.ThricePuncturedSphere.Exchange
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-!
# The positive end chart of the output end

The positive end chart `φ'_∞` (`TauCeti.Floer.positiveEndChart inf`) of the output end of the pair
of pants `S = ℂ ∖ {0, 1}` sends `(s, t)` to `2 exp (2π (s + i t))`, read in real coordinates. This
file records its norm and direction, and how it moves under a translation of the plane, together
with the norm and signed longitudinal coordinate of the end chart `φ_∞`
(`TauCeti.Floer.endChart inf`) itself.

## Main results

* `TauCeti.Floer.norm_equivRealProdCLM_symm_positiveEndChart_inf`,
  `TauCeti.Floer.equivRealProdCLM_symm_positiveEndChart_inf_div_norm`: the output end, read in
  the positive end chart at `(s, t)`, lies at the norm `2 exp (2πs)` in the direction
  `exp (2π i t)`; so beyond the height `max R 0` it lies at distance at least `R` from `0`
  (`TauCeti.Floer.le_norm_equivRealProdCLM_symm_positiveEndChart_inf`), and moved by any `v` it
  leaves every compact set (`TauCeti.Floer.exists_forall_le_fst_positiveEndChart_inf_add_notMem`).
* `TauCeti.Floer.norm_equivRealProdCLM_symm_endChart_inf`: the end chart `φ_∞` of the output end
  sends `(s, t)` to the norm `2 exp (-2πs)`, so the part `s ≥ -ρ` lies in the disc
  `‖w‖ ≤ 2 exp (2πρ)` (`TauCeti.Floer.norm_equivRealProdCLM_symm_endChart_inf_le`); its signed
  longitudinal coordinate is `-s` (`TauCeti.Floer.endSign_mul_re_endCoord_endChart_inf`).
* `TauCeti.Floer.positiveEndChart_inf_add_half`: half a period along `φ'_∞` is the half turn
  `w ↦ -w` of the plane.
* `TauCeti.Floer.mem_image_positiveEndChart_inf_of_two_lt_norm`: off the disc `‖w‖ ≤ 2` the plane
  lies in the image of the band `(0, ∞) × [0, 1)` under `φ'_∞`.
* `TauCeti.Floer.exists_positiveEndChart_inf_eq_add`: a point beyond the height `T + 1` of `φ'_∞`
  lies beyond the height `T` of the end chart `c + φ'_∞` recentred at `c`, for `|c| ≤ 1`.
  Whenever `φ'_∞(ζ) = φ'_∞(ζ') + c`, read in `ℂ` the point `φ'_∞(ζ')` is `φ'_∞(ζ) - c`
  (`TauCeti.Floer.equivRealProdCLM_symm_positiveEndChart_inf_eq_sub`).
* `TauCeti.Floer.positiveEndChart_inf_add_mem_thricePuncturedSphereReal`: beyond the height `0`,
  where `φ'_∞(ζ)` has norm at least `2`
  (`TauCeti.Floer.two_le_norm_equivRealProdCLM_symm_positiveEndChart_inf`), so that it misses
  the open disc `|c| < 2`
  (`TauCeti.Floer.equivRealProdCLM_symm_positiveEndChart_inf_ne_of_norm_lt_two`), the output end
  translated by `c` with `|c| ≤ 1` stays in `S`. Conversely, for such `c` a
  point beyond the height `T + 1` of the output end recentred at `c` lies beyond the height `T ≥ 0`
  of the output end (`TauCeti.Floer.lt_fst_positiveEndCoord_inf_of_add_one_lt`), and beyond the
  height `1` it lies in `S`
  (`TauCeti.Floer.mem_thricePuncturedSphereReal_and_pos_of_one_lt`).
* `TauCeti.Floer.exists_forall_positiveEndChart_inf_add_mem_sdiff`: far out, the output end
  recentred at any real `c` avoids `0`, `1` and a finite set `Z`.
* A point of `S` outside the truncation `S_{T+1}` lies beyond the height `T` of an input end or of
  the output end recentred at `c`
  (`exists_lt_fst_positiveEndCoord_or_eq_positiveEndChart_inf_add_of_notMem_truncation`).
* `TauCeti.Floer.eq_zero_and_fderiv_eq_zero_of_lt_fst_positiveEndCoord_inf_add`: a map vanishing on
  the output end recentred at `c` beyond some height vanishes there with its derivative.
* `TauCeti.Floer.contDiff_uncurry_endStructure_of_eq_positiveEndChart_inf_add`: end structures
  that agree, at one height of the output end recentred at `c`, with structures `Cⁿ` on a set
  containing that circle are `Cⁿ`.
* `TauCeti.Floer.smul_realChart_inv_endChart_inf`: the end chart `φ_∞` of the output end followed
  by the chart `y ↦ λ_R y⁻¹` at the pole, with `λ_R = 4 exp (2π (R + 3))`, is `φ'_∞` translated by
  `R + 3`.
* `TauCeti.Floer.realChart_ofReal_add_one_mul_positiveEndChart_inf`: the positive end chart `φ'_∞`
  followed by the translation `w ↦ c + 1 w` is `ζ ↦ φ_∞(-ζ) + (c, 0)`; so a map read through it is
  `ζ ↦ u(φ_∞(-ζ) + (c, 0))`
  (`TauCeti.Floer.comp_realChart_ofReal_add_one_mul_comp_positiveEndChart_inf`).
* `TauCeti.Floer.endOffset`, `TauCeti.Floer.exchangeEndChart`: the translation of each end when the
  output end is recentred at `c`, and the positive end charts moved by it.
  The exchange `w ↦ 1 - w` of the inputs swaps the two input ends
  (`TauCeti.Floer.const_sub_exchangeEndChart_zero`, `TauCeti.Floer.const_sub_exchangeEndChart_one`)
  and carries the output end recentred at `c` to the output end recentred at `1 - c`, rotated by
  half a period (`TauCeti.Floer.const_sub_exchangeEndChart_inf`).
-/

public section

open Set Real TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture

namespace TauCeti.Floer

/-- The output end, read in the positive end chart `φ'_∞`, lies at the norm `2 exp (2πs)`. -/
theorem norm_equivRealProdCLM_symm_positiveEndChart_inf (s t : ℝ) :
    ‖Complex.equivRealProdCLM.symm (positiveEndChart inf (s, t))‖ = 2 * exp (2 * π * s) := by
  have h := norm_cylindricalEndLift_sub_endCenter inf
    (Complex.equivRealProdCLM.symm (inf.endSign • (s, t)))
  rw [positiveEndChart_apply, equivRealProdCLM_symm_endChart]
  simpa [endRadius_def] using h

/-- Beyond the height `max R 0` of the output end, points are at distance at least `R` from `0`. -/
theorem le_norm_equivRealProdCLM_symm_positiveEndChart_inf {R : ℝ} {ζ : ℝ × ℝ}
    (hζ : max R 0 ≤ ζ.1) : R ≤ ‖Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)‖ := by
  obtain ⟨s, t⟩ := ζ
  rw [norm_equivRealProdCLM_symm_positiveEndChart_inf]
  have := add_one_le_exp (2 * π * s)
  nlinarith [le_max_left R 0, le_max_right R 0, two_le_pi]

/-- **The output end chart moved by `v` leaves every compact set** of the plane as `s → +∞`, since
`|φ'_∞(s, t)| = 2 e^{2πs}`. -/
theorem exists_forall_le_fst_positiveEndChart_inf_add_notMem (v : ℝ × ℝ) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) : ∃ N, ∀ ζ : ℝ × ℝ, N ≤ ζ.1 → positiveEndChart inf ζ + v ∉ K := by
  obtain ⟨r, hr⟩ := hK.exists_bound_of_continuousOn
    (Complex.equivRealProdCLM.symm.continuous.continuousOn (s := K))
  set k := ‖Complex.equivRealProdCLM.symm v‖
  refine ⟨max (r + k + 1) 0, fun ζ hs hζK ↦ ?_⟩
  have h := hr _ hζK
  rw [map_add] at h
  have hR := le_norm_equivRealProdCLM_symm_positiveEndChart_inf (R := r + k + 1) hs
  have htri := norm_le_add_norm_add (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ))
    (Complex.equivRealProdCLM.symm v)
  linarith

/-- Away from `0`, a point of norm at most `2 exp (2πR)` lies at height at most `R` on the output
end. -/
theorem fst_positiveEndCoord_inf_le_of_norm_le {R : ℝ} {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ 0)
    (h : ‖Complex.equivRealProdCLM.symm z‖ ≤ 2 * exp (2 * π * R)) :
    (positiveEndCoord inf z).1 ≤ R :=
  not_lt.1 fun h' ↦ (lt_fst_positiveEndCoord_inf_iff hz).1 h' |>.not_ge h

/-- The end chart `φ_∞` of the end at `∞` sends `(s, t)` to the circle of radius
`2 exp (-2πs)`. -/
theorem norm_equivRealProdCLM_symm_endChart_inf (z : ℝ × ℝ) :
    ‖Complex.equivRealProdCLM.symm (endChart inf z)‖ = 2 * exp (-(2 * π * z.1)) := by
  have h := norm_cylindricalEndLift_sub_endCenter inf (Complex.equivRealProdCLM.symm z)
  rw [endCenter_inf, sub_zero, endRadius_def, endScale_inf] at h
  rw [equivRealProdCLM_symm_endChart, h]
  simp

/-- A point `(s, t)` of the end at `∞` with `-ρ ≤ s` lies, read in the end chart `φ_∞`, in the disc
`‖w‖ ≤ 2 exp (2πρ)`. -/
theorem norm_equivRealProdCLM_symm_endChart_inf_le {ρ : ℝ} {z : ℝ × ℝ} (hz : -ρ ≤ z.1) :
    ‖Complex.equivRealProdCLM.symm (endChart inf z)‖ ≤ 2 * exp (2 * π * ρ) := by
  rw [norm_equivRealProdCLM_symm_endChart_inf]
  gcongr
  nlinarith [pi_pos]

/-- The signed longitudinal coordinate of the end at `∞` at the image of `(s, t)` under the end
chart `φ_∞` is `-s`. -/
theorem endSign_mul_re_endCoord_endChart_inf (z : ℝ × ℝ) :
    inf.endSign * (inf.endCoord (Complex.equivRealProdCLM.symm (endChart inf z))).re = -z.1 := by
  rw [re_endCoord_endChart, endSign_inf, neg_one_mul]

/-- The coordinate `-s` of the output end recentred at `c` is bounded above on every compact
set. -/
theorem exists_forall_fst_positiveEndCoord_inf_sub_le {c : ℝ} {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    ∃ N, ∀ z ∈ K, (positiveEndCoord inf (z - (c, 0))).1 ≤ N := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (f := fun z ↦ Complex.equivRealProdCLM.symm z - c)
    (Complex.equivRealProdCLM.symm.continuous.sub continuous_const).continuousOn
  refine ⟨|M|, fun z hz ↦ ?_⟩
  rw [fst_positiveEndCoord, endSign_inf, neg_one_mul,
    TauCeti.Complex.equivRealProdCLM_symm_sub_prodMk_zero]
  refine neg_re_endCoord_inf_le (abs_nonneg M) ((hM z hz).trans ?_)
  -- `M ≤ |M| ≤ 2 exp (2π|M|)`, from `exp x ≥ 1 + x`.
  have h₁ := add_one_le_exp (2 * π * |M|)
  nlinarith [le_abs_self M, abs_nonneg M, two_le_pi]

/-- The output end, read in the positive end chart `φ'_∞` at `(s, t)`, lies in the direction
`exp (2π i t)`. -/
theorem equivRealProdCLM_symm_positiveEndChart_inf_div_norm (ζ : ℝ × ℝ) :
    Complex.equivRealProdCLM.symm (positiveEndChart inf ζ) /
        ‖Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)‖ =
      Complex.exp ((2 * π * ζ.2 : ℝ) * Complex.I) := by
  obtain ⟨s, t⟩ := ζ
  have h : Complex.equivRealProdCLM.symm (positiveEndChart inf (s, t)) =
      (2 * Real.exp (2 * π * s) : ℝ) * Complex.exp ((2 * π * t : ℝ) * Complex.I) := by
    rw [positiveEndChart_apply, equivRealProdCLM_symm_endChart, cylindricalEndLift_inf,
      endSign_inf]
    simp only [neg_smul, one_smul, Prod.neg_mk, Complex.equivRealProdCLM_symm_apply,
      Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_exp]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [norm_equivRealProdCLM_symm_positiveEndChart_inf, h]
  have h2 : ((2 * Real.exp (2 * π * s) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  field_simp

/-- A point at distance more than `2` from `0` lies in the image of the band `(0, ∞) × [0, 1)`
under the positive end chart of the output end. -/
theorem mem_image_positiveEndChart_inf_of_two_lt_norm {v : ℝ × ℝ}
    (hv : 2 < ‖Complex.equivRealProdCLM.symm v‖) :
    v ∈ positiveEndChart inf '' (Ioi 0 ×ˢ Ico 0 1) := by
  have hv0 : Complex.equivRealProdCLM.symm v ≠ 0 := norm_pos_iff.1 (by linarith)
  refine ⟨endBandCoord inf v, ⟨?_, (endBandCoord_mem inf v).2⟩,
    positiveEndChart_endBandCoord inf (by rwa [endCenter_inf])⟩
  rw [endBandCoord_apply, mem_Ioi, lt_fst_positiveEndCoord_inf_iff hv0, mul_zero, exp_zero,
    mul_one]
  exact hv

/-- A point beyond the height `T + 1` of the standard end chart `φ'_∞` of the output end, with
`T ≥ 0`, lies beyond the height `T` of the end chart `c + φ'_∞` recentred at `c`, for `|c| ≤ 1`:
it is `φ'_∞(ζ') + c` for some `ζ' = (s, t)` with `s > T` and `t ∈ [0, 1)`. -/
theorem exists_positiveEndChart_inf_eq_add {c : ℝ} (hc : |c| ≤ 1) {T : ℝ} (hT : 0 ≤ T)
    {ζ : ℝ × ℝ} (hζ : T + 1 < ζ.1) :
    ∃ ζ' : ℝ × ℝ, T < ζ'.1 ∧ ζ'.2 ∈ Ico (0 : ℝ) 1 ∧
      positiveEndChart inf ζ = positiveEndChart inf ζ' + (c, 0) := by
  set w := positiveEndChart inf ζ - (c, 0)
  have hz0 := equivRealProdCLM_symm_positiveEndChart_ne_endCenter inf ζ
  rw [endCenter_inf] at hz0
  have hz := (lt_fst_positiveEndCoord_inf_iff hz0).1 (by
    rwa [fst_positiveEndCoord_positiveEndChart])
  have hcn : ‖(c : ℂ)‖ ≤ 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  -- `|w| ≥ |φ'_∞(ζ)| - 1 > 2 exp (2π (T + 1)) - 1 ≥ 2 exp (2π T)`.
  have hw : 2 * exp (2 * π * T) < ‖Complex.equivRealProdCLM.symm w‖ := by
    have hsub : Complex.equivRealProdCLM.symm w =
        Complex.equivRealProdCLM.symm (positiveEndChart inf ζ) - c :=
      TauCeti.Complex.equivRealProdCLM_symm_sub_prodMk_zero _ c
    have hexp := two_mul_exp_two_pi_mul_add_one_le T (by linarith)
    rw [hsub]
    linarith [norm_sub_norm_le (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) (c : ℂ)]
  have hw0 : Complex.equivRealProdCLM.symm w ≠ 0 :=
    norm_pos_iff.1 ((by positivity : 0 < 2 * exp (2 * π * T)).trans hw)
  refine ⟨endBandCoord inf w, ?_, (endBandCoord_mem inf w).2, ?_⟩
  · rw [endBandCoord_apply]
    exact (lt_fst_positiveEndCoord_inf_iff hw0).2 hw
  · rw [positiveEndChart_endBandCoord inf (by rwa [endCenter_inf]), sub_add_cancel]

/-- If `φ'_∞(ζ) = φ'_∞(ζ') + c`, then, read in `ℂ`, the point `φ'_∞(ζ')` is `φ'_∞(ζ) - c`. -/
theorem equivRealProdCLM_symm_positiveEndChart_inf_eq_sub {c : ℝ} {ζ ζ' : ℝ × ℝ}
    (hζζ' : positiveEndChart inf ζ = positiveEndChart inf ζ' + (c, 0)) :
    Complex.equivRealProdCLM.symm (positiveEndChart inf ζ') =
      Complex.equivRealProdCLM.symm (positiveEndChart inf ζ) - c := by
  rw [hζζ', TauCeti.Complex.equivRealProdCLM_symm_add_prodMk_zero, add_sub_cancel_right]

/-- On the part `s ≥ 0` of the output end, the point `φ'_∞(ζ)` is at distance at least `2` from
`0`. -/
theorem two_le_norm_equivRealProdCLM_symm_positiveEndChart_inf {ζ : ℝ × ℝ} (hζ : 0 ≤ ζ.1) :
    2 ≤ ‖Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)‖ := by
  rw [norm_equivRealProdCLM_symm_positiveEndChart_inf ζ.1 ζ.2]
  have := add_one_le_exp (2 * π * ζ.1)
  nlinarith [pi_pos]

/-- On the part `s ≥ 0` of the output end, the point `φ'_∞(ζ)` misses every point `c` of the open
disc `|c| < 2`. -/
theorem equivRealProdCLM_symm_positiveEndChart_inf_ne_of_norm_lt_two {c : ℂ} (hc : ‖c‖ < 2)
    {ζ : ℝ × ℝ} (hζ : 0 ≤ ζ.1) : Complex.equivRealProdCLM.symm (positiveEndChart inf ζ) ≠ c :=
  ne_of_apply_ne norm (hc.trans_le (two_le_norm_equivRealProdCLM_symm_positiveEndChart_inf hζ)).ne'

/-- Half a period along the output end is the half turn `w ↦ -w` of the plane. -/
theorem positiveEndChart_inf_add_half (s t : ℝ) :
    positiveEndChart inf (s, t + 1 / 2) = -positiveEndChart inf (s, t) := by
  have h := cylindricalEndLift_inf_add_I_div_two
    (Complex.equivRealProdCLM.symm (-s, -(t + 1 / 2)))
  have hz : Complex.equivRealProdCLM.symm (-s, -(t + 1 / 2)) + Complex.I / 2 =
      Complex.equivRealProdCLM.symm (-s, -t) := by
    apply Complex.ext <;> simp
  rw [hz] at h
  rw [positiveEndChart_inf, positiveEndChart_inf, endChart_apply, endChart_apply, h, map_neg,
    neg_neg]

/-- A point beyond the height `0` of the output end, translated by `c` with `|c| ≤ 1`, lies on
the pair of pants `S`: the point `w = φ'_∞(ζ)` has `|w| > 2`, so `w + c` is neither `0` nor `1`. -/
theorem positiveEndChart_inf_add_mem_thricePuncturedSphereReal {c : ℝ} (hc : |c| ≤ 1)
    {ζ : ℝ × ℝ} (hζ : 0 < ζ.1) : positiveEndChart inf ζ + (c, 0) ∈ thricePuncturedSphereReal := by
  set w := Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)
  have hw : 2 < ‖w‖ := by
    rw [norm_equivRealProdCLM_symm_positiveEndChart_inf ζ.1 ζ.2]
    have := exp_lt_exp.2 (by positivity : (0 : ℝ) < 2 * π * ζ.1)
    rw [exp_zero] at this
    linarith
  have hcn : ‖(c : ℂ)‖ ≤ 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  rw [mem_thricePuncturedSphereReal_iff, TauCeti.Complex.equivRealProdCLM_symm_add_prodMk_zero]
  constructor
  · intro h
    rw [show w = -(c : ℂ) by linear_combination h, norm_neg] at hw
    linarith
  · intro h
    have h₁ := norm_sub_le (1 : ℂ) (c : ℂ)
    rw [show w = 1 - (c : ℂ) by linear_combination h] at hw
    rw [norm_one] at h₁
    linarith

/-- Beyond the height `T + 1` of the output end recentred at `c` with `|c| ≤ 1`, a point lies
beyond the height `T ≥ 0` of the output end. -/
theorem lt_fst_positiveEndCoord_inf_of_add_one_lt {c : ℝ} (hc : |c| ≤ 1) {T : ℝ}
    (hT : 0 ≤ T) {z : ℝ × ℝ} (hz : T + 1 < (positiveEndCoord inf (z - (c, 0))).1) :
    T < (positiveEndCoord inf z).1 := by
  have h0 := inf.ne_endCenter_of_endSign_mul_re_endCoord_pos
    (w := Complex.equivRealProdCLM.symm (z - (c, 0))) (by rw [← fst_positiveEndCoord]; linarith)
  rw [endCenter_inf] at h0
  have h := (lt_fst_positiveEndCoord_inf_iff h0).1 hz
  rw [TauCeti.Complex.equivRealProdCLM_symm_sub_prodMk_zero] at h
  have hcz := norm_sub_le (Complex.equivRealProdCLM.symm z) (c : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs] at hcz
  have h₁ := two_mul_exp_two_pi_mul_add_one_le T (by linarith)
  have hpos : 2 * exp (2 * π * T) < ‖Complex.equivRealProdCLM.symm z‖ := by linarith
  have hz0 : Complex.equivRealProdCLM.symm z ≠ 0 :=
    norm_pos_iff.1 ((by positivity : (0 : ℝ) < 2 * exp (2 * π * T)).trans hpos)
  exact (lt_fst_positiveEndCoord_inf_iff hz0).2 hpos

/-- Beyond the height `1` of the output end recentred at `c` with `|c| ≤ 1`, a point lies in `S`,
and beyond the height `0` of the output end. -/
theorem mem_thricePuncturedSphereReal_and_pos_of_one_lt {c : ℝ} (hc : |c| ≤ 1)
    {z : ℝ × ℝ} (hz : 1 < (positiveEndCoord inf (z - (c, 0))).1) :
    z ∈ thricePuncturedSphereReal ∧ 0 < (positiveEndCoord inf z).1 := by
  have h := lt_fst_positiveEndCoord_inf_of_add_one_lt hc le_rfl (by linarith)
  refine ⟨mem_thricePuncturedSphereReal_of_two_le_norm ?_, h⟩
  have hz0 := inf.ne_endCenter_of_endSign_mul_re_endCoord_pos
    (w := Complex.equivRealProdCLM.symm z) (by rwa [← fst_positiveEndCoord])
  rw [endCenter_inf] at hz0
  have := (lt_fst_positiveEndCoord_inf_iff hz0).1 h
  rw [mul_zero, exp_zero, mul_one] at this
  exact this.le

/-- Far out, the output end recentred at a real number `c` avoids `0`, `1` and a finite set `Z`:
the point `φ'_∞(s, t)` has norm `2 exp (2πs)`, which exceeds `|c|` and the norms of the points of
`Z` by more than `1` once `s` is large. -/
theorem exists_forall_positiveEndChart_inf_add_mem_sdiff (c : ℝ) (Z : Finset (ℝ × ℝ)) :
    ∃ T, ∀ ζ : ℝ × ℝ, T < ζ.1 →
      positiveEndChart inf ζ + (c, 0) ∈ thricePuncturedSphereReal \ ↑Z := by
  set S := ∑ z ∈ Z, ‖Complex.equivRealProdCLM.symm z‖
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hZ (z : ℝ × ℝ) (hz : z ∈ Z) : ‖Complex.equivRealProdCLM.symm z‖ ≤ S :=
    Finset.single_le_sum (f := fun z ↦ ‖Complex.equivRealProdCLM.symm z‖)
      (fun _ _ ↦ norm_nonneg _) hz
  refine ⟨1 + |c| + S, fun ⟨s, t⟩ hs ↦ ?_⟩
  -- The recentred point has norm more than `s + 1`.
  have hfar : s + 1 < ‖Complex.equivRealProdCLM.symm (positiveEndChart inf (s, t) + (c, 0))‖ := by
    have h1 : s + 1 + |c| < 2 * exp (2 * π * s) := by
      nlinarith [add_one_le_exp (2 * π * s), two_le_pi, abs_nonneg c]
    rw [TauCeti.Complex.equivRealProdCLM_symm_add_prodMk_zero]
    have h2 := norm_sub_le (Complex.equivRealProdCLM.symm (positiveEndChart inf (s, t)) + c) (c : ℂ)
    rw [add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs,
      norm_equivRealProdCLM_symm_positiveEndChart_inf] at h2
    linarith
  refine ⟨⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩, fun hz ↦ ?_⟩
  · rw [h0, norm_zero] at hfar
    linarith [abs_nonneg c]
  · rw [h0, norm_one] at hfar
    linarith [abs_nonneg c]
  · linarith [hZ _ hz, abs_nonneg c]

/-- A point of the pair of pants `S` outside the truncation `S_{T+1}`, for `T ≥ 0`, lies beyond the
height `T` of an input end, or beyond the height `T` of the end chart `c + φ'_∞` of the output end
recentred at `c`, for `|c| ≤ 1`. -/
theorem exists_lt_fst_positiveEndCoord_or_eq_positiveEndChart_inf_add_of_notMem_truncation {c : ℝ}
    (hc : |c| ≤ 1) {T : ℝ} (hT : 0 ≤ T) {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal)
    (hzT : Complex.equivRealProdCLM.symm z ∉ truncation (T + 1)) :
    (∃ q, q ≠ inf ∧ T < (positiveEndCoord q z).1) ∨
      ∃ ζ : ℝ × ℝ, T < ζ.1 ∧ z = positiveEndChart inf ζ + (c, 0) := by
  obtain ⟨q, hq⟩ := exists_lt_fst_positiveEndCoord_of_notMem_truncation hz hzT
  by_cases hqi : q = inf
  · subst hqi
    obtain ⟨ζ, hζ, -, hzζ⟩ := exists_positiveEndChart_inf_eq_add hc hT hq
    refine .inr ⟨ζ, hζ, ?_⟩
    rw [← hzζ, positiveEndChart_positiveEndCoord inf
      (ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) inf)]
  · exact .inl ⟨q, hqi, by linarith⟩

/-- If a map vanishes at `z + (c, 0)` for every `z` beyond the height `R₀` of the output end, it
vanishes with its derivative at `z + (c, 0)` for every `z` strictly beyond the heights `R₀` and `0`
of the output end. This is the counterpart, for the output end recentred at `c`, of
`TauCeti.Floer.eq_zero_and_fderiv_eq_zero_of_lt_fst_positiveEndCoord`. -/
theorem eq_zero_and_fderiv_eq_zero_of_lt_fst_positiveEndCoord_inf_add {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℝ × ℝ → V} {c R₀ : ℝ}
    (hd₀ : ∀ z : ℝ × ℝ, R₀ ≤ (positiveEndCoord inf z).1 → d (z + (c, 0)) = 0) {z : ℝ × ℝ}
    (hz : 0 < (positiveEndCoord inf z).1) (hR : R₀ < (positiveEndCoord inf z).1) :
    d (z + (c, 0)) = 0 ∧ fderiv ℝ d (z + (c, 0)) = 0 := by
  -- Apply the untranslated lemma to the translate `d (· + (c, 0))`.
  obtain ⟨h₀, h₁⟩ := eq_zero_and_fderiv_eq_zero_of_lt_fst_positiveEndCoord
    (d := fun w ↦ d (w + (c, 0))) (q := inf) (fun w _ hw ↦ hd₀ w hw)
    (mem_thricePuncturedSphereReal_of_pos_fst_positiveEndCoord hz) hR
  exact ⟨h₀, by rwa [fderiv_comp_add_right] at h₁⟩

/-- **End structures agreeing with regular ones along the recentred output end are as regular.**
If the structures `J` are `Cⁿ` jointly in `(z, y)` on `U × V` and, at some height `s` of the output
end recentred at `c`, the chart `t ↦ φ'_∞(s, t) + (c, 0)` lands in `U` and `J` there is the end
structure `J_e(t)`, then `J_e` is `Cⁿ` jointly in `(t, y)`. This is the counterpart, for the output
end recentred at `c` and structures regular on `U` only, of
`TauCeti.Floer.PSSPlane.contDiff_uncurry_endStructure_of_eq`. -/
theorem contDiff_uncurry_endStructure_of_eq_positiveEndChart_inf_add {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    {U : Set (ℝ × ℝ)} {c s : ℝ} {n : WithTop ℕ∞}
    (hJ : ContDiffOn ℝ n (Function.uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (U ×ˢ univ))
    (hU : ∀ t, positiveEndChart inf (s, t) + (c, 0) ∈ U)
    (hJeq : ∀ t, J (positiveEndChart inf (s, t) + (c, 0)) = Je t) :
    ContDiff ℝ n (Function.uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap) :=
  contDiff_uncurry_of_comp_eq hJ (((contDiff_positiveEndChart inf n).comp
    (contDiff_const.prodMk contDiff_id)).add contDiff_const) hU
    fun t ↦ congrArg (fun A y ↦ (A y).toLinearMap.toContinuousLinearMap) (hJeq t)

/-- **The pole chart of the output plane at the long-neck end.** The end chart
`φ_∞(z) = 2 exp (-2π z)` of the output end, followed by the chart `y ↦ λ_R y⁻¹` with
`λ_R = 4 exp (2π (R + 3))`, is the positive end chart of the output end translated by `R + 3`. -/
theorem smul_realChart_inv_endChart_inf (R : ℝ) (z : ℝ × ℝ) :
    (4 * Real.exp (2 * Real.pi * (R + 3))) •
        TauCeti.Complex.realChart (fun ζ ↦ ζ⁻¹) (endChart .inf z) =
      positiveEndChart .inf (z + (R + 3, 0)) := by
  rw [positiveEndChart_apply, endChart_apply, endChart_apply, TauCeti.Complex.realChart_apply,
    ContinuousLinearEquiv.symm_apply_apply, ← map_smul]
  congr 1
  obtain ⟨s, t⟩ := z
  simp only [Puncture.endSign_inf, Puncture.cylindricalEndLift_inf, Complex.real_smul,
    Complex.ofReal_mul, Complex.ofReal_exp, Complex.equivRealProdCLM_symm_apply, Prod.smul_mk,
    Prod.mk_add_mk, smul_eq_mul, add_zero, Complex.ofReal_ofNat, Complex.ofReal_add,
    Complex.ofReal_neg, Complex.ofReal_one]
  -- Collect the two exponentials into one, leaving the constant `4 * 2⁻¹ = 2` in front.
  rw [mul_inv, ← Complex.exp_neg, mul_mul_mul_comm, ← Complex.exp_add]
  congr 1
  · norm_num
  · congr 1
    ring

/-- **The positive end chart of the output end recentred at a real `c`.** The positive end chart
`φ'_∞(ζ) = φ_∞(-ζ)` of the output end followed by the translation `w ↦ c + 1 w` is
`ζ ↦ φ_∞(-ζ) + (c, 0)`. -/
theorem realChart_ofReal_add_one_mul_positiveEndChart_inf (c : ℝ) (ζ : ℝ × ℝ) :
    TauCeti.Complex.realChart (fun w ↦ c + 1 * w) (positiveEndChart inf ζ) =
      endChart inf (-ζ) + (c, 0) := by
  rw [TauCeti.Complex.realChart_ofReal_add_one_mul, positiveEndChart_apply, endSign_inf,
    neg_one_smul]

/-- **A map read in the positive end chart of the output end recentred at a real `c`.** Reading
`u` through the translation `w ↦ c + 1 w` of the positive end chart `φ'_∞(ζ) = φ_∞(-ζ)` of the
output end is the map `ζ ↦ u(φ_∞(-ζ) + (c, 0))`. -/
theorem comp_realChart_ofReal_add_one_mul_comp_positiveEndChart_inf {α : Type*}
    (u : ℝ × ℝ → α) (c : ℝ) :
    (u ∘ TauCeti.Complex.realChart fun w ↦ c + 1 * w) ∘ positiveEndChart inf =
      fun ζ ↦ u (endChart inf (-ζ) + (c, 0)) :=
  funext fun ζ ↦ congrArg u (realChart_ofReal_add_one_mul_positiveEndChart_inf c ζ)

/-! ### The output end recentred at `c` -/

/-- **The offset of an end** when the output end is recentred at `c`: the translation `(c, 0)` on
the output end, and `0` on the two input ends. -/
noncomputable def endOffset (c : ℝ) (r : Puncture) : ℝ × ℝ :=
  (Pi.single inf (c, 0) : Puncture → ℝ × ℝ) r

/-- The offset of the output end is `(c, 0)`. -/
@[simp]
theorem endOffset_inf (c : ℝ) : endOffset c inf = (c, 0) :=
  Pi.single_eq_same _ _

/-- The input ends are not moved. -/
theorem endOffset_of_ne {c : ℝ} {r : Puncture} (hr : r ≠ inf) : endOffset c r = 0 :=
  Pi.single_eq_of_ne hr _

/-- Recentring at `0` moves no end. -/
@[simp]
theorem endOffset_zero (r : Puncture) : endOffset 0 r = 0 := by
  rw [endOffset, Prod.mk_zero_zero, Pi.single_zero, Pi.zero_apply]

/-- **The positive end charts with output end recentred at `c`.** On the input ends this is the
positive end chart `φ'_r` (`TauCeti.Floer.positiveEndChart`), and on the output end it is
`ζ ↦ φ'_∞(ζ) + c`. For `0 ≤ c ≤ 1` these are the ends on which the member `c` of the
input-exchange family `TauCeti.Floer.exchangePerturbation` is cylindrical. -/
noncomputable def exchangeEndChart (c : ℝ) (r : Puncture) (ζ : ℝ × ℝ) : ℝ × ℝ :=
  positiveEndChart r ζ + endOffset c r

/-- On the output end, the recentred chart is `ζ ↦ φ'_∞(ζ) + c`. -/
theorem exchangeEndChart_inf (c : ℝ) (ζ : ℝ × ℝ) :
    exchangeEndChart c inf ζ = positiveEndChart inf ζ + (c, 0) := by
  rw [exchangeEndChart, endOffset_inf]

/-- On an input end, the recentred chart is the positive end chart. -/
theorem exchangeEndChart_of_ne_inf (c : ℝ) {r : Puncture} (hr : r ≠ inf) (ζ : ℝ × ℝ) :
    exchangeEndChart c r ζ = positiveEndChart r ζ := by
  rw [exchangeEndChart, endOffset_of_ne hr, add_zero]

/-- Recentring at `0` changes nothing. -/
@[simp]
theorem exchangeEndChart_zero (r : Puncture) : exchangeEndChart 0 r = positiveEndChart r := by
  funext ζ
  rw [exchangeEndChart, endOffset_zero, add_zero]

/-- The recentred charts have period one in the angular coordinate. -/
theorem exchangeEndChart_add_one (c : ℝ) (r : Puncture) (s t : ℝ) :
    exchangeEndChart c r (s, t + 1) = exchangeEndChart c r (s, t) := by
  rw [exchangeEndChart, exchangeEndChart, positiveEndChart_add_one]

/-- The exchange `w ↦ 1 - w` carries the end at `0` to the end at `1`. -/
theorem const_sub_exchangeEndChart_zero (c c' : ℝ) (ζ : ℝ × ℝ) :
    (1, 0) - exchangeEndChart c zero ζ = exchangeEndChart c' one ζ := by
  rw [exchangeEndChart_of_ne_inf c (by decide), exchangeEndChart_of_ne_inf c' (by decide),
    positiveEndChart_of_endSign_eq_one endSign_zero, positiveEndChart_of_endSign_eq_one endSign_one,
    endChart_apply, endChart_apply, ← one_sub_cylindricalEndLift_zero]
  apply Complex.equivRealProdCLM.symm.injective
  simp

/-- The exchange `w ↦ 1 - w` carries the end at `1` to the end at `0`. -/
theorem const_sub_exchangeEndChart_one (c c' : ℝ) (ζ : ℝ × ℝ) :
    (1, 0) - exchangeEndChart c one ζ = exchangeEndChart c' zero ζ := by
  rw [← const_sub_exchangeEndChart_zero c', sub_sub_cancel]

/-- The exchange `w ↦ 1 - w` carries the output end recentred at `c` to the output end recentred at
`1 - c`, rotated by half a period. -/
theorem const_sub_exchangeEndChart_inf (c s t : ℝ) :
    (1, 0) - exchangeEndChart c inf (s, t) = exchangeEndChart (1 - c) inf (s, t + 1 / 2) := by
  rw [exchangeEndChart_inf, exchangeEndChart_inf, positiveEndChart_inf_add_half]
  ext
  · simp only [Prod.fst_sub, Prod.fst_add, Prod.fst_neg]
    ring
  · simp only [Prod.snd_sub, Prod.snd_add, add_zero, zero_sub, Prod.snd_neg]

end TauCeti.Floer
