/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RootsOfUnity.TwistedDescent
public import TauCeti.Analysis.Complex.UpperHalfPlane.Disc.Coordinate
public import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold

/-!
# Weighted pullbacks in the disc coordinate

The weight-k pullback is the inverse disc-coordinate pullback multiplied by `(1 - w) ^ (-k)`.
If `g • z = z` and `f (g • τ) = denom g τ ^ k • f τ` for every `τ`, rotating the disc coordinate
by `denom g z ^ (-2)` multiplies the pullback by the weight character `denom g z ^ k`.
The API covers the centre value, linearity, products of weights and vector-valued Taylor support.
The definition needs only a complex scalar action; algebraic and rotation laws use the
corresponding action and addition laws. A norm on the target is used only for analytic and
derivative results.

At `w = discCoordinate z τ`, it is the automorphy untwist `((τ : ℂ) - conj z) ^ k • f τ`
multiplied by the constant `((z : ℂ) - conj z) ^ (-k)`.

## References

* H. Larson and G. Smith, *Congruence Properties of Taylor Coefficients of Modular Forms*,
  arXiv:1406.2999v1, equation (1) and Example 1.4.
-/

public section

noncomputable section

open Complex Filter Matrix.SpecialLinearGroup Metric ModularGroup UpperHalfPlane
open scoped ComplexConjugate Manifold MatrixGroups Topology

namespace UpperHalfPlane

variable {E : Type*}

/-- The weight-`k` pullback of a function on the upper half-plane along the inverse disc
coordinate centred at `z`. -/
public noncomputable def discPullback [SMul ℂ E] (z : ℍ) (k : ℤ) (f : ℍ → E) (w : ℂ) : E :=
  (1 - w) ^ (-k) • f (ofComplex (((z : ℂ) - conj (z : ℂ) * w) / (1 - w)))

theorem discPullback_def [SMul ℂ E] (z : ℍ) (k : ℤ) (f : ℍ → E) (w : ℂ) :
    z.discPullback k f w =
      (1 - w) ^ (-k) • f (ofComplex (((z : ℂ) - conj (z : ℂ) * w) / (1 - w))) :=
  by rw [discPullback]

@[simp]
theorem discPullback_zero [Zero E] [SMulZeroClass ℂ E]
    (z : ℍ) (k : ℤ) : z.discPullback k (0 : ℍ → E) = 0 := by
  funext w
  simp [discPullback]

/-- The disc pullback takes the value of the original function at its centre. -/
@[simp]
theorem discPullback_apply_zero [MulAction ℂ E] (z : ℍ) (k : ℤ) (f : ℍ → E) :
    z.discPullback k f 0 = f z := by
  simp [discPullback, ofComplex_apply]

/-- The disc pullback preserves addition at a fixed weight. -/
theorem discPullback_add [AddZeroClass E] [DistribSMul ℂ E] (z : ℍ) (k : ℤ) (f g : ℍ → E) :
    z.discPullback k (f + g) = z.discPullback k f + z.discPullback k g := by
  funext w
  simp [discPullback, smul_add]

/-- The disc pullback commutes with constant complex scalar multiplication. -/
theorem discPullback_const_smul [SMul ℂ E] [SMulCommClass ℂ ℂ E]
    (z : ℍ) (k : ℤ) (c : ℂ) (f : ℍ → E) :
    z.discPullback k (c • f) = c • z.discPullback k f := by
  funext w
  simp only [discPullback, Pi.smul_apply]
  exact smul_comm _ _ _

/-- The pullback of a product has the sum of the two weights. -/
theorem discPullback_mul (z : ℍ) (k l : ℤ) (f g : ℍ → ℂ) {w : ℂ} (hw : w ≠ 1) :
    z.discPullback (k + l) (f * g) w = z.discPullback k f w * z.discPullback l g w := by
  have hne : (1 : ℂ) - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw)
  simp only [discPullback, neg_add, zpow_add₀ hne, Pi.mul_apply, smul_eq_mul]
  ring

/-- The disc pullback of a holomorphic function is analytic on the open unit disc. -/
theorem analyticOnNhd_discPullback [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (z : ℍ) (k : ℤ) {f : ℍ → E}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, E) f) :
    AnalyticOnNhd ℂ (z.discPullback k f) (Metric.ball 0 1) := by
  intro w hw
  let q : ℂ → ℂ := fun w ↦ ((z : ℂ) - conj (z : ℂ) * w) / (1 - w)
  have hq : AnalyticAt ℂ q w := analyticOnNhd_discCoordinateHomeomorph_symm z w hw
  have hw' : ‖w‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hw
  have hqpos : 0 < (q w).im := by
    have hpos := ((discCoordinateHomeomorph z).symm (Complex.UnitDisc.mk w hw')).im_pos
    rw [← coe_im, coe_discCoordinateHomeomorph_symm_apply, Complex.UnitDisc.coe_mk] at hpos
    simpa only [q] using hpos
  have hF : AnalyticAt ℂ (fun w ↦ f (ofComplex (q w))) w := by
    have hfq := (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex hf
      hqpos).comp hq
    simpa only [Function.comp_def] using hfq
  have hw1 : w ≠ 1 := by
    intro h
    rw [h, norm_one] at hw'
    exact (lt_irrefl 1) hw'
  have hp : AnalyticAt ℂ (fun w : ℂ ↦ (1 - w) ^ (-k)) w :=
    (analyticAt_const.sub analyticAt_id).zpow (sub_ne_zero.mpr (Ne.symm hw1))
  rw [show z.discPullback k f = fun w ↦
      (1 - w) ^ (-k) • f (ofComplex (((z : ℂ) - conj (z : ℂ) * w) / (1 - w))) by
    funext w
    rw [discPullback_def]]
  have h := hp.fun_smul hF
  simpa only [q] using h

/-- At a point represented by its disc coordinate, the disc pullback is a fixed nonzero scalar
times the untwisted local section `((τ : ℂ) - conj z) ^ k • f τ`. -/
theorem discPullback_discCoordinate [MulAction ℂ E] (z τ : ℍ) (k : ℤ) (f : ℍ → E) :
    z.discPullback k f (discCoordinate z τ) =
      ((z : ℂ) - conj (z : ℂ)) ^ (-k) •
        (((τ : ℂ) - conj (z : ℂ)) ^ k • f τ) := by
  have hτ : (τ : ℂ) - conj (z : ℂ) ≠ 0 := coe_sub_conj_ne_zero z τ
  have hnorm := norm_discCoordinate_lt_one z τ
  have hinv :
      ofComplex (((z : ℂ) - conj (z : ℂ) * discCoordinate z τ) /
        (1 - discCoordinate z τ)) = τ := by
    rw [ofComplex_discCoordinateInv z hnorm]
    have hm : Complex.UnitDisc.mk (discCoordinate z τ) hnorm = discCoordinateHomeomorph z τ := by
      exact Complex.UnitDisc.coe_injective
        (by rw [Complex.UnitDisc.coe_mk, coe_discCoordinateHomeomorph_apply])
    rw [hm]
    exact (discCoordinateHomeomorph z).symm_apply_apply τ
  rw [discPullback, hinv, discCoordinate_def]
  have hone : 1 - (((τ : ℂ) - (z : ℂ)) / ((τ : ℂ) - conj (z : ℂ))) =
      ((z : ℂ) - conj (z : ℂ)) / ((τ : ℂ) - conj (z : ℂ)) := by
    field_simp
    ring
  rw [hone, div_zpow]
  simp only [zpow_neg, smul_smul]
  congr 1
  simp only [div_eq_mul_inv, inv_inv]

/-- If `g` fixes `z` and `f` satisfies the weight-`k` law under `g`, rotating the disc coordinate
by `denom g z ^ (-2)` multiplies the disc pullback by `denom g z ^ k`. -/
theorem discPullback_denom_zpow_mul_discCoordinate_of_smul_eq_self [MulAction ℂ E]
    {g : SL(2, ℝ)} {z : ℍ}
    (hg : g • z = z)
    {k : ℤ} {f : ℍ → E}
    (hf : ∀ τ : ℍ, f (g • τ) = denom (mapGL ℝ g) τ ^ k • f τ) (τ : ℍ) :
    z.discPullback k f (denom (mapGL ℝ g) z ^ (-2 : ℤ) * discCoordinate z τ) =
      denom (mapGL ℝ g) z ^ k • z.discPullback k f (discCoordinate z τ) := by
  have hD : denom (mapGL ℝ g) τ ≠ 0 := denom_ne_zero _ _
  have hcoord : discCoordinate z (g • τ) =
      denom (mapGL ℝ g) z ^ (-2 : ℤ) * discCoordinate z τ := by
    rw [discCoordinate_specialLinearGroup_smul_of_smul_eq_self hg]
    have hmap : mapGL ℝ g = toGL g := by
      ext i j
      simp [mapGL_coe_matrix]
    rw [← hmap]
    rw [Matrix.SpecialLinearGroup.conj_denom_eq_inv_of_smul_eq_self hg]
    rw [div_eq_mul_inv]
    norm_num [zpow_neg, pow_two, mul_inv_rev]
  rw [← hcoord, discPullback_discCoordinate, discPullback_discCoordinate, hf]
  have hdisp := coe_specialLinearGroup_smul_sub_conj_of_smul_eq_self hg τ
  have hscalar : (((g • τ : ℍ) : ℂ) - conj (z : ℂ)) ^ k *
      denom (mapGL ℝ g) τ ^ k =
      denom (mapGL ℝ g) z ^ k * ((τ : ℂ) - conj (z : ℂ)) ^ k := by
    rw [hdisp, mul_zpow, mul_zpow, inv_zpow']
    calc
      _ = ((τ : ℂ) - conj (z : ℂ)) ^ k * denom (mapGL ℝ g) z ^ k *
          (denom (mapGL ℝ g) τ ^ (-k) * denom (mapGL ℝ g) τ ^ k) := by ring
      _ = denom (mapGL ℝ g) z ^ k * ((τ : ℂ) - conj (z : ℂ)) ^ k := by
        rw [zpow_neg_mul_zpow_self k hD]
        ring
  simp only [smul_smul]
  congr 1
  rw [hscalar]
  ring

/-- If `g` fixes `z` and `f` satisfies the weight-`k` law under `g`, then for `‖w‖ < 1`,
`F (denom g z ^ (-2) * w) = denom g z ^ k • F w`, where `F = z.discPullback k f`. -/
theorem discPullback_denom_zpow_mul_of_smul_eq_self [MulAction ℂ E]
    {g : SL(2, ℝ)} {z : ℍ} (hg : g • z = z)
    {k : ℤ} {f : ℍ → E}
    (hf : ∀ τ : ℍ, f (g • τ) = denom (mapGL ℝ g) τ ^ k • f τ)
    {w : ℂ} (hw : ‖w‖ < 1) :
    z.discPullback k f (denom (mapGL ℝ g) z ^ (-2 : ℤ) * w) =
      denom (mapGL ℝ g) z ^ k • z.discPullback k f w := by
  let τ := (discCoordinateHomeomorph z).symm (Complex.UnitDisc.mk w hw)
  have hwτ : discCoordinate z τ = w := by
    simpa only [τ, Complex.UnitDisc.coe_mk] using
      discCoordinate_discCoordinateHomeomorph_symm z (Complex.UnitDisc.mk w hw)
  simpa only [hwτ] using discPullback_denom_zpow_mul_discCoordinate_of_smul_eq_self hg hf τ

/-- The germ form of `UpperHalfPlane.discPullback_denom_zpow_mul_of_smul_eq_self`. -/
theorem discPullback_eventuallyEq_smul [MulAction ℂ E]
    {g : SL(2, ℝ)} {z : ℍ} (hg : g • z = z)
    {k : ℤ} {f : ℍ → E}
    (hf : ∀ τ : ℍ, f (g • τ) = denom (mapGL ℝ g) τ ^ k • f τ) :
    (fun w ↦ z.discPullback k f (denom (mapGL ℝ g) z ^ (-2 : ℤ) * w)) =ᶠ[𝓝 0]
      fun w ↦ denom (mapGL ℝ g) z ^ k • z.discPullback k f w := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with w hw
  exact discPullback_denom_zpow_mul_of_smul_eq_self hg hf
    (by simpa only [Metric.mem_ball, dist_zero_right] using hw)

/-- If `g • z = z` and `f (g • τ) = denom g τ ^ k • f τ` for every `τ`, the derivative of
order `n` at `0` vanishes unless `(denom g z ^ (-2)) ^ n = denom g z ^ k`. -/
theorem iteratedDeriv_discPullback_eq_zero_of_pow_ne
    [NormedAddCommGroup E] [NormedSpace ℂ E] {g : SL(2, ℝ)} {z : ℍ}
    (hg : g • z = z) {k : ℤ} {f : ℍ → E}
    (hf : ∀ τ : ℍ, f (g • τ) = denom (mapGL ℝ g) τ ^ k • f τ)
    {n : ℕ} (hn : (denom (mapGL ℝ g) z ^ (-2 : ℤ)) ^ n ≠
      denom (mapGL ℝ g) z ^ k) : iteratedDeriv n (z.discPullback k f) 0 = 0 :=
  TauCeti.iteratedDeriv_eq_zero_of_eventuallyEq_smul_of_pow_ne
    (discPullback_eventuallyEq_smul hg hf) hn

end UpperHalfPlane

end
