/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Perimeter
public import TauCeti.Analysis.BoundedVariation.Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.BoundedVariation.Coarea
import TauCeti.Analysis.BoundedVariation.Composition
import TauCeti.Analysis.BoundedVariation.Isoperimetric.Basic
import TauCeti.Analysis.BoundedVariation.Truncation
import TauCeti.MeasureTheory.Function.LpSeminorm.LayerCake
import TauCeti.MeasureTheory.Function.Lp.StrictConvex
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# The sharp BV Sobolev bound and its equality cases

In a real Euclidean space of dimension `n ≥ 2`, put `ωₙ = volume (ball 0 1)` and
`p = n / (n - 1)`. Every integrable real-valued function satisfies

`‖u‖ₚ ≤ (n ωₙ^(1/n))⁻¹ |Du|(E)`.

The bound allows infinite variation. Finite variation gives membership in `Lᵖ`, not just
a bound on a seminorm. The exponent is expressed by `NNReal.HolderConjugate n p`, as in
the nonsharp BV Sobolev inequality.

For a nonnegative function, integral Minkowski bounds its norm by the integral of the
superlevel-set norms. The sharp perimeter inequality bounds these norms, and scalar
coarea integrates the perimeters. Lipschitz composition with absolute value extends
the result to signed functions. The geometric inputs are
`MeasureTheory.NullMeasurableSet.ofReal_mul_volume_real_rpow_mul_le_perimeter` and
`TauCeti.totalVariationOn_eq_lintegral_perimeter`; the absolute-value step uses
`TauCeti.totalVariationOn_comp_lipschitz_le`. No regularity or bounded support is required
of `u`.

## Equality

If `|Du|(E) < ∞`, equality holds exactly when `u` agrees a.e. with a constant multiple `c • 1_s`
of the indicator of a set `s` of finite volume that attains equality
`n ωₙ^(1/n) |s|^(1 - 1/n) = P(s)` in the sharp isoperimetric inequality
(`TauCeti.eLpNorm_eq_inv_mul_totalVariationOn_iff_exists_ae_eq_smul_indicator`). For such a
multiple of an indicator, equality in the Sobolev bound and in the isoperimetric inequality are
the same statement (`TauCeti.mul_eLpNorm_smul_indicator_eq_totalVariationOn_iff`). By ball
rigidity in the isoperimetric inequality (Maggi, §14.2), such sets are the balls up to null
sets; this file neither proves nor uses that rigidity.

The proof clips an extremal `u` to `f = max 0 (min u τ)` for a level `τ > 0` and compares `f` with
the remainder `g = u - f`. Variation is additive over this split
(`TauCeti.totalVariationOn_sub_max_min_const_add_max_min_const`), while the `Lᵖ` norm is
subadditive, so Minkowski's inequality `‖f + g‖ₚ ≤ ‖f‖ₚ + ‖g‖ₚ` is an equality. Since `Lᵖ` is
strictly convex for `1 < p < ∞` (`MeasureTheory.Lp.strictConvexSpace`), `f` and `g` are
proportional when neither vanishes. As `g = 0` where `u ≤ τ` while `f > 0` where `u > 0`, this
forces `u` to take a single positive value where it is positive; applying the argument to `-u`
treats negative values.

## References

* L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*,
  revised edition, §5.6.1 (Sobolev inequalities for BV functions).
* F. Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*,
  Theorem 12.37 (the sharp BV Sobolev inequality).
* N. Fusco, F. Maggi, A. Pratelli, *The sharp quantitative Sobolev inequality for functions of
  bounded variation*, J. Funct. Anal. **244** (2007), §1, inequality (1.4) and its equality case.
-/

public noncomputable section

open MeasureTheory Metric Module Set
open scoped ENNReal NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {u : E → ℝ} {p : ℝ≥0}

private theorem sharpSobolevConst_pos (hp : NNReal.HolderConjugate (finrank ℝ E) p) :
    0 < (finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1) ^ (finrank ℝ E : ℝ)⁻¹ := by
  have hn : 0 < (finrank ℝ E : ℝ) := by exact_mod_cast hp.pos
  have hball : 0 < volume.real (ball (0 : E) 1) :=
    Metric.measureReal_ball_pos volume 0 one_pos
  positivity

private theorem ofReal_sharpSobolevConst_ne_zero (hp : NNReal.HolderConjugate (finrank ℝ E) p) :
    ENNReal.ofReal ((finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1) ^ (finrank ℝ E : ℝ)⁻¹) ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (sharpSobolevConst_pos hp)).ne'

/-- The `Lᵖ` norm of a constant multiple `c • 1_s` of an indicator is `‖c‖ₑ |s|^(1/p)`. -/
private theorem eLpNorm_smul_indicator_one (hp : p ≠ 0) (c : ℝ) {s : Set E}
    (hs : NullMeasurableSet s volume) :
    eLpNorm (c • s.indicator (1 : E → ℝ)) p volume = ‖c‖ₑ * volume s ^ (1 / (p : ℝ)) := by
  rw [eLpNorm_const_smul, Pi.one_def, eLpNorm_indicator_const hs (ENNReal.coe_ne_zero.2 hp)
    ENNReal.coe_ne_top, eNorm_one, one_mul, ENNReal.coe_toReal]

/-- A function attaining the sharp BV Sobolev bound with finite variation has finite `Lᵖ` norm. -/
private theorem eLpNorm_ne_top_of_mul_eLpNorm_eq_totalVariationOn
    (hp : NNReal.HolderConjugate (finrank ℝ E) p) {f : E → ℝ}
    (heq : ENNReal.ofReal (finrank ℝ E * volume.real (ball (0 : E) 1) ^
      (finrank ℝ E : ℝ)⁻¹) * eLpNorm f p volume = totalVariationOn volume ⊤ f)
    (hfin : totalVariationOn volume ⊤ f ≠ ∞) : eLpNorm f p volume ≠ ∞ :=
  fun h ↦ hfin (by rw [← heq, h, ENNReal.mul_top (ofReal_sharpSobolevConst_ne_zero hp)])

private theorem mul_eLpNorm_le_totalVariationOn_of_nonneg (hu : Integrable u)
    (hu0 : 0 ≤ᵐ[volume] u) (hp : NNReal.HolderConjugate (finrank ℝ E) p) :
    ENNReal.ofReal (finrank ℝ E * volume.real (ball (0 : E) 1) ^
      (finrank ℝ E : ℝ)⁻¹) * eLpNorm u p volume ≤ totalVariationOn volume ⊤ u := by
  let C := ENNReal.ofReal (finrank ℝ E * volume.real (ball (0 : E) 1) ^
    (finrank ℝ E : ℝ)⁻¹)
  have hpower : 1 / (p : ℝ) = 1 - (finrank ℝ E : ℝ)⁻¹ := by
    simpa only [one_div, NNReal.coe_natCast] using hp.coe.one_sub_inv.symm
  have hlevel (t : ℝ) (ht : 0 < t) :
      C * volume {x | t < u x} ^ (1 / (p : ℝ)) ≤
        perimeter volume ⊤ {x | t < u x} := by
    have hs : NullMeasurableSet {x | t < u x} volume :=
      nullMeasurableSet_lt aemeasurable_const hu.aemeasurable
    have hfin : volume {x | t < u x} ≠ ∞ := (hu.measure_gt_lt_top ht).ne
    by_cases hzero : volume {x | t < u x} = 0
    · simp [hzero, inv_pos.mpr hp.coe.symm.pos]
    · have h := hs.ofReal_mul_volume_real_rpow_mul_le_perimeter hfin hzero
      rw [ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg
        measureReal_nonneg _)), ← ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg
        (by rw [← hpower]; positivity), ofReal_measureReal hfin] at h
      simpa only [C, hpower] using h
  have hlayer := eLpNorm_le_lintegral_measure_norm_gt hu.aestronglyMeasurable
    (p := (p : ℝ≥0∞)) (by exact_mod_cast hp.symm.lt.le) ENNReal.coe_ne_top
  have hnorm (t : ℝ) : volume {x | t < ‖u x‖} = volume {x | t < u x} := by
    exact measure_congr (hu0.mono fun x hx ↦ by simp [Real.norm_eq_abs, abs_of_nonneg hx])
  simp_rw [hnorm, ENNReal.coe_toReal] at hlayer
  calc
    C * eLpNorm u p volume ≤
        C * ∫⁻ t in Ioi (0 : ℝ), volume {x | t < u x} ^ (1 / (p : ℝ)) :=
      by gcongr
    _ = ∫⁻ t in Ioi (0 : ℝ), C * volume {x | t < u x} ^ (1 / (p : ℝ)) :=
      (lintegral_const_mul' C _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), perimeter volume ⊤ {x | t < u x} :=
      setLIntegral_mono' measurableSet_Ioi hlevel
    _ ≤ ∫⁻ t : ℝ, perimeter volume ⊤ {x | t < u x} := setLIntegral_le_lintegral _ _
    _ = totalVariationOn volume ⊤ u :=
      (totalVariationOn_eq_lintegral_perimeter
        (hu.locallyIntegrable.locallyIntegrableOn ⊤)).symm

/-- The sharp BV Sobolev bound in multiplicative form: in dimension `n ≥ 2`, every integrable
real-valued function satisfies `n ωₙ^(1/n) ‖u‖ₚ ≤ |Du|(E)` for `p = n / (n - 1)`.
The total variation may be infinite. -/
theorem mul_eLpNorm_le_totalVariationOn (hu : Integrable u)
    (hp : NNReal.HolderConjugate (finrank ℝ E) p) :
    ENNReal.ofReal (finrank ℝ E * volume.real (ball (0 : E) 1) ^ (finrank ℝ E : ℝ)⁻¹) *
      eLpNorm u p volume ≤ totalVariationOn volume ⊤ u := by
  have habs := mul_eLpNorm_le_totalVariationOn_of_nonneg hu.norm
    (Filter.Eventually.of_forall fun x ↦ norm_nonneg (u x)) hp
  rw [eLpNorm_norm u hu.aestronglyMeasurable] at habs
  refine habs.trans ?_
  simpa only [Function.comp_def, ENNReal.coe_one, one_mul] using
    totalVariationOn_comp_lipschitz_le (hu.locallyIntegrable.locallyIntegrableOn ⊤)
      (lipschitzWith_one_norm : LipschitzWith 1 (norm : ℝ → ℝ))

/-- **The sharp BV Sobolev bound.** In dimension `n ≥ 2`, every integrable real-valued
function satisfies `‖u‖ₚ ≤ (n ωₙ^(1/n))⁻¹ |Du|(E)` for `p = n / (n - 1)`.
The total variation may be infinite. -/
theorem eLpNorm_le_inv_mul_totalVariationOn (hu : Integrable u)
    (hp : NNReal.HolderConjugate (finrank ℝ E) p) :
    eLpNorm u p volume ≤
      (ENNReal.ofReal (finrank ℝ E * volume.real (ball (0 : E) 1) ^
        (finrank ℝ E : ℝ)⁻¹))⁻¹ * totalVariationOn volume ⊤ u := by
  let C := ENNReal.ofReal ((finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1) ^
    (finrank ℝ E : ℝ)⁻¹)
  calc
    eLpNorm u p volume = C⁻¹ * (C * eLpNorm u p volume) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel
        (ofReal_sharpSobolevConst_ne_zero hp) ENNReal.ofReal_ne_top, one_mul]
    _ ≤ C⁻¹ * totalVariationOn volume ⊤ u := by
      gcongr; exact mul_eLpNorm_le_totalVariationOn hu hp

/-- A whole-space BV function belongs to the critical Lebesgue space `L^(n/(n-1))`. -/
theorem MemBV.memLp_of_holderConjugate (hu : MemBV volume ⊤ u)
    (hp : NNReal.HolderConjugate (finrank ℝ E) p) : MemLp u p volume := by
  obtain ⟨hint, hvar⟩ := memBV_iff.mp hu
  have hint' : Integrable u := by simpa using hint
  apply (memLp_iff_eLpNorm_of_ne_zero (ENNReal.coe_ne_zero.2 hp.symm.pos.ne')).mpr
  refine (eLpNorm_le_inv_mul_totalVariationOn hint' hp).trans_lt ?_
  apply ENNReal.mul_lt_top _ hvar
  exact ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr (ofReal_sharpSobolevConst_ne_zero hp))

/-- A constant multiple `c • 1_s` of the indicator of a set of finite volume attains the sharp BV
Sobolev bound exactly when `c = 0` or `s` attains equality in the sharp isoperimetric inequality,
written in the root form `n ωₙ^(1/n) |s|^(1 - 1/n) = P(s)`. -/
theorem mul_eLpNorm_smul_indicator_eq_totalVariationOn_iff
    (hp : NNReal.HolderConjugate (finrank ℝ E) p) (c : ℝ) {s : Set E}
    (hs : NullMeasurableSet s volume) (hμs : volume s ≠ ∞) :
    ENNReal.ofReal (finrank ℝ E * volume.real (ball (0 : E) 1) ^ (finrank ℝ E : ℝ)⁻¹) *
        eLpNorm (c • s.indicator (1 : E → ℝ)) p volume =
      totalVariationOn volume ⊤ (c • s.indicator (1 : E → ℝ)) ↔
      c = 0 ∨ ENNReal.ofReal (finrank ℝ E * volume.real (ball (0 : E) 1) ^
        (finrank ℝ E : ℝ)⁻¹ * volume.real s ^ (1 - (finrank ℝ E : ℝ)⁻¹)) =
          perimeter volume ⊤ s := by
  have hpower : 1 / (p : ℝ) = 1 - (finrank ℝ E : ℝ)⁻¹ := by
    simpa only [one_div, NNReal.coe_natCast] using hp.coe.one_sub_inv.symm
  rw [ENNReal.ofReal_mul (sharpSobolevConst_pos hp).le, ← ENNReal.ofReal_rpow_of_nonneg
    measureReal_nonneg (by rw [← hpower]; positivity), ofReal_measureReal hμs, ← hpower,
    eLpNorm_smul_indicator_one hp.symm.pos.ne' c hs, totalVariationOn_smul, ← perimeter_def,
    mul_left_comm]
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rw [ENNReal.mul_right_inj (eNorm_ne_zero.2 hc) eNorm_ne_top, or_iff_right hc]

/-- If an extremal function of the sharp BV Sobolev bound splits as `f + g` with additive
variations, then one of the pieces vanishes or `f` is a positive multiple of `g`. -/
private theorem ae_eq_zero_or_ae_eq_zero_or_exists_of_mul_eLpNorm_eq_totalVariationOn
    (hp : NNReal.HolderConjugate (finrank ℝ E) p) {f g : E → ℝ} (hf : Integrable f)
    (hg : Integrable g)
    (hsplit : totalVariationOn volume ⊤ f + totalVariationOn volume ⊤ g =
      totalVariationOn volume ⊤ (f + g))
    (heq : ENNReal.ofReal (finrank ℝ E * volume.real (ball (0 : E) 1) ^
      (finrank ℝ E : ℝ)⁻¹) * eLpNorm (f + g) p volume = totalVariationOn volume ⊤ (f + g))
    (hfin : totalVariationOn volume ⊤ (f + g) ≠ ∞) :
    f =ᵐ[volume] 0 ∨ g =ᵐ[volume] 0 ∨ ∃ r : ℝ, 0 < r ∧ f =ᵐ[volume] r • g := by
  set C := ENNReal.ofReal (finrank ℝ E * volume.real (ball (0 : E) 1) ^ (finrank ℝ E : ℝ)⁻¹)
  have hC0 : C ≠ 0 := ofReal_sharpSobolevConst_ne_zero hp
  have hp1 : 1 < (p : ℝ≥0∞) := by exact_mod_cast hp.symm.lt
  -- Minkowski's inequality is an equality for `f` and `g`.
  have hsum : eLpNorm f p volume + eLpNorm g p volume = eLpNorm (f + g) p volume := by
    refine le_antisymm ?_ (eLpNorm_add_le hp1.le)
    refine (ENNReal.mul_le_mul_iff_right hC0 ENNReal.ofReal_ne_top).1 ?_
    rw [mul_add, heq, ← hsplit]
    exact add_le_add (mul_eLpNorm_le_totalVariationOn hf hp) (mul_eLpNorm_le_totalVariationOn hg hp)
  have hfg : eLpNorm (f + g) p volume ≠ ∞ :=
    eLpNorm_ne_top_of_mul_eLpNorm_eq_totalVariationOn hp heq hfin
  have hfp : eLpNorm f p volume ≠ ∞ := ne_top_of_le_ne_top hfg (hsum ▸ le_self_add)
  have hgp : eLpNorm g p volume ≠ ∞ := ne_top_of_le_ne_top hfg (hsum ▸ le_add_self)
  have hp0 : (p : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hp.symm.pos.ne'
  have hfm : MemLp f p volume := (memLp_iff_eLpNorm_of_ne_zero hp0).2 hfp.lt_top
  have hgm : MemLp g p volume := (memLp_iff_eLpNorm_of_ne_zero hp0).2 hgp.lt_top
  -- Strict convexity of `Lᵖ` makes `f` and `g` lie on a common ray.
  have : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨hp1.le⟩
  have := Lp.strictConvexSpace (E := ℝ) (μ := (volume : Measure E)) hp1 ENNReal.coe_ne_top
  have hray : SameRay ℝ (hfm.toLp f) (hgm.toLp g) := by
    rw [sameRay_iff_norm_add, ← MemLp.toLp_add, Lp.norm_toLp, Lp.norm_toLp, Lp.norm_toLp, ← hsum,
      ENNReal.toReal_add hfp hgp]
  rcases hray with h | h | ⟨r₁, r₂, hr₁, hr₂, h⟩
  · left
    have hcoe := hfm.coeFn_toLp
    rw [h] at hcoe
    exact hcoe.symm.trans (Lp.coeFn_zero _ _ _)
  · right; left
    have hcoe := hgm.coeFn_toLp
    rw [h] at hcoe
    exact hcoe.symm.trans (Lp.coeFn_zero _ _ _)
  · right; right
    refine ⟨r₂ / r₁, div_pos hr₂ hr₁, ?_⟩
    have h₁ := Lp.coeFn_smul r₁ (hfm.toLp f)
    have h₂ := Lp.coeFn_smul r₂ (hgm.toLp g)
    rw [h] at h₁
    filter_upwards [h₁, h₂, hfm.coeFn_toLp, hgm.coeFn_toLp] with x hx₁ hx₂ hxf hxg
    simp only [Pi.smul_apply, smul_eq_mul, hxf, hxg] at hx₁ hx₂ ⊢
    rw [div_mul_eq_mul_div, eq_div_iff hr₁.ne', mul_comm, ← hx₁, hx₂]

/-- An extremal function of the sharp BV Sobolev bound with a positive superlevel set of positive
volume is a.e. a constant multiple of the indicator of its positivity set. -/
private theorem exists_ae_eq_smul_indicator_setOf_pos_of_mul_eLpNorm_eq_totalVariationOn
    (hp : NNReal.HolderConjugate (finrank ℝ E) p) (hu : Integrable u)
    (heq : ENNReal.ofReal (finrank ℝ E * volume.real (ball (0 : E) 1) ^
      (finrank ℝ E : ℝ)⁻¹) * eLpNorm u p volume = totalVariationOn volume ⊤ u)
    (hfin : totalVariationOn volume ⊤ u ≠ ∞) {τ : ℝ} (hτ : 0 < τ)
    (hτu : volume {x | τ < u x} ≠ 0) :
    ∃ c : ℝ, u =ᵐ[volume] c • {x | 0 < u x}.indicator (1 : E → ℝ) := by
  -- Split `u` into its clipping `f` to `[0, τ]` and the remainder `g`.
  set f : E → ℝ := fun x ↦ max 0 (min (u x) τ)
  set g : E → ℝ := fun x ↦ u x - max 0 (min (u x) τ)
  have hfg : f + g = u := by ext x; simp [f, g]
  have hf : Integrable f := by
    refine hu.mono ((continuous_const.max (continuous_id.min continuous_const))
      |>.comp_aestronglyMeasurable hu.aestronglyMeasurable) (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [f]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le (abs_nonneg _) ((min_le_left _ _).trans (le_abs_self _))
  have hg : Integrable g := hu.sub hf
  have hsplit : totalVariationOn volume ⊤ f + totalVariationOn volume ⊤ g =
      totalVariationOn volume ⊤ (f + g) := by
    rw [hfg, add_comm]
    exact totalVariationOn_sub_max_min_const_add_max_min_const
      (hu.locallyIntegrable.locallyIntegrableOn _) 0 τ
  rw [← hfg] at heq hfin
  -- If `τ < u x` then `f x = τ` and `g x = u x - τ`, both positive.
  have hpos : ∀ᵐ x ∂volume, τ < u x → 0 < f x ∧ 0 < g x :=
    Filter.Eventually.of_forall fun x hx ↦ by
      simp only [f, g, min_eq_right hx.le, max_eq_right hτ.le]
      exact ⟨hτ, sub_pos.2 hx⟩
  have hτu' : ¬ ∀ᵐ x ∂volume, ¬ τ < u x := fun h ↦ hτu (measure_eq_zero_iff_ae_notMem.2 h)
  obtain h | h | ⟨r, hr, h⟩ := ae_eq_zero_or_ae_eq_zero_or_exists_of_mul_eLpNorm_eq_totalVariationOn
    hp hf hg hsplit heq hfin
  · exact absurd (by filter_upwards [h, hpos] with x hx hx' hlt using (hx' hlt).1.ne' hx) hτu'
  · exact absurd (by filter_upwards [h, hpos] with x hx hx' hlt using (hx' hlt).2.ne' hx) hτu'
  refine ⟨τ + τ / r, ?_⟩
  filter_upwards [h] with x hx
  simp only [f, g, Pi.smul_apply, smul_eq_mul] at hx ⊢
  by_cases h0 : 0 < u x
  · rw [indicator_of_mem (show x ∈ {x | 0 < u x} from h0), Pi.one_apply, mul_one]
    rcases le_or_gt (u x) τ with h1 | h1
    · rw [min_eq_left h1, max_eq_right h0.le, sub_self, mul_zero] at hx
      exact absurd hx h0.ne'
    · rw [min_eq_right h1.le, max_eq_right hτ.le] at hx
      have hτr : τ / r = u x - τ := by
        rw [div_eq_iff hr.ne']
        linarith
      linarith
  · rw [indicator_of_notMem h0, mul_zero]
    push Not at h0
    rw [min_eq_left (h0.trans hτ.le), max_eq_left h0, sub_zero] at hx
    exact (mul_eq_zero.1 hx.symm).resolve_left hr.ne'

/-- An extremal function of the sharp BV Sobolev bound is a.e. a constant multiple of the
indicator of a Lebesgue-measurable set. -/
private theorem exists_ae_eq_smul_indicator_of_mul_eLpNorm_eq_totalVariationOn
    (hp : NNReal.HolderConjugate (finrank ℝ E) p) (hu : Integrable u)
    (heq : ENNReal.ofReal (finrank ℝ E * volume.real (ball (0 : E) 1) ^
      (finrank ℝ E : ℝ)⁻¹) * eLpNorm u p volume = totalVariationOn volume ⊤ u)
    (hfin : totalVariationOn volume ⊤ u ≠ ∞) :
    ∃ (c : ℝ) (s : Set E), NullMeasurableSet s volume ∧ u =ᵐ[volume] c • s.indicator 1 := by
  by_cases h₁ : ∃ τ, 0 < τ ∧ volume {x | τ < u x} ≠ 0
  · obtain ⟨τ, hτ, hτu⟩ := h₁
    obtain ⟨c, hc⟩ :=
      exists_ae_eq_smul_indicator_setOf_pos_of_mul_eLpNorm_eq_totalVariationOn hp hu heq hfin hτ hτu
    exact ⟨c, {x | 0 < u x}, nullMeasurableSet_lt aemeasurable_const hu.aemeasurable, hc⟩
  by_cases h₂ : ∃ τ, 0 < τ ∧ volume {x | τ < -u x} ≠ 0
  · obtain ⟨τ, hτ, hτu⟩ := h₂
    obtain ⟨c, hc⟩ := exists_ae_eq_smul_indicator_setOf_pos_of_mul_eLpNorm_eq_totalVariationOn hp
      hu.neg (by rwa [eLpNorm_neg, totalVariationOn_neg]) (by rwa [totalVariationOn_neg]) hτ hτu
    refine ⟨-c, {x | 0 < (-u) x}, nullMeasurableSet_lt aemeasurable_const hu.aemeasurable.neg, ?_⟩
    filter_upwards [hc] with x hx
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢
    linarith
  push Not at h₁ h₂
  refine ⟨0, ∅, nullMeasurableSet_empty, ?_⟩
  have hsmall : ∀ᵐ x ∂volume, ∀ n : ℕ, |u x| ≤ 1 / (n + 1) := ae_all_iff.2 fun n ↦ by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (h₁ _ Nat.one_div_pos_of_nat),
      measure_eq_zero_iff_ae_notMem.1 (h₂ _ Nat.one_div_pos_of_nat)] with x hx₁ hx₂
    simp only [not_lt] at hx₁ hx₂
    exact abs_le.2 ⟨neg_le.1 hx₂, hx₁⟩
  filter_upwards [hsmall] with x hx
  have hx0 : u x = 0 := by
    by_contra hne
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 hne)
    exact (hx n).not_gt hn
  simp [hx0]

/-- **Equality in the sharp BV Sobolev bound.** Let `u` be integrable with finite total variation,
in dimension `n ≥ 2` with `p = n / (n - 1)`. Then `‖u‖ₚ = (n ωₙ^(1/n))⁻¹ |Du|(E)` exactly when `u`
agrees a.e. with a constant multiple `c • 1_s` of the indicator of a set `s` of finite volume that
attains equality `n ωₙ^(1/n) |s|^(1 - 1/n) = P(s)` in the sharp isoperimetric inequality.
The zero function is included, with `c = 0` or `s = ∅`. -/
theorem eLpNorm_eq_inv_mul_totalVariationOn_iff_exists_ae_eq_smul_indicator (hu : Integrable u)
    (hp : NNReal.HolderConjugate (finrank ℝ E) p) (hfin : totalVariationOn volume ⊤ u ≠ ∞) :
    eLpNorm u p volume = (ENNReal.ofReal (finrank ℝ E * volume.real (ball (0 : E) 1) ^
        (finrank ℝ E : ℝ)⁻¹))⁻¹ * totalVariationOn volume ⊤ u ↔
      ∃ (c : ℝ) (s : Set E), NullMeasurableSet s volume ∧ volume s ≠ ∞ ∧
        ENNReal.ofReal (finrank ℝ E * volume.real (ball (0 : E) 1) ^ (finrank ℝ E : ℝ)⁻¹ *
          volume.real s ^ (1 - (finrank ℝ E : ℝ)⁻¹)) = perimeter volume ⊤ s ∧
        u =ᵐ[volume] c • s.indicator 1 := by
  set C := ENNReal.ofReal (finrank ℝ E * volume.real (ball (0 : E) 1) ^ (finrank ℝ E : ℝ)⁻¹)
  have hC0 : C ≠ 0 := ofReal_sharpSobolevConst_ne_zero hp
  rw [← ENNReal.div_eq_inv_mul, ENNReal.eq_div_iff hC0 ENNReal.ofReal_ne_top]
  constructor
  swap
  · rintro ⟨c, s, hs, hμs, hiso, hus⟩
    rw [eLpNorm_congr_ae hus, totalVariationOn_congr_ae (ae_restrict_of_ae hus)]
    exact (mul_eLpNorm_smul_indicator_eq_totalVariationOn_iff hp c hs hμs).2 (Or.inr hiso)
  intro heq
  obtain ⟨c, s, hs, hus⟩ := exists_ae_eq_smul_indicator_of_mul_eLpNorm_eq_totalVariationOn hp hu
    heq hfin
  rw [eLpNorm_congr_ae hus] at heq
  rw [totalVariationOn_congr_ae (ae_restrict_of_ae hus)] at heq hfin
  rcases eq_or_ne c 0 with rfl | hc
  · refine ⟨0, ∅, nullMeasurableSet_empty, by simp, ?_, by simpa using hus⟩
    exact ((mul_eLpNorm_smul_indicator_eq_totalVariationOn_iff hp 1 nullMeasurableSet_empty
      (by simp)).1 (by simp)).resolve_left one_ne_zero
  -- The set `s` has finite volume because `c • 1_s` has finite `Lᵖ` norm.
  have hμs : volume s ≠ ∞ := by
    have hnorm := eLpNorm_ne_top_of_mul_eLpNorm_eq_totalVariationOn hp heq hfin
    rw [eLpNorm_smul_indicator_one hp.symm.pos.ne' c hs] at hnorm
    exact fun h ↦ hnorm (by rw [h, ENNReal.top_rpow_of_pos (one_div_pos.2
      (NNReal.coe_pos.2 hp.symm.pos)), ENNReal.mul_top (eNorm_ne_zero.2 hc)])
  exact ⟨c, s, hs, hμs, ((mul_eLpNorm_smul_indicator_eq_totalVariationOn_iff hp c hs hμs).1
    heq).resolve_left hc, hus⟩

end TauCeti
