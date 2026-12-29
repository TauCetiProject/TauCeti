/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.InformationTheory.FDivergence.DivFunction.RealFun
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.ExtendFrom
import TauCeti.Analysis.Convex.PositivePart
import TauCeti.Topology.Instances.ENNReal

/-!
# The divergence function of a real convex function

For `φ : ℝ → ℝ` convex on `(0, ∞)` with `φ 1 = 0`, `DivFunction.ofReal φ` is the divergence function
which is `ENNReal.ofReal ∘ φ` on `(0, ∞)`, extended by continuity to `0` and `∞`. The values of `φ`
on `(-∞, 0]` play no role, and negative values of `φ` are truncated to `0`: the divergence function
of the Kullback–Leibler divergence is that of `x * log x + 1 - x`, not that of `x * log x`, which
vanishes on `(0, 1]`.

Let `g` be a function with values in `[0, ∞]` which is finite a.e., such that `φ ∘ g` is nonnegative
a.e. Assume that `φ` is continuous at `0` on the right, so that `φ 0` is the value of the extension
at `0`, or that `g` is positive a.e. If `φ ∘ g` is integrable, then `∫⁻ ofReal φ ∘ g dν` is its
Bochner integral. If `g` is a.e. measurable, then `φ ∘ g` is integrable if and only if
`∫⁻ ofReal φ ∘ g dν` is finite.

## Main definitions

* `TauCeti.DivFunction.ofReal`: the divergence function of a real convex function.

## Main results

* `TauCeti.DivFunction.tendsto_ofReal_nhdsGT_zero`, `TauCeti.DivFunction.tendsto_ofReal_atTop`: the
  values at `0` and `∞` are limits.
* `TauCeti.DivFunction.xmin_ofReal`, `TauCeti.DivFunction.xmax_ofReal`: the effective domain of
  `ofReal φ` has end points `0` and `∞`.
* `TauCeti.DivFunction.realFun_ofReal`: the real function of `ofReal φ` is `φ` at the points of
  `(0, ∞)` where `φ` is nonnegative; `TauCeti.DivFunction.rightDeriv_ofReal` for the right
  derivatives, where `φ` is nonnegative at the point and just to the right of it.
* `TauCeti.DivFunction.ofReal_realFun_eq_self`: a divergence function which is finite on `(0, ∞)`
  comes from its real function.
* `TauCeti.DivFunction.lintegral_ofReal_ne_top_iff_integrable`,
  `TauCeti.DivFunction.lintegral_ofReal_eq_ofReal_integral`: comparison with the Bochner integral.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2024 Rémy Degenne: file
`Statlib/Divergence/FDiv/DivFunction/OfReal.lean` by Rémy Degenne, declarations `ofReal`,
`convexOn_ofRealFun`, `continuous_ofRealFun`, the lemmas on the values of `ofReal`, and the
comparisons with the Bochner integral. Here the function is defined with `extendFrom`, and the
comparisons are for any function `g` instead of a density.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti.DivFunction

variable {φ : ℝ → ℝ}

/-- The extension by continuity to `[0, ∞]` of `ENNReal.ofReal ∘ φ` on `(0, ∞)`. -/
private noncomputable def ofRealFun (φ : ℝ → ℝ) : ℝ≥0∞ → ℝ≥0∞ :=
  extendFrom (Ioo 0 ∞) fun x ↦ ENNReal.ofReal (φ x.toReal)

private theorem continuous_ofRealFun (hφ : ConvexOn ℝ (Ioi 0) φ) :
    Continuous (ofRealFun φ) :=
  continuous_extendFrom ENNReal.dense_Ioo_zero_top hφ.exists_tendsto_ofReal_comp_toReal

private theorem ofRealFun_apply (hφ : ConvexOn ℝ (Ioi 0) φ) {x : ℝ≥0∞} (hx : x ∈ Ioo 0 ∞) :
    ofRealFun φ x = ENNReal.ofReal (φ x.toReal) :=
  extendFrom_extends (hφ.continuousOn isOpen_Ioi).ennreal_ofReal_comp_toReal x hx

private theorem convexOn_ofRealFun (hφ : ConvexOn ℝ (Ioi 0) φ) :
    ConvexOn ℝ≥0 univ (ofRealFun φ) := by
  have hc := continuous_ofRealFun hφ
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  -- by continuity, it suffices to prove the inequality for `x` and `y` in `(0, ∞)`
  refine le_on_closure (s := Ioo 0 ∞ ×ˢ Ioo 0 ∞)
    (f := fun p : ℝ≥0∞ × ℝ≥0∞ ↦ ofRealFun φ (a • p.1 + b • p.2))
    (g := fun p ↦ a • ofRealFun φ p.1 + b • ofRealFun φ p.2) (fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ ?_)
    (by fun_prop) (by fun_prop) (x := (x, y))
    (by simp [closure_prod_eq, ENNReal.dense_Ioo_zero_top.closure_eq])
  have hab' : (a : ℝ) + b = 1 := mod_cast hab
  lift x to ℝ≥0 using hx.2.ne
  lift y to ℝ≥0 using hy.2.ne
  have hx0 : (x : ℝ) ∈ Ioi 0 := by simpa using hx.1
  have hy0 : (y : ℝ) ∈ Ioi 0 := by simpa using hy.1
  have hcoe : a • (x : ℝ≥0∞) + b • (y : ℝ≥0∞) = ((a * x + b * y : ℝ≥0) : ℝ≥0∞) := by
    simp [ENNReal.smul_def]
  have hpos : (0 : ℝ) < (a * x + b * y : ℝ≥0) := by
    simpa using hφ.1 hx0 hy0 a.coe_nonneg b.coe_nonneg hab'
  simp only [hcoe]
  rw [ofRealFun_apply hφ hx, ofRealFun_apply hφ hy,
    ofRealFun_apply hφ ⟨mod_cast hpos, ENNReal.coe_lt_top⟩]
  simp only [ENNReal.coe_toReal, NNReal.coe_add, NNReal.coe_mul, ENNReal.smul_def, smul_eq_mul]
  calc ENNReal.ofReal (φ (a * x + b * y))
      ≤ ENNReal.ofReal (a * φ x + b * φ y) :=
        ENNReal.ofReal_le_ofReal (hφ.2 hx0 hy0 a.coe_nonneg b.coe_nonneg hab')
    _ ≤ ENNReal.ofReal (a * φ x) + ENNReal.ofReal (b * φ y) := ENNReal.ofReal_add_le
    _ = a * ENNReal.ofReal (φ x) + b * ENNReal.ofReal (φ y) := by
        simp [ENNReal.ofReal_mul]

/-- The divergence function of a function `φ : ℝ → ℝ` convex on `(0, ∞)` with `φ 1 = 0`: it is
`ENNReal.ofReal ∘ φ` on `(0, ∞)`, extended to `0` and `∞` by continuity. -/
noncomputable def ofReal (φ : ℝ → ℝ) (hφ : ConvexOn ℝ (Ioi 0) φ) (h1 : φ 1 = 0) : DivFunction where
  toFun := ofRealFun φ
  one := by simp [ofRealFun_apply hφ (x := 1) ⟨one_pos, ENNReal.one_lt_top⟩, h1]
  convexOn' := convexOn_ofRealFun hφ
  continuous' := continuous_ofRealFun hφ

variable {hφ : ConvexOn ℝ (Ioi 0) φ} {h1 : φ 1 = 0}

theorem ofReal_apply {x : ℝ≥0∞} (hx0 : x ≠ 0) (hx : x ≠ ∞) :
    ofReal φ hφ h1 x = ENNReal.ofReal (φ x.toReal) :=
  ofRealFun_apply hφ ⟨pos_iff_ne_zero.2 hx0, hx.lt_top⟩

@[simp]
theorem ofReal_apply_ofReal {x : ℝ} (hx : 0 < x) :
    ofReal φ hφ h1 (ENNReal.ofReal x) = ENNReal.ofReal (φ x) := by
  rw [ofReal_apply (by simpa using hx) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hx.le]

@[simp]
theorem xmin_ofReal : (ofReal φ hφ h1).xmin = 0 :=
  xmin_eq_zero_iff.2 fun x hx ↦ by simp [ofReal_apply hx.1.ne' hx.2.ne_top]

@[simp]
theorem xmax_ofReal : (ofReal φ hφ h1).xmax = ∞ :=
  xmax_eq_top_iff.2 fun x hx ↦ by simp [ofReal_apply (one_pos.trans hx.1).ne' hx.2.ne]

/-- The value at `0` of the divergence function of `φ` is the limit of the positive part of `φ`. -/
theorem tendsto_ofReal_nhdsGT_zero :
    Tendsto (fun x ↦ ENNReal.ofReal (φ x)) (𝓝[>] 0) (𝓝 (ofReal φ hφ h1 0)) := by
  have h : Tendsto (fun x : ℝ ↦ ofReal φ hφ h1 (ENNReal.ofReal x)) (𝓝[>] 0)
      (𝓝 (ofReal φ hφ h1 0)) :=
    (((ofReal φ hφ h1).continuous.comp ENNReal.continuous_ofReal).tendsto' _ _
      (by simp)).mono_left nhdsWithin_le_nhds
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx using ofReal_apply_ofReal hx

/-- The value at `∞` of the divergence function of `φ` is the limit of the positive part of `φ`. -/
theorem tendsto_ofReal_atTop :
    Tendsto (fun x ↦ ENNReal.ofReal (φ x)) atTop (𝓝 (ofReal φ hφ h1 ∞)) := by
  refine (((ofReal φ hφ h1).continuous.tendsto ∞).comp ENNReal.tendsto_ofReal_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx using ofReal_apply_ofReal hx

theorem ofReal_apply_zero_of_continuousWithinAt (hc : ContinuousWithinAt φ (Ioi 0) 0) :
    ofReal φ hφ h1 0 = ENNReal.ofReal (φ 0) :=
  tendsto_nhds_unique tendsto_ofReal_nhdsGT_zero (ENNReal.tendsto_ofReal hc)

theorem ofReal_apply_zero_of_tendsto_atTop (h : Tendsto φ (𝓝[>] 0) atTop) :
    ofReal φ hφ h1 0 = ∞ :=
  tendsto_nhds_unique tendsto_ofReal_nhdsGT_zero (ENNReal.tendsto_ofReal_atTop.comp h)

theorem ofReal_apply_top_of_tendsto_atTop (h : Tendsto φ atTop atTop) :
    ofReal φ hφ h1 ∞ = ∞ :=
  tendsto_nhds_unique tendsto_ofReal_atTop (ENNReal.tendsto_ofReal_atTop.comp h)

/-- The real function of the divergence function of `φ` is `φ` at the points of `(0, ∞)` where `φ`
is nonnegative. -/
theorem realFun_ofReal {x : ℝ} (hx : 0 < x) (h0 : 0 ≤ φ x) :
    (ofReal φ hφ h1).realFun x = φ x := by
  rw [realFun_def, ofReal_apply_ofReal hx, ENNReal.toReal_ofReal h0]

/-- The right derivative of the divergence function of `φ` is that of `φ` at the points `x` of
`(0, ∞)` such that `φ` is nonnegative at `x` and just to the right of `x`. -/
theorem rightDeriv_ofReal {x : ℝ} (hx : 0 < x) (h0 : ∀ᶠ y in 𝓝[≥] x, 0 ≤ φ y) :
    (ofReal φ hφ h1).rightDeriv x = derivWithin φ (Ioi x) x := by
  rw [rightDeriv_def]
  refine EventuallyEq.derivWithin_eq ?_ (realFun_ofReal hx (h0.self_of_nhdsWithin self_mem_Ici))
  filter_upwards [h0.filter_mono (nhdsWithin_mono x Ioi_subset_Ici_self), self_mem_nhdsWithin]
    with y hy hxy using realFun_ofReal (hx.trans hxy) hy

/-- A divergence function which is finite on `(0, ∞)` is the divergence function of its real
function. -/
theorem ofReal_realFun_eq_self {f : DivFunction} (hf : ∀ x, x ≠ 0 → x ≠ ∞ → f x ≠ ∞) :
    ofReal f.realFun (convexOn_realFun_Ioi hf) f.realFun_one = f :=
  eq_of_forall_ne_zero_ne_top fun x hx0 hx ↦ by
    rw [ofReal_apply hx0 hx, f.realFun_toReal hx, ENNReal.ofReal_toReal (hf x hx0 hx)]

/-! ### Comparison with the Bochner integral -/

section Integral

variable {X : Type*} {mX : MeasurableSpace X} {ν : Measure X} {g : X → ℝ≥0∞}

private theorem ofReal_comp_ae_eq (hg_top : ∀ᵐ x ∂ν, g x ≠ ∞)
    (hg0 : ∀ᵐ x ∂ν, g x = 0 → ContinuousWithinAt φ (Ioi 0) 0) :
    (fun x ↦ ofReal φ hφ h1 (g x)) =ᵐ[ν] fun x ↦ ENNReal.ofReal (φ (g x).toReal) := by
  filter_upwards [hg_top, hg0] with x hx hx0
  rcases eq_or_ne (g x) 0 with h | h
  · rw [h, ofReal_apply_zero_of_continuousWithinAt (hx0 h), ENNReal.toReal_zero]
  · exact ofReal_apply h hx

/-- Let `g` be a.e. measurable and finite a.e., with `φ ∘ g` nonnegative a.e. If `φ` is continuous
at `0` on the right, or if `g` is positive a.e., then `∫⁻ ofReal φ ∘ g dν` is finite if and only if
`φ ∘ g` is integrable. For `g` one can take a density `dμ/dν`, which is positive a.e. for
`ν ≪ μ`. -/
theorem lintegral_ofReal_ne_top_iff_integrable (h0 : ∀ᵐ x ∂ν, 0 ≤ φ (g x).toReal)
    (hg : AEMeasurable g ν) (hg_top : ∀ᵐ x ∂ν, g x ≠ ∞)
    (hg0 : ∀ᵐ x ∂ν, g x = 0 → ContinuousWithinAt φ (Ioi 0) 0) :
    ∫⁻ x, ofReal φ hφ h1 (g x) ∂ν ≠ ∞ ↔ Integrable (fun x ↦ φ (g x).toReal) ν := by
  have h := ofReal_comp_ae_eq (hφ := hφ) (h1 := h1) hg_top hg0
  have h' : (fun x ↦ (ofReal φ hφ h1 (g x)).toReal) =ᵐ[ν] fun x ↦ φ (g x).toReal := by
    filter_upwards [h, h0] with x hx hx0
    rw [hx, ENNReal.toReal_ofReal hx0]
  rw [← integrable_congr h',
    integrable_toReal_iff (f := fun x ↦ ofReal φ hφ h1 (g x)) (by fun_prop)]
  filter_upwards [h] with x hx
  simp [hx]

/-- Let `g` be finite a.e., with `φ ∘ g` nonnegative a.e. and integrable. If `φ` is continuous at
`0` on the right, or if `g` is positive a.e., then `∫⁻ ofReal φ ∘ g dν` is the Bochner integral of
`φ ∘ g`. -/
theorem lintegral_ofReal_eq_ofReal_integral (h0 : ∀ᵐ x ∂ν, 0 ≤ φ (g x).toReal)
    (hg_top : ∀ᵐ x ∂ν, g x ≠ ∞) (hg0 : ∀ᵐ x ∂ν, g x = 0 → ContinuousWithinAt φ (Ioi 0) 0)
    (h_int : Integrable (fun x ↦ φ (g x).toReal) ν) :
    ∫⁻ x, ofReal φ hφ h1 (g x) ∂ν = ENNReal.ofReal (∫ x, φ (g x).toReal ∂ν) := by
  rw [ofReal_integral_eq_lintegral_ofReal h_int h0]
  exact lintegral_congr_ae (ofReal_comp_ae_eq hg_top hg0)

end Integral

end TauCeti.DivFunction
