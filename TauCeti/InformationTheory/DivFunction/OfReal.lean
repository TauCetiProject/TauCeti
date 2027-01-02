/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ExtendFrom
public import TauCeti.InformationTheory.DivFunction.RealFun
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.PositivePart

/-!
# The divergence function of a real convex function

For `φ : ℝ → ℝ` convex on `(0, ∞)` with `φ 1 = 0`, `DivFunction.ofReal φ` is the divergence function
which is `ENNReal.ofReal ∘ φ` on `(0, ∞)`, extended by continuity to `0` and `∞`. The values of `φ`
on `(-∞, 0]` play no role, and negative values of `φ` are truncated to `0`: the divergence function
of the Kullback–Leibler divergence is that of `x * log x + 1 - x`, not that of `x * log x`, which
vanishes on `(0, 1]`.

Let `g` be a function with values in `[0, ∞]` which is finite a.e., such that `φ ∘ g` is nonnegative
a.e. Assume that `φ` is continuous at `0` on the right, so that the extension takes the value
`ENNReal.ofReal (φ 0)` at `0`, or that `g` is positive a.e. If `φ ∘ g` is integrable, then
`∫⁻ ofReal φ ∘ g dν` is its Bochner integral. If `g` is a.e. measurable, then `φ ∘ g` is integrable
if and only if `∫⁻ ofReal φ ∘ g dν` is finite.

## Main definitions

* `TauCeti.DivFunction.ofReal`: the divergence function of a real convex function.

## Main results

* `TauCeti.DivFunction.coe_ofReal`: `ofReal φ` is the extension by continuity (`extendFrom`) of the
  positive part of `φ` from `(0, ∞)` to `[0, ∞]`.
* `TauCeti.DivFunction.tendsto_ennrealOfReal_nhdsGT_zero`,
  `TauCeti.DivFunction.tendsto_ennrealOfReal_atTop`: the values at `0` and `∞` are limits.
* `TauCeti.DivFunction.xmin_ofReal`, `TauCeti.DivFunction.xmax_ofReal`: the effective domain of
  `ofReal φ` has end points `0` and `∞`.
* `TauCeti.DivFunction.realFun_ofReal`: the real function of `ofReal φ` is `φ` at the points of
  `(0, ∞)` where `φ` is nonnegative; `TauCeti.DivFunction.rightDeriv_ofReal` for the right
  derivatives, where `φ` is nonnegative at the point and just to the right of it.
* `TauCeti.DivFunction.ofReal_apply_of_continuousWithinAt`,
  `TauCeti.DivFunction.realFun_ofReal_of_continuousWithinAt`,
  `TauCeti.DivFunction.rightDeriv_ofReal_of_continuousWithinAt`: if `φ` is continuous at `0` on the
  right, the formulas for the value, the real function and the right derivative also hold at `0`.
* `TauCeti.DivFunction.ofReal_realFun_eq_self`: a divergence function which is finite on `(0, ∞)`
  comes from its real function.
* `TauCeti.DivFunction.ofReal_comp_ae_eq`: along a function `g` finite a.e., `ofReal φ` is a.e. the
  positive part of `φ`, provided that `φ` is continuous at `0` on the right or that `g` is positive
  a.e.
* `TauCeti.DivFunction.lintegral_ofReal_ne_top_iff_integrable`,
  `TauCeti.DivFunction.lintegral_ofReal_eq_ennrealOfReal_integral`: comparison with the Bochner
  integral.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2024 Rémy Degenne: file
`Statlib/Divergence/FDiv/DivFunction/OfReal.lean` by Rémy Degenne, declarations `ofReal`, the lemmas
on its values, and the comparisons with the Bochner integral. Here the function is defined with
`extendFrom`, and the comparisons are for any function `g` instead of a density. The convexity and
the continuity of the extension are in `TauCeti/Analysis/Convex/PositivePart.lean`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti.DivFunction

variable {φ : ℝ → ℝ}

/-- The divergence function of a function `φ : ℝ → ℝ` convex on `(0, ∞)` with `φ 1 = 0`: it is
`ENNReal.ofReal ∘ φ` on `(0, ∞)`, extended to `0` and `∞` by continuity. -/
noncomputable def ofReal (φ : ℝ → ℝ) (hφ : ConvexOn ℝ (Ioi 0) φ) (h1 : φ 1 = 0) : DivFunction where
  toFun := extendFrom (Ioo 0 ∞) fun x ↦ ENNReal.ofReal (φ x.toReal)
  apply_one' := by
    simp [(hφ.continuousOn isOpen_Ioi).extendFrom_ofReal_comp_toReal_apply (x := 1)
      ⟨one_pos, ENNReal.one_lt_top⟩, h1]
  convexOn' := hφ.extendFrom_ofReal_comp_toReal
  continuous' := hφ.continuous_extendFrom_ofReal_comp_toReal

variable {hφ : ConvexOn ℝ (Ioi 0) φ} {h1 : φ 1 = 0}

/-- The divergence function of `φ` is the extension by continuity of the positive part of `φ` from
`(0, ∞)` to `[0, ∞]`. -/
theorem coe_ofReal :
    ⇑(ofReal φ hφ h1) = extendFrom (Ioo 0 ∞) fun x ↦ ENNReal.ofReal (φ x.toReal) := (rfl)

theorem ofReal_apply {x : ℝ≥0∞} (hx0 : x ≠ 0) (hx : x ≠ ∞) :
    ofReal φ hφ h1 x = ENNReal.ofReal (φ x.toReal) :=
  (hφ.continuousOn isOpen_Ioi).extendFrom_ofReal_comp_toReal_apply
    ⟨pos_iff_ne_zero.2 hx0, hx.lt_top⟩

@[simp]
theorem ofReal_apply_ennrealOfReal {x : ℝ} (hx : 0 < x) :
    ofReal φ hφ h1 (ENNReal.ofReal x) = ENNReal.ofReal (φ x) := by
  rw [ofReal_apply (by simpa using hx) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hx.le]

@[simp]
theorem xmin_ofReal : (ofReal φ hφ h1).xmin = 0 :=
  xmin_eq_zero_iff.2 fun x hx ↦ by simp [ofReal_apply hx.1.ne' hx.2.ne_top]

@[simp]
theorem xmax_ofReal : (ofReal φ hφ h1).xmax = ∞ :=
  xmax_eq_top_iff.2 fun x hx ↦ by simp [ofReal_apply (one_pos.trans hx.1).ne' hx.2.ne]

/-- The value at `0` of the divergence function of `φ` is the limit of the positive part of `φ`. -/
theorem tendsto_ennrealOfReal_nhdsGT_zero :
    Tendsto (fun x ↦ ENNReal.ofReal (φ x)) (𝓝[>] 0) (𝓝 (ofReal φ hφ h1 0)) := by
  have h : Tendsto (fun x : ℝ ↦ ofReal φ hφ h1 (ENNReal.ofReal x)) (𝓝[>] 0)
      (𝓝 (ofReal φ hφ h1 0)) :=
    (((ofReal φ hφ h1).continuous.comp ENNReal.continuous_ofReal).tendsto' _ _
      (by simp)).mono_left nhdsWithin_le_nhds
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx using ofReal_apply_ennrealOfReal hx

/-- The value at `∞` of the divergence function of `φ` is the limit of the positive part of `φ`. -/
theorem tendsto_ennrealOfReal_atTop :
    Tendsto (fun x ↦ ENNReal.ofReal (φ x)) atTop (𝓝 (ofReal φ hφ h1 ∞)) := by
  refine (((ofReal φ hφ h1).continuous.tendsto ∞).comp ENNReal.tendsto_ofReal_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx using ofReal_apply_ennrealOfReal hx

theorem ofReal_apply_zero_of_continuousWithinAt (hc : ContinuousWithinAt φ (Ioi 0) 0) :
    ofReal φ hφ h1 0 = ENNReal.ofReal (φ 0) :=
  tendsto_nhds_unique tendsto_ennrealOfReal_nhdsGT_zero (ENNReal.tendsto_ofReal hc)

/-- If `φ` is continuous at `0` on the right, then the divergence function of `φ` is the positive
part of `φ` at every finite point, `0` included. -/
theorem ofReal_apply_of_continuousWithinAt (hc : ContinuousWithinAt φ (Ioi 0) 0) {x : ℝ≥0∞}
    (hx : x ≠ ∞) : ofReal φ hφ h1 x = ENNReal.ofReal (φ x.toReal) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simpa using ofReal_apply_zero_of_continuousWithinAt hc
  · exact ofReal_apply hx0 hx

theorem ofReal_apply_zero_of_tendsto_atTop (h : Tendsto φ (𝓝[>] 0) atTop) :
    ofReal φ hφ h1 0 = ∞ :=
  tendsto_nhds_unique tendsto_ennrealOfReal_nhdsGT_zero (ENNReal.tendsto_ofReal_atTop.comp h)

theorem ofReal_apply_top_of_tendsto_atTop (h : Tendsto φ atTop atTop) :
    ofReal φ hφ h1 ∞ = ∞ :=
  tendsto_nhds_unique tendsto_ennrealOfReal_atTop (ENNReal.tendsto_ofReal_atTop.comp h)

/-- The real function of the divergence function of `φ` is `φ` at the points of `(0, ∞)` where `φ`
is nonnegative. -/
@[simp]
theorem realFun_ofReal {x : ℝ} (hx : 0 < x) (h0 : 0 ≤ φ x) :
    (ofReal φ hφ h1).realFun x = φ x := by
  rw [realFun_def, ofReal_apply_ennrealOfReal hx, ENNReal.toReal_ofReal h0]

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

/-- If `φ` is continuous at `0` on the right, then the real function of the divergence function of
`φ` is `φ` at the points of `[0, ∞)` where `φ` is nonnegative, `0` included. -/
theorem realFun_ofReal_of_continuousWithinAt (hc : ContinuousWithinAt φ (Ioi 0) 0) {x : ℝ}
    (hx : 0 ≤ x) (h0 : 0 ≤ φ x) : (ofReal φ hφ h1).realFun x = φ x := by
  rw [realFun_def, ofReal_apply_of_continuousWithinAt hc ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hx, ENNReal.toReal_ofReal h0]

/-- If `φ` is continuous at `0` on the right, then the right derivative of the divergence function
of `φ` is that of `φ` at the points `x` of `[0, ∞)` such that `φ` is nonnegative at `x` and just to
the right of `x`. -/
theorem rightDeriv_ofReal_of_continuousWithinAt (hc : ContinuousWithinAt φ (Ioi 0) 0) {x : ℝ}
    (hx : 0 ≤ x) (h0 : ∀ᶠ y in 𝓝[≥] x, 0 ≤ φ y) :
    (ofReal φ hφ h1).rightDeriv x = derivWithin φ (Ioi x) x := by
  have h : (ofReal φ hφ h1).realFun =ᶠ[𝓝[≥] x] φ := by
    filter_upwards [h0, self_mem_nhdsWithin] with y hy hxy
      using realFun_ofReal_of_continuousWithinAt hc (hx.trans hxy) hy
  rw [rightDeriv_def]
  exact (h.filter_mono (nhdsWithin_mono x Ioi_subset_Ici_self)).derivWithin_eq
    (h.self_of_nhdsWithin self_mem_Ici)

/-! ### Comparison with the Bochner integral -/

section Integral

variable {X : Type*} {mX : MeasurableSpace X} {ν : Measure X} {g : X → ℝ≥0∞}

/-- Let `g` be finite a.e. If `φ` is continuous at `0` on the right, or if `g` is positive a.e.,
then `ofReal φ ∘ g` is a.e. equal to the positive part of `φ ∘ g`. The hypothesis at `0` is needed
since the value of `ofReal φ` at `0` is a limit, which is unrelated to `φ 0` in general. Neither
measurability of `g` nor nonnegativity of `φ ∘ g` is assumed. -/
theorem ofReal_comp_ae_eq (hg_top : ∀ᵐ x ∂ν, g x ≠ ∞)
    (hg0 : ∀ᵐ x ∂ν, g x = 0 → ContinuousWithinAt φ (Ioi 0) 0) :
    (fun x ↦ ofReal φ hφ h1 (g x)) =ᵐ[ν] fun x ↦ ENNReal.ofReal (φ (g x).toReal) := by
  filter_upwards [hg_top, hg0] with x hx hx0
  rcases eq_or_ne (g x) 0 with h | h
  · rw [h, ofReal_apply_zero_of_continuousWithinAt (hx0 h), ENNReal.toReal_zero]
  · exact ofReal_apply h hx

/-- Let `g` be a.e. measurable and finite a.e., with `φ ∘ g` nonnegative a.e. If `φ` is continuous
at `0` on the right, or if `g` is positive a.e., then `∫⁻ ofReal φ ∘ g dν` is finite if and only if
`φ ∘ g` is integrable. For `g` one can take a density `dμ/dν` with `μ` σ-finite, which is positive
a.e. if moreover `ν` is σ-finite and `ν ≪ μ`. -/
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
theorem lintegral_ofReal_eq_ennrealOfReal_integral (h0 : ∀ᵐ x ∂ν, 0 ≤ φ (g x).toReal)
    (hg_top : ∀ᵐ x ∂ν, g x ≠ ∞) (hg0 : ∀ᵐ x ∂ν, g x = 0 → ContinuousWithinAt φ (Ioi 0) 0)
    (h_int : Integrable (fun x ↦ φ (g x).toReal) ν) :
    ∫⁻ x, ofReal φ hφ h1 (g x) ∂ν = ENNReal.ofReal (∫ x, φ (g x).toReal ∂ν) := by
  rw [ofReal_integral_eq_lintegral_ofReal h_int h0]
  exact lintegral_congr_ae (ofReal_comp_ae_eq hg_top hg0)

end Integral

end TauCeti.DivFunction
