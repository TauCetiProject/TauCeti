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

/-!
# The divergence function of a real convex function

For `φ : ℝ → ℝ` convex on `(0, ∞)` with `φ 1 = 0`, `DivFunction.ofReal φ` is the divergence function
which is `ENNReal.ofReal ∘ φ` on `(0, ∞)`, extended by continuity to `0` and `∞`. The values of `φ`
on `(-∞, 0]` play no role, and negative values of `φ` are truncated to `0`: the divergence function
of the Kullback–Leibler divergence is that of `x * log x + 1 - x`, not that of `x * log x`, which
vanishes on `(0, 1]`.

If `φ` is nonnegative on `(0, ∞)`, then `∫⁻ ofReal φ ∘ g dν` is the Bochner integral of `φ ∘ g`. For
this one needs that `φ 0` is the value of the extension at `0`, when `g` takes the value `0`.

## Main definitions

* `TauCeti.DivFunction.ofReal`: the divergence function of a real convex function.

## Main results

* `TauCeti.DivFunction.tendsto_ofReal_nhdsGT_zero`, `TauCeti.DivFunction.tendsto_ofReal_atTop`: the
  values at `0` and `∞` are limits.
* `TauCeti.DivFunction.realFun_ofReal`: for nonnegative `φ`, the real function of `ofReal φ` is `φ`
  on `(0, ∞)`; `TauCeti.DivFunction.rightDeriv_ofReal` for the right derivatives.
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

/-- The positive part of `φ` is smaller between `1` and `y` than at `y`. -/
private theorem ofReal_le_ofReal_of_mem_uIcc (hφ : ConvexOn ℝ (Ioi 0) φ) (h1 : φ 1 = 0) {x y : ℝ}
    (hy : 0 < y) (hx : x ∈ uIcc 1 y) : ENNReal.ofReal (φ x) ≤ ENNReal.ofReal (φ y) := by
  have h := hφ.le_on_segment (mem_Ioi.2 one_pos) (mem_Ioi.2 hy) (segment_eq_uIcc (1 : ℝ) y ▸ hx)
  rw [h1] at h
  rcases le_total (φ y) 0 with h0 | h0
  · simp [ENNReal.ofReal_of_nonpos (h.trans_eq (max_eq_left h0))]
  · exact ENNReal.ofReal_le_ofReal (h.trans_eq (max_eq_right h0))

private theorem continuousOn_ofReal_comp_toReal (hφ : ConvexOn ℝ (Ioi 0) φ) :
    ContinuousOn (fun x : ℝ≥0∞ ↦ ENNReal.ofReal (φ x.toReal)) (Ioo 0 ∞) :=
  ENNReal.continuous_ofReal.comp_continuousOn ((hφ.continuousOn isOpen_Ioi).comp
    (ENNReal.continuousOn_toReal.mono fun _ hx ↦ hx.2.ne)
    fun _ hx ↦ ENNReal.toReal_pos hx.1.ne' hx.2.ne)

private theorem exists_tendsto_ofReal_comp_toReal (hφ : ConvexOn ℝ (Ioi 0) φ) (h1 : φ 1 = 0)
    (x : ℝ≥0∞) :
    ∃ y, Tendsto (fun x : ℝ≥0∞ ↦ ENNReal.ofReal (φ x.toReal)) (𝓝[Ioo 0 ∞] x) (𝓝 y) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [nhdsWithin_Ioo_eq_nhdsGT ENNReal.zero_lt_top]
    refine ⟨_, AntitoneOn.tendsto_nhdsWithin_Ioo_right (y := 1) (nonempty_Ioo.2 one_pos)
      (fun a ha b hb hab ↦ ?_) (OrderTop.bddAbove _)⟩
    have ha' := ENNReal.toReal_pos ha.1.ne' ha.2.ne_top
    refine ofReal_le_ofReal_of_mem_uIcc hφ h1 ha' (mem_uIcc_of_ge
      (ENNReal.toReal_mono hb.2.ne_top hab) ?_)
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hb.2.le
  rcases eq_or_ne x ∞ with rfl | hx
  · rw [nhdsWithin_Ioo_eq_nhdsLT ENNReal.zero_lt_top]
    refine ⟨_, MonotoneOn.tendsto_nhdsWithin_Ioo_left (y := 1)
      (nonempty_Ioo.2 ENNReal.one_lt_top) (fun a ha b hb hab ↦ ?_) (OrderTop.bddAbove _)⟩
    refine ofReal_le_ofReal_of_mem_uIcc hφ h1
      (ENNReal.toReal_pos (one_pos.trans hb.1).ne' hb.2.ne) (mem_uIcc_of_le ?_
      (ENNReal.toReal_mono hb.2.ne hab))
    simpa using ENNReal.toReal_mono ha.2.ne ha.1.le
  · exact ⟨_, continuousOn_ofReal_comp_toReal hφ x ⟨pos_iff_ne_zero.2 hx0, hx.lt_top⟩⟩

private theorem dense_Ioo_zero_top : Dense (Ioo (0 : ℝ≥0∞) ∞) := by
  simp [dense_iff_closure_eq, closure_Ioo ENNReal.zero_ne_top]

private theorem continuous_ofRealFun (hφ : ConvexOn ℝ (Ioi 0) φ) (h1 : φ 1 = 0) :
    Continuous (ofRealFun φ) :=
  continuous_extendFrom dense_Ioo_zero_top (exists_tendsto_ofReal_comp_toReal hφ h1)

private theorem ofRealFun_apply (hφ : ConvexOn ℝ (Ioi 0) φ) {x : ℝ≥0∞} (hx : x ∈ Ioo 0 ∞) :
    ofRealFun φ x = ENNReal.ofReal (φ x.toReal) :=
  extendFrom_extends (continuousOn_ofReal_comp_toReal hφ) x hx

private theorem convexOn_ofRealFun (hφ : ConvexOn ℝ (Ioi 0) φ) (h1 : φ 1 = 0) :
    ConvexOn ℝ≥0 univ (ofRealFun φ) := by
  have hc := continuous_ofRealFun hφ h1
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  -- by continuity, it suffices to prove the inequality for `x` and `y` in `(0, ∞)`
  refine le_on_closure (s := Ioo 0 ∞ ×ˢ Ioo 0 ∞)
    (f := fun p : ℝ≥0∞ × ℝ≥0∞ ↦ ofRealFun φ (a • p.1 + b • p.2))
    (g := fun p ↦ a • ofRealFun φ p.1 + b • ofRealFun φ p.2) (fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ ?_)
    (by fun_prop) (by fun_prop) (x := (x, y))
    (by simp [closure_prod_eq, dense_Ioo_zero_top.closure_eq])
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
  convexOn' := convexOn_ofRealFun hφ h1
  continuous' := continuous_ofRealFun hφ h1

variable {hφ : ConvexOn ℝ (Ioi 0) φ} {h1 : φ 1 = 0}

theorem ofReal_apply {x : ℝ≥0∞} (hx0 : x ≠ 0) (hx : x ≠ ∞) :
    ofReal φ hφ h1 x = ENNReal.ofReal (φ x.toReal) :=
  ofRealFun_apply hφ ⟨pos_iff_ne_zero.2 hx0, hx.lt_top⟩

@[simp]
theorem ofReal_apply_ofReal {x : ℝ} (hx : 0 < x) :
    ofReal φ hφ h1 (ENNReal.ofReal x) = ENNReal.ofReal (φ x) := by
  rw [ofReal_apply (by simpa using hx) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hx.le]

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

/-- For `φ` nonnegative on `(0, ∞)`, the real function of the divergence function of `φ` is `φ` on
`(0, ∞)`. -/
theorem realFun_ofReal (h0 : ∀ x, 0 < x → 0 ≤ φ x) {x : ℝ} (hx : 0 < x) :
    (ofReal φ hφ h1).realFun x = φ x := by
  rw [realFun_def, ofReal_apply_ofReal hx, ENNReal.toReal_ofReal (h0 x hx)]

/-- For `φ` nonnegative on `(0, ∞)`, the right derivative of the divergence function of `φ` is that
of `φ` on `(0, ∞)`. -/
theorem rightDeriv_ofReal (h0 : ∀ x, 0 < x → 0 ≤ φ x) {x : ℝ} (hx : 0 < x) :
    (ofReal φ hφ h1).rightDeriv x = derivWithin φ (Ioi x) x := by
  rw [rightDeriv_def]
  exact derivWithin_congr (fun y hy ↦ realFun_ofReal h0 (hx.trans hy)) (realFun_ofReal h0 hx)

/-- A divergence function which is finite on `(0, ∞)` is the divergence function of its real
function. -/
theorem ofReal_realFun_eq_self {f : DivFunction} (hf : ∀ x, x ≠ 0 → x ≠ ∞ → f x ≠ ∞)
    (hφ : ConvexOn ℝ (Ioi 0) f.realFun) : ofReal f.realFun hφ f.realFun_one = f :=
  eq_of_forall_ne_zero_ne_top fun x hx0 hx ↦ by
    rw [ofReal_apply hx0 hx, f.realFun_toReal hx, ENNReal.ofReal_toReal (hf x hx0 hx)]

/-! ### Comparison with the Bochner integral -/

section Integral

variable {X : Type*} {mX : MeasurableSpace X} {ν : Measure X} {g : X → ℝ≥0∞}

private theorem ofReal_apply_eq_and_nonneg (h0 : ∀ x, 0 < x → 0 ≤ φ x) {x : ℝ≥0∞} (hx : x ≠ ∞)
    (hx0 : x = 0 → ContinuousWithinAt φ (Ioi 0) 0) :
    ofReal φ hφ h1 x = ENNReal.ofReal (φ x.toReal) ∧ 0 ≤ φ x.toReal := by
  rcases eq_or_ne x 0 with rfl | h
  · exact ⟨ofReal_apply_zero_of_continuousWithinAt (hx0 rfl), by
      simpa using ge_of_tendsto (hx0 rfl) (eventually_nhdsWithin_of_forall h0)⟩
  · exact ⟨ofReal_apply h hx, h0 _ (ENNReal.toReal_pos h hx)⟩

private theorem toReal_ofReal_comp_ae_eq (h0 : ∀ x, 0 < x → 0 ≤ φ x) (hg_top : ∀ᵐ x ∂ν, g x ≠ ∞)
    (hg0 : ∀ᵐ x ∂ν, g x = 0 → ContinuousWithinAt φ (Ioi 0) 0) :
    (fun x ↦ (ofReal φ hφ h1 (g x)).toReal) =ᵐ[ν] fun x ↦ φ (g x).toReal := by
  filter_upwards [hg_top, hg0] with x hx hx0
  obtain ⟨h, h'⟩ := ofReal_apply_eq_and_nonneg (hφ := hφ) (h1 := h1) h0 hx hx0
  rw [h, ENNReal.toReal_ofReal h']

/-- Let `φ` be nonnegative on `(0, ∞)`, and `g` finite a.e. If `φ` is continuous at `0` on the
right, or if `g` is positive a.e., then `∫⁻ ofReal φ ∘ g dν` is finite if and only if `φ ∘ g` is
integrable. For `g` one can take a density `dμ/dν`, which is positive a.e. for `ν ≪ μ`. -/
theorem lintegral_ofReal_ne_top_iff_integrable (h0 : ∀ x, 0 < x → 0 ≤ φ x) (hg : AEMeasurable g ν)
    (hg_top : ∀ᵐ x ∂ν, g x ≠ ∞) (hg0 : ∀ᵐ x ∂ν, g x = 0 → ContinuousWithinAt φ (Ioi 0) 0) :
    ∫⁻ x, ofReal φ hφ h1 (g x) ∂ν ≠ ∞ ↔ Integrable (fun x ↦ φ (g x).toReal) ν := by
  rw [← integrable_congr (toReal_ofReal_comp_ae_eq (hφ := hφ) (h1 := h1) h0 hg_top hg0),
    integrable_toReal_iff (f := fun x ↦ ofReal φ hφ h1 (g x)) (by fun_prop)]
  filter_upwards [hg_top, hg0] with x hx hx0
  simp [(ofReal_apply_eq_and_nonneg (hφ := hφ) (h1 := h1) h0 hx hx0).1]

/-- Let `φ` be nonnegative on `(0, ∞)`, and `g` finite a.e. If `φ` is continuous at `0` on the
right, or if `g` is positive a.e., then `∫⁻ ofReal φ ∘ g dν` is the Bochner integral of `φ ∘ g`,
when `φ ∘ g` is integrable. -/
theorem lintegral_ofReal_eq_ofReal_integral (h0 : ∀ x, 0 < x → 0 ≤ φ x)
    (hg_top : ∀ᵐ x ∂ν, g x ≠ ∞) (hg0 : ∀ᵐ x ∂ν, g x = 0 → ContinuousWithinAt φ (Ioi 0) 0)
    (h_int : Integrable (fun x ↦ φ (g x).toReal) ν) :
    ∫⁻ x, ofReal φ hφ h1 (g x) ∂ν = ENNReal.ofReal (∫ x, φ (g x).toReal ∂ν) := by
  have h : ∀ᵐ x ∂ν, ofReal φ hφ h1 (g x) = ENNReal.ofReal (φ (g x).toReal) ∧
      0 ≤ φ (g x).toReal := by
    filter_upwards [hg_top, hg0] with x hx hx0 using ofReal_apply_eq_and_nonneg h0 hx hx0
  rw [ofReal_integral_eq_lintegral_ofReal h_int (h.mono fun _ hx ↦ hx.2)]
  exact lintegral_congr_ae (h.mono fun _ hx ↦ hx.1)

end Integral

end TauCeti.DivFunction
