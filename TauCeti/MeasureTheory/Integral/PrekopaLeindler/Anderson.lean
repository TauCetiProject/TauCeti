/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Quasiconvex
public import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Analysis.Convex.Quasiconvex
import TauCeti.MeasureTheory.Integral.Bochner.StrictMono

/-!
# Anderson's inequality for functions

Let `ν` be a finite negation-invariant measure with the Prékopa–Leindler property at every weight,
such as a centred Gaussian measure, and let `ℓ` be a measurable even quasiconvex function with
values in `ℝ≥0∞`. Then `∫⁻ y, ℓ (a • v + y) ∂ν` increases with `|a|`
(`QuasiconvexOn.lintegral_smul_add_le`). In particular the integral of `ℓ` is at most the integral
of any translate of `ℓ` (`QuasiconvexOn.lintegral_le_lintegral_add`).

The same holds for measurable real functions `f`, if the larger integrand is integrable
(`QuasiconvexOn.integral_smul_add_le`). If moreover `ν ≠ 0`, `f (c • y) < K * f y` for all `y ≠ 0`
and some `c` with `|c| ≥ 1`, `f (v + ·)` is integrable, and `v + c • y` is almost surely nonzero,
then `∫ y, f (v + c • y) ∂ν < K * ∫ y, f (v + y) ∂ν` (`QuasiconvexOn.integral_add_smul_lt`):
dilating the measure while the shift `v` stays fixed costs less than the factor `K`.

The proof applies Anderson's inequality for sets, `Convex.measure_preimage_smul_add_le`, to the
strict sublevel sets of `ℓ` and passes to `ℓ` by the layer-cake formula.

## References

* T. W. Anderson, *The integral of a symmetric unimodal function over a symmetric convex set and
  some probability inequalities*, Proc. Amer. Math. Soc. **6** (1955), 170–176.

The passage from sets to functions is adapted from the lean-CKSD project
(<https://github.com/bjbraams/lean-CKSD>), file `CKSD/Asymptotics/LAN/GaussianAnderson.lean`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

variable {F : Type*} [MeasurableSpace F] [AddCommGroup F] [Module ℝ F] [MeasurableAdd₂ F]
  [MeasurableNeg F] {ν : Measure F} [IsFiniteMeasure ν] [ν.IsNegInvariant] {ℓ : F → ℝ≥0∞}

/-- **Anderson's inequality for functions, along a ray.** For a measurable even quasiconvex function
`ℓ` and a finite negation-invariant measure `ν` with the Prékopa–Leindler property at every weight,
the integral of `ℓ (a • v + ·)` is at most that of `ℓ (b • v + ·)` when `|a| ≤ |b|`. The function
`ℓ` may be unbounded or take the value `∞`. -/
theorem QuasiconvexOn.lintegral_smul_add_le (hℓc : QuasiconvexOn ℝ univ ℓ) (hℓ : Measurable ℓ)
    (hℓe : ℓ.Even) (hν : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → ν.HasPrekopaLeindler θ) {a b : ℝ}
    (hab : |a| ≤ |b|) (v : F) :
    ∫⁻ y, ℓ (a • v + y) ∂ν ≤ ∫⁻ y, ℓ (b • v + y) ∂ν := by
  have hℓv (c : ℝ) : Measurable fun y ↦ ℓ (c • v + y) := hℓ.comp (measurable_const_add _)
  rw [lintegral_eq_lintegral_measure_ofReal_le _ (hℓv a).aemeasurable,
    lintegral_eq_lintegral_measure_ofReal_le _ (hℓv b).aemeasurable]
  refine lintegral_mono fun t ↦ ?_
  -- The strict sublevel set below `t` is measurable, convex and symmetric.
  set C := {x | ℓ x < ENNReal.ofReal t}
  have hC : MeasurableSet C := measurableSet_lt hℓ measurable_const
  have hCc : Convex ℝ C := by simpa [C] using hℓc.convex_lt (ENNReal.ofReal t)
  have hCv (c : ℝ) : MeasurableSet ((c • v + ·) ⁻¹' C) := measurable_const_add _ hC
  have h := hCc.measure_preimage_smul_add_le hν hC
    (fun x hx ↦ by simpa only [C, mem_ofPred_eq, hℓe x] using hx) hab v
  have hcompl : ν ((a • v + ·) ⁻¹' C)ᶜ ≤ ν ((b • v + ·) ⁻¹' C)ᶜ := by
    rw [measure_compl (hCv a) (measure_ne_top _ _), measure_compl (hCv b) (measure_ne_top _ _)]
    exact tsub_le_tsub_left h _
  simpa [C, Set.compl_ofPred, not_lt] using hcompl

/-- **Anderson's inequality for functions.** For a measurable even quasiconvex function `ℓ` and a
finite negation-invariant measure `ν` with the Prékopa–Leindler property at every weight, no
translate of `ℓ` has a smaller integral than `ℓ`. -/
theorem QuasiconvexOn.lintegral_le_lintegral_add (hℓc : QuasiconvexOn ℝ univ ℓ) (hℓ : Measurable ℓ)
    (hℓe : ℓ.Even) (hν : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → ν.HasPrekopaLeindler θ) (v : F) :
    ∫⁻ y, ℓ y ∂ν ≤ ∫⁻ y, ℓ (v + y) ∂ν := by
  simpa using hℓc.lintegral_smul_add_le hℓ hℓe hν (a := 0) (b := 1) (by simp) v

section Real

variable {f : F → ℝ}

/-- Anderson's inequality for the nonnegative function `f - f 0`. -/
private theorem QuasiconvexOn.lintegral_ofReal_sub_smul_add_le (hfc : QuasiconvexOn ℝ univ f)
    (hf : Measurable f) (hfe : f.Even)
    (hν : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → ν.HasPrekopaLeindler θ) {a b : ℝ} (hab : |a| ≤ |b|) (v : F) :
    ∫⁻ y, ENNReal.ofReal (f (a • v + y) - f 0) ∂ν ≤
      ∫⁻ y, ENNReal.ofReal (f (b • v + y) - f 0) ∂ν :=
  (hfc.monotone_comp (g := fun t ↦ ENNReal.ofReal (t - f 0)) fun _ _ hst ↦
    ENNReal.ofReal_le_ofReal (sub_le_sub_right hst _)).lintegral_smul_add_le (by fun_prop)
    (fun y ↦ by simp only [Function.comp_apply, hfe y]) hν hab v

omit [MeasurableAdd₂ F] in
/-- For a measurable even quasiconvex real function `f` and a finite negation-invariant measure `ν`,
integrability of `f (b • v + ·)` gives integrability of `f (a • v + ·)` when `|a| ≤ |b|`. The
Prékopa–Leindler property is not needed. -/
theorem QuasiconvexOn.integrable_smul_add [MeasurableAdd F] (hfc : QuasiconvexOn ℝ univ f)
    (hf : Measurable f) (hfe : f.Even) {a b : ℝ} (hab : |a| ≤ |b|) {v : F}
    (hint : Integrable (fun y ↦ f (b • v + y)) ν) : Integrable (fun y ↦ f (a • v + y)) ν := by
  -- `f (a • v + y)` is at least `f 0`, and at most the larger of `f (-b • v + y)` and
  -- `f (b • v + y)`. The former is integrable since `ν` is invariant under negation.
  have hint' : Integrable (fun y ↦ f (-b • v + y)) ν := by
    refine ((Measure.measurePreserving_neg ν).integrable_comp_of_integrable hint).congr
      (.of_forall fun y ↦ ?_)
    have hy : -(b • v + -y) = -b • v + y := by rw [neg_add, neg_neg, neg_smul]
    rw [Function.comp_apply, ← hfe, hy]
  refine integrable_of_le_of_le (hf.comp (measurable_const_add _)).aestronglyMeasurable
    (.of_forall fun y ↦ hfc.apply_zero_le_apply hfe _) (.of_forall fun y ↦ ?_)
    (integrable_const _) (hint'.sup hint)
  simpa only [Pi.sup_apply, add_comm y] using hfc.apply_add_smul_le_max hab y v

/-- **Anderson's inequality for real functions, along a ray.** For a measurable even quasiconvex
real function `f` and a finite negation-invariant measure `ν` with the Prékopa–Leindler property at
every weight, the integral of `f (a • v + ·)` is at most that of `f (b • v + ·)` when `|a| ≤ |b|`
and the latter function is integrable. No sign of `f` is assumed. -/
theorem QuasiconvexOn.integral_smul_add_le (hfc : QuasiconvexOn ℝ univ f) (hf : Measurable f)
    (hfe : f.Even) (hν : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → ν.HasPrekopaLeindler θ) {a b : ℝ}
    (hab : |a| ≤ |b|) {v : F} (hint : Integrable (fun y ↦ f (b • v + y)) ν) :
    ∫ y, f (a • v + y) ∂ν ≤ ∫ y, f (b • v + y) ∂ν := by
  have h := hfc.lintegral_ofReal_sub_smul_add_le hf hfe hν hab v
  have hinta := hfc.integrable_smul_add hf hfe hab hint
  have hnonneg (c : ℝ) : 0 ≤ᵐ[ν] fun y ↦ f (c • v + y) - f 0 :=
    .of_forall fun y ↦ sub_nonneg.2 (hfc.apply_zero_le_apply hfe _)
  have hsub {c : ℝ} (hc : Integrable (fun y ↦ f (c • v + y)) ν) :
      ∫⁻ y, ENNReal.ofReal (f (c • v + y) - f 0) ∂ν =
        ENNReal.ofReal (∫ y, f (c • v + y) ∂ν - ∫ _, f 0 ∂ν) := by
    rw [← integral_sub hc (integrable_const _)]
    exact (ofReal_integral_eq_lintegral_ofReal (hc.sub (integrable_const _)) (hnonneg c)).symm
  rw [hsub hinta, hsub hint, ENNReal.ofReal_le_ofReal_iff] at h
  · exact (sub_le_sub_iff_right _).1 h
  · rw [← integral_sub hint (integrable_const _)]
    exact integral_nonneg_of_ae (hnonneg b)

/-- **Dilating the measure under a fixed shift.** Let `f` be a measurable even quasiconvex real
function with `f (c • y) < K * f y` for all `y ≠ 0`, where `1 ≤ |c|`, and let `ν` be a nonzero
finite negation-invariant measure with the Prékopa–Leindler property at every weight. Then the
integral of `f (v + c • ·)` is less than `K` times that of `f (v + ·)`, if the latter function is
integrable and `v + c • y` is almost surely nonzero. -/
theorem QuasiconvexOn.integral_add_smul_lt [MeasurableConstSMul ℝ F] [NeZero ν]
    (hfc : QuasiconvexOn ℝ univ f) (hf : Measurable f) (hfe : f.Even)
    (hν : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → ν.HasPrekopaLeindler θ) {c K : ℝ} (hc : 1 ≤ |c|)
    (hscale : ∀ y ≠ 0, f (c • y) < K * f y) {v : F} (hv : ∀ᵐ y ∂ν, v + c • y ≠ 0)
    (hint : Integrable (fun y ↦ f (v + y)) ν) :
    ∫ y, f (v + c • y) ∂ν < K * ∫ y, f (v + y) ∂ν := by
  have hc₀ : c ≠ 0 := abs_pos.1 (one_pos.trans_le hc)
  -- `v + c • y = c • (c⁻¹ • v + y)`: scaling gives the factor `K`, and Anderson's inequality
  -- replaces the shift `c⁻¹ • v` by `v`.
  have hlt : ∀ᵐ y ∂ν, f (v + c • y) < K * f (c⁻¹ • v + y) := by
    filter_upwards [hv] with y hy
    have hshift : v + c • y = c • (c⁻¹ • v + y) := by rw [smul_add, smul_inv_smul₀ hc₀]
    rw [hshift] at hy ⊢
    exact hscale _ (right_ne_zero_of_smul hy)
  have hc₁ : |c⁻¹| ≤ |1| := by
    rw [abs_one, abs_inv]
    exact inv_le_one_of_one_le₀ hc
  have hint₁ : Integrable (fun y ↦ f ((1 : ℝ) • v + y)) ν := by simpa only [one_smul] using hint
  have hint' := (hfc.integrable_smul_add hf hfe hc₁ hint₁).const_mul K
  have hle := hfc.integral_smul_add_le hf hfe hν hc₁ hint₁
  have hmeas : Measurable fun y ↦ v + c • y := (measurable_const_smul c).const_add v
  have hintc : Integrable (fun y ↦ f (v + c • y)) ν :=
    integrable_of_le_of_le (hf.comp hmeas).aestronglyMeasurable
      (.of_forall fun y ↦ hfc.apply_zero_le_apply hfe _) (hlt.mono fun _ ↦ le_of_lt)
      (integrable_const _) hint'
  rcases le_or_gt 0 K with hK | hK
  · calc ∫ y, f (v + c • y) ∂ν < K * ∫ y, f (c⁻¹ • v + y) ∂ν := by
          rw [← integral_const_mul]
          exact integral_strict_mono_ae hintc hint' hlt
      _ ≤ K * ∫ y, f (v + y) ∂ν := by
          simpa only [one_smul] using mul_le_mul_of_nonneg_left hle hK
  · -- For `K < 0` the scaling hypothesis makes `f` negative, so the left side is nonpositive and
    -- the right side is positive.
    have hneg (y : F) (hy : y ≠ 0) : f y < 0 := by
      have h := (hfc.apply_smul_le_apply_smul hfe (a := 1) (b := c)
        (by rwa [abs_one]) y).trans_lt (hscale y hy)
      rw [one_smul] at h
      nlinarith
    obtain ⟨y, hy⟩ := hv.exists
    have hneg₀ : f 0 < 0 := (hfc.apply_zero_le_apply hfe _).trans_lt (hneg _ hy)
    have hneg' (y : F) : f y < 0 := by
      rcases eq_or_ne y 0 with rfl | hy
      exacts [hneg₀, hneg y hy]
    have hpos : ∫ y, f (v + y) ∂ν < 0 := by
      simpa using integral_strict_mono_ae hint (integrable_const 0) (.of_forall fun y ↦ hneg' _)
    exact (integral_nonpos fun y ↦ (hneg' _).le).trans_lt (mul_pos_of_neg_of_neg hK hpos)

end Real
