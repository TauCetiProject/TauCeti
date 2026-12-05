/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Restriction
public import TauCeti.Analysis.Sobolev.W1p.Zero
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.InnerProductSpace.HalfSpace
import TauCeti.Analysis.Sobolev.Poincare.TransverseBoundary
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.Slab

/-!
# The Poincaré inequality near a hyperplane

Let `ν` be a unit vector of a finite-dimensional real inner product space `E`, let `x ∈ E`, and
write `h(z) = ⟪z - x, ν⟫` for the signed distance to the hyperplane through `x` normal to `ν`. If a
function vanishes on the part of a ball `B(x, ρ + (b - a))` below the level `h = a`, then on the
part of the smaller ball `B(x, ρ)` below the level `h = b` it is controlled by its gradient: for
`1 ≤ p < ∞`,

`‖f‖_{Lᵖ(B(x, ρ) ∩ {h < b})} ≤ (b - a) ‖Df‖_{Lᵖ(B(x, ρ + (b - a)) ∩ {h < b})}`.

Only the width `b - a` of the layer `{a < h < b}` enters the constant, and nothing is assumed about
`f` above the level `b`: this is a one-sided Poincaré inequality for a function with zero boundary
values on a flat piece of boundary. For `C¹` functions it is
`TauCeti.eLpNorm_ball_inter_le_eLpNorm_fderiv_of_eq_zero`. For `u ∈ W^{1,p}_0(Ω)` with
`Ω ∩ B(x, ρ + (b - a)) ⊆ {h > a}`, so that the zero extension of `u` vanishes below the level `a`,
it is `TauCeti.W1p.eLpNorm_value_le_eLpNorm_gradient_of_forall_lt_inner_sub`, with the squared
integral form for `p = 2` in
`TauCeti.W1p.setIntegral_inter_ball_value_sq_le_of_forall_lt_inner_sub`.

The proof is the classical one-dimensional argument along the lines parallel to `ν`. For `z` with
`a < h(z) < b`, the point `z - (h(z) - a) ν` lies on the level `h = a`, where `f` vanishes, and the
whole segment between them lies in `B(x, ρ + (b - a)) ∩ {h < b}`. The fundamental theorem of
calculus and Hölder's inequality (`TauCeti.eNorm_sub_rpow_le_lintegral_eNorm_deriv_rpow`) give
`‖f z‖ᵖ ≤ (b - a)^{p - 1} ∫_0^{b - a} 1_{B(x, ρ + (b - a)) ∩ {h < b}} ‖Df‖ᵖ(z - s ν) ds`, and
integrating in `z`, exchanging the integrals and using the translation invariance of the measure
gives the estimate. The Sobolev form follows by density of the test functions in `W^{1,p}_0(Ω)`.
See
L. C. Evans, *Partial Differential Equations*, Section 5.6.
-/

public section

namespace TauCeti

open MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace Distributions Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **The one-dimensional step.** Let `1 ≤ r`. If `f` is `C¹`, vanishes on `B(x, ρ + (b - a))`
below the level `a` of `h(z) = ⟪z - x, ν⟫`, and `z ∈ B(x, ρ)` has `h(z) < b`, then
`‖f z‖^r ≤ (b - a)^{r - 1} ∫_0^{b - a} g(z - s ν) ds`, where
`g = 1_{B(x, ρ + (b - a)) ∩ {h < b}} ‖Df‖^r`. -/
private theorem enorm_rpow_le_lintegral_indicator {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f : E → V} (hf : ContDiff ℝ 1 f) {ν : E} (hν : ‖ν‖ = 1) {x : E}
    {ρ a b r : ℝ} (hab : a ≤ b) (hr : 1 ≤ r)
    (hf0 : ∀ z ∈ ball x (ρ + (b - a)), ⟪z - x, ν⟫_ℝ ≤ a → f z = 0) {z : E}
    (hz : z ∈ ball x ρ ∩ {z : E | ⟪z - x, ν⟫_ℝ < b}) :
    ‖f z‖ₑ ^ r ≤ ENNReal.ofReal (b - a) ^ (r - 1) * ∫⁻ s in Icc 0 (b - a),
      (ball x (ρ + (b - a)) ∩ {z : E | ⟪z - x, ν⟫_ℝ < b}).indicator
        (fun y => ‖fderiv ℝ f y‖ₑ ^ r) (z - s • ν) := by
  have hzx := mem_ball_iff_norm.1 hz.1
  have hzb : ⟪z - x, ν⟫_ℝ < b := hz.2
  have hinner : ∀ s : ℝ, ⟪z - s • ν - x, ν⟫_ℝ = ⟪z - x, ν⟫_ℝ - s :=
    fun s => by
      rw [show z - s • ν - x = (z - x) + (-s) • ν by module,
        real_inner_add_smul_self_of_norm_eq_one hν]
      ring
  have hnorm : ∀ s : ℝ, 0 ≤ s → ‖z - s • ν - x‖ < ρ + s := fun s hs => by
    calc ‖z - s • ν - x‖ = ‖(z - x) - s • ν‖ := by congr 1; abel
      _ ≤ ‖z - x‖ + ‖s • ν‖ := norm_sub_le _ _
      _ < ρ + s := by rw [norm_smul, hν, mul_one, Real.norm_of_nonneg hs]; linarith
  -- Below the level `a` the function vanishes already.
  by_cases hza : ⟪z - x, ν⟫_ℝ ≤ a
  · rw [hf0 z (ball_subset_ball (by linarith) hz.1) hza, eNorm_zero,
      ENNReal.zero_rpow_of_pos (by linarith)]
    exact bot_le
  rw [not_le] at hza
  set s₀ := ⟪z - x, ν⟫_ℝ - a
  have hs₀ : 0 ≤ s₀ := by linarith
  have hs₀w : s₀ ≤ b - a := by linarith
  set v : ℝ → V := fun s => f (z - s • ν)
  have hline : ∀ s : ℝ, HasDerivAt (fun s : ℝ => z - s • ν) (-((1 : ℝ) • ν)) s := fun s =>
    ((hasDerivAt_id s).smul_const ν).const_sub z
  have hv : ContDiff ℝ 1 v := hf.comp (contDiff_const.sub (contDiff_id.smul contDiff_const))
  have hderiv : ∀ s, deriv v s = fderiv ℝ f (z - s • ν) (-((1 : ℝ) • ν)) := fun s =>
    (((hf.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt s (hline s)).deriv
  -- `v` vanishes at `s₀`, where the line through `z` meets the level `a`.
  have hvs₀ : v s₀ = 0 :=
    hf0 _ (mem_ball_iff_norm.2 ((hnorm s₀ hs₀).trans_le (by linarith)))
      (by rw [hinner]; simp [s₀])
  have key := eNorm_sub_rpow_le_lintegral_eNorm_deriv_rpow hr hv.contDiffOn (a := 0) (b := s₀)
    (s := 0) (t := s₀) ⟨le_rfl, hs₀⟩ ⟨hs₀, le_rfl⟩
  rw [hvs₀, show v 0 = f z by simp [v], zero_sub, eNorm_neg, sub_zero] at key
  refine key.trans (mul_le_mul' (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hs₀w)
    (sub_nonneg.2 hr)) ?_)
  refine (setLIntegral_mono' measurableSet_Icc fun s hs => ?_).trans
    (lintegral_mono_set (Icc_subset_Icc_right hs₀w))
  -- On the segment, `‖v'‖ ≤ ‖Df‖` and the segment lies in `B(x, ρ + (b - a)) ∩ {h < b}`.
  have hmem : z - s • ν ∈ ball x (ρ + (b - a)) ∩ {z : E | ⟪z - x, ν⟫_ℝ < b} :=
    ⟨mem_ball_iff_norm.2 ((hnorm s hs.1).trans_le (by linarith [hs.2])),
      by simp only [mem_ofPred_eq, hinner]; linarith [hs.1]⟩
  rw [indicator_of_mem hmem, hderiv]
  refine ENNReal.rpow_le_rpow ?_ (by linarith)
  calc ‖fderiv ℝ f (z - s • ν) (-((1 : ℝ) • ν))‖ₑ
      ≤ ‖fderiv ℝ f (z - s • ν)‖ₑ * ‖-((1 : ℝ) • ν)‖ₑ := ContinuousLinearMap.le_opENorm _ _
    _ = ‖fderiv ℝ f (z - s • ν)‖ₑ := by
        have hν' : ‖ν‖ₑ = 1 := by rw [← ofReal_norm, hν, ENNReal.ofReal_one]
        rw [eNorm_neg, one_smul, hν', mul_one]

/-- **The Poincaré inequality near a hyperplane, for `C¹` functions.** Let `ν` be a unit vector,
`h(z) = ⟪z - x, ν⟫`, `a ≤ b` and `1 ≤ p < ∞`. If a `C¹` function `f` vanishes on the part of the
ball `B(x, ρ + (b - a))` where `h ≤ a`, then

`‖f‖_{Lᵖ(B(x, ρ) ∩ {h < b})} ≤ (b - a) ‖Df‖_{Lᵖ(B(x, ρ + (b - a)) ∩ {h < b})}`

for every additive Haar measure. -/
theorem eLpNorm_ball_inter_le_eLpNorm_fderiv_of_eq_zero {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f : E → V} (hf : ContDiff ℝ 1 f) {ν : E} (hν : ‖ν‖ = 1) {x : E}
    {ρ a b : ℝ} (hab : a ≤ b) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hf0 : ∀ z ∈ ball x (ρ + (b - a)), ⟪z - x, ν⟫_ℝ ≤ a → f z = 0) :
    eLpNorm f p (μ.restrict (ball x ρ ∩ {z : E | ⟪z - x, ν⟫_ℝ < b})) ≤
      ENNReal.ofReal (b - a) * eLpNorm (fderiv ℝ f) p
        (μ.restrict (ball x (ρ + (b - a)) ∩ {z : E | ⟪z - x, ν⟫_ℝ < b})) := by
  set r := p.toReal
  have hr : 1 ≤ r := by simpa using ENNReal.toReal_mono hp' hp
  set T := ball x ρ ∩ {z : E | ⟪z - x, ν⟫_ℝ < b}
  set T' := ball x (ρ + (b - a)) ∩ {z : E | ⟪z - x, ν⟫_ℝ < b}
  set g : E → ℝ≥0∞ := T'.indicator fun y => ‖fderiv ℝ f y‖ₑ ^ r
  have hT'm : MeasurableSet T' :=
    measurableSet_ball.inter (measurableSet_setOf_inner_sub_lt x ν b)
  have hgm : Measurable g :=
    (((hf.continuous_fderiv one_ne_zero).measurable.eNorm).pow_const r).indicator hT'm
  have hswap : AEMeasurable (Function.uncurry fun (z : E) (s : ℝ) => g (z - s • ν))
      (μ.prod ((volume : Measure ℝ).restrict (Icc 0 (b - a)))) :=
    (hgm.comp (measurable_fst.sub (measurable_snd.smul_const ν))).aemeasurable
  refine eLpNorm_le_eLpNorm_of_lintegral_rpow_le (sub_nonneg.2 hab) hp'
    hf.continuous.aestronglyMeasurable ?_
  have htrans : ∀ s : ℝ, ∫⁻ z, g (z - s • ν) ∂μ = ∫⁻ z, g z ∂μ := fun s =>
    lintegral_sub_right_eq_self g (s • ν)
  -- `(b - a)^{r - 1} (b - a) = (b - a)^r`.
  have hpow : ENNReal.ofReal (b - a) ^ (r - 1) * ENNReal.ofReal (b - a) =
      ENNReal.ofReal ((b - a) ^ r) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.2 hab) (by linarith : (0 : ℝ) ≤ r - 1),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (sub_nonneg.2 hab) _),
      ← Real.rpow_add_one' (sub_nonneg.2 hab) (by linarith), sub_add_cancel]
  calc ∫⁻ z in T, ‖f z‖ₑ ^ r ∂μ
      ≤ ∫⁻ z in T, ENNReal.ofReal (b - a) ^ (r - 1) * (∫⁻ s in Icc 0 (b - a), g (z - s • ν)) ∂μ :=
        setLIntegral_mono' (measurableSet_ball.inter (measurableSet_setOf_inner_sub_lt x ν b))
          fun z hz => enorm_rpow_le_lintegral_indicator hf hν hab hr hf0 hz
    _ ≤ ∫⁻ z, ENNReal.ofReal (b - a) ^ (r - 1) * (∫⁻ s in Icc 0 (b - a), g (z - s • ν)) ∂μ :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (b - a) ^ (r - 1) * ∫⁻ s in Icc 0 (b - a), ∫⁻ z, g (z - s • ν) ∂μ := by
        rw [lintegral_const_mul' _ _ (by finiteness), lintegral_lintegral_swap hswap]
    _ = ENNReal.ofReal ((b - a) ^ r) * ∫⁻ z in T', ‖fderiv ℝ f z‖ₑ ^ r ∂μ := by
        simp only [htrans]
        rw [setLIntegral_const, Real.volume_Icc, sub_zero, lintegral_indicator hT'm, ← hpow]
        ring

variable {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The Poincaré inequality near a hyperplane for a test function on `Ω`, when `Ω` lies above
the level `a` near `x`: the `Lᵖ` norms are taken on the parts of `Ω` below the level `b`. -/
private theorem eLpNorm_inter_le_eLpNorm_fderiv_of_testFunction {ν : E} (hν : ‖ν‖ = 1) {x : E}
    {ρ a b : ℝ} (hab : a ≤ b) (hp : p ≠ ∞)
    (hΩ : ∀ z ∈ (Omega : Set E) ∩ ball x (ρ + (b - a)), a < ⟪z - x, ν⟫_ℝ) (phi : 𝓓(Omega, ℝ)) :
    eLpNorm (phi : E → ℝ) p (μ.restrict ((Omega : Set E) ∩ (ball x ρ ∩ {z : E | ⟪z - x, ν⟫_ℝ < b})))
      ≤ ENNReal.ofReal (b - a) * eLpNorm (fderiv ℝ (phi : E → ℝ)) p
        (μ.restrict ((Omega : Set E) ∩ (ball x (ρ + (b - a)) ∩ {z : E | ⟪z - x, ν⟫_ℝ < b}))) := by
  -- The test function vanishes off `Ω`, hence below the level `a` near `x`.
  have hzero : ∀ z ∈ ball x (ρ + (b - a)), ⟪z - x, ν⟫_ℝ ≤ a → (phi : E → ℝ) z = 0 :=
    fun z hz hza => image_eq_zero_of_notMem_tsupport fun hz' =>
      (hΩ z ⟨phi.tsupport_subset hz', hz⟩).not_ge hza
  have hP := eLpNorm_ball_inter_le_eLpNorm_fderiv_of_eq_zero (μ := μ)
    (phi.contDiff.of_le (by simp)) hν hab Fact.out hp hzero
  -- Shrinking the set to the ball and enlarging the ball to `Ω ∩ ...` uses that `Dφ` vanishes
  -- off `Ω`.
  refine (eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_right le_rfl)).trans
    (hP.trans_eq ?_)
  rw [← Measure.restrict_restrict Omega.isOpen.measurableSet,
    eLpNorm_restrict_eq_of_support_subset
      (phi.contDiff.continuous_fderiv (by simp)).aestronglyMeasurable
      ((support_fderiv_subset ℝ).trans phi.tsupport_subset)]

/-- The Poincaré inequality near a hyperplane on `W^{1,p}_0(Ω)`, between the norms of the
restrictions of `u` to the open sets `Ω ∩ B(x, ρ) ∩ {h < b}` and `Ω ∩ B(x, ρ + (b - a)) ∩ {h < b}`:
a closed condition on `u` that holds for the test functions. -/
private theorem norm_value_restrictL_le_mul_norm_gradient_restrictL {ν : E} (hν : ‖ν‖ = 1)
    {x : E} {ρ a b : ℝ} (hab : a ≤ b) (hp : p ≠ ∞)
    (hΩ : ∀ z ∈ (Omega : Set E) ∩ ball x (ρ + (b - a)), a < ⟪z - x, ν⟫_ℝ)
    {u : W1p μ Omega p} (hu : u ∈ w1p0Submodule μ Omega p) :
    ‖W1p.value (W1p.restrictL (inf_le_left : Omega ⊓ ⟨_, (isOpen_ball (x := x) (ε := ρ)).inter
        (isOpen_setOf_inner_sub_lt x ν b)⟩ ≤ Omega) u)‖ ≤
      (b - a) * ‖W1p.gradient (W1p.restrictL (inf_le_left : Omega ⊓
        ⟨_, (isOpen_ball (x := x) (ε := ρ + (b - a))).inter (isOpen_setOf_inner_sub_lt x ν b)⟩ ≤
          Omega) u)‖ := by
  set T : Opens E :=
    Omega ⊓ ⟨_, (isOpen_ball (x := x) (ε := ρ)).inter (isOpen_setOf_inner_sub_lt x ν b)⟩
  set T' : Opens E :=
    Omega ⊓ ⟨_, (isOpen_ball (x := x) (ε := ρ + (b - a))).inter (isOpen_setOf_inner_sub_lt x ν b)⟩
  have hT : T ≤ Omega := inf_le_left
  have hT' : T' ≤ Omega := inf_le_left
  have hclosed : IsClosed {v : W1p μ Omega p |
      ‖W1p.value (W1p.restrictL hT v)‖ ≤ (b - a) * ‖W1p.gradient (W1p.restrictL hT' v)‖} := by
    have h := isClosed_le ((W1p.valueL (mu := μ) (Omega := T) (p := p)).continuous.comp
      (W1p.restrictL hT).continuous).norm
      (((W1p.gradientL (mu := μ) (Omega := T') (p := p)).continuous.comp
        (W1p.restrictL hT').continuous).norm.const_mul (b - a))
    simpa only [Function.comp_apply, W1p.valueL_apply, W1p.gradientL_apply] using h
  refine w1p0Submodule_subset_of_isClosed hclosed (fun phi => ?_) hu
  simp only [mem_ofPred_eq]
  rw [W1p.norm_value_restrictL_ofTestFunctionₗ, W1p.norm_gradient_restrictL_ofTestFunctionₗ]
  have hfin : eLpNorm (fderiv ℝ (phi : E → ℝ)) p (μ.restrict T') ≠ ⊤ :=
    ((phi.contDiff.continuous_fderiv (by simp)).memLp_of_hasCompactSupport
      (phi.hasCompactSupport.fderiv ℝ)).restrict _ |>.eLpNorm_ne_top
  rw [← ENNReal.toReal_ofReal (sub_nonneg.2 hab), ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
    (eLpNorm_inter_le_eLpNorm_fderiv_of_testFunction hν hab hp hΩ phi)

/-- **The Poincaré inequality near a hyperplane on `W^{1,p}_0(Ω)`.** Let `ν` be a unit vector,
`h(z) = ⟪z - x, ν⟫`, `a ≤ b` and `1 ≤ p < ∞`, and suppose that `Ω` lies above the level `a` inside
the ball `B(x, ρ + (b - a))`: `a < h(z)` for `z ∈ Ω ∩ B(x, ρ + (b - a))`. Then every
`u ∈ W^{1,p}_0(Ω)` satisfies

`‖u‖_{Lᵖ(Ω ∩ B(x, ρ) ∩ {h < b})} ≤ (b - a) ‖∇u‖_{Lᵖ(Ω ∩ B(x, ρ + (b - a)) ∩ {h < b})}`. -/
theorem W1p.eLpNorm_value_le_eLpNorm_gradient_of_forall_lt_inner_sub {ν : E} (hν : ‖ν‖ = 1)
    {x : E} {ρ a b : ℝ} (hab : a ≤ b) (hp : p ≠ ∞)
    (hΩ : ∀ z ∈ (Omega : Set E) ∩ ball x (ρ + (b - a)), a < ⟪z - x, ν⟫_ℝ)
    {u : W1p μ Omega p} (hu : u ∈ w1p0Submodule μ Omega p) :
    eLpNorm (W1p.value u) p
        (μ.restrict ((Omega : Set E) ∩ (ball x ρ ∩ {z : E | ⟪z - x, ν⟫_ℝ < b}))) ≤
      ENNReal.ofReal (b - a) * eLpNorm (W1p.gradient u) p
        (μ.restrict ((Omega : Set E) ∩ (ball x (ρ + (b - a)) ∩ {z : E | ⟪z - x, ν⟫_ℝ < b}))) := by
  have h := norm_value_restrictL_le_mul_norm_gradient_restrictL hν hab hp hΩ hu
  rw [Lp.norm_def, Lp.norm_def] at h
  have h' := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), ENNReal.ofReal_mul (sub_nonneg.2 hab),
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), eLpNorm_congr_ae (W1p.value_restrictL_ae _ u),
    eLpNorm_congr_ae (W1p.gradient_restrictL_ae _ u)] at h'
  simpa only [Opens.coe_inf, Opens.coe_mk] using h'

/-- **The Poincaré inequality near a hyperplane on `W^{1,2}_0(Ω)`, in squared form.** Let `ν` be a
unit vector, `h(z) = ⟪z - x, ν⟫` and `a ≤ b`, and suppose that `Ω` lies above the level `a` inside
the ball `B(x, ρ + (b - a))`: `a < h(z)` for `z ∈ Ω ∩ B(x, ρ + (b - a))`. Then every
`u ∈ W^{1,2}_0(Ω)` satisfies

`∫_{Ω ∩ B(x, ρ) ∩ {h < b}} u² ≤ (b - a)² ∫_{Ω ∩ B(x, ρ + (b - a)) ∩ {h < b}} ‖∇u‖²`. -/
theorem W1p.setIntegral_inter_ball_value_sq_le_of_forall_lt_inner_sub {ν : E} (hν : ‖ν‖ = 1)
    {x : E} {ρ a b : ℝ} (hab : a ≤ b)
    (hΩ : ∀ z ∈ (Omega : Set E) ∩ ball x (ρ + (b - a)), a < ⟪z - x, ν⟫_ℝ)
    {u : W1p μ Omega 2} (hu : u ∈ w1p0Submodule μ Omega 2) :
    ∫ z in (Omega : Set E) ∩ (ball x ρ ∩ {z : E | ⟪z - x, ν⟫_ℝ < b}), W1p.value u z ^ 2 ∂μ ≤
      (b - a) ^ 2 * ∫ z in (Omega : Set E) ∩ (ball x (ρ + (b - a)) ∩ {z : E | ⟪z - x, ν⟫_ℝ < b}),
        ‖W1p.gradient u z‖ ^ 2 ∂μ := by
  have h := norm_value_restrictL_le_mul_norm_gradient_restrictL hν hab ENNReal.ofNat_ne_top hΩ hu
  have hv := W1p.setIntegral_norm_value_rpow_eq_norm_value_restrictL_rpow
    (inf_le_left : Omega ⊓ ⟨_, (isOpen_ball (x := x) (ε := ρ)).inter
      (isOpen_setOf_inner_sub_lt x ν b)⟩ ≤ Omega) ENNReal.ofNat_ne_top u
  have hg := W1p.setIntegral_norm_gradient_rpow_eq_norm_gradient_restrictL_rpow
    (inf_le_left : Omega ⊓ ⟨_, (isOpen_ball (x := x) (ε := ρ + (b - a))).inter
      (isOpen_setOf_inner_sub_lt x ν b)⟩ ≤ Omega) ENNReal.ofNat_ne_top u
  simp only [Opens.coe_inf, Opens.coe_mk, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs,
    sq_abs] at hv hg
  rw [hv, hg, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

end TauCeti
