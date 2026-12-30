/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Beltrami.Quasilinear.Disc
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.Analysis.Complex.Wirtinger.Basic
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.Complex.Pompeiu.Holder.Lp
import TauCeti.Analysis.Complex.Pompeiu.Pointwise
import TauCeti.Analysis.Complex.Wirtinger.Beurling.AreaIdentity
import TauCeti.Analysis.Complex.Wirtinger.Beurling.Lp
import TauCeti.Analysis.Complex.Wirtinger.Beurling.NearTwo
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Entire solutions of a quasilinear Beltrami equation

Let `E` be a finite-dimensional complex inner product space and `D : E → (E →L[ℝ] E)` a continuous
field of real-linear endomorphisms with `‖D y‖ ≤ a < 1`. Suppose that `D` vanishes outside the
cylinder `‖⟪e, y⟫‖ ≤ R` over a disc, where `e` is a unit vector. This file constructs a curve
`Z : ℂ → E` through a given point which solves the quasilinear Beltrami equation

`∂bar Z = D(Z) ∂Z`

on the whole plane, whose component `⟪e, Z⟫` tends to infinity, and which meets the cylinder in
symplectic area at most the area of its base:

`∫_{‖⟪e, Z⟫‖ ≤ R} (‖∂Z‖² - ‖∂bar Z‖²) ≤ π R²`

(`TauCeti.exists_entire_quasilinear_beltrami`).

The curve is a solution of the equation cut off to a disc of radius `ρ`
(`TauCeti.exists_ae_eq_indicator_apply_add_beurlingLp`). It has the form
`Z(z) = q + z • e + (T h(z) - T h(0))` with the Cauchy transform `T`. The area inequality
(`TauCeti.integrable_and_integral_mul_sq_norm_add_beurlingLp_sub_le`) bounds `h` in `L²`
independently of `ρ`, and the linear theory bounds it in `Lᵖ` by a multiple of `ρ^(2/p)`.
Interpolation between the two shows that `Z(z) - z • e` is `O(‖z‖^(1/2))` for `‖z‖ ≥ ρ` uniformly
in `ρ`. So for large `ρ` the curve has left the cylinder when `‖z‖ ≥ ρ`, where the coefficient
vanishes, and the cutoff has no effect.

## Main results

* `TauCeti.exists_entire_quasilinear_beltrami`: entire solutions with the sharp area bound.

## References

* A. Sukhov and A. Tumanov, *Gromov's non-squeezing theorem and Beltrami type equation*,
  arXiv:1306.5489 (the quasilinear equation, on a disc with a nonlinear boundary condition).
* L. V. Ahlfors, *Lectures on Quasiconformal Mappings*, second edition, Chapter V (the linear
  Beltrami equation in the plane).
* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Invent. Math. 82 (1985), 307–347.
-/

public noncomputable section

open MeasureTheory Complex Metric Filter Topology Function Set
open scoped ENNReal NNReal

namespace TauCeti

/-- A cutoff function equal to one on the disc of radius `R`, with integral at most the area of the
disc of radius `R + ε`. -/
private theorem exists_cutoff_integral_le {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ β : ℂ → ℝ, Continuous β ∧ HasCompactSupport β ∧ (∀ v, 0 ≤ β v) ∧ (∀ v, β v ≤ 1) ∧
      (∀ v, ‖v‖ ≤ R → β v = 1) ∧ ∫ v, β v ≤ Real.pi * (R + ε) ^ 2 := by
  obtain ⟨β, h1, h0, hc, h01⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_closedBall (0 : ℂ) R) (isOpen_ball (x := (0 : ℂ)) (ε := R + ε)).isClosed_compl
    (disjoint_compl_right_iff_subset.2 (closedBall_subset_ball (by linarith)))
  refine ⟨β, β.continuous, hc, fun v ↦ (h01 v).1, fun v ↦ (h01 v).2,
    fun v hv ↦ h1 (by simpa using hv), ?_⟩
  calc ∫ v, β v ≤ ∫ v, (ball (0 : ℂ) (R + ε)).indicator (fun _ ↦ (1 : ℝ)) v := by
        refine integral_mono (β.continuous.integrable_of_hasCompactSupport hc)
          ((integrable_indicator_iff measurableSet_ball).2
            (integrableOn_const measure_ball_lt_top.ne)) fun v ↦ ?_
        by_cases hv : v ∈ ball (0 : ℂ) (R + ε)
        · simpa [indicator_of_mem hv] using (h01 v).2
        · rw [indicator_of_notMem hv, h0 hv, Pi.zero_apply]
    _ = Real.pi * (R + ε) ^ 2 := by
        rw [integral_indicator measurableSet_ball, setIntegral_const,
          Complex.volume_real_ball 0 (by positivity), smul_eq_mul, mul_one]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

omit [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] in
/-- Interpolation half way between `L²` and `Lᵖ`, in terms of upper bounds for the two norms. -/
private theorem memLp_and_lpNorm_le_of_interpolation {p s : ℝ} (hp : 0 < p) (hs : 0 < s)
    (hsp : 1 / s = 1 / 4 + 1 / (2 * p)) {h : ℂ → E} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hhA : eLpNorm h 2 volume ≤ ENNReal.ofReal A)
    (hhB : eLpNorm h (ENNReal.ofReal p) volume ≤ ENNReal.ofReal B) :
    MemLp h (ENNReal.ofReal s) volume ∧
      lpNorm h (ENNReal.ofReal s) volume ≤ A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) := by
  have hexp : (ENNReal.ofReal s)⁻¹ = ENNReal.ofReal (1 - 1 / 2) * 2⁻¹ +
      ENNReal.ofReal (1 / 2) * (ENNReal.ofReal p)⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos hs, ← ENNReal.ofReal_inv_of_pos hp,
      ← ENNReal.ofReal_mul (by norm_num), show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2⁻¹) by
        rw [ENNReal.ofReal_inv_of_pos two_pos]; simp,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by positivity)]
    congr 1
    rw [← one_div, hsp]
    field_simp
    ring
  have hle : eLpNorm h (ENNReal.ofReal s) volume ≤
      ENNReal.ofReal (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) := by
    refine (MeasureTheory.eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow (f := h) (μ := volume)
      (θ := 1 / 2) ⟨by norm_num, by norm_num⟩ hexp).trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg hA (by norm_num),
      ← ENNReal.ofReal_rpow_of_nonneg hB (by norm_num)]
    norm_num only
    gcongr
  refine ⟨(memLp_iff_eLpNorm_of_ne_zero (by simpa using hs)).2 (hle.trans_lt ENNReal.ofReal_lt_top),
    ?_⟩
  rw [← toReal_eLpNorm]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle

omit [FiniteDimensional ℂ E] in
/-- If `‖h‖₂ ≤ A` and `‖h‖_p ≤ B ρ^(2/p)`, then `T h(z) - T h(0)` grows at most like `‖z‖^(1/2)` for
`‖z‖ ≥ ρ`, with a constant independent of `ρ`. The loss `ρ^(2/p)` is absorbed by interpolating
between the two norms. -/
private theorem exists_growth {p : ℝ} (hp : 2 < p) :
    ∃ C : ℝ, ∀ (h : ℂ → E) (A B ρ : ℝ), 0 < ρ → 0 ≤ A → 0 ≤ B →
      eLpNorm h 2 volume ≤ ENNReal.ofReal A →
      eLpNorm h (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (B * ρ ^ (2 / p)) →
      ∀ z, ρ ≤ ‖z‖ → ‖cauchyTransform h z - cauchyTransform h 0‖ ≤
        C * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) * ‖z‖ ^ (1 / 2 : ℝ) := by
  have hp0 : 0 < p := by linarith
  set s : ℝ := (1 / 4 + 1 / (2 * p))⁻¹ with hs
  have hsinv : 1 / s = 1 / 4 + 1 / (2 * p) := by rw [hs, one_div, inv_inv]
  have hs2 : 2 < s := by
    rw [hs, lt_inv_comm₀ two_pos (by positivity)]
    have : 1 / (2 * p) < 1 / 4 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  obtain ⟨C, hC0, hC⟩ := exists_nonneg_norm_cauchyTransform_sub_le hs2
  refine ⟨C, fun h A B ρ hρ hA hB hhA hhB z hz ↦ ?_⟩
  obtain ⟨hhs, hlp⟩ := memLp_and_lpNorm_le_of_interpolation hp0 (by linarith) hsinv hA
    (by positivity) hhA hhB
  have hpow : (B * ρ ^ (2 / p)) ^ (1 / 2 : ℝ) = B ^ (1 / 2 : ℝ) * ρ ^ (1 / p) := by
    rw [Real.mul_rpow hB (by positivity), ← Real.rpow_mul hρ.le]
    congr 2
    field_simp
  rw [hpow] at hlp
  have hz0 : 0 < ‖z‖ := hρ.trans_le hz
  have h1 := hC hhs z 0
  rw [sub_zero] at h1
  calc _ ≤ C * (A ^ (1 / 2 : ℝ) * (B ^ (1 / 2 : ℝ) * ‖z‖ ^ (1 / p))) * ‖z‖ ^ (1 - 2 / s) :=
        h1.trans (by gcongr; exact hlp.trans (by gcongr))
    _ = C * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) * (‖z‖ ^ (1 / p) * ‖z‖ ^ (1 - 2 / s)) := by ring
    _ = _ := by
        rw [← Real.rpow_add hz0]
        congr 2
        rw [show 2 / s = 2 * (1 / s) by ring, hsinv]
        field_simp
        ring

variable {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

/-- The linear `Lᵖ` bound: if `‖h‖ ≤ a ‖e + B h‖` and `a ‖B‖ < 1`, with `h` vanishing outside the
disc of radius `ρ`, then `‖h‖_p` is at most a constant times `ρ^(2/p)`. -/
private theorem eLpNorm_le_of_ae_le (hp1 : 1 < ENNReal.ofReal p) (hp : 2 < p) {a : ℝ} (ha0 : 0 ≤ a)
    (ha : a * ‖beurlingLp (F := E) (ENNReal.ofReal p) hp1 ENNReal.ofReal_ne_top‖ < 1)
    {e : E} (he : ‖e‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) {h : ℂ → E}
    (hh : MemLp h (ENNReal.ofReal p) volume) (hs : support h ⊆ closedBall 0 ρ)
    (hle : ∀ᵐ z, ‖h z‖ ≤ a * ‖e + beurlingLp _ hp1 ENNReal.ofReal_ne_top (hh.toLp h) z‖) :
    eLpNorm h (ENNReal.ofReal p) volume ≤ ENNReal.ofReal
      (a * Real.pi ^ (1 / p) /
        (1 - a * ‖beurlingLp (F := E) (ENNReal.ofReal p) hp1 ENNReal.ofReal_ne_top‖) *
        ρ ^ (2 / p)) := by
  have hp0 : 0 < p := by linarith
  set κ := ‖beurlingLp (F := E) (ENNReal.ofReal p) hp1 ENNReal.ofReal_ne_top‖
  set K := closedBall (0 : ℂ) ρ
  have hKm : MeasurableSet K := measurableSet_closedBall
  set ε : Lp E (ENNReal.ofReal p) (volume : Measure ℂ) :=
    indicatorConstLp (ENNReal.ofReal p) hKm measure_closedBall_lt_top.ne e with hε
  have hεn : ‖ε‖ = Real.pi ^ (1 / p) * ρ ^ (2 / p) := by
    rw [hε, norm_indicatorConstLp (by simpa using hp0) ENNReal.ofReal_ne_top, he, one_mul,
      Complex.volume_real_closedBall 0 hρ.le, ENNReal.toReal_ofReal hp0.le,
      Real.mul_rpow Real.pi_pos.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hρ.le]
    congr 2
    push_cast
    ring
  have h1 : ‖hh.toLp h‖ ≤ a * ‖ε + beurlingLp _ hp1 ENNReal.ofReal_ne_top (hh.toLp h)‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [hle, hh.coeFn_toLp, indicatorConstLp_coeFn (p := ENNReal.ofReal p) (hs := hKm)
      (hμs := measure_closedBall_lt_top.ne) (c := e), Lp.coeFn_add ε
      (beurlingLp _ hp1 ENNReal.ofReal_ne_top (hh.toLp h))] with z h1 h2 h3 h4
    rw [h2, h4, Pi.add_apply, h3]
    by_cases hz : z ∈ K
    · rwa [indicator_of_mem hz]
    · rw [notMem_support.1 fun h ↦ hz (hs h), norm_zero]
      positivity
  have h2 : ‖hh.toLp h‖ ≤ a * (Real.pi ^ (1 / p) * ρ ^ (2 / p) + κ * ‖hh.toLp h‖) :=
    h1.trans (by
      gcongr
      exact (norm_add_le _ _).trans (by rw [hεn]; gcongr; exact ContinuousLinearMap.le_opNorm _ _))
  rw [← ENNReal.ofReal_toReal hh.eLpNorm_ne_top, ← Lp.norm_toLp h hh]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  linarith

omit [FiniteDimensional ℂ E] [Fact (1 ≤ ENNReal.ofReal p)] in
/-- The component along `e` of the curve `q + z • e + (T h(z) - T h(0))` is a plane curve of the
form `z + b + T⟪e, h⟫(z)`. -/
private theorem inner_curve_eq (hp : 2 < p) {e : E} (he : ‖e‖ = 1) (q : E) {ρ : ℝ} {h : ℂ → E}
    [CompleteSpace E] (hh : MemLp h (ENNReal.ofReal p) volume) (hs : support h ⊆ closedBall 0 ρ)
    (z : ℂ) :
    innerSL ℂ e (q + z • e + (cauchyTransform h z - cauchyTransform h 0)) =
      z + (innerSL ℂ e q - cauchyTransform (fun z ↦ innerSL ℂ e (h z)) 0) +
        cauchyTransform (fun z ↦ innerSL ℂ e (h z)) z := by
  have hT (w : ℂ) : innerSL ℂ e (cauchyTransform h w) =
      cauchyTransform (fun z ↦ innerSL ℂ e (h z)) w :=
    ((innerSL ℂ e).cauchyTransform_comp_comm_of_memLp_of_two_lt (ENNReal.ofNat_lt_ofReal.2 hp)
      hh hs w).symm
  have hee : innerSL ℂ e e = 1 := by simp [he]
  simp only [map_add, map_sub, map_smul, hT, hee, smul_eq_mul, mul_one]
  ring

/-- The data `h` solves the quasilinear Beltrami equation cut off to the disc of radius `ρ`, for the
curve `q + z • e + (T h(z) - T h(0))`. -/
private structure IsDiscSolution (hp1 : 1 < ENNReal.ofReal p) (D : E → E →L[ℝ] E) (e q : E)
    (ρ : ℝ) (h : ℂ → E) (hh : MemLp h (ENNReal.ofReal p) volume) : Prop where
  support_subset : support h ⊆ closedBall 0 ρ
  ae_eq : h =ᵐ[volume] (closedBall 0 ρ).indicator fun z ↦
    D (q + z • e + (cauchyTransform h z - cauchyTransform h 0))
      (e + beurlingLp _ hp1 ENNReal.ofReal_ne_top (hh.toLp h) z)

namespace IsDiscSolution

variable {hp1 : 1 < ENNReal.ofReal p} {D : E → E →L[ℝ] E} {e q : E} {ρ : ℝ} {h : ℂ → E}
  {hh : MemLp h (ENNReal.ofReal p) volume} {a R : ℝ}

private theorem ae_norm_le (H : IsDiscSolution hp1 D e q ρ h hh)
    (hDa : ∀ y, ‖D y‖ ≤ a) :
    ∀ᵐ z, ‖h z‖ ≤ a * ‖e + beurlingLp _ hp1 ENNReal.ofReal_ne_top (hh.toLp h) z‖ := by
  filter_upwards [H.ae_eq] with z hz
  rw [hz]
  refine (norm_indicator_le_norm_self _ _).trans ((D _).le_of_opNorm_le (hDa _) _)

/-- The area inequality for a solution, tested with a cutoff `β` equal to one on the disc of radius
`R`. -/
private theorem integrable_and_integral_le (H : IsDiscSolution hp1 D e q ρ h hh) (hp : 2 < p)
    (he : ‖e‖ = 1) (hDR : ∀ y, D y ≠ 0 → ‖innerSL ℂ e y‖ ≤ R)
    {β : ℂ → ℝ} (hβ : Continuous β) (hβc : HasCompactSupport β) (hβ1 : ∀ v, β v ≤ 1)
    (hβR : ∀ v, ‖v‖ ≤ R → β v = 1) :
    Integrable (fun z ↦ β (innerSL ℂ e (q + z • e + (cauchyTransform h z - cauchyTransform h 0))) *
      (‖e + beurlingLp _ hp1 ENNReal.ofReal_ne_top (hh.toLp h) z‖ ^ 2 - ‖h z‖ ^ 2)) ∧
    ∫ z, β (innerSL ℂ e (q + z • e + (cauchyTransform h z - cauchyTransform h 0))) *
      (‖e + beurlingLp _ hp1 ENNReal.ofReal_ne_top (hh.toLp h) z‖ ^ 2 - ‖h z‖ ^ 2) ≤
        ∫ z, β z := by
  have := FiniteDimensional.completeSpace ℂ E
  simp only [inner_curve_eq hp he q hh H.support_subset]
  refine integrable_and_integral_mul_sq_norm_add_beurlingLp_sub_le hp hp1 he hh
    H.support_subset _ hβ hβc hβ1 ?_
  filter_upwards [H.ae_eq] with z hz h0
  rw [← inner_curve_eq hp he q hh H.support_subset]
  refine hβR _ (hDR _ fun hD ↦ h0 ?_)
  rw [hz]
  exact indicator_apply_eq_zero.2 fun _ ↦ by rw [hD, zero_apply]

/-- The energy bound `‖h‖₂² ≤ π (R + 1)² / (1 - a²)`, which does not depend on the disc. -/
private theorem eLpNorm_two_le (H : IsDiscSolution hp1 D e q ρ h hh) (hp : 2 < p)
    (he : ‖e‖ = 1) (hR : 0 ≤ R) (hDR : ∀ y, D y ≠ 0 → ‖innerSL ℂ e y‖ ≤ R)
    (ha1 : a < 1) (hDa : ∀ y, ‖D y‖ ≤ a) :
    eLpNorm h 2 volume ≤ ENNReal.ofReal (√(Real.pi * (R + 1) ^ 2 / (1 - a ^ 2))) := by
  have := FiniteDimensional.completeSpace ℂ E
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (hDa 0)
  have hh2 : MemLp h 2 volume := hh.mono_exponent_of_measure_support_ne_top (s := closedBall 0 ρ)
    (fun z hz ↦ notMem_support.1 fun h ↦ hz (H.support_subset h)) measure_closedBall_lt_top.ne
    (by simpa using ENNReal.ofReal_le_ofReal hp.le)
  obtain ⟨β, hβ, hβc, hβ0, hβ1, hβR, hβi⟩ := exists_cutoff_integral_le hR one_pos
  obtain ⟨hi, hle⟩ := H.integrable_and_integral_le hp he hDR hβ hβc hβ1 hβR
  have ha2 : a ^ 2 < 1 := by nlinarith
  have hh2' := (memLp_two_iff_integrable_sq_norm hh2.aestronglyMeasurable).1 hh2
  have h1 : (1 - a ^ 2) * ∫ z, ‖h z‖ ^ 2 ≤ Real.pi * (R + 1) ^ 2 := by
    rw [← integral_const_mul]
    refine (integral_mono_ae (hh2'.const_mul _) hi ?_).trans (hle.trans hβi)
    filter_upwards [H.ae_eq, H.ae_norm_le hDa] with z h1 h2
    by_cases h0 : h z = 0
    · simp only [h0, norm_zero]
      have := hβ0 (innerSL ℂ e (q + z • e + (cauchyTransform h z - cauchyTransform h 0)))
      simpa using mul_nonneg this (sq_nonneg _)
    · rw [hβR _ (hDR _ fun hD ↦ h0 ?_)]
      · have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
        rw [mul_pow] at h3
        nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 2 - a ^ 2),
          mul_nonneg (sq_nonneg (1 - a ^ 2))
            (sq_nonneg ‖e + beurlingLp _ hp1 ENNReal.ofReal_ne_top (hh.toLp h) z‖)]
      · rw [h1]
        exact indicator_apply_eq_zero.2 fun _ ↦ by rw [hD, zero_apply]
  rw [← ENNReal.ofReal_toReal hh2.eLpNorm_ne_top]
  refine ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ?_)
  rw [le_div_iff₀ (by linarith), mul_comm, ← MeasureTheory.integral_norm_sq_eq_toReal_eLpNorm_sq
    hh2.aestronglyMeasurable]
  exact h1

/-- For `ρ` large, in terms of constants independent of the solution, the curve has left the
cylinder `‖⟪e, y⟫‖ ≤ R` when `‖z‖ ≥ ρ`. -/
private theorem lt_norm_inner_curve (H : IsDiscSolution hp1 D e q ρ h hh) (hp : 2 < p)
    (he : ‖e‖ = 1) (hR : 0 ≤ R) (hDR : ∀ y, D y ≠ 0 → ‖innerSL ℂ e y‖ ≤ R)
    (ha1 : a < 1) (hDa : ∀ y, ‖D y‖ ≤ a) (hρ : 0 < ρ)
    (ha : a * ‖beurlingLp (F := E) (ENNReal.ofReal p) hp1 ENNReal.ofReal_ne_top‖ < 1)
    {C : ℝ} (hC : ∀ (h : ℂ → E) (A B ρ : ℝ), 0 < ρ → 0 ≤ A → 0 ≤ B →
      eLpNorm h 2 volume ≤ ENNReal.ofReal A →
      eLpNorm h (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (B * ρ ^ (2 / p)) →
      ∀ z, ρ ≤ ‖z‖ → ‖cauchyTransform h z - cauchyTransform h 0‖ ≤
        C * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) * ‖z‖ ^ (1 / 2 : ℝ))
    (hρR : ∀ t, ρ ≤ t → R + ‖q‖ + C * ((√(Real.pi * (R + 1) ^ 2 / (1 - a ^ 2))) ^ (1 / 2 : ℝ) *
      (a * Real.pi ^ (1 / p) / (1 - a * ‖beurlingLp (F := E) (ENNReal.ofReal p) hp1
        ENNReal.ofReal_ne_top‖)) ^ (1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ) < t)
    {z : ℂ} (hz : ρ ≤ ‖z‖) :
    R < ‖innerSL ℂ e (q + z • e + (cauchyTransform h z - cauchyTransform h 0))‖ := by
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (hDa 0)
  have h1 := hC h _ _ ρ hρ (Real.sqrt_nonneg _) (div_nonneg (by positivity) (sub_pos.2 ha).le)
    (H.eLpNorm_two_le hp he hR hDR ha1 hDa)
    (eLpNorm_le_of_ae_le hp1 hp ha0 ha he hρ hh H.support_subset (H.ae_norm_le hDa)) z hz
  have h2 := hρR ‖z‖ hz
  have hn (w : E) : ‖innerSL ℂ e w‖ ≤ ‖w‖ := by
    simpa [he] using norm_inner_le_norm (𝕜 := ℂ) e w
  have hee : innerSL ℂ e (z • e) = z := by simp [he]
  have h3 : ‖z‖ ≤ ‖innerSL ℂ e (q + z • e + (cauchyTransform h z - cauchyTransform h 0))‖ +
      ‖q‖ + ‖cauchyTransform h z - cauchyTransform h 0‖ := by
    calc ‖z‖ = ‖innerSL ℂ e (q + z • e + (cauchyTransform h z - cauchyTransform h 0)) -
          innerSL ℂ e q - innerSL ℂ e (cauchyTransform h z - cauchyTransform h 0)‖ := by
          rw [map_add, map_add, hee]; congr 1; ring
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
          (add_le_add le_rfl (hn _))) (hn _))
  linarith

private theorem continuous_curve (H : IsDiscSolution hp1 D e q ρ h hh) (hp : 2 < p) :
    Continuous fun z ↦ q + z • e + (cauchyTransform h z - cauchyTransform h 0) := by
  have := continuous_cauchyTransform_of_memLp_of_two_lt (ENNReal.ofNat_lt_ofReal.2 hp) hh
    H.support_subset
  fun_prop

/-- The component of the curve along `e` tends to infinity. -/
private theorem isBounded_inner_curve (H : IsDiscSolution hp1 D e q ρ h hh) (hp : 2 < p)
    (he : ‖e‖ = 1) (ρ' : ℝ) :
    Bornology.IsBounded {z | ‖innerSL ℂ e (q + z • e +
      (cauchyTransform h z - cauchyTransform h 0))‖ ≤ ρ'} := by
  have := FiniteDimensional.completeSpace ℂ E
  have hLh : MemLp (fun z ↦ innerSL ℂ e (h z)) (ENNReal.ofReal p) volume :=
    (innerSL ℂ e).comp_memLp' hh
  obtain ⟨R', hR'⟩ := exists_forall_lt_norm_add_cauchyTransform hp
    (innerSL ℂ e q - cauchyTransform (fun z ↦ innerSL ℂ e (h z)) 0)
    (max ‖hLh.toLp _‖ ‖cauchyTransform (fun z ↦ innerSL ℂ e (h z)) 0‖) ρ'
  refine (isBounded_ball (x := (0 : ℂ)) (r := R')).subset fun z hz ↦ ?_
  by_contra hzR
  have h1 := hR' _ hLh (le_max_left _ _) (le_max_right _ _) z (by simpa using hzR)
  rw [← inner_curve_eq hp he q hh H.support_subset] at h1
  exact h1.not_ge hz

/-- The area of the curve in the cylinder is at most `π R²`: let the cutoffs decrease to the
indicator function of the disc of radius `R`. -/
private theorem setLIntegral_le (H : IsDiscSolution hp1 D e q ρ h hh) (hp : 2 < p)
    (he : ‖e‖ = 1) (hR : 0 ≤ R) (hDR : ∀ y, D y ≠ 0 → ‖innerSL ℂ e y‖ ≤ R)
    (ha1 : a < 1) (hDa : ∀ y, ‖D y‖ ≤ a) :
    ∫⁻ z in {z | ‖innerSL ℂ e (q + z • e + (cauchyTransform h z - cauchyTransform h 0))‖ ≤ R},
      ENNReal.ofReal (‖e + beurlingLp _ hp1 ENNReal.ofReal_ne_top (hh.toLp h) z‖ ^ 2 -
        ‖h z‖ ^ 2) ≤ ENNReal.ofReal (Real.pi * R ^ 2) := by
  set V : ℂ → ℂ := fun z ↦
    innerSL ℂ e (q + z • e + (cauchyTransform h z - cauchyTransform h 0))
  have hS : MeasurableSet {z | ‖V z‖ ≤ R} :=
    (isClosed_le ((innerSL ℂ e).continuous.comp (H.continuous_curve hp)).norm
      continuous_const).measurableSet
  have hlim : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (Real.pi * (R + ε) ^ 2)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (Real.pi * R ^ 2))) := by
    have : ContinuousAt (fun ε : ℝ ↦ ENNReal.ofReal (Real.pi * (R + ε) ^ 2)) 0 :=
      ENNReal.continuous_ofReal.continuousAt.comp (by fun_prop)
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
  obtain ⟨β, hβ, hβc, hβ0, hβ1, hβR, hβi⟩ := exists_cutoff_integral_le hR hε
  obtain ⟨hi, hle⟩ := H.integrable_and_integral_le hp he hDR hβ hβc hβ1 hβR
  have hJ : ∀ᵐ z, 0 ≤ ‖e + beurlingLp _ hp1 ENNReal.ofReal_ne_top (hh.toLp h) z‖ ^ 2 -
      ‖h z‖ ^ 2 := by
    filter_upwards [H.ae_norm_le hDa] with z hz
    refine sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _) (hz.trans ?_) 2)
    exact mul_le_of_le_one_left (norm_nonneg _) ha1.le
  calc _ ≤ ∫⁻ z in {z | ‖V z‖ ≤ R}, ENNReal.ofReal (β (V z) *
        (‖e + beurlingLp _ hp1 ENNReal.ofReal_ne_top (hh.toLp h) z‖ ^ 2 - ‖h z‖ ^ 2)) :=
        setLIntegral_mono' hS fun z hz ↦ by rw [hβR _ hz, one_mul]
    _ ≤ ∫⁻ z, ENNReal.ofReal (β (V z) *
        (‖e + beurlingLp _ hp1 ENNReal.ofReal_ne_top (hh.toLp h) z‖ ^ 2 - ‖h z‖ ^ 2)) :=
        setLIntegral_le_lintegral _ _
    _ ≤ ENNReal.ofReal (Real.pi * (R + ε) ^ 2) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hi (hJ.mono fun z hz ↦ mul_nonneg (hβ0 _) hz)]
        exact ENNReal.ofReal_le_ofReal (hle.trans hβi)

/-- The weak derivative of the curve has the parts `∂ = e + B h` and `∂bar = h`. -/
private theorem hasWeakFDerivOn (H : IsDiscSolution hp1 D e q ρ h hh) :
    HasWeakFDerivOn volume ⊤ (fun z ↦ q + z • e + (cauchyTransform h z - cauchyTransform h 0))
      fun z ↦ wirtingerPartsCLM (e + beurlingLp _ hp1 ENNReal.ofReal_ne_top (hh.toLp h) z)
        (h z) := by
  have h1 := hasWeakFDerivOn_cauchyTransform_of_memLp hp1 ENNReal.ofReal_ne_top hh
    H.support_subset ⊤
  have h2 : HasWeakFDerivOn volume ⊤ (fun z : ℂ ↦ z • e) (fun _ ↦ wirtingerPartsCLM e 0) :=
    hasWeakFDerivOn_of_eqOn_continuousLinearMap fun z _ ↦ by simp [wirtingerPartsCLM_apply]
  refine (((h2.add (hasWeakFDerivOn_const (q - cauchyTransform h 0))).add h1).congr_ae
    (.of_forall fun z ↦ ?_)).congr_ae_deriv (.of_forall fun z ↦ ?_)
  · simp only [Pi.add_apply]; abel
  · simp only [Pi.add_apply]
    rw [add_zero, ← wirtingerPartsCLM_add, zero_add]

end IsDiscSolution

/-- **Entire solutions of a quasilinear Beltrami equation.** Let `D` be a continuous field of
real-linear endomorphisms of a finite-dimensional complex inner product space `E` with
`‖D y‖ ≤ a < 1`, vanishing outside the cylinder `‖⟪e, y⟫‖ ≤ R` for a unit vector `e`. Through every
point `q` there is a continuous curve `Z : ℂ → E` with a weak derivative with parts `∂Z = G` and
`∂bar Z = D(Z) G`, such that `⟪e, Z⟫` is bounded only on bounded sets and
`∫_{‖⟪e, Z⟫‖ ≤ R} (‖G‖² - ‖D(Z) G‖²) ≤ π R²`. -/
theorem exists_entire_quasilinear_beltrami {D : E → E →L[ℝ] E} (hD : Continuous D) {a : ℝ}
    (ha1 : a < 1) (hDa : ∀ y, ‖D y‖ ≤ a) {e : E} (he : ‖e‖ = 1) {R : ℝ} (hR : 0 ≤ R)
    (hDR : ∀ y, D y ≠ 0 → ‖innerSL ℂ e y‖ ≤ R) (q : E) :
    ∃ Z G : ℂ → E, Continuous Z ∧ Z 0 = q ∧
      HasWeakFDerivOn volume ⊤ Z (fun z ↦ wirtingerPartsCLM (G z) (D (Z z) (G z))) ∧
      (∀ ρ, Bornology.IsBounded {z | ‖innerSL ℂ e (Z z)‖ ≤ ρ}) ∧
      ∫⁻ z in {z | ‖innerSL ℂ e (Z z)‖ ≤ R}, ENNReal.ofReal (‖G z‖ ^ 2 - ‖D (Z z) (G z)‖ ^ 2) ≤
        ENNReal.ofReal (Real.pi * R ^ 2) := by
  have := FiniteDimensional.completeSpace ℂ E
  obtain ⟨p, hfact, hp, hp1, ha⟩ := exists_two_lt_mul_norm_beurlingLp_lt_one E ha1
  obtain ⟨C, hC⟩ := exists_growth (E := E) hp
  -- Choose the disc so large that the curve leaves the strip `‖⟪e, y⟫‖ ≤ R` outside it.
  set C' := C * ((√(Real.pi * (R + 1) ^ 2 / (1 - a ^ 2))) ^ (1 / 2 : ℝ) *
    (a * Real.pi ^ (1 / p) / (1 - a * ‖beurlingLp (F := E) (ENNReal.ofReal p) hp1
      ENNReal.ofReal_ne_top‖)) ^ (1 / 2 : ℝ))
  have hlt : ∀ᶠ t : ℝ in atTop, R + ‖q‖ + C' * t ^ (1 / 2 : ℝ) < t := by
    filter_upwards [eventually_const_mul_rpow_le_rpow one_half_lt_one (2 * C'),
      eventually_gt_atTop (2 * (R + ‖q‖))] with t h1 h2
    rw [Real.rpow_one] at h1
    linarith
  obtain ⟨ρ, hρR, hρ⟩ := ((eventually_forall_ge_atTop.2 hlt).and (eventually_gt_atTop 0)).exists
  obtain ⟨h, hh, hs, hae⟩ := exists_ae_eq_indicator_apply_add_beurlingLp hp hp1 hD hDa ha e q ρ
  have H : IsDiscSolution hp1 D e q ρ h hh := ⟨hs, hae⟩
  set Z : ℂ → E := fun z ↦ q + z • e + (cauchyTransform h z - cauchyTransform h 0) with hZ
  set G : ℂ → E := fun z ↦ e + beurlingLp _ hp1 ENNReal.ofReal_ne_top (hh.toLp h) z
  have hout (z : ℂ) (hz : ρ ≤ ‖z‖) : R < ‖innerSL ℂ e (Z z)‖ :=
    H.lt_norm_inner_curve hp he hR hDR ha1 hDa hρ ha hC hρR hz
  -- Outside the disc the coefficient vanishes, so the cutoff has no effect.
  have hDG : h =ᵐ[volume] fun z ↦ D (Z z) (G z) := by
    filter_upwards [hae] with z hz
    rw [hz]
    by_cases hzρ : z ∈ closedBall (0 : ℂ) ρ
    · rw [indicator_of_mem hzρ]
    · rw [indicator_of_notMem hzρ]
      have h0 : D (Z z) = 0 := by
        by_contra h0
        exact (hout z (by simpa using (not_le.1 (by simpa using hzρ)).le)).not_ge (hDR _ h0)
      rw [h0, zero_apply]
  refine ⟨Z, G, H.continuous_curve hp, by simp [hZ],
    H.hasWeakFDerivOn.congr_ae_deriv (ae_restrict_of_ae ?_), H.isBounded_inner_curve hp he, ?_⟩
  · filter_upwards [hDG] with z hz
    rw [← hz]
  · refine le_of_eq_of_le (lintegral_congr_ae (ae_restrict_of_ae ?_))
      (H.setLIntegral_le hp he hR hDR ha1 hDa)
    filter_upwards [hDG] with z hz
    rw [← hz]

end TauCeti
