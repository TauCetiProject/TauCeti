/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.MellinTransform
import TauCeti.Analysis.Complex.Sector.Bounds
import TauCeti.Analysis.Contour.HorizontalLineShift
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.Analysis.MellinTransform.StripBounds
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Exp.Limits

/-!
# Exponential decay of Mellin transforms on vertical lines

Let `0 < α, β ≤ π` and let `F` be holomorphic on the sector `-α < arg z < β`, with power bounds
`O(|z| ^ (-a - δ))` at `0` and `O(|z| ^ (-b + δ))` at `∞` on every closed subsector and for every
`δ > 0`. For `s = σ + iτ` with `a < σ < b`, the Mellin integral of `f = F` on `(0, ∞)` may be taken
along any ray `arg z = η`
with `-α < η < β`: in the variable `u = -log z` a truncated sector is a rectangle, Cauchy's theorem
on rectangles applies to `u ↦ e^{-s u} F(e^{-u})`, and the vertical sides vanish in the limit by
the power bounds. On that ray `|z ^ (s - 1)| = |z| ^ (σ - 1) e^{-τ η}`, which gives exponential
decay of `mellin f (σ + τ i)` as `τ → ±∞`, uniformly on closed substrips of `(a, b)`.

## Main results

* `TauCeti.mellin_eq_integral_argRay`: the Mellin integral along a rotated ray.
* `TauCeti.mellin_eq_exp_smul_mellin_argRay`: rotation in terms of the radial Mellin transform.
* `TauCeti.mellinConvergent_argRay`: power bounds give radial Mellin convergence on a ray.
* `TauCeti.integrable_mellin_argRay`: the integrand along the rotated ray is integrable.
* `TauCeti.norm_mellin_le_argRay`: the resulting bound `‖𝓜f(s)‖ ≤ e^{-τ η} ∫ e^{-σ u} ‖F‖ du`.
* `TauCeti.exists_norm_mellin_le_exp_argRay`: a fixed-ray bound uniform over a closed substrip.
* `TauCeti.isBigO_mellin_of_differentiableOn_sector`: `𝓜f(σ + iτ) = O(e^{-(β - ε) τ})` as
  `τ → +∞` and `O(e^{(α - ε) τ})` as `τ → -∞`, uniformly for `σ` in a closed substrip.

The file is adapted from B. Braams, `lean-SFIT`
(<https://github.com/bjbraams/lean-SFIT>), file `SFIT/Mellin/RayRotation.lean`.

## References

* R. B. Paris and D. Kaminski, *Asymptotics and Mellin–Barnes Integrals*, Cambridge University
  Press, 2001, Lemma 3.2 and the examples following it, pp. 85–86.
-/

public section

open Set MeasureTheory Complex Filter Topology Asymptotics
open scoped Interval

namespace TauCeti

/-- Closed bounds `-α' ≤ -y ≤ β'` for `y` between `0` and `-η`, strictly inside `(-α, β)`. -/
private theorem exists_argBounds_uIcc {α β η : ℝ} (hα : 0 < α) (hβ : 0 < β) (hηα : -α < η)
    (hηβ : η < β) :
    ∃ α' β', α' < α ∧ β' < β ∧ ∀ y ∈ [[(0 : ℝ), -η]], -α' ≤ -y ∧ -y ≤ β' := by
  obtain ⟨α', ha, ha'⟩ := exists_between (max_lt hα (neg_lt.mp hηα))
  obtain ⟨β', hb, hb'⟩ := exists_between (max_lt hβ hηβ)
  refine ⟨α', β', ha', hb', fun y hy => ?_⟩
  obtain ⟨ha₀, haη⟩ := max_lt_iff.mp ha
  obtain ⟨hb₀, hbη⟩ := max_lt_iff.mp hb
  rcases mem_uIcc.1 hy with h | h <;> constructor <;> linarith [h.1, h.2]

/-- An angle of the open sector `-α < η < β`, with `α, β ≤ π`, lies in `(-π, π]`. -/
private theorem mem_Ioc_of_sector {α β η : ℝ} (hαπ : α ≤ Real.pi) (hβπ : β ≤ Real.pi)
    (hηα : -α < η) (hηβ : η < β) : η ∈ Ioc (-Real.pi) Real.pi :=
  ⟨by linarith, by linarith⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Absolute convergence on the positive half-line after parametrizing the ray by radius. -/
theorem mellinConvergent_argRay
    {F : ℂ → E} {a b η : ℝ} {s : ℂ}
    (hη : η ∈ Ioc (-Real.pi) Real.pi)
    (hF : LocallyIntegrableOn (fun r : ℝ => F (r * exp (η * I))) (Ioi 0))
    (h0 : F =O[𝓝[≠] 0 ⊓ 𝓟 {z | z.arg = η}] fun z => ‖z‖ ^ (-a))
    (hinf : F =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | z.arg = η}] fun z => ‖z‖ ^ (-b))
    (hσa : a < s.re) (hσb : s.re < b) :
    MellinConvergent (fun r : ℝ => F (r * exp (η * I))) s := by
  let z (r : ℝ) := (r : ℂ) * exp (η * I)
  have hz (r : ℝ) (hr : 0 < r) : (z r).arg = η :=
    arg_ofReal_mul_exp_mul_I hr hη
  have hp {l : Filter ℝ} (hl : ∀ᶠ r in l, 0 < r) :
      Tendsto z l (𝓟 {w : ℂ | w.arg = η}) :=
    tendsto_principal.mpr (hl.mono fun r hr => hz r hr)
  have ht : Tendsto z atTop (Bornology.cobounded ℂ) :=
    (tendsto_ofReal_mul_exp_mul_I_cobounded_sector (le_refl |η|)).mono_right inf_le_left
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hn : Tendsto z (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hpos.mono fun r hr =>
      mul_ne_zero (ofReal_ne_zero.mpr hr.ne') (exp_ne_zero _)⟩
    have hc' : Continuous z := by unfold z; fun_prop
    simpa [z] using (hc'.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine mellinConvergent_of_isBigO_rpow hF ?_ hσb ?_ hσa
  · refine (hinf.comp_tendsto (tendsto_inf.mpr ⟨ht, hp (eventually_gt_atTop 0)⟩)).congr' .rfl ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    simp only [Function.comp_apply, show ‖z r‖ = r from norm_ofReal_mul_exp_mul_I hr.le η]
  · refine (h0.comp_tendsto (tendsto_inf.mpr ⟨hn, hp hpos⟩)).congr' .rfl ?_
    filter_upwards [hpos] with r hr
    simp only [Function.comp_apply, show ‖z r‖ = r from norm_ofReal_mul_exp_mul_I hr.le η]

/-- Separate the constant phase and decay factor from the radial Mellin integrand. -/
private theorem mellin_integrand_argRay_eq (F : ℂ → E) (s : ℂ) (η u : ℝ) :
    exp (-s * (↑u - η * I)) • F (exp (-(↑u - η * I))) =
      exp (s * (η * I)) • (exp (-s * ↑u) • F (↑(Real.exp (-u)) * exp (η * I))) := by
  rw [ofReal_exp, ofReal_neg, ← exp_add, smul_smul, ← exp_add,
    show -s * (↑u - η * I) = s * (η * I) + -s * ↑u by ring,
    show -(↑u - η * I) = -↑u + η * I by ring]

/-- For `a < Re s < b`, local integrability in the radius and power bounds on the ray `arg z = η`
ensure that
`u ↦ e^{-s(u - iη)} F(e^{-(u - iη)})` is integrable. -/
theorem integrable_mellin_argRay {F : ℂ → E} {a b η : ℝ} {s : ℂ}
    (hη : η ∈ Ioc (-Real.pi) Real.pi)
    (hF : LocallyIntegrableOn (fun r : ℝ => F (r * exp (η * I))) (Ioi 0))
    (h0 : F =O[𝓝[≠] 0 ⊓ 𝓟 {z | z.arg = η}] fun z => ‖z‖ ^ (-a))
    (hinf : F =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | z.arg = η}] fun z => ‖z‖ ^ (-b))
    (hσa : a < s.re) (hσb : s.re < b) :
    Integrable fun u : ℝ => exp (-s * (↑u - η * I)) • F (exp (-(↑u - η * I))) := by
  have h := mellinConvergent_argRay hη hF h0 hinf hσa hσb
  simp_rw [mellin_integrand_argRay_eq]
  exact ((mellinConvergent_iff_integrable_exp_smul _ _).mp h).smul (exp (s * (η * I)))

omit [NormedSpace ℂ E] in
/-- Restrict the sector estimates to a single ray, choosing exponents around `Re s`. -/
private theorem exists_argRay_bounds {F : ℂ → E} {a b α β η : ℝ} {σ : ℝ}
    (hη : η ∈ Ioc (-Real.pi) Real.pi)
    (hF : ContinuousOn F {z | z ≠ 0 ∧ -α < z.arg ∧ z.arg < β})
    (hηα : -α < η) (hηβ : η < β) (hσa : a < σ) (hσb : σ < b)
    (h0 : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[𝓝[≠] 0 ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}] fun z => ‖z‖ ^ (-a - δ))
    (hinf : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}]
        fun z => ‖z‖ ^ (-b + δ)) :
    LocallyIntegrableOn (fun r : ℝ => F (r * exp (η * I))) (Ioi 0) ∧
    ∃ a' b' : ℝ, a' < σ ∧ σ < b' ∧
      (F =O[𝓝[≠] 0 ⊓ 𝓟 {z | z.arg = η}] fun z => ‖z‖ ^ (-a')) ∧
      (F =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | z.arg = η}] fun z => ‖z‖ ^ (-b')) := by
  obtain ⟨δ, hδ, h⟩ := exists_between (lt_min (sub_pos.mpr hσa) (sub_pos.mpr hσb))
  obtain ⟨ha, hb⟩ := lt_min_iff.mp h
  have heq : {z : ℂ | - -η ≤ z.arg ∧ z.arg ≤ η} = {z | z.arg = η} := by
    ext z
    simp [le_antisymm_iff, and_comm]
  refine ⟨?_, a + δ, b - δ, by linarith, by linarith, ?_, ?_⟩
  · apply ContinuousOn.locallyIntegrableOn _ measurableSet_Ioi
    refine hF.comp (f := fun r : ℝ => r * exp (η * I)) (by fun_prop) fun r hr => ?_
    refine ⟨mul_ne_zero (ofReal_ne_zero.mpr (ne_of_gt hr)) (exp_ne_zero _), ?_⟩
    rw [arg_ofReal_mul_exp_mul_I hr hη]
    exact ⟨hηα, hηβ⟩
  · simpa only [heq, neg_add, sub_eq_add_neg] using h0 (-η) (neg_lt.mp hηα) η hηβ δ hδ
  · simpa only [heq, show -(b - δ) = -b + δ by ring] using hinf (-η) (neg_lt.mp hηα) η hηβ δ hδ

/-- A radial power bound controls the logarithmic integrand on either vertical side. -/
private theorem norm_mellin_vertical_le {F : ℂ → E} {u y η C p : ℝ} (s : ℂ)
    (hy : y ∈ [[0, -η]])
    (h : ‖F (exp (-(↑u + y * I)))‖ ≤ C * ‖exp (-(↑u + y * I))‖ ^ p) :
    ‖exp (-s * (↑u + y * I)) • F (exp (-(↑u + y * I)))‖ ≤
      C * Real.exp (|s.im| * |η|) * Real.exp (-(s.re + p) * u) := by
  have hy' : |y| ≤ |η| := by simpa using abs_sub_left_of_mem_uIcc hy
  have hτ : s.im * y ≤ |s.im| * |η| := (le_abs_self _).trans ((abs_mul _ _).trans_le
    (mul_le_mul_of_nonneg_left hy' (abs_nonneg _)))
  rw [norm_smul, norm_exp, mul_re]
  simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im,
    mul_zero, mul_one, sub_zero, add_zero, zero_add]
  refine (mul_le_mul (Real.exp_le_exp.mpr (show (-s).re * u - (-s).im * y ≤
    -s.re * u + |s.im| * |η| by simp; linarith)) h (norm_nonneg _) (Real.exp_nonneg _)).trans ?_
  rw [norm_exp, ← Real.exp_mul, mul_left_comm, ← Real.exp_add, mul_assoc C, ← Real.exp_add]
  simp only [neg_re, add_re, ofReal_re, mul_re, I_re, ofReal_im, I_im]
  exact le_of_eq (by ring_nf)

/-- Both vertical sides admit a common bound tending to zero. -/
private theorem exists_vertical_bound {F : ℂ → E} {a b α β η : ℝ} {s : ℂ}
    (hα : 0 < α) (hαπ : α ≤ Real.pi) (hβ : 0 < β) (hβπ : β ≤ Real.pi)
    (h0 : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[𝓝[≠] 0 ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}] fun z => ‖z‖ ^ (-a - δ))
    (hinf : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}]
        fun z => ‖z‖ ^ (-b + δ))
    (hηα : -α < η) (hηβ : η < β) (hσa : a < s.re) (hσb : s.re < b) :
    ∃ B : ℝ → ℝ, Tendsto B atTop (𝓝 0) ∧ ∀ᶠ T : ℝ in atTop, ∀ y ∈ [[0, -η]],
      ‖exp (-s * (↑T + y * I)) • F (exp (-(↑T + y * I)))‖ ≤ B T ∧
      ‖exp (-s * (↑(-T) + y * I)) • F (exp (-(↑(-T) + y * I)))‖ ≤ B T := by
  obtain ⟨δ, hδ, h⟩ := exists_between (lt_min (sub_pos.mpr hσa) (sub_pos.mpr hσb))
  obtain ⟨ha, hb⟩ := lt_min_iff.mp h
  obtain ⟨α', β', hα', hβ', hbnd⟩ := exists_argBounds_uIcc hα hβ hηα hηβ
  obtain ⟨C, -, ε, hε, hsmall⟩ := (h0 α' hα' β' hβ' δ hδ).exists_mem_basis
    (Metric.nhdsWithin_basis_ball.inf_principal _)
  obtain ⟨D, -, R, -, hlarge⟩ := (hinf α' hα' β' hβ' δ hδ).exists_mem_basis
    (Filter.hasBasis_cobounded_norm.inf_principal _)
  let A := Real.exp (|s.im| * |η|)
  have ht (K c : ℝ) (hc : 0 < c) :
      Tendsto (fun T => K * A * Real.exp (-c * T)) atTop (𝓝 0) := by
    simpa only [neg_mul] using Real.tendsto_const_mul_exp_neg_mul_atTop (K * A) hc
  refine ⟨_, by simpa only [max_self] using
    (ht C (s.re + (-a - δ)) (by linarith)).max (ht D (-(s.re + (-b + δ))) (by linarith)), ?_⟩
  filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds hε),
    Real.tendsto_exp_atTop.eventually_ge_atTop R] with T hT hR
  intro y hy
  obtain ⟨hl, hu⟩ := hbnd y hy
  have hyπ := mem_Ioc_of_sector hαπ hβπ ((neg_lt_neg hα').trans_le hl) (hu.trans_lt hβ')
  have hsector (u : ℝ) : exp (-(↑u + y * I)) ∈
      {z : ℂ | -α' ≤ z.arg ∧ z.arg ≤ β'} := by
    simp only [mem_ofPred_eq, arg_exp_of_im_mem_Ioc (z := -(↑u + y * I)) (by simpa using hyπ)]
    simpa using And.intro hl hu
  constructor
  · apply le_max_of_le_left
    apply norm_mellin_vertical_le s hy
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using
      hsmall _ ⟨⟨by simpa [Metric.mem_ball, norm_exp] using hT, exp_ne_zero _⟩, hsector T⟩
  · apply le_max_of_le_right
    have h := norm_mellin_vertical_le (F := F) (u := -T) (C := D) (p := -b + δ) s hy
      (by simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using
        hlarge _ ⟨by simpa [norm_exp] using hR, hsector (-T)⟩)
    simpa only [neg_mul_neg, neg_neg] using h

/-- The logarithmic Mellin integrand is holomorphic throughout the closed strip. -/
private theorem differentiableOn_mellinSector_integrand {F : ℂ → E} {α β η : ℝ} {s : ℂ}
    (hαπ : α ≤ Real.pi) (hβπ : β ≤ Real.pi) (hα : 0 < α) (hβ : 0 < β)
    (hF : DifferentiableOn ℂ F {z | z ≠ 0 ∧ -α < z.arg ∧ z.arg < β})
    (hηα : -α < η) (hηβ : η < β) :
    DifferentiableOn ℂ (fun w : ℂ => exp (-s * w) • F (exp (-w)))
      {w | w.im ∈ [[0, -η]]} := by
  have he : Differentiable ℂ (fun w : ℂ => exp (-s * w)) := by fun_prop
  refine he.differentiableOn.smul (hF.fun_comp (f := fun w => exp (-w)) (by fun_prop) ?_)
  intro w hw
  obtain ⟨α', β', hα', hβ', hbnd⟩ := exists_argBounds_uIcc hα hβ hηα hηβ
  obtain ⟨hlo, hhi⟩ := hbnd _ hw
  have hopen₁ : -α < -w.im := lt_of_lt_of_le (neg_lt_neg hα') hlo
  have hopen₂ : -w.im < β := lt_of_le_of_lt hhi hβ'
  have harg := arg_exp_of_im_mem_Ioc (z := -w) (mem_Ioc_of_sector hαπ hβπ hopen₁ hopen₂)
  rw [neg_im] at harg
  exact ⟨exp_ne_zero _, harg.symm ▸ hopen₁, harg.symm ▸ hopen₂⟩

/-- Rotating the Mellin ray inside the sector does not change the integral: for
`a < Re s < b` and `-α < η < β`, `𝓜f(s) = ∫ e^{-s(u - iη)} F(e^{-(u - iη)}) du`. -/
theorem mellin_eq_integral_argRay {f : ℝ → E} {F : ℂ → E} {a b α β η : ℝ} {s : ℂ}
    (hα : 0 < α) (hαπ : α ≤ Real.pi) (hβ : 0 < β) (hβπ : β ≤ Real.pi)
    (hF : DifferentiableOn ℂ F {z | z ≠ 0 ∧ -α < z.arg ∧ z.arg < β})
    (hfF : ∀ x : ℝ, 0 < x → f x = F x)
    (h0 : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[𝓝[≠] 0 ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}] fun z => ‖z‖ ^ (-a - δ))
    (hinf : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}]
        fun z => ‖z‖ ^ (-b + δ))
    (hηα : -α < η) (hηβ : η < β) (hσa : a < s.re) (hσb : s.re < b) :
    mellin f s =
      ∫ (u : ℝ), exp (-s * (↑u - η * I)) • F (exp (-(↑u - η * I))) := by
  let G (w : ℂ) := exp (-s * w) • F (exp (-w))
  have hd := differentiableOn_mellinSector_integrand (s := s) hαπ hβπ hα hβ hF hηα hηβ
  obtain ⟨B, hB, hbound⟩ := exists_vertical_bound hα hαπ hβ hβπ h0 hinf hηα hηβ hσa hσb
  have hi (y : ℝ) (hy : y ∈ [[0, -η]]) : Integrable fun x : ℝ => G (x + y * I) := by
    obtain ⟨_, _, ha, hb, H⟩ := exists_argBounds_uIcc hα hβ hηα hηβ
    obtain ⟨hl, hu⟩ := H y hy
    have hyα := (neg_lt_neg ha).trans_le hl
    have hyβ := hu.trans_lt hb
    have hangle := mem_Ioc_of_sector hαπ hβπ hyα hyβ
    obtain ⟨hc, _, _, h₁, h₂, h₀, htop⟩ :=
      exists_argRay_bounds hangle hF.continuousOn hyα hyβ hσa hσb h0 hinf
    simpa [G, sub_eq_add_neg] using integrable_mellin_argRay (s := s)
      hangle hc h₀ htop h₁ h₂
  have H := Contour.integral_horizontal_eq_of_norm_le (F := G)
    (min_le_max : min 0 (-η) ≤ max 0 (-η))
    hd.continuousOn (hd.mono fun _ hw => ⟨hw.1.le, hw.2.le⟩)
    (hi _ (left_mem_Icc.mpr min_le_max)) (hi _ (right_mem_Icc.mpr min_le_max))
    hB hbound
  have heq : (∫ x : ℝ, G (x + (↑(0 : ℝ) : ℂ) * I)) = ∫ x : ℝ, G (x + ↑(-η) * I) := by
    rcases le_total 0 (-η) with h | h
    · simpa only [min_eq_left h, max_eq_right h] using H.symm
    · simpa only [min_eq_right h, max_eq_left h] using H
  rw [mellin_eq_integral_exp_smul]
  simp only [G, ofReal_zero, zero_mul, add_zero, ofReal_neg, neg_mul (η : ℂ),
    ← sub_eq_add_neg] at heq
  refine Eq.trans ?_ heq
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp [hfF _ (Real.exp_pos _), ofReal_exp]

/-- Rotating the ray by `η` expresses the Mellin transform as the transform of the radial
profile `r ↦ F (r * exp (η * I))` multiplied by the scalar `exp (s * (η * I))`. -/
theorem mellin_eq_exp_smul_mellin_argRay {f : ℝ → E} {F : ℂ → E} {a b α β η : ℝ} {s : ℂ}
    (hα : 0 < α) (hαπ : α ≤ Real.pi) (hβ : 0 < β) (hβπ : β ≤ Real.pi)
    (hF : DifferentiableOn ℂ F {z | z ≠ 0 ∧ -α < z.arg ∧ z.arg < β})
    (hfF : ∀ x : ℝ, 0 < x → f x = F x)
    (h0 : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[𝓝[≠] 0 ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}] fun z => ‖z‖ ^ (-a - δ))
    (hinf : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}]
        fun z => ‖z‖ ^ (-b + δ))
    (hηα : -α < η) (hηβ : η < β) (hσa : a < s.re) (hσb : s.re < b) :
    mellin f s = exp (s * (η * I)) • mellin (fun r : ℝ => F (r * exp (η * I))) s := by
  rw [mellin_eq_integral_argRay hα hαπ hβ hβπ hF hfF h0 hinf hηα hηβ hσa hσb,
    mellin_eq_integral_exp_smul, ← integral_smul]
  simp only [mellin_integrand_argRay_eq]

/-- Norm bound after rotating the Mellin ray. -/
theorem norm_mellin_le_argRay {f : ℝ → E} {F : ℂ → E} {a b α β η : ℝ} {s : ℂ}
    (hα : 0 < α) (hαπ : α ≤ Real.pi) (hβ : 0 < β) (hβπ : β ≤ Real.pi)
    (hF : DifferentiableOn ℂ F {z | z ≠ 0 ∧ -α < z.arg ∧ z.arg < β})
    (hfF : ∀ x : ℝ, 0 < x → f x = F x)
    (h0 : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[𝓝[≠] 0 ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}] fun z => ‖z‖ ^ (-a - δ))
    (hinf : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}]
        fun z => ‖z‖ ^ (-b + δ))
    (hηα : -α < η) (hηβ : η < β) (hs : s.re ∈ Ioo a b) :
    ‖mellin f s‖ ≤ Real.exp (-s.im * η) *
      ∫ u, Real.exp (-s.re * u) * ‖F (exp (-↑u + η * I))‖ := by
  rw [mellin_eq_integral_argRay hα hαπ hβ hβπ hF hfF h0 hinf hηα hηβ hs.1 hs.2]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp_rw [mellin_integrand_argRay_eq, norm_smul, norm_exp, ofReal_exp,
    ofReal_neg, ← exp_add]
  simp [mul_re, integral_const_mul]

/-- On a closed substrip, rotating the Mellin ray to angle `η` gives
`‖𝓜f(σ + iτ)‖ ≤ M e^{-τη}` uniformly. -/
theorem exists_norm_mellin_le_exp_argRay {f : ℝ → E} {F : ℂ → E}
    {a b α β σ₁ σ₂ η : ℝ}
    (hα : 0 < α) (hαπ : α ≤ Real.pi) (hβ : 0 < β) (hβπ : β ≤ Real.pi)
    (hF : DifferentiableOn ℂ F {z | z ≠ 0 ∧ -α < z.arg ∧ z.arg < β})
    (hfF : ∀ x : ℝ, 0 < x → f x = F x)
    (h0 : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[𝓝[≠] 0 ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}] fun z => ‖z‖ ^ (-a - δ))
    (hinf : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}] fun z => ‖z‖ ^ (-b + δ))
    (hηα : -α < η) (hηβ : η < β) (hσ : Icc σ₁ σ₂ ⊆ Ioo a b) :
    ∃ M : ℝ, ∀ σ ∈ Icc σ₁ σ₂, ∀ τ : ℝ,
      ‖mellin f (σ + τ * I)‖ ≤ M * Real.exp (-τ * η) := by
  rcases lt_or_ge σ₂ σ₁ with hlt | hle
  · exact ⟨0, fun _ h => False.elim (hlt.not_ge (h.1.trans h.2))⟩
  let g (r : ℝ) := F (r * exp (η * I))
  have hc (σ : ℝ) (h : σ ∈ Icc σ₁ σ₂) : MellinConvergent g σ := by
    have hangle := mem_Ioc_of_sector hαπ hβπ hηα hηβ
    obtain ⟨hc, _, _, h₁, h₂, h₀, htop⟩ :=
      exists_argRay_bounds hangle hF.continuousOn hηα hηβ (hσ h).1 (hσ h).2 h0 hinf
    exact mellinConvergent_argRay hangle hc h₀ htop h₁ h₂
  obtain ⟨M, hM⟩ := (hc _ (left_mem_Icc.mpr hle)).exists_norm_mellin_le_on_strip
    (hc _ (right_mem_Icc.mpr hle))
  suffices H : ∀ s : ℂ, s.re ∈ Icc σ₁ σ₂ → ‖mellin f s‖ ≤ M * Real.exp (-s.im * η) by
    refine ⟨M, fun σ h τ => ?_⟩
    simpa using H (σ + τ * I) (by simpa using h)
  intro s hmem
  rw [mellin_eq_exp_smul_mellin_argRay hα hαπ hβ hβπ hF hfF h0 hinf hηα hηβ
    (hσ hmem).1 (hσ hmem).2, norm_smul, mul_comm]
  have he : ‖exp (s * (η * I))‖ = Real.exp (-s.im * η) := by simp [norm_exp, mul_re]
  rw [he]
  exact mul_le_mul_of_nonneg_right (hM s hmem) (Real.exp_nonneg _)

/-- A uniform bound `M e^{-τη}` with `-τη ≤ κτ` eventually along `l` gives `O(e^{κτ})`
uniformly on the substrip. -/
private theorem isBigO_mellin_of_norm_le_exp {f : ℝ → E} {σ₁ σ₂ η κ M : ℝ} {l : Filter ℝ}
    (hM : ∀ σ ∈ Icc σ₁ σ₂, ∀ τ : ℝ, ‖mellin f (σ + τ * I)‖ ≤ M * Real.exp (-τ * η))
    (hl : ∀ᶠ τ in l, -τ * η ≤ κ * τ) :
    (fun p : ℝ × ℝ => mellin f (p.1 + p.2 * I))
      =O[𝓟 (Icc σ₁ σ₂) ×ˢ l] fun p => Real.exp (κ * p.2) := by
  refine IsBigO.of_bound |M| ?_
  rw [eventually_prod_iff]
  refine ⟨fun σ => σ ∈ Icc σ₁ σ₂, eventually_principal.2 fun _ h => h, _, hl, ?_⟩
  intro σ hσ τ hτ
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact (hM σ hσ τ).trans
    (mul_le_mul (le_abs_self M) (Real.exp_le_exp.2 hτ) (Real.exp_nonneg _) (abs_nonneg M))

/-- **Exponential decay on vertical lines from holomorphy in a sector.** Let `0 < α, β ≤ π`, let
`F` be holomorphic on the sector `-α < arg z < β` (with `z ≠ 0`) and equal to `f` on `(0, ∞)`, and
suppose that on every closed subsector `-α' ≤ arg z ≤ β'` with `α' < α`, `β' < β`, and for every
`δ > 0`, `F(z) = O(|z| ^ (-a - δ))` as `z → 0` and `F(z) = O(|z| ^ (-b + δ))` as `z → ∞`. Then for
`ε > 0` and `[σ₁, σ₂] ⊆ (a, b)`, uniformly in `σ ∈ [σ₁, σ₂]`,
`𝓜f(σ + iτ) = O(e^{-(β - ε) τ})` as `τ → +∞` and `𝓜f(σ + iτ) = O(e^{(α - ε) τ})` as `τ → -∞`. -/
theorem isBigO_mellin_of_differentiableOn_sector {f : ℝ → E} {F : ℂ → E}
    {a b α β σ₁ σ₂ ε : ℝ} (hα : 0 < α) (hαπ : α ≤ Real.pi) (hβ : 0 < β) (hβπ : β ≤ Real.pi)
    (hF : DifferentiableOn ℂ F {z | z ≠ 0 ∧ -α < z.arg ∧ z.arg < β})
    (hfF : ∀ x : ℝ, 0 < x → f x = F x)
    (h0 : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[𝓝[≠] 0 ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}] fun z => ‖z‖ ^ (-a - δ))
    (hinf : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}] fun z => ‖z‖ ^ (-b + δ))
    (hσ : Icc σ₁ σ₂ ⊆ Ioo a b) (hε : 0 < ε) :
    (fun p : ℝ × ℝ => mellin f (p.1 + p.2 * I))
        =O[𝓟 (Icc σ₁ σ₂) ×ˢ atTop] (fun p => Real.exp (-(β - ε) * p.2)) ∧
      (fun p : ℝ × ℝ => mellin f (p.1 + p.2 * I))
        =O[𝓟 (Icc σ₁ σ₂) ×ˢ atBot] (fun p => Real.exp ((α - ε) * p.2)) := by
  -- Rotate the ray to an angle `θ ∈ (β - ε, β)` for `τ → +∞`, to `-θ'` for `τ → -∞`.
  obtain ⟨θ, hθ, hθβ⟩ := exists_between (max_lt (sub_lt_self β hε) hβ)
  obtain ⟨θ', hθ', hθ'α⟩ := exists_between (max_lt (sub_lt_self α hε) hα)
  obtain ⟨hθε, hθ0⟩ := max_lt_iff.mp hθ
  obtain ⟨hθ'ε, hθ'0⟩ := max_lt_iff.mp hθ'
  obtain ⟨M, hM⟩ := exists_norm_mellin_le_exp_argRay hα hαπ hβ hβπ hF hfF h0 hinf
    (by linarith) hθβ hσ
  obtain ⟨M', hM'⟩ := exists_norm_mellin_le_exp_argRay (η := -θ') hα hαπ hβ hβπ hF hfF h0
    hinf (by linarith) (by linarith) hσ
  refine ⟨isBigO_mellin_of_norm_le_exp hM ?_, isBigO_mellin_of_norm_le_exp hM' ?_⟩
  · filter_upwards [eventually_ge_atTop 0] with τ hτ
    nlinarith
  · filter_upwards [eventually_le_atBot 0] with τ hτ
    nlinarith

end TauCeti
