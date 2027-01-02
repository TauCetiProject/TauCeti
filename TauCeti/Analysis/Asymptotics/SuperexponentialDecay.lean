/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# Superexponentially decaying functions on the real line

A continuous function `f : ℝ → E` with values in a normed space *decays superexponentially* at `∞`
if `f(x) = O(e^{-kx})` as `x → ∞` for every real `k`; nothing is asked at `-∞`. The Airy function
`Ai` and its derivative are the motivating examples, together with the curve of their translates in
`L²(0, ∞)`. This file records the closure properties of the class, which is stable under
multiplication by the coordinate and by exponentials, and the integrability it gives on half-lines
`(s, ∞)`.

## Main definitions

* `TauCeti.SuperexponentialDecay`: the predicate.

## Main results

* `TauCeti.SuperexponentialDecay.id_smul`: `x • f(x)` decays superexponentially if `f` does.
* `TauCeti.SuperexponentialDecay.cexp_smul`: `e^{sx} • f(x)` decays superexponentially if `f` does,
  for every complex `s`.
* `TauCeti.SuperexponentialDecay.memLp`, `TauCeti.SuperexponentialDecay.integrableOn_Ioi`: a
  superexponentially decaying function lies in every `Lᵖ(s, ∞)` with `p ≠ 0`; in particular it is
  integrable on `(s, ∞)`.
* `TauCeti.SuperexponentialDecay.integral_Ioi`: the tail integral `t ↦ ∫ₜ^∞ f` of a
  superexponentially decaying function decays superexponentially.
* `TauCeti.SuperexponentialDecay.integral_Ioi_of_hasDerivAt`: `∫ₜ^∞ f' = -f(t)`.
-/

public section

open Asymptotics Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- A continuous function `f : ℝ → E` *decays superexponentially* if `f(x) = O(e^{-kx})` as
`x → ∞` for every real `k`. -/
def SuperexponentialDecay (f : ℝ → E) : Prop :=
  Continuous f ∧ ∀ k : ℝ, f =O[atTop] fun x ↦ Real.exp (-(k * x))

namespace SuperexponentialDecay

variable {f g : ℝ → E}

/-- A superexponentially decaying function is continuous. -/
theorem continuous (hf : SuperexponentialDecay f) : Continuous f := hf.left

/-- A superexponentially decaying function is `O(e^{-kx})` for every real `k`. -/
theorem isBigO (hf : SuperexponentialDecay f) (k : ℝ) :
    f =O[atTop] fun x ↦ Real.exp (-(k * x)) := hf.right k

/-- A continuous function which is `O(e^{-kx})` for every real `k` decays superexponentially. -/
theorem intro (hc : Continuous f) (h : ∀ k : ℝ, f =O[atTop] fun x ↦ Real.exp (-(k * x))) :
    SuperexponentialDecay f := ⟨hc, h⟩

/-- A continuous function dominated by a superexponentially decaying one decays
superexponentially. -/
theorem of_isBigO {g : ℝ → F} (hf : SuperexponentialDecay f) (hg : Continuous g)
    (h : g =O[atTop] f) : SuperexponentialDecay g :=
  ⟨hg, fun k ↦ h.trans (hf.isBigO k)⟩

/-- The norm of a superexponentially decaying function decays superexponentially. -/
theorem norm (hf : SuperexponentialDecay f) : SuperexponentialDecay fun x ↦ ‖f x‖ :=
  ⟨hf.continuous.norm, fun k ↦ (hf.isBigO k).norm_left⟩

/-- A real function that decays superexponentially still does so as a real or complex function. -/
protected theorem ofReal (𝕜 : Type*) [RCLike 𝕜] {f : ℝ → ℝ} (hf : SuperexponentialDecay f) :
    SuperexponentialDecay fun x ↦ (f x : 𝕜) :=
  hf.of_isBigO (RCLike.continuous_ofReal.comp hf.continuous) (isBigO_of_le _ fun x ↦ by simp)

/-- The sum of two superexponentially decaying functions decays superexponentially. -/
theorem add (hf : SuperexponentialDecay f) (hg : SuperexponentialDecay g) :
    SuperexponentialDecay fun x ↦ f x + g x :=
  ⟨hf.continuous.add hg.continuous, fun k ↦ (hf.isBigO k).add (hg.isBigO k)⟩

/-- The negative of a superexponentially decaying function decays superexponentially. -/
theorem neg (hf : SuperexponentialDecay f) : SuperexponentialDecay fun x ↦ -f x :=
  ⟨hf.continuous.neg, fun k ↦ (hf.isBigO k).neg_left⟩

/-- The difference of two superexponentially decaying functions decays superexponentially. -/
theorem sub (hf : SuperexponentialDecay f) (hg : SuperexponentialDecay g) :
    SuperexponentialDecay fun x ↦ f x - g x :=
  ⟨hf.continuous.sub hg.continuous, fun k ↦ (hf.isBigO k).sub (hg.isBigO k)⟩

section Module

variable {R : Type*} [NormedRing R] [Module R E] [IsBoundedSMul R E]

/-- A constant multiple of a superexponentially decaying function decays superexponentially. -/
theorem const_smul (hf : SuperexponentialDecay f) (c : R) :
    SuperexponentialDecay fun x ↦ c • f x :=
  ⟨hf.continuous.const_smul c, fun k ↦ (hf.isBigO k).const_smul_left c⟩

/-- The product of two superexponentially decaying functions, the first of them scalar, decays
superexponentially. -/
theorem smul {φ : ℝ → R} (hφ : SuperexponentialDecay φ) (hf : SuperexponentialDecay f) :
    SuperexponentialDecay fun x ↦ φ x • f x :=
  ⟨hφ.continuous.smul hf.continuous, fun k ↦ by simpa using (hφ.isBigO k).smul (hf.isBigO 0)⟩

/-- The product of two superexponentially decaying functions decays superexponentially. -/
theorem mul {φ ψ : ℝ → R} (hφ : SuperexponentialDecay φ) (hψ : SuperexponentialDecay ψ) :
    SuperexponentialDecay fun x ↦ φ x * ψ x :=
  hφ.smul hψ

end Module

/-- A continuous bilinear map applied to a continuous function which is bounded at `∞` and to a
superexponentially decaying one decays superexponentially. -/
theorem clm_apply₂ {𝕜 V G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup V]
    [NormedSpace 𝕜 V] [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedSpace 𝕜 E]
    (hf : SuperexponentialDecay f) (B : V →L[𝕜] E →L[𝕜] G) {v : ℝ → V} (hv : Continuous v)
    (hO : v =O[atTop] fun _ ↦ (1 : ℝ)) : SuperexponentialDecay fun x ↦ B (v x) (f x) :=
  .intro ((B.continuous.comp hv).clm_apply hf.continuous) fun k ↦ by
    simpa using ((B.isBigO_comp v atTop).trans hO).clm_apply (hf.isBigO k)

/-- Multiplication by the coordinate preserves superexponential decay. -/
theorem id_smul [NormedSpace ℝ E] (hf : SuperexponentialDecay f) :
    SuperexponentialDecay fun x ↦ x • f x := by
  refine ⟨continuous_id.smul hf.continuous, fun k ↦ ?_⟩
  have h : (fun x : ℝ ↦ x) =O[atTop] Real.exp := by
    simpa using (Real.isLittleO_pow_exp_atTop (n := 1)).isBigO
  refine (h.smul (hf.isBigO (k + 1))).congr_right fun x ↦ ?_
  rw [smul_eq_mul, ← Real.exp_add]
  ring_nf

/-- Multiplication by an exponential `e^{sx}`, `s` complex, preserves superexponential decay. -/
theorem cexp_smul [NormedSpace ℂ E] (hf : SuperexponentialDecay f) (s : ℂ) :
    SuperexponentialDecay fun x : ℝ ↦ Complex.exp (s * x) • f x := by
  refine ⟨.smul (by fun_prop) hf.continuous, fun k ↦ ?_⟩
  have h : (fun x : ℝ ↦ Complex.exp (s * x)) =O[atTop] fun x ↦ Real.exp (s.re * x) :=
    .of_norm_le fun x ↦ by simp [Complex.norm_exp]
  refine (h.smul (hf.isBigO (k + s.re))).congr_right fun x ↦ ?_
  rw [smul_eq_mul, ← Real.exp_add]
  ring_nf

/-- Every translate of a superexponentially decaying function decays superexponentially. -/
theorem comp_add_const (hf : SuperexponentialDecay f) (t : ℝ) :
    SuperexponentialDecay fun x ↦ f (x + t) := by
  refine ⟨hf.continuous.comp (by fun_prop), fun k ↦ ?_⟩
  have h := (hf.isBigO k).comp_tendsto (tendsto_atTop_add_const_right _ t tendsto_id)
  refine h.trans (.of_bound (Real.exp (-(k * t))) (.of_forall fun x ↦ le_of_eq ?_))
  simp only [Function.comp_apply, id_eq, Real.norm_eq_abs, Real.abs_exp, ← Real.exp_add]
  ring_nf

/-- Every dilate of a superexponentially decaying function by a positive factor decays
superexponentially. -/
theorem comp_const_mul (hf : SuperexponentialDecay f) {c : ℝ} (hc : 0 < c) :
    SuperexponentialDecay fun x ↦ f (c * x) := by
  refine ⟨hf.continuous.comp (by fun_prop), fun k ↦ ?_⟩
  have h := (hf.isBigO (k / c)).comp_tendsto (tendsto_id.const_mul_atTop hc)
  refine h.congr_right fun x ↦ ?_
  simp only [Function.comp_apply, id_eq]
  field_simp

/-- The norm of a superexponentially decaying function is at most `C e^{-kx}` on every half-line
`[s, ∞)`. -/
theorem exists_norm_le (hf : SuperexponentialDecay f) (k s : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ x, s ≤ x → ‖f x‖ ≤ C * Real.exp (-(k * x)) := by
  obtain ⟨C, hC, h⟩ := ((hf.isBigO k).isBigO_principal_Ici_of_continuousOn
    hf.continuous.continuousOn (a := s) (by fun_prop) (by simp)).exists_nonneg
  exact ⟨C, hC, fun x hx ↦ by simpa using isBigOWith_principal.1 h x hx⟩

/-- A superexponentially decaying function tends to `0` at `∞`. -/
theorem tendsto_zero (hf : SuperexponentialDecay f) : Tendsto f atTop (𝓝 0) :=
  (hf.isBigO 1).trans_tendsto (by simpa using Real.tendsto_exp_neg_atTop_nhds_zero)

/-- A superexponentially decaying function lies in `Lᵖ(s, ∞)` for every real `s` and `p ≠ 0`. -/
theorem memLp (hf : SuperexponentialDecay f) (s : ℝ) {p : ℝ≥0∞} (hp : p ≠ 0) :
    MemLp f p (volume.restrict (Ioi s)) := by
  obtain ⟨C, -, hC⟩ := hf.exists_norm_le 1 s
  refine ((memLp_exp_neg_mul_Ioi one_pos s p hp).const_mul C).mono'
    hf.continuous.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  simpa using hC x (le_of_lt hx)

/-- A superexponentially decaying function is integrable on every half-line `(s, ∞)`. -/
theorem integrableOn_Ioi (hf : SuperexponentialDecay f) (s : ℝ) : IntegrableOn f (Ioi s) :=
  memLp_one_iff_integrable.1 (hf.memLp s one_ne_zero)

/-- The tail integral of a superexponentially decaying function has derivative `-f`. -/
theorem hasDerivAt_integral_Ioi [NormedSpace ℝ E] [CompleteSpace E] (hf : SuperexponentialDecay f)
    (t : ℝ) : HasDerivAt (fun t ↦ ∫ x in Ioi t, f x) (-f t) t :=
  (hf.integrableOn_Ioi (t - 1)).hasDerivAt_integral_Ioi hf.continuous.continuousAt (sub_one_lt t)

/-- If `f` and its derivative `f'` decay superexponentially, then `∫ₜ^∞ f' = -f(t)`. -/
theorem integral_Ioi_of_hasDerivAt [NormedSpace ℝ E] [CompleteSpace E]
    (hf : SuperexponentialDecay f) (hg : SuperexponentialDecay g)
    (h : ∀ x, HasDerivAt f (g x) x) (t : ℝ) :
    ∫ x in Ioi t, g x = -f t := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ ↦ h x) (hg.integrableOn_Ioi t)
    hf.tendsto_zero, zero_sub]

/-- The tail integral of a superexponentially decaying function decays superexponentially. -/
theorem integral_Ioi [NormedSpace ℝ E] (hf : SuperexponentialDecay f) :
    SuperexponentialDecay fun t ↦ ∫ x in Ioi t, f x := by
  by_cases hE : CompleteSpace E
  swap
  · simp only [integral_of_not_completeSpace hE]
    exact .intro continuous_const fun k ↦ isBigO_zero _ _
  refine .intro (continuous_iff_continuousAt.2 fun t ↦ (hf.hasDerivAt_integral_Ioi t).continuousAt)
    fun k ↦ ?_
  have hk : 0 < max k 1 := lt_max_of_lt_right one_pos
  obtain ⟨C, hC, hle⟩ := hf.exists_norm_le (max k 1) 0
  refine .of_bound (C / max k 1) ((eventually_ge_atTop 0).mono fun t ht ↦ ?_)
  refine (norm_integral_Ioi_le_of_norm_le_mul_exp hk (ae_restrict_of_forall_mem measurableSet_Ioi
    fun x hx ↦ hle x (ht.trans (le_of_lt hx)))).trans ?_
  rw [Real.norm_eq_abs, Real.abs_exp]
  gcongr
  exact le_max_left k 1

end SuperexponentialDecay

end TauCeti
