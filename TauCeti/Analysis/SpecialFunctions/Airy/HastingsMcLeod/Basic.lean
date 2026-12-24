/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.SpecialFunctions.Airy.Transform
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.SpecialFunctions.Airy.Recessive
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.RankOne
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# The Hastings–McLeod solution of Painlevé II

Let `K_s` be the Airy kernel on `L²(s, ∞)`. The Hastings–McLeod function is
`q(s) = ((1 - K_s)⁻¹ Ai)(s)` (`TauCeti.hastingsMcLeod`). This file proves that it is a solution of
the Painlevé II equation `q'' = s q + 2 q³` on the whole real line, with `q(s) ~ Ai(s)` as `s → ∞`.
As it is a differentiable function on `ℝ`, it has no real poles. The diagonal value
`R_s(s, s)` of the resolvent kernel `R_s = K_s (1 - K_s)⁻¹` (`TauCeti.airyResolvent`) satisfies
`d/ds R_s(s, s) = -q(s)²`, so `R_s(s, s) = ∫ₛ^∞ q(x)² dx`.

## Realization on a fixed Hilbert space

Put `a_t = Ai(· + t)` in `L²(0, ∞)` and `T f = ⟪a ·, f⟫`, from `L²(0, ∞)` to `L²(s, ∞)`. Then
`K_s = T T†`, and `T† T` is the operator `G_s = ∫ₛ^∞ a_t ⊗ a_t dt` (`TauCeti.airyGram`), whose norm
is less than `1` (`TauCeti.norm_airyGram_lt_one`). With `k_s = T† Ai = ∫ₛ^∞ Ai(t) a_t dt`
(`TauCeti.airySource`),

`q(s) = Ai(s) + ⟪a_s, (1 - G_s)⁻¹ k_s⟫` and `R_s(s, s) = ⟪a_s, (1 - G_s)⁻¹ a_s⟫`.

These are the definitions used here. All operators act on the fixed space `L²(0, ∞)`, so they can
be differentiated in `s`: `G_s' = -a_s ⊗ a_s`, `a_s' = Ai'(· + s)` and `k_s' = -Ai(s) a_s`.

## Derivation of the equation

Write `ψ = (1 - G_s)⁻¹ a_s`, `φ = (1 - G_s)⁻¹ k_s`, `r = R_s(s, s)`, `u = ⟪a_s', ψ⟫` and
`p = Ai'(s) + ⟪a_s', φ⟫`. Then `φ' = -q ψ`, and differentiation gives the system

`q' = p - q r`, `r' = 2 u - r²`, `p' = s q + ⟪x a_s, φ⟫ - q u`.

It closes by two identities. Integrating the derivative of `⟪a_t, f⟫ ⟪a_t, g⟫` over `(s, ∞)` gives
`2 u = r² - q²`. Integrating that of `⟪a_t, f⟫ ⟪a_t', g⟫ - ⟪a_t, g⟫ ⟪a_t', f⟫`, by the Airy equation
`a_t'' = (x + t) a_t`, gives `⟪x a_s, φ⟫ = p r - q u`. Hence `r' = -q²` and `q'' = s q + 2 q³`.

## Main definitions

* `TauCeti.hastingsMcLeod`: the Hastings–McLeod function `q`.
* `TauCeti.airyResolvent`: the diagonal value `R_s(s, s)` of the resolvent kernel of the Airy
  kernel on `L²(s, ∞)`.

## Main results

* `TauCeti.hasDerivAt_deriv_hastingsMcLeod`: `q'' = s q + 2 q³` on `ℝ`.
* `TauCeti.contDiff_hastingsMcLeod`: `q` is smooth on `ℝ`.
* `TauCeti.isEquivalent_hastingsMcLeod`, `TauCeti.tendsto_hastingsMcLeod_div_airyAi`:
  `q(s) ~ Ai(s)` as `s → ∞`.
* `TauCeti.hasDerivAt_airyResolvent`, `TauCeti.airyResolvent_eq_integral`: `R_s(s, s)` has
  derivative `-q(s)²` and equals `∫ₛ^∞ q(x)² dx`.
* `TauCeti.integral_airyResolvent`: `∫ₛ^∞ R_x(x, x) dx = ∫ₛ^∞ (x - s) q(x)² dx`.

## References

* S. P. Hastings and J. B. McLeod, *A boundary value problem associated with the second Painlevé
  transcendent and the Korteweg–de Vries equation*, Arch. Rational Mech. Anal. 73 (1980), 31–51.
* C. A. Tracy and H. Widom, *Level-spacing distributions and the Airy kernel*, Comm. Math. Phys.
  159 (1994), 151–174.
* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, §3.8.
-/

public noncomputable section

open Asymptotics Filter MeasureTheory Set InnerProductSpace
open scoped RealInnerProductSpace Ring Topology

namespace TauCeti

/-- `L²(0, ∞)`. -/
local notation "L2₊" => Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ)))

/-! ### The translates of `Ai`, `Ai'` and `x Ai` -/

/-- `x ↦ Ai(x + t)`. -/
local notation "𝐚" => tailTranslate Real.airyAi

/-- `x ↦ Ai'(x + t)`. -/
local notation "𝐛" => tailTranslate (deriv Real.airyAi)

/-- The class of `x ↦ x Ai(x + t)` in `L²(0, ∞)`. -/
private def airyMul (t : ℝ) : L2₊ := tailTranslate (fun x ↦ x * Real.airyAi x) t - t • 𝐚 t

private theorem superexp_deriv_mul :
    SuperexponentialDecay fun x ↦ Real.airyAi x + x * deriv Real.airyAi x :=
  superexponentialDecay_airyAi.add superexponentialDecay_deriv_airyAi.id_mul

private theorem hasDerivAt_mul_airyAi (x : ℝ) :
    HasDerivAt (fun x ↦ x * Real.airyAi x) (Real.airyAi x + x * deriv Real.airyAi x) x :=
  ((hasDerivAt_id x).mul (Real.differentiable_airyAi x).hasDerivAt).congr_deriv (by simp)

private theorem hasDerivAt_tailTranslate_deriv_airyAi (t : ℝ) :
    HasDerivAt 𝐛 (t • 𝐚 t + airyMul t) t := by
  rw [airyMul, add_sub_cancel]
  exact superexponentialDecay_deriv_airyAi.hasDerivAt_tailTranslate
    superexponentialDecay_airyAi.id_mul superexp_deriv_mul Real.hasDerivAt_deriv_airyAi
    hasDerivAt_mul_airyAi t

private theorem continuous_tailTranslate_mul_airyAi :
    Continuous (tailTranslate fun x ↦ x * Real.airyAi x) := by
  refine continuous_iff_continuousAt.2 fun t ↦
    (superexponentialDecay_airyAi.id_mul.hasDerivAt_tailTranslate superexp_deriv_mul
      ((superexponentialDecay_deriv_airyAi.const_mul 2).add
        superexponentialDecay_airyAi.id_mul.id_mul) hasDerivAt_mul_airyAi (fun x ↦ ?_)
      t).continuousAt
  refine ((Real.differentiable_airyAi x).hasDerivAt.add
    ((hasDerivAt_id x).mul (Real.hasDerivAt_deriv_airyAi x))).congr_deriv ?_
  rw [id_eq]
  ring

private theorem memLp_deriv (s : ℝ) : MemLp 𝐛 2 (volume.restrict (Ioi s)) :=
  superexponentialDecay_deriv_airyAi.memLp_tailTranslate (continuous_iff_continuousAt.2 fun t ↦
    (hasDerivAt_tailTranslate_deriv_airyAi t).continuousAt) s

private theorem superexp_norm : SuperexponentialDecay fun t ↦ ‖𝐚 t‖ := by
  refine .intro continuous_tailTranslate_airyAi.norm fun k ↦ ?_
  obtain ⟨C, -, hC⟩ := superexponentialDecay_airyAi.exists_norm_tailTranslate_le k 0
  exact .of_bound C ((eventually_ge_atTop 0).mono fun t ht ↦ by simpa using hC t ht)

private theorem memLp_airyMul (s : ℝ) : MemLp airyMul 2 (volume.restrict (Ioi s)) := by
  have h : MemLp (fun t ↦ t • 𝐚 t) 2 (volume.restrict (Ioi s)) :=
    (superexp_norm.id_mul.memLp s two_ne_zero).mono
      (continuous_id.smul continuous_tailTranslate_airyAi).aestronglyMeasurable
      (.of_forall fun t ↦ by simp [norm_smul])
  exact (superexponentialDecay_airyAi.id_mul.memLp_tailTranslate
    continuous_tailTranslate_mul_airyAi s).sub h

private theorem coeFn_airyMul (t : ℝ) :
    airyMul t =ᵐ[volume.restrict (Ioi 0)] fun x ↦ x * Real.airyAi (x + t) := by
  filter_upwards [Lp.coeFn_sub (tailTranslate (fun x ↦ x * Real.airyAi x) t) (t • 𝐚 t),
    Lp.coeFn_smul t (𝐚 t), superexponentialDecay_airyAi.id_mul.coeFn_tailTranslate t,
    superexponentialDecay_airyAi.coeFn_tailTranslate t] with x h1 h2 h3 h4
  rw [airyMul, h1, Pi.sub_apply, h2, Pi.smul_apply, h3, h4, smul_eq_mul]
  ring

/-- Multiplication by the coordinate is symmetric. -/
private theorem inner_airyMul_comm (x y : ℝ) : ⟪airyMul x, 𝐚 y⟫ = ⟪𝐚 x, airyMul y⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_airyMul x, coeFn_airyMul y,
    superexponentialDecay_airyAi.coeFn_tailTranslate x,
    superexponentialDecay_airyAi.coeFn_tailTranslate y] with u h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- Differentiation is skew-symmetric up to the boundary value at `0`. -/
private theorem inner_deriv_add (x y : ℝ) :
    ⟪𝐛 x, 𝐚 y⟫ + ⟪𝐚 x, 𝐛 y⟫ = -(Real.airyAi x * Real.airyAi y) := by
  have ha := superexponentialDecay_airyAi
  have hb := superexponentialDecay_deriv_airyAi
  have h1 : IntegrableOn (fun u ↦ deriv Real.airyAi (u + x) * Real.airyAi (u + y)) (Ioi 0) :=
    ((hb.comp_add_const x).mul (ha.comp_add_const y)).integrableOn_Ioi 0
  have h2 : IntegrableOn (fun u ↦ Real.airyAi (u + x) * deriv Real.airyAi (u + y)) (Ioi 0) :=
    ((ha.comp_add_const x).mul (hb.comp_add_const y)).integrableOn_Ioi 0
  rw [hb.inner_tailTranslate_tailTranslate ha, ha.inner_tailTranslate_tailTranslate hb,
    ← integral_add h1 h2]
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun u _ ↦
    ((Real.differentiable_airyAi (u + x)).hasDerivAt.comp_add_const u x).mul
      ((Real.differentiable_airyAi (u + y)).hasDerivAt.comp_add_const u y)) (h1.add h2)
    ((ha.comp_add_const x).tendsto_zero.mul (ha.comp_add_const y).tendsto_zero)
  simpa using h

/-! ### The resolvent -/

/-- The transpose of the Airy transform applied to `Ai`: the vector `∫ₛ^∞ Ai(t) a_t dt`. -/
def airySource (s : ℝ) : L2₊ := ∫ t in Ioi s, Real.airyAi t • 𝐚 t

/-- The defining formula of `airySource`. -/
theorem airySource_def (s : ℝ) : airySource s = ∫ t in Ioi s, Real.airyAi t • 𝐚 t := (rfl)

private theorem integrable_airySource (s : ℝ) :
    Integrable (fun t ↦ Real.airyAi t • 𝐚 t) (volume.restrict (Ioi s)) :=
  memLp_one_iff_integrable.1
    (MemLp.smul (superexponentialDecay_airyAi.memLp s two_ne_zero) (memLp_tailTranslate_airyAi s))

private theorem inner_airySource (s : ℝ) (f : L2₊) :
    ⟪airySource s, f⟫ = ∫ t in Ioi s, Real.airyAi t * ⟪𝐚 t, f⟫ := by
  rw [real_inner_comm, airySource_def, ← integral_inner (integrable_airySource s)]
  simp only [real_inner_smul_right, real_inner_comm]

private theorem inner_airyGram (s : ℝ) (f g : L2₊) :
    ⟪g, airyGram s f⟫ = ∫ t in Ioi s, ⟪𝐚 t, f⟫ * ⟪g, 𝐚 t⟫ := by
  have h := memLp_tailTranslate_airyAi s
  rw [airyGram_def, inner_integral_rankOne_apply (h.integrable_rankOne h)]

/-- **The Hastings–McLeod function** `q(s) = ((1 - K_s)⁻¹ Ai)(s)`, where `K_s` is the Airy kernel on
`L²(s, ∞)`. -/
def hastingsMcLeod (s : ℝ) : ℝ :=
  Real.airyAi s + ⟪𝐚 s, (1 - airyGram s)⁻¹ʳ (airySource s)⟫

/-- The defining formula of `hastingsMcLeod`. -/
theorem hastingsMcLeod_def (s : ℝ) :
    hastingsMcLeod s = Real.airyAi s + ⟪tailTranslate Real.airyAi s,
      (1 - airyGram s)⁻¹ʳ (airySource s)⟫ := (rfl)

private theorem isUnit_one_sub_airyGram (s : ℝ) : IsUnit (1 - airyGram s) :=
  isUnit_one_sub_of_norm_lt_one (norm_airyGram_lt_one s)

/-- `(1 - G)⁻¹ f = f + G (1 - G)⁻¹ f`. -/
private theorem resolvent_eq (s : ℝ) (f : L2₊) :
    (1 - airyGram s)⁻¹ʳ f = f + airyGram s ((1 - airyGram s)⁻¹ʳ f) := by
  have h := congr($(Ring.mul_inverse_cancel _ (isUnit_one_sub_airyGram s)) f)
  have h' : (1 - airyGram s)⁻¹ʳ f - airyGram s ((1 - airyGram s)⁻¹ʳ f) = f := by simpa using h
  exact sub_eq_iff_eq_add.1 h'

private theorem inner_resolvent_comm (s : ℝ) (f g : L2₊) :
    ⟪(1 - airyGram s)⁻¹ʳ f, g⟫ = ⟪f, (1 - airyGram s)⁻¹ʳ g⟫ := by
  have hG := (isPositive_airyGram s).isSymmetric
  have h (u v : L2₊) : ⟪u - airyGram s u, v⟫ = ⟪u, v - airyGram s v⟫ := by
    rw [inner_sub_left, inner_sub_right]
    exact congr(_ - $(hG u v))
  have h1 (u : L2₊) := sub_eq_iff_eq_add.2 (resolvent_eq s u)
  calc ⟪(1 - airyGram s)⁻¹ʳ f, g⟫
      = ⟪(1 - airyGram s)⁻¹ʳ f, (1 - airyGram s)⁻¹ʳ g - airyGram s ((1 - airyGram s)⁻¹ʳ g)⟫ := by
        rw [h1 g]
    _ = ⟪f, (1 - airyGram s)⁻¹ʳ g⟫ := by rw [← h, h1 f]

private theorem hasDerivAt_airyGram (s : ℝ) :
    HasDerivAt airyGram (-rankOne ℝ (𝐚 s) (𝐚 s)) s := by
  have h : IntegrableOn (fun t ↦ rankOne ℝ (𝐚 t) (𝐚 t)) (Ioi (s - 1)) :=
    (memLp_tailTranslate_airyAi _).integrable_rankOne (memLp_tailTranslate_airyAi _)
  have hc := continuous_tailTranslate_airyAi
  rw [funext airyGram_def]
  exact h.hasDerivAt_integral_Ioi (((rankOne ℝ).continuous.comp hc).clm_apply hc).continuousAt
    (sub_one_lt s)

private theorem hasDerivAt_airySource (s : ℝ) :
    HasDerivAt airySource (-(Real.airyAi s • 𝐚 s)) s :=
  IntegrableOn.hasDerivAt_integral_Ioi (integrable_airySource (s - 1))
    (Real.differentiable_airyAi.continuous.smul continuous_tailTranslate_airyAi).continuousAt
    (sub_one_lt s)

/-- The derivative of the resolvent applied to a differentiable curve. -/
private theorem hasDerivAt_resolvent {v : ℝ → L2₊} {v' : L2₊} {s : ℝ} (hv : HasDerivAt v v' s) :
    HasDerivAt (fun s ↦ (1 - airyGram s)⁻¹ʳ (v s)) ((1 - airyGram s)⁻¹ʳ v' -
      ⟪𝐚 s, (1 - airyGram s)⁻¹ʳ (v s)⟫ • (1 - airyGram s)⁻¹ʳ (𝐚 s)) s := by
  have h1 : HasDerivAt (fun s ↦ 1 - airyGram s) (rankOne ℝ (𝐚 s) (𝐚 s)) s := by
    simpa using (hasDerivAt_airyGram s).const_sub 1
  have h := h1.clm_inverse_apply_of_completeSpace
    (ContinuousLinearMap.isInvertible_iff_isUnit.2 (isUnit_one_sub_airyGram s)) hv
  simpa [ContinuousLinearMap.ringInverse_eq_inverse] using h

/-! ### Two quadratic identities for the resolvent -/

private theorem integrable_inner_mul_inner {u v : ℝ → L2₊} {s : ℝ}
    (hu : MemLp u 2 (volume.restrict (Ioi s))) (hv : MemLp v 2 (volume.restrict (Ioi s)))
    (f g : L2₊) : Integrable (fun t ↦ ⟪u t, f⟫ * ⟪v t, g⟫) (volume.restrict (Ioi s)) :=
  (MemLp.inner_const (𝕜 := ℝ) hu f).integrable_mul (MemLp.inner_const (𝕜 := ℝ) hv g)

private theorem integrable_airyAi_mul_inner {v : ℝ → L2₊} {s : ℝ}
    (hv : MemLp v 2 (volume.restrict (Ioi s))) (g : L2₊) :
    Integrable (fun t ↦ Real.airyAi t * ⟪v t, g⟫) (volume.restrict (Ioi s)) :=
  (superexponentialDecay_airyAi.memLp s two_ne_zero).integrable_mul
    (MemLp.inner_const (𝕜 := ℝ) hv g)

/-- The operator `∫ₛ^∞ a'_t ⊗ a_t dt`. -/
private def gramDeriv (s : ℝ) : L2₊ →L[ℝ] L2₊ := ∫ t in Ioi s, rankOne ℝ (𝐛 t) (𝐚 t)

/-- The operator `∫ₛ^∞ (x a_t) ⊗ a_t dt`. -/
private def gramMul (s : ℝ) : L2₊ →L[ℝ] L2₊ := ∫ t in Ioi s, rankOne ℝ (airyMul t) (𝐚 t)

private theorem inner_gramDeriv (s : ℝ) (f g : L2₊) :
    ⟪g, gramDeriv s f⟫ = ∫ t in Ioi s, ⟪𝐚 t, f⟫ * ⟪𝐛 t, g⟫ := by
  rw [gramDeriv, inner_integral_rankOne_apply
    ((memLp_deriv s).integrable_rankOne (memLp_tailTranslate_airyAi s))]
  simp only [real_inner_comm g]

private theorem inner_gramMul (s : ℝ) (f g : L2₊) :
    ⟪g, gramMul s f⟫ = ∫ t in Ioi s, ⟪𝐚 t, f⟫ * ⟪airyMul t, g⟫ := by
  rw [gramMul, inner_integral_rankOne_apply
    ((memLp_airyMul s).integrable_rankOne (memLp_tailTranslate_airyAi s))]
  simp only [real_inner_comm g]

private theorem inner_airyGram' (s : ℝ) (f g : L2₊) :
    ⟪g, airyGram s f⟫ = ∫ t in Ioi s, ⟪𝐚 t, f⟫ * ⟪𝐚 t, g⟫ := by
  rw [inner_airyGram]
  simp only [real_inner_comm g]

private theorem tendsto_inner {u : ℝ → L2₊} (hu : Tendsto u atTop (𝓝 0)) (f : L2₊) :
    Tendsto (fun t ↦ ⟪u t, f⟫) atTop (𝓝 0) := by
  simpa using hu.inner (tendsto_const_nhds (x := f))

private theorem hasDerivAt_inner_airyAi (f : L2₊) (t : ℝ) :
    HasDerivAt (fun t ↦ ⟪𝐚 t, f⟫) ⟪𝐛 t, f⟫ t := by
  simpa using HasDerivAt.inner ℝ (hasDerivAt_tailTranslate_airyAi t) (hasDerivAt_const t f)

private theorem hasDerivAt_inner_deriv_airyAi (f : L2₊) (t : ℝ) :
    HasDerivAt (fun t ↦ ⟪𝐛 t, f⟫) (t * ⟪𝐚 t, f⟫ + ⟪airyMul t, f⟫) t := by
  simpa [inner_add_left, real_inner_smul_left] using
    HasDerivAt.inner ℝ (hasDerivAt_tailTranslate_deriv_airyAi t) (hasDerivAt_const t f)

/-- `H + H† = -a_s ⊗ a_s` for `H = ∫ₛ^∞ a'_t ⊗ a_t dt`. -/
private theorem inner_gramDeriv_self (s : ℝ) (f : L2₊) :
    2 * ⟪f, gramDeriv s f⟫ = -⟪𝐚 s, f⟫ ^ 2 := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := s) (fun t _ ↦
    (hasDerivAt_inner_airyAi f t).mul (hasDerivAt_inner_airyAi f t))
    ((integrable_inner_mul_inner (memLp_deriv s) (memLp_tailTranslate_airyAi s) f f).add
      (integrable_inner_mul_inner (memLp_tailTranslate_airyAi s) (memLp_deriv s) f f))
    ((tendsto_inner superexponentialDecay_airyAi.tendsto_tailTranslate f).mul
      (tendsto_inner superexponentialDecay_airyAi.tendsto_tailTranslate f))
  rw [inner_gramDeriv, ← integral_const_mul]
  calc _ = ∫ t in Ioi s, (⟪𝐛 t, f⟫ * ⟪𝐚 t, f⟫ + ⟪𝐚 t, f⟫ * ⟪𝐛 t, f⟫) := by
        congr with t
        ring
    _ = _ := by
        rw [h]
        simp [sq]

/-- `N - N† = a_s ⊗ a'_s - a'_s ⊗ a_s` for `N = ∫ₛ^∞ (x a_t) ⊗ a_t dt`, by Airy's equation. -/
private theorem inner_gramMul_sub (s : ℝ) (f g : L2₊) :
    ⟪g, gramMul s f⟫ - ⟪f, gramMul s g⟫ = ⟪𝐚 s, g⟫ * ⟪𝐛 s, f⟫ - ⟪𝐚 s, f⟫ * ⟪𝐛 s, g⟫ := by
  have hi1 := integrable_inner_mul_inner (memLp_tailTranslate_airyAi s) (memLp_airyMul s) f g
  have hi2 := integrable_inner_mul_inner (memLp_tailTranslate_airyAi s) (memLp_airyMul s) g f
  have hd (t : ℝ) : HasDerivAt (fun t ↦ ⟪𝐚 t, f⟫ * ⟪𝐛 t, g⟫ - ⟪𝐚 t, g⟫ * ⟪𝐛 t, f⟫)
      (⟪𝐚 t, f⟫ * ⟪airyMul t, g⟫ - ⟪𝐚 t, g⟫ * ⟪airyMul t, f⟫) t :=
    (((hasDerivAt_inner_airyAi f t).mul (hasDerivAt_inner_deriv_airyAi g t)).sub
      ((hasDerivAt_inner_airyAi g t).mul (hasDerivAt_inner_deriv_airyAi f t))).congr_deriv
      (by ring)
  have hl (f g : L2₊) : Tendsto (fun t ↦ ⟪𝐚 t, f⟫ * ⟪𝐛 t, g⟫) atTop (𝓝 0) := by
    simpa using (tendsto_inner superexponentialDecay_airyAi.tendsto_tailTranslate f).mul
      (tendsto_inner superexponentialDecay_deriv_airyAi.tendsto_tailTranslate g)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := s) (fun t _ ↦ hd t) (hi1.sub hi2)
    ((hl f g).sub (hl g f))
  rw [inner_gramMul, inner_gramMul, ← integral_sub hi1 hi2, h]
  ring

/-- `∫ₛ^∞ Ai(t) (x a_t) dt = Ai'(s) a_s - Ai(s) a'_s`, by Airy's equation. -/
private theorem integral_airyAi_mul_inner_airyMul (s : ℝ) (f : L2₊) :
    ∫ t in Ioi s, Real.airyAi t * ⟪airyMul t, f⟫ =
      deriv Real.airyAi s * ⟪𝐚 s, f⟫ - Real.airyAi s * ⟪𝐛 s, f⟫ := by
  have hd (t : ℝ) : HasDerivAt
      (fun t ↦ Real.airyAi t * ⟪𝐛 t, f⟫ - deriv Real.airyAi t * ⟪𝐚 t, f⟫)
      (Real.airyAi t * ⟪airyMul t, f⟫) t :=
    (((Real.differentiable_airyAi t).hasDerivAt.mul (hasDerivAt_inner_deriv_airyAi f t)).sub
      ((Real.hasDerivAt_deriv_airyAi t).mul (hasDerivAt_inner_airyAi f t))).congr_deriv (by ring)
  have hl : Tendsto (fun t ↦ Real.airyAi t * ⟪𝐛 t, f⟫ - deriv Real.airyAi t * ⟪𝐚 t, f⟫) atTop
      (𝓝 0) := by
    simpa using (superexponentialDecay_airyAi.tendsto_zero.mul
      (tendsto_inner superexponentialDecay_deriv_airyAi.tendsto_tailTranslate f)).sub
      (superexponentialDecay_deriv_airyAi.tendsto_zero.mul
        (tendsto_inner superexponentialDecay_airyAi.tendsto_tailTranslate f))
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hd t)
    (integrable_airyAi_mul_inner (memLp_airyMul s) f) hl]
  ring

/-- `⟪a'_t, G f⟫ + ⟪a_t, H f⟫ = -Ai(t) ⟪k, f⟫`. -/
private theorem inner_deriv_airyGram_add (s t : ℝ) (f : L2₊) :
    ⟪𝐛 t, airyGram s f⟫ + ⟪𝐚 t, gramDeriv s f⟫ = -(Real.airyAi t * ⟪airySource s, f⟫) := by
  rw [inner_airyGram', inner_gramDeriv, inner_airySource, ← integral_const_mul,
    ← integral_add (integrable_inner_mul_inner (memLp_tailTranslate_airyAi s)
      (memLp_tailTranslate_airyAi s) f _)
      (integrable_inner_mul_inner (memLp_tailTranslate_airyAi s) (memLp_deriv s) f _),
    ← integral_neg]
  congr with u
  linear_combination ⟪𝐚 u, f⟫ * inner_deriv_add u t

/-- Multiplication by the coordinate is symmetric: `⟪x a_t, G f⟫ = ⟪a_t, N f⟫`. -/
private theorem inner_airyMul_airyGram (s t : ℝ) (f : L2₊) :
    ⟪airyMul t, airyGram s f⟫ = ⟪𝐚 t, gramMul s f⟫ := by
  rw [inner_airyGram', inner_gramMul]
  simp only [inner_airyMul_comm]

/-! ### The system of differential equations -/

/-- The diagonal value `R_s(s, s)` of the resolvent kernel `R_s = K_s (1 - K_s)⁻¹`, where `K_s` is
the Airy kernel on `L²(s, ∞)`. -/
def airyResolvent (s : ℝ) : ℝ := ⟪𝐚 s, (1 - airyGram s)⁻¹ʳ (𝐚 s)⟫

/-- The defining formula of `airyResolvent`. -/
theorem airyResolvent_def (s : ℝ) :
    airyResolvent s = ⟪tailTranslate Real.airyAi s,
      (1 - airyGram s)⁻¹ʳ (tailTranslate Real.airyAi s)⟫ := (rfl)

/-- `ψ = (1 - G_s)⁻¹ a_s`. -/
local notation "ψᵣ" => fun s ↦ (1 - airyGram s)⁻¹ʳ (tailTranslate Real.airyAi s)

/-- `φ = (1 - G_s)⁻¹ k_s`. -/
local notation "φᵣ" => fun s ↦ (1 - airyGram s)⁻¹ʳ (airySource s)

/-- `q(s) = Ai(s) + ⟪k_s, ψ⟫`, since the resolvent is self-adjoint. -/
private theorem hastingsMcLeod_eq (s : ℝ) :
    hastingsMcLeod s = Real.airyAi s + ⟪airySource s, ψᵣ s⟫ := by
  rw [hastingsMcLeod, ← inner_resolvent_comm, real_inner_comm]

/-- `2 ⟪a'_s, ψ⟫ = R_s(s, s)² - q(s)²`. -/
private theorem two_mul_inner_deriv_psi (s : ℝ) :
    2 * ⟪𝐛 s, ψᵣ s⟫ = airyResolvent s ^ 2 - hastingsMcLeod s ^ 2 := by
  set ψ := ψᵣ s with hψ
  have hr : airyResolvent s = ⟪𝐚 s, ψ⟫ := rfl
  have hψ' : ψ = 𝐚 s + airyGram s ψ := resolvent_eq s _
  have h1 := inner_gramDeriv_self s ψ
  have h2 := inner_deriv_airyGram_add s s ψ
  have h3 : 2 * ⟪airyGram s ψ, gramDeriv s ψ⟫ = -⟪airySource s, ψ⟫ ^ 2 := by
    have e1 := inner_gramDeriv s ψ (airyGram s ψ)
    have e2 := inner_airyGram' s ψ (gramDeriv s ψ)
    rw [real_inner_comm] at e2
    have e3 := inner_airySource s ψ
    calc 2 * ⟪airyGram s ψ, gramDeriv s ψ⟫
        = ∫ t in Ioi s, (⟪𝐚 t, ψ⟫ * ⟪𝐛 t, airyGram s ψ⟫ + ⟪𝐚 t, ψ⟫ * ⟪𝐚 t, gramDeriv s ψ⟫) := by
          rw [integral_add (integrable_inner_mul_inner (memLp_tailTranslate_airyAi s)
            (memLp_deriv s) _ _) (integrable_inner_mul_inner (memLp_tailTranslate_airyAi s)
            (memLp_tailTranslate_airyAi s) _ _), ← e1, ← e2, two_mul]
      _ = ∫ t in Ioi s, -⟪airySource s, ψ⟫ * (Real.airyAi t * ⟪𝐚 t, ψ⟫) := by
          congr with t
          linear_combination ⟪𝐚 t, ψ⟫ * inner_deriv_airyGram_add s t ψ
      _ = -⟪airySource s, ψ⟫ ^ 2 := by
          rw [integral_const_mul, ← e3]
          ring
  have h4 : ⟪ψ, gramDeriv s ψ⟫ = ⟪𝐚 s, gramDeriv s ψ⟫ + ⟪airyGram s ψ, gramDeriv s ψ⟫ := by
    rw [← inner_add_left, ← hψ']
  have h5 : ⟪𝐛 s, ψ⟫ = ⟪𝐛 s, 𝐚 s⟫ + ⟪𝐛 s, airyGram s ψ⟫ := by rw [← inner_add_right, ← hψ']
  have h6 : 2 * ⟪𝐛 s, 𝐚 s⟫ = -Real.airyAi s ^ 2 := by
    linear_combination inner_deriv_add s s + real_inner_comm (𝐚 s) (𝐛 s)
  rw [hr, hastingsMcLeod_eq, ← hψ]
  linear_combination 2 * h5 + h6 + 2 * h2 + 2 * h4 - h1 + h3

/-- `⟪x a_s, φ⟫ = p r - q u`, by Airy's equation. -/
private theorem inner_airyMul_phi (s : ℝ) :
    ⟪airyMul s, φᵣ s⟫ = (deriv Real.airyAi s + ⟪𝐛 s, φᵣ s⟫) * airyResolvent s -
      hastingsMcLeod s * ⟪𝐛 s, ψᵣ s⟫ := by
  set ψ := ψᵣ s
  set φ := φᵣ s
  have hr : airyResolvent s = ⟪𝐚 s, ψ⟫ := rfl
  have hq : hastingsMcLeod s = Real.airyAi s + ⟪𝐚 s, φ⟫ := rfl
  have hψ' : ψ = 𝐚 s + airyGram s ψ := resolvent_eq s _
  have hφ' : φ = airySource s + airyGram s φ := resolvent_eq s _
  have h1 : ⟪airyMul s, φ⟫ = ⟪airyMul s, airySource s⟫ + ⟪𝐚 s, gramMul s φ⟫ := by
    rw [← inner_airyMul_airyGram, ← inner_add_right, ← hφ']
  have h2 : ⟪airyMul s, airySource s⟫ + ⟪airySource s, gramMul s ψ⟫ =
      ∫ t in Ioi s, Real.airyAi t * ⟪airyMul t, ψ⟫ := by
    rw [real_inner_comm, inner_airySource, inner_airySource, ← integral_add
      (integrable_airyAi_mul_inner (memLp_tailTranslate_airyAi s) _)
      (integrable_airyAi_mul_inner (memLp_tailTranslate_airyAi s) _)]
    congr with t
    rw [← inner_airyMul_airyGram, ← inner_airyMul_comm, ← mul_add, ← inner_add_right, ← hψ']
  have h3 : ⟪airyGram s ψ, gramMul s φ⟫ = ⟪airyGram s φ, gramMul s ψ⟫ := by
    rw [real_inner_comm, inner_airyGram', inner_gramMul]
    simp only [inner_airyMul_airyGram]
  have h4 : ⟪ψ, gramMul s φ⟫ = ⟪𝐚 s, gramMul s φ⟫ + ⟪airyGram s ψ, gramMul s φ⟫ := by
    rw [← inner_add_left, ← hψ']
  have h5 : ⟪φ, gramMul s ψ⟫ = ⟪airySource s, gramMul s ψ⟫ + ⟪airyGram s φ, gramMul s ψ⟫ := by
    rw [← inner_add_left, ← hφ']
  rw [hr, hq]
  linear_combination h1 + h2 + integral_airyAi_mul_inner_airyMul s ψ - h4 + h5 - h3 +
    inner_gramMul_sub s φ ψ

/-- The auxiliary function `p(s) = Ai'(s) + ⟪a'_s, φ⟫`. -/
private def auxP (s : ℝ) : ℝ := deriv Real.airyAi s + ⟪𝐛 s, φᵣ s⟫

private theorem hasDerivAt_phi (s : ℝ) : HasDerivAt φᵣ (-hastingsMcLeod s • ψᵣ s) s := by
  refine (hasDerivAt_resolvent (hasDerivAt_airySource s)).congr_deriv ?_
  rw [hastingsMcLeod, map_neg, map_smul]
  module

private theorem hasDerivAt_psi (s : ℝ) :
    HasDerivAt ψᵣ ((1 - airyGram s)⁻¹ʳ (𝐛 s) - airyResolvent s • ψᵣ s) s :=
  hasDerivAt_resolvent (hasDerivAt_tailTranslate_airyAi s)

/-- The derivative of the diagonal resolvent kernel of the Airy kernel on `(s, ∞)` is minus the
square of the Hastings–McLeod function. -/
theorem hasDerivAt_airyResolvent (s : ℝ) :
    HasDerivAt airyResolvent (-hastingsMcLeod s ^ 2) s := by
  refine (HasDerivAt.inner ℝ (hasDerivAt_tailTranslate_airyAi s) (hasDerivAt_psi s)).congr_deriv ?_
  have hr : airyResolvent s = ⟪𝐚 s, ψᵣ s⟫ := rfl
  rw [inner_sub_right, real_inner_smul_right, ← hr, ← inner_resolvent_comm, real_inner_comm]
  linear_combination two_mul_inner_deriv_psi s

private theorem hasDerivAt_hastingsMcLeod_aux (s : ℝ) :
    HasDerivAt hastingsMcLeod (auxP s - hastingsMcLeod s * airyResolvent s) s := by
  refine ((Real.differentiable_airyAi s).hasDerivAt.add (HasDerivAt.inner ℝ
    (hasDerivAt_tailTranslate_airyAi s) (hasDerivAt_phi s))).congr_deriv ?_
  rw [real_inner_smul_right, auxP, airyResolvent]
  ring

private theorem hasDerivAt_auxP (s : ℝ) :
    HasDerivAt auxP (s * hastingsMcLeod s + auxP s * airyResolvent s -
      2 * hastingsMcLeod s * ⟪𝐛 s, ψᵣ s⟫) s := by
  refine ((Real.hasDerivAt_deriv_airyAi s).add (HasDerivAt.inner ℝ
    (hasDerivAt_tailTranslate_deriv_airyAi s) (hasDerivAt_phi s))).congr_deriv ?_
  have hq : hastingsMcLeod s = Real.airyAi s + ⟪𝐚 s, φᵣ s⟫ := rfl
  rw [real_inner_smul_right, inner_add_left, real_inner_smul_left, inner_airyMul_phi, ← auxP]
  linear_combination -s * hq

/-- The Hastings–McLeod function is differentiable on the whole real line. -/
theorem differentiable_hastingsMcLeod : Differentiable ℝ hastingsMcLeod := fun s ↦
  (hasDerivAt_hastingsMcLeod_aux s).differentiableAt

/-- The Hastings–McLeod function is continuous on the whole real line. -/
theorem continuous_hastingsMcLeod : Continuous hastingsMcLeod :=
  differentiable_hastingsMcLeod.continuous

/-- The diagonal resolvent kernel `s ↦ R_s(s, s)` of the Airy kernel is continuous. -/
theorem continuous_airyResolvent : Continuous airyResolvent :=
  continuous_iff_continuousAt.2 fun s ↦ (hasDerivAt_airyResolvent s).continuousAt

/-- **The Hastings–McLeod function solves the Painlevé II equation** `q'' = s q + 2 q³` on the whole
real line. In particular it has no real poles. -/
theorem hasDerivAt_deriv_hastingsMcLeod (s : ℝ) :
    HasDerivAt (deriv hastingsMcLeod) (s * hastingsMcLeod s + 2 * hastingsMcLeod s ^ 3) s := by
  rw [funext fun s ↦ (hasDerivAt_hastingsMcLeod_aux s).deriv]
  refine ((hasDerivAt_auxP s).sub
    ((hasDerivAt_hastingsMcLeod_aux s).mul (hasDerivAt_airyResolvent s))).congr_deriv ?_
  linear_combination -hastingsMcLeod s * two_mul_inner_deriv_psi s

/-- The Hastings–McLeod function is smooth on the whole real line. -/
theorem contDiff_hastingsMcLeod {n : ℕ∞} : ContDiff ℝ n hastingsMcLeod := by
  -- By the equation, `q` and `q'` gain one derivative at a time.
  have h (n : ℕ) : ContDiff ℝ n hastingsMcLeod ∧ ContDiff ℝ n (deriv hastingsMcLeod) := by
    have hd : Differentiable ℝ (deriv hastingsMcLeod) := fun s ↦
      (hasDerivAt_deriv_hastingsMcLeod s).differentiableAt
    induction n with
    | zero => exact ⟨contDiff_zero.2 continuous_hastingsMcLeod, contDiff_zero.2 hd.continuous⟩
    | succ n ih =>
      push_cast
      refine ⟨contDiff_succ_iff_deriv.2 ⟨differentiable_hastingsMcLeod, by simp, ih.right⟩,
        contDiff_succ_iff_deriv.2 ⟨hd, by simp, ?_⟩⟩
      rw [funext fun s ↦ (hasDerivAt_deriv_hastingsMcLeod s).deriv]
      exact (contDiff_id.mul ih.left).add (contDiff_const.mul (ih.left.pow 3))
  exact (contDiff_infty.2 fun n ↦ (h n).left).of_le (mod_cast le_top)

/-! ### Asymptotics at `∞` -/

private theorem tendsto_resolvent : Tendsto (fun s ↦ (1 - airyGram s)⁻¹ʳ) atTop (𝓝 1) := by
  have h0 : Tendsto airyGram atTop (𝓝 0) := by
    rw [funext airyGram_def]
    exact tendsto_integral_Ioi_zero tendsto_id
  have h : Tendsto (fun s ↦ 1 - airyGram s) atTop (𝓝 1) := by simpa using h0.const_sub 1
  have h1 := (NormedRing.inverse_continuousAt (1 : (L2₊ →L[ℝ] L2₊)ˣ)).tendsto
  simpa [Function.comp_def] using h1.comp h

private theorem tendsto_psi : Tendsto ψᵣ atTop (𝓝 0) := by
  have h := (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := L2₊) (F := L2₊)).continuous.tendsto (1, 0)
  simpa [Function.comp_def] using h.comp
    (tendsto_resolvent.prodMk_nhds superexponentialDecay_airyAi.tendsto_tailTranslate)

/-- The diagonal resolvent kernel of the Airy kernel on `(s, ∞)` decays superexponentially. -/
theorem superexponentialDecay_airyResolvent : SuperexponentialDecay airyResolvent := by
  refine superexp_norm.of_isBigO continuous_airyResolvent ?_
  have h : (fun s ↦ ‖𝐚 s‖ * ‖ψᵣ s‖) =O[atTop] fun s ↦ ‖𝐚 s‖ * (1 : ℝ) :=
    (isBigO_refl _ _).mul ((tendsto_psi.norm).isBigO_one ℝ)
  refine (IsBigO.of_bound 1 (.of_forall fun s ↦ ?_)).trans (h.congr_right fun s ↦ mul_one _)
  simpa [airyResolvent] using abs_real_inner_le_norm (𝐚 s) (ψᵣ s)

private theorem abs_hastingsMcLeod_sub_airyAi_le {s : ℝ} (hs : 0 ≤ s) :
    |hastingsMcLeod s - Real.airyAi s| ≤
      Real.airyAi s * ((∫ t in Ioi s, ‖𝐚 t‖) * ‖ψᵣ s‖) := by
  rw [hastingsMcLeod_eq, add_sub_cancel_left, inner_airySource, ← integral_mul_const,
    ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le
    (((superexp_norm.integrableOn_Ioi s).mul_const _).const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 ≤ t := hs.trans (le_of_lt ht)
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.airyAi_pos ht')]
  exact mul_le_mul (Real.strictAntiOn_airyAi.antitoneOn hs ht' (le_of_lt ht))
    (norm_inner_le_norm _ _) (norm_nonneg _) (Real.airyAi_pos hs).le

/-- **The boundary condition of the Hastings–McLeod function**: `q(s) ~ Ai(s)` as `s → ∞`. -/
theorem isEquivalent_hastingsMcLeod : hastingsMcLeod ~[atTop] Real.airyAi := by
  have h0 : Tendsto (fun s ↦ (∫ t in Ioi s, ‖𝐚 t‖) * ‖ψᵣ s‖) atTop (𝓝 0) := by
    simpa using (tendsto_integral_Ioi_zero (f := fun t ↦ ‖𝐚 t‖) tendsto_id).mul tendsto_psi.norm
  have h1 : (fun s ↦ hastingsMcLeod s - Real.airyAi s) =O[atTop]
      fun s ↦ Real.airyAi s * ((∫ t in Ioi s, ‖𝐚 t‖) * ‖ψᵣ s‖) :=
    .of_bound 1 ((eventually_ge_atTop 0).mono fun s hs ↦ by
      simpa using (abs_hastingsMcLeod_sub_airyAi_le hs).trans (le_abs_self _))
  refine h1.trans_isLittleO ?_
  simpa using (isBigO_refl Real.airyAi atTop).mul_isLittleO ((isLittleO_one_iff ℝ).2 h0)

/-- The boundary condition of the Hastings–McLeod function in quotient form: `q(s) / Ai(s) → 1` as
`s → ∞`. -/
theorem tendsto_hastingsMcLeod_div_airyAi :
    Tendsto (fun s ↦ hastingsMcLeod s / Real.airyAi s) atTop (𝓝 1) :=
  (isEquivalent_iff_tendsto_one ((eventually_ge_atTop 0).mono fun _ hs ↦
    (Real.airyAi_pos hs).ne')).1 isEquivalent_hastingsMcLeod

/-- The Hastings–McLeod function is positive near `∞`. -/
theorem eventually_hastingsMcLeod_pos : ∀ᶠ s in atTop, 0 < hastingsMcLeod s := by
  have hAi : ∀ᶠ s in atTop, 0 < Real.airyAi s :=
    (eventually_ge_atTop 0).mono fun s hs ↦ Real.airyAi_pos hs
  obtain ⟨u, hu, h⟩ := isEquivalent_hastingsMcLeod.exists_eq_mul
  filter_upwards [hAi, h, hu.eventually (lt_mem_nhds one_pos)] with s h1 h2 h3
  rw [h2]
  exact mul_pos h3 h1

/-- The Hastings–McLeod function decays superexponentially at `∞`. -/
theorem superexponentialDecay_hastingsMcLeod : SuperexponentialDecay hastingsMcLeod :=
  superexponentialDecay_airyAi.of_isBigO continuous_hastingsMcLeod
    isEquivalent_hastingsMcLeod.isBigO

private theorem superexp_sq : SuperexponentialDecay fun x ↦ hastingsMcLeod x ^ 2 := by
  simpa only [sq] using
    superexponentialDecay_hastingsMcLeod.mul superexponentialDecay_hastingsMcLeod

/-- The square of the Hastings–McLeod function is integrable on every half-line `(s, ∞)`. -/
theorem integrableOn_hastingsMcLeod_sq (s : ℝ) :
    IntegrableOn (fun x ↦ hastingsMcLeod x ^ 2) (Ioi s) :=
  superexp_sq.integrableOn_Ioi s

/-- `(x - s) q(x)²` is integrable on `(s, ∞)` for the Hastings–McLeod function `q`. -/
theorem integrableOn_sub_mul_hastingsMcLeod_sq (s : ℝ) :
    IntegrableOn (fun x ↦ (x - s) * hastingsMcLeod x ^ 2) (Ioi s) := by
  simpa only [sub_mul, Pi.sub_def] using
    (superexp_sq.id_mul.integrableOn_Ioi s).sub ((superexp_sq.const_mul s).integrableOn_Ioi s)

/-- The diagonal resolvent kernel of the Airy kernel on `(s, ∞)` is `∫ₛ^∞ q(x)² dx`, where `q` is
the Hastings–McLeod function. -/
theorem airyResolvent_eq_integral (s : ℝ) :
    airyResolvent s = ∫ x in Ioi s, hastingsMcLeod x ^ 2 := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := s)
    (fun x _ ↦ hasDerivAt_airyResolvent x) (integrableOn_hastingsMcLeod_sq s).neg
    superexponentialDecay_airyResolvent.tendsto_zero
  rw [integral_neg] at h
  linarith

/-- The integral over `(s, ∞)` of the diagonal resolvent kernel is `∫ₛ^∞ (x - s) q(x)² dx`, where
`q` is the Hastings–McLeod function. -/
theorem integral_airyResolvent (s : ℝ) :
    ∫ x in Ioi s, airyResolvent x = ∫ x in Ioi s, (x - s) * hastingsMcLeod x ^ 2 := by
  have hr := superexponentialDecay_airyResolvent
  have hd (x : ℝ) : HasDerivAt (fun x ↦ (x - s) * airyResolvent x)
      (airyResolvent x - (x - s) * hastingsMcLeod x ^ 2) x :=
    (((hasDerivAt_id x).sub_const s).mul (hasDerivAt_airyResolvent x)).congr_deriv (by
      rw [id_eq]
      ring)
  have hl : Tendsto (fun x ↦ (x - s) * airyResolvent x) atTop (𝓝 0) := by
    simpa [sub_mul] using hr.id_mul.tendsto_zero.sub (hr.const_mul s).tendsto_zero
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := s) (fun x _ ↦ hd x)
    ((hr.integrableOn_Ioi s).sub (integrableOn_sub_mul_hastingsMcLeod_sq s)) hl
  rw [integral_sub (hr.integrableOn_Ioi s) (integrableOn_sub_mul_hastingsMcLeod_sq s)] at h
  simpa [sub_eq_zero] using h

/-- The diagonal resolvent kernel of the Airy kernel on `(s, ∞)` is positive. -/
theorem airyResolvent_pos (s : ℝ) : 0 < airyResolvent s := by
  have hanti : Antitone airyResolvent := antitone_of_hasDerivAt_nonpos hasDerivAt_airyResolvent
    fun s ↦ neg_nonpos.2 (sq_nonneg _)
  have hnn (x : ℝ) : 0 ≤ airyResolvent x := by
    rw [airyResolvent_eq_integral]
    positivity
  refine (hnn s).lt_of_ne' fun h0 ↦ ?_
  -- Otherwise every `x ≥ s` minimizes `R_x(x, x)`, so `q = 0` on `[s, ∞)`, against `q ~ Ai`.
  obtain ⟨x, hx, hsx⟩ := (eventually_hastingsMcLeod_pos.and (eventually_ge_atTop s)).exists
  have hx0 : airyResolvent x = 0 := le_antisymm ((hanti hsx).trans_eq h0) (hnn x)
  have hmin : IsLocalMin airyResolvent x := .of_forall fun y ↦ hx0.trans_le (hnn y)
  exact hx.ne' (by simpa using hmin.hasDerivAt_eq_zero (hasDerivAt_airyResolvent x))

end TauCeti
