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
import TauCeti.Algebra.Ring.Invertible
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Normed.Operator.BoundedLinearMaps
import TauCeti.Analysis.ODE.Regularity
import TauCeti.Analysis.SpecialFunctions.Airy.Recessive
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.MeasureTheory.Integral.RankOne
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# The Hastings–McLeod solution of Painlevé II

Let `K_s` be the Airy kernel on `L²(s, ∞)`. The Hastings–McLeod function is
`q(s) = ((1 - K_s)⁻¹ Ai)(s)` (`TauCeti.hastingsMcLeod`). This file proves that it is a solution of
the Painlevé II equation `q'' = s q + 2 q³` on the whole real line, with `q(s) ~ Ai(s)` as `s → ∞`.
As it is a differentiable function on `ℝ`, it has no real poles. The diagonal value
`R_s(s, s)` of the resolvent kernel `R_s = K_s (1 - K_s)⁻¹` (`TauCeti.airyResolventDiag`) satisfies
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

## The integral of `q`

Let `Λ(t) = ∫ₜ^∞ Ai(x) dx` and `w = (1 - G_s)⁻¹ ∫ₛ^∞ (1 - Λ(t)) a_t dt`
(`TauCeti.airyPrimitiveSource`), where the integral converges in `L²(0, ∞)`, and put
`v(t) = 1 - Λ(t) + ⟪a_t, w⟫`. For `f` in `L²(s, ∞)` the resolvent of `K_s` is
`(1 - K_s)⁻¹ f = f + T (1 - G_s)⁻¹ T† f`. The formula for `v` extends this to `f = 1 - Λ`, which
tends to `1` at `∞` and is not in `L²(s, ∞)`, so `v` is not a value of the resolvent. The numbers
`x = v(s)` and `y = 1 - ∫ₛ^∞ Ai(t) v(t) dt`, as functions of `s`, solve the linear system
`x' = q y`, `y' = q x` and tend to `1` as `s → ∞`, so `x = y = exp(-∫ₛ^∞ q)`.

## Main definitions

* `TauCeti.hastingsMcLeod`: the Hastings–McLeod function `q`.
* `TauCeti.airyResolventDiag`: the diagonal value `R_s(s, s)` of the resolvent kernel of the Airy
  kernel on `L²(s, ∞)`.

## Main results

* `TauCeti.hasDerivAt_deriv_hastingsMcLeod`: `q'' = s q + 2 q³` on `ℝ`.
* `TauCeti.contDiff_hastingsMcLeod`: `q` is smooth on `ℝ`.
* `TauCeti.isEquivalent_hastingsMcLeod`, `TauCeti.tendsto_hastingsMcLeod_div_airyAi`:
  `q(s) ~ Ai(s)` as `s → ∞`.
* `TauCeti.hasDerivAt_airyResolventDiag`, `TauCeti.airyResolventDiag_eq_integral`: `R_s(s, s)` has
  derivative `-q(s)²` and equals `∫ₛ^∞ q(x)² dx`.
* `TauCeti.integral_airyResolventDiag`: `∫ₛ^∞ R_x(x, x) dx = ∫ₛ^∞ (x - s) q(x)² dx`.
* `TauCeti.exp_neg_integral_hastingsMcLeod_eq_add_inner`,
  `TauCeti.exp_neg_integral_hastingsMcLeod_eq_sub_inner`: two expressions for `exp(-∫ₛ^∞ q)`
  through the resolvent of the Airy kernel.

## References

* S. P. Hastings and J. B. McLeod, *A boundary value problem associated with the second Painlevé
  transcendent and the Korteweg–de Vries equation*, Arch. Rational Mech. Anal. 73 (1980), 31–51.
* C. A. Tracy and H. Widom, *Level-spacing distributions and the Airy kernel*, Comm. Math. Phys.
  159 (1994), 151–174.
* C. A. Tracy and H. Widom, *On orthogonal and symplectic matrix ensembles*, Comm. Math. Phys. 177
  (1996), 727–754.
* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, §3.8 and §3.9.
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

private theorem superexponentialDecay_mul_airyAi :
    SuperexponentialDecay fun x ↦ x * Real.airyAi x :=
  superexponentialDecay_airyAi.id_smul

private theorem hasDerivAt_tailTranslate_deriv_airyAi (t : ℝ) :
    HasDerivAt 𝐛 (t • 𝐚 t + airyMul t) t := by
  rw [airyMul, add_sub_cancel]
  exact superexponentialDecay_deriv_airyAi.hasDerivAt_tailTranslate
    superexponentialDecay_mul_airyAi Real.hasDerivAt_deriv_airyAi t

private theorem memLp_deriv (s : ℝ) : MemLp 𝐛 2 (volume.restrict (Ioi s)) :=
  superexponentialDecay_deriv_airyAi.tailTranslate.memLp s two_ne_zero

private theorem memLp_airyMul (s : ℝ) : MemLp airyMul 2 (volume.restrict (Ioi s)) :=
  (superexponentialDecay_mul_airyAi.tailTranslate.sub
    superexponentialDecay_airyAi.tailTranslate.id_smul).memLp s two_ne_zero

private theorem coeFn_airyMul (t : ℝ) :
    airyMul t =ᵐ[volume.restrict (Ioi 0)] fun x ↦ x * Real.airyAi (x + t) := by
  filter_upwards [Lp.coeFn_sub (tailTranslate (fun x ↦ x * Real.airyAi x) t) (t • 𝐚 t),
    Lp.coeFn_smul t (𝐚 t), superexponentialDecay_mul_airyAi.coeFn_tailTranslate t,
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
  (superexponentialDecay_airyAi.smul superexponentialDecay_airyAi.tailTranslate).integrableOn_Ioi s

/-- Pairing with `airySource s` integrates `Ai` against the Airy transform on `(s, ∞)`. -/
theorem inner_airySource (s : ℝ) (f : L2₊) :
    ⟪airySource s, f⟫ = ∫ t in Ioi s, Real.airyAi t * ⟪tailTranslate Real.airyAi t, f⟫ := by
  rw [real_inner_comm, airySource_def, ← integral_inner (integrable_airySource s)]
  simp only [real_inner_smul_right, real_inner_comm]

/-- **The Hastings–McLeod function** `q(s) = ((1 - K_s)⁻¹ Ai)(s)`, where `K_s` is the Airy kernel on
`L²(s, ∞)`. -/
def hastingsMcLeod (s : ℝ) : ℝ :=
  Real.airyAi s + ⟪𝐚 s, (1 - airyGram s)⁻¹ʳ (airySource s)⟫

/-- The defining formula of `hastingsMcLeod`. -/
theorem hastingsMcLeod_def (s : ℝ) :
    hastingsMcLeod s = Real.airyAi s + ⟪tailTranslate Real.airyAi s,
      (1 - airyGram s)⁻¹ʳ (airySource s)⟫ := (rfl)

/-- `(1 - G)⁻¹ f = f + G (1 - G)⁻¹ f`. -/
private theorem resolvent_eq (s : ℝ) (f : L2₊) :
    (1 - airyGram s)⁻¹ʳ f = f + airyGram s ((1 - airyGram s)⁻¹ʳ f) := by
  simpa using congr($(Ring.inverse_one_sub_eq (isUnit_one_sub_airyGram s)) f)

private theorem inner_resolvent_comm (s : ℝ) (f g : L2₊) :
    ⟪(1 - airyGram s)⁻¹ʳ f, g⟫ = ⟪f, (1 - airyGram s)⁻¹ʳ g⟫ :=
  ((IsSelfAdjoint.one _).sub (isPositive_airyGram s).isSelfAdjoint).ringInverse.isSymmetric f g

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
    ((tendsto_inner superexponentialDecay_airyAi.tailTranslate.tendsto_zero f).mul
      (tendsto_inner superexponentialDecay_airyAi.tailTranslate.tendsto_zero f))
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
    simpa using (tendsto_inner superexponentialDecay_airyAi.tailTranslate.tendsto_zero f).mul
      (tendsto_inner superexponentialDecay_deriv_airyAi.tailTranslate.tendsto_zero g)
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
      (tendsto_inner superexponentialDecay_deriv_airyAi.tailTranslate.tendsto_zero f)).sub
      (superexponentialDecay_deriv_airyAi.tendsto_zero.mul
        (tendsto_inner superexponentialDecay_airyAi.tailTranslate.tendsto_zero f))
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hd t)
    (integrable_airyAi_mul_inner (memLp_airyMul s) f) hl]
  ring

/-- `⟪a'_t, G f⟫ + ⟪a_t, H f⟫ = -Ai(t) ⟪k, f⟫`. -/
private theorem inner_deriv_airyGram_add (s t : ℝ) (f : L2₊) :
    ⟪𝐛 t, airyGram s f⟫ + ⟪𝐚 t, gramDeriv s f⟫ = -(Real.airyAi t * ⟪airySource s, f⟫) := by
  rw [inner_airyGram, inner_gramDeriv, inner_airySource, ← integral_const_mul,
    ← integral_add (integrable_inner_mul_inner (memLp_tailTranslate_airyAi s)
      (memLp_tailTranslate_airyAi s) f _)
      (integrable_inner_mul_inner (memLp_tailTranslate_airyAi s) (memLp_deriv s) f _),
    ← integral_neg]
  congr with u
  linear_combination ⟪𝐚 u, f⟫ * inner_deriv_add u t

/-- Multiplication by the coordinate is symmetric: `⟪x a_t, G f⟫ = ⟪a_t, N f⟫`. -/
private theorem inner_airyMul_airyGram (s t : ℝ) (f : L2₊) :
    ⟪airyMul t, airyGram s f⟫ = ⟪𝐚 t, gramMul s f⟫ := by
  rw [inner_airyGram, inner_gramMul]
  simp only [inner_airyMul_comm]

/-! ### The system of differential equations -/

/-- The diagonal value `R_s(s, s)` of the resolvent kernel `R_s = K_s (1 - K_s)⁻¹`, where `K_s` is
the Airy kernel on `L²(s, ∞)`. -/
def airyResolventDiag (s : ℝ) : ℝ := ⟪𝐚 s, (1 - airyGram s)⁻¹ʳ (𝐚 s)⟫

/-- The defining formula of `airyResolventDiag`. -/
theorem airyResolventDiag_def (s : ℝ) :
    airyResolventDiag s = ⟪tailTranslate Real.airyAi s,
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
    2 * ⟪𝐛 s, ψᵣ s⟫ = airyResolventDiag s ^ 2 - hastingsMcLeod s ^ 2 := by
  set ψ := ψᵣ s with hψ
  have hr : airyResolventDiag s = ⟪𝐚 s, ψ⟫ := rfl
  have hψ' : ψ = 𝐚 s + airyGram s ψ := resolvent_eq s _
  have h1 := inner_gramDeriv_self s ψ
  have h2 := inner_deriv_airyGram_add s s ψ
  have h3 : 2 * ⟪airyGram s ψ, gramDeriv s ψ⟫ = -⟪airySource s, ψ⟫ ^ 2 := by
    have e1 := inner_gramDeriv s ψ (airyGram s ψ)
    have e2 := inner_airyGram s ψ (gramDeriv s ψ)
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
    ⟪airyMul s, φᵣ s⟫ = (deriv Real.airyAi s + ⟪𝐛 s, φᵣ s⟫) * airyResolventDiag s -
      hastingsMcLeod s * ⟪𝐛 s, ψᵣ s⟫ := by
  set ψ := ψᵣ s
  set φ := φᵣ s
  have hr : airyResolventDiag s = ⟪𝐚 s, ψ⟫ := rfl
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
    rw [real_inner_comm, inner_airyGram, inner_gramMul]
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
    HasDerivAt ψᵣ ((1 - airyGram s)⁻¹ʳ (𝐛 s) - airyResolventDiag s • ψᵣ s) s :=
  hasDerivAt_resolvent (hasDerivAt_tailTranslate_airyAi s)

/-- The derivative of the diagonal resolvent kernel of the Airy kernel on `(s, ∞)` is minus the
square of the Hastings–McLeod function. -/
theorem hasDerivAt_airyResolventDiag (s : ℝ) :
    HasDerivAt airyResolventDiag (-hastingsMcLeod s ^ 2) s := by
  refine (HasDerivAt.inner ℝ (hasDerivAt_tailTranslate_airyAi s) (hasDerivAt_psi s)).congr_deriv ?_
  have hr : airyResolventDiag s = ⟪𝐚 s, ψᵣ s⟫ := rfl
  rw [inner_sub_right, real_inner_smul_right, ← hr, ← inner_resolvent_comm, real_inner_comm]
  linear_combination two_mul_inner_deriv_psi s

private theorem hasDerivAt_hastingsMcLeod_aux (s : ℝ) :
    HasDerivAt hastingsMcLeod (auxP s - hastingsMcLeod s * airyResolventDiag s) s := by
  refine ((Real.differentiable_airyAi s).hasDerivAt.add (HasDerivAt.inner ℝ
    (hasDerivAt_tailTranslate_airyAi s) (hasDerivAt_phi s))).congr_deriv ?_
  rw [real_inner_smul_right, auxP, airyResolventDiag]
  ring

private theorem hasDerivAt_auxP (s : ℝ) :
    HasDerivAt auxP (s * hastingsMcLeod s + auxP s * airyResolventDiag s -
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
theorem continuous_airyResolventDiag : Continuous airyResolventDiag :=
  continuous_iff_continuousAt.2 fun s ↦ (hasDerivAt_airyResolventDiag s).continuousAt

/-- **The Hastings–McLeod function solves the Painlevé II equation** `q'' = s q + 2 q³` on the whole
real line. In particular it has no real poles. -/
theorem hasDerivAt_deriv_hastingsMcLeod (s : ℝ) :
    HasDerivAt (deriv hastingsMcLeod) (s * hastingsMcLeod s + 2 * hastingsMcLeod s ^ 3) s := by
  rw [funext fun s ↦ (hasDerivAt_hastingsMcLeod_aux s).deriv]
  refine ((hasDerivAt_auxP s).sub
    ((hasDerivAt_hastingsMcLeod_aux s).mul (hasDerivAt_airyResolventDiag s))).congr_deriv ?_
  linear_combination -hastingsMcLeod s * two_mul_inner_deriv_psi s

/-- The Hastings–McLeod function is smooth on the whole real line. -/
theorem contDiff_hastingsMcLeod {n : ℕ∞} : ContDiff ℝ n hastingsMcLeod := by
  -- The pair `(q, q')` solves a first-order equation with polynomial right-hand side.
  have h : ContDiff ℝ (n + 1) fun s ↦ (hastingsMcLeod s, deriv hastingsMcLeod s) :=
    contDiff_succ_of_hasDerivAt (X := fun s u ↦ (u.2, s * u.1 + 2 * u.1 ^ 3)) (by fun_prop) fun s ↦
      (differentiable_hastingsMcLeod s).hasDerivAt.prodMk (hasDerivAt_deriv_hastingsMcLeod s)
  exact (contDiff_fst.comp h).of_le le_self_add

/-! ### Asymptotics at `∞` -/

private theorem tendsto_resolvent : Tendsto (fun s ↦ (1 - airyGram s)⁻¹ʳ) atTop (𝓝 1) := by
  have h0 : Tendsto airyGram atTop (𝓝 0) := by
    rw [funext airyGram_def]
    exact tendsto_integral_Ioi_zero tendsto_id
  have h : Tendsto (fun s ↦ 1 - airyGram s) atTop (𝓝 1) := by simpa using h0.const_sub 1
  have h1 := (NormedRing.inverse_continuousAt (1 : (L2₊ →L[ℝ] L2₊)ˣ)).tendsto
  simpa [Function.comp_def] using h1.comp h

private theorem tendsto_psi : Tendsto ψᵣ atTop (𝓝 0) := by
  simpa using tendsto_resolvent.smul superexponentialDecay_airyAi.tailTranslate.tendsto_zero

/-- The diagonal resolvent kernel of the Airy kernel on `(s, ∞)` decays superexponentially. -/
theorem superexponentialDecay_airyResolventDiag : SuperexponentialDecay airyResolventDiag := by
  refine superexponentialDecay_airyAi.tailTranslate.norm.of_isBigO continuous_airyResolventDiag ?_
  have h : (fun s ↦ ‖𝐚 s‖ * ‖ψᵣ s‖) =O[atTop] fun s ↦ ‖𝐚 s‖ * (1 : ℝ) :=
    (isBigO_refl _ _).mul ((tendsto_psi.norm).isBigO_one ℝ)
  refine (IsBigO.of_bound 1 (.of_forall fun s ↦ ?_)).trans (h.congr_right fun s ↦ mul_one _)
  simpa [airyResolventDiag] using abs_real_inner_le_norm (𝐚 s) (ψᵣ s)

private theorem abs_hastingsMcLeod_sub_airyAi_le {s : ℝ} (hs : 0 ≤ s) :
    |hastingsMcLeod s - Real.airyAi s| ≤
      Real.airyAi s * ((∫ t in Ioi s, ‖𝐚 t‖) * ‖ψᵣ s‖) := by
  rw [hastingsMcLeod_eq, add_sub_cancel_left, inner_airySource, ← integral_mul_const,
    ← integral_const_mul, ← Real.norm_eq_abs]
  have hint := superexponentialDecay_airyAi.tailTranslate.norm.integrableOn_Ioi s
  refine norm_integral_le_of_norm_le ((hint.mul_const _).const_mul _) ?_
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
theorem eventually_hastingsMcLeod_pos : ∀ᶠ s in atTop, 0 < hastingsMcLeod s :=
  isEquivalent_hastingsMcLeod.eventually_pos
    ((eventually_ge_atTop 0).mono fun _ hs ↦ Real.airyAi_pos hs)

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
  simpa only [sub_mul, smul_eq_mul] using
    (superexp_sq.id_smul.sub (superexp_sq.const_smul s)).integrableOn_Ioi s

/-- The diagonal resolvent kernel of the Airy kernel on `(s, ∞)` is `∫ₛ^∞ q(x)² dx`, where `q` is
the Hastings–McLeod function. -/
theorem airyResolventDiag_eq_integral (s : ℝ) :
    airyResolventDiag s = ∫ x in Ioi s, hastingsMcLeod x ^ 2 := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := s)
    (fun x _ ↦ hasDerivAt_airyResolventDiag x) (integrableOn_hastingsMcLeod_sq s).neg
    superexponentialDecay_airyResolventDiag.tendsto_zero
  rw [integral_neg] at h
  linarith

/-- The integral over `(s, ∞)` of the diagonal resolvent kernel is `∫ₛ^∞ (x - s) q(x)² dx`, where
`q` is the Hastings–McLeod function. -/
theorem integral_airyResolventDiag (s : ℝ) :
    ∫ x in Ioi s, airyResolventDiag x = ∫ x in Ioi s, (x - s) * hastingsMcLeod x ^ 2 := by
  simp only [airyResolventDiag_eq_integral]
  simpa using (integral_Ioi_integral_Ioi_pow_smul (g := fun x ↦ hastingsMcLeod x ^ 2) (t := s)
    (j := 0) (by simpa using integrableOn_sub_mul_hastingsMcLeod_sq s)).right

/-- The diagonal resolvent kernel of the Airy kernel on `(s, ∞)` is positive. -/
theorem airyResolventDiag_pos (s : ℝ) : 0 < airyResolventDiag s := by
  have hanti : Antitone airyResolventDiag :=
    antitone_of_hasDerivAt_nonpos hasDerivAt_airyResolventDiag fun s ↦ neg_nonpos.2 (sq_nonneg _)
  have hnn (x : ℝ) : 0 ≤ airyResolventDiag x := by
    rw [airyResolventDiag_eq_integral]
    positivity
  refine (hnn s).lt_of_ne' fun h0 ↦ ?_
  -- Otherwise every `x ≥ s` minimizes `R_x(x, x)`, so `q = 0` on `[s, ∞)`, against `q ~ Ai`.
  obtain ⟨x, hx, hsx⟩ := (eventually_hastingsMcLeod_pos.and (eventually_ge_atTop s)).exists
  have hx0 : airyResolventDiag x = 0 := le_antisymm ((hanti hsx).trans_eq h0) (hnn x)
  have hmin : IsLocalMin airyResolventDiag x := .of_forall fun y ↦ hx0.trans_le (hnn y)
  exact hx.ne' (by simpa using hmin.hasDerivAt_eq_zero (hasDerivAt_airyResolventDiag x))

/-! ### The integral of `q` -/

/-- `Λ(t) = ∫ₜ^∞ Ai(x) dx`. -/
local notation "Λ" => fun t : ℝ ↦ ∫ x in Ioi t, Real.airyAi x

/-- The vector `∫ₛ^∞ (1 - ∫ₜ^∞ Ai(x) dx) a_t dt` of `L²(0, ∞)`. The integral converges since `a_t`
decays superexponentially. The coefficient `1 - ∫ₜ^∞ Ai` is the primitive of `Ai` that tends to `1`
at `∞`. It is therefore not in `L²(s, ∞)`, and the integral cannot be read as the value of the `L²`
adjoint of the Airy transform at this coefficient. -/
def airyPrimitiveSource (s : ℝ) : L2₊ :=
  ∫ t in Ioi s, (1 - ∫ x in Ioi t, Real.airyAi x) • 𝐚 t

/-- The defining formula of `airyPrimitiveSource`. -/
theorem airyPrimitiveSource_def (s : ℝ) :
    airyPrimitiveSource s = ∫ t in Ioi s, (1 - ∫ x in Ioi t, Real.airyAi x) • 𝐚 t := (rfl)

private theorem superexp_tail : SuperexponentialDecay Λ := superexponentialDecay_airyAi.integral_Ioi

private theorem superexp_primitive_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ → E} (hv : SuperexponentialDecay v) : SuperexponentialDecay fun t ↦ (1 - Λ t) • v t := by
  simpa only [sub_smul, one_smul] using hv.sub (superexp_tail.smul hv)

private theorem inner_integral_primitive_smul {v : ℝ → L2₊} (hv : SuperexponentialDecay v) (s : ℝ)
    (f : L2₊) : ⟪∫ t in Ioi s, (1 - Λ t) • v t, f⟫ = ∫ t in Ioi s, (1 - Λ t) * ⟪v t, f⟫ := by
  rw [real_inner_comm, ← integral_inner ((superexp_primitive_smul hv).integrableOn_Ioi s)]
  simp only [real_inner_smul_right, real_inner_comm]

private theorem integrable_primitive_mul_inner {v : ℝ → L2₊} (hv : SuperexponentialDecay v) (s : ℝ)
    (f : L2₊) : Integrable (fun x ↦ (1 - Λ x) * ⟪v x, f⟫) (volume.restrict (Ioi s)) := by
  simpa only [real_inner_smul_left] using
    Integrable.inner_const (𝕜 := ℝ) ((superexp_primitive_smul hv).integrableOn_Ioi s) f

/-- Pairing with `airyPrimitiveSource s` integrates `1 - ∫ₜ^∞ Ai` against the Airy transform on
`(s, ∞)`. -/
theorem inner_airyPrimitiveSource (s : ℝ) (f : L2₊) : ⟪airyPrimitiveSource s, f⟫ =
    ∫ t in Ioi s, (1 - ∫ x in Ioi t, Real.airyAi x) * ⟪tailTranslate Real.airyAi t, f⟫ :=
  inner_integral_primitive_smul superexponentialDecay_airyAi.tailTranslate s f

private theorem hasDerivAt_airyPrimitiveSource (s : ℝ) :
    HasDerivAt airyPrimitiveSource (-((1 - Λ s) • 𝐚 s)) s :=
  (superexp_primitive_smul superexponentialDecay_airyAi.tailTranslate).hasDerivAt_integral_Ioi s

/-- `w = (1 - G_s)⁻¹ ∫ₛ^∞ (1 - Λ(t)) a_t dt`. -/
local notation "wᵣ" => fun s ↦ (1 - airyGram s)⁻¹ʳ (airyPrimitiveSource s)

/-- The value `v(s) = 1 - Λ(s) + ⟪a_s, w⟫`. -/
private def edgeValue (s : ℝ) : ℝ := 1 - Λ s + ⟪𝐚 s, wᵣ s⟫

/-- The number `1 - ∫ₛ^∞ Ai v = 1 - ∫ₛ^∞ (1 - Λ) Ai - ⟪k_s, w⟫`. -/
private def edgeMean (s : ℝ) : ℝ :=
  1 - (∫ t in Ioi s, (1 - Λ t) * Real.airyAi t) - ⟪airySource s, wᵣ s⟫

/-- The vector `∫ₛ^∞ v(t) a'_t dt`, the derivative of `w` in the variable of `L²(0, ∞)`. -/
private def edgeDeriv (s : ℝ) : L2₊ :=
  (∫ t in Ioi s, (1 - Λ t) • 𝐛 t) + gramDeriv s (wᵣ s)

/-- `⟪a'_t, w⟫ = -⟪a_t, ∫ₛ^∞ v a'⟫ - Ai(t) ∫ₛ^∞ Ai v`. -/
private theorem inner_deriv_w (s t : ℝ) :
    ⟪𝐛 t, wᵣ s⟫ = -⟪𝐚 t, edgeDeriv s⟫ - Real.airyAi t * (1 - edgeMean s) := by
  have ha := superexponentialDecay_airyAi.tailTranslate
  have hb := superexponentialDecay_deriv_airyAi.tailTranslate
  have h1 : ⟪𝐛 t, wᵣ s⟫ = ⟪𝐛 t, airyPrimitiveSource s⟫ + ⟪𝐛 t, airyGram s (wᵣ s)⟫ := by
    rw [← inner_add_right, ← resolvent_eq]
  have h2 := inner_deriv_airyGram_add s t (wᵣ s)
  have h3 : ⟪airyPrimitiveSource s, 𝐛 t⟫ + ⟪∫ x in Ioi s, (1 - Λ x) • 𝐛 x, 𝐚 t⟫ =
      -(Real.airyAi t * ∫ x in Ioi s, (1 - Λ x) * Real.airyAi x) := by
    rw [inner_airyPrimitiveSource, inner_integral_primitive_smul hb, ← integral_add
      (integrable_primitive_mul_inner ha s _) (integrable_primitive_mul_inner hb s _),
      ← integral_const_mul, ← integral_neg]
    congr with x
    linear_combination (1 - Λ x) * inner_deriv_add x t
  rw [edgeDeriv, inner_add_right, edgeMean]
  rw [real_inner_comm] at h3
  linear_combination h1 + h2 + h3 - real_inner_comm (𝐚 t) (∫ x in Ioi s, (1 - Λ x) • 𝐛 x)

/-- Integration by parts: pairing `∫ₛ^∞ v a'` with `f` gives `∫ₛ^∞ v ⟪a', f⟫`, the boundary value
minus `∫ₛ^∞ v' ⟪a, f⟫`. -/
private theorem inner_edgeDeriv (s : ℝ) (f : L2₊) : ⟪edgeDeriv s, f⟫ = -(edgeValue s * ⟪𝐚 s, f⟫) -
    ⟪airySource s, f⟫ - ∫ t in Ioi s, ⟪𝐛 t, wᵣ s⟫ * ⟪𝐚 t, f⟫ := by
  have ha := superexponentialDecay_airyAi.tailTranslate
  have hb := superexponentialDecay_deriv_airyAi.tailTranslate
  set w := wᵣ s
  have hu (t : ℝ) : HasDerivAt (fun t ↦ 1 - Λ t + ⟪𝐚 t, w⟫) (Real.airyAi t + ⟪𝐛 t, w⟫) t := by
    simpa using ((superexponentialDecay_airyAi.hasDerivAt_integral_Ioi t).const_sub 1).fun_add
      (hasDerivAt_inner_airyAi w t)
  have hv := hasDerivAt_inner_airyAi f
  have i1 := integrable_airyAi_mul_inner (memLp_tailTranslate_airyAi s) f
  have i2 := integrable_inner_mul_inner (memLp_deriv s) (memLp_tailTranslate_airyAi s) w f
  have i3 := integrable_primitive_mul_inner hb s f
  have i4 := integrable_inner_mul_inner (memLp_tailTranslate_airyAi s) (memLp_deriv s) w f
  have h0 (f : L2₊) := tendsto_inner ha.tendsto_zero f
  have h := integral_Ioi_mul_deriv_eq_deriv_mul (fun t _ ↦ hu t) (fun t _ ↦ hv t)
    (by simpa only [IntegrableOn, Pi.mul_def, add_mul] using i3.fun_add i4)
    (by simpa only [IntegrableOn, Pi.mul_def, add_mul] using i1.fun_add i2)
    ((hu s).continuousAt.mul (hv s).continuousAt).continuousWithinAt
    (((superexp_tail.tendsto_zero.const_sub 1).add (h0 w)).mul (h0 f))
  simp only [add_mul, Pi.mul_apply] at h
  rw [integral_add i3 i4, integral_add i1 i2, ← inner_integral_primitive_smul hb,
    ← inner_gramDeriv, ← inner_airySource] at h
  rw [edgeDeriv, inner_add_left, edgeValue, real_inner_comm f (gramDeriv s _)]
  linear_combination h

/-- The resolvent identity `∫ₛ^∞ v a' = -(v(s) ψ + (1 - ∫ₛ^∞ Ai v) φ)`. -/
private theorem edgeDeriv_eq (s : ℝ) : edgeDeriv s = -(edgeValue s • (1 - airyGram s)⁻¹ʳ (𝐚 s) +
    edgeMean s • (1 - airyGram s)⁻¹ʳ (airySource s)) := by
  have hG : edgeDeriv s - airyGram s (edgeDeriv s) =
      -(edgeValue s • 𝐚 s + edgeMean s • airySource s) := by
    refine ext_inner_right ℝ fun f ↦ ?_
    have h : ∫ t in Ioi s, ⟪𝐛 t, wᵣ s⟫ * ⟪𝐚 t, f⟫ =
        -⟪airyGram s (edgeDeriv s), f⟫ - (1 - edgeMean s) * ⟪airySource s, f⟫ := by
      have i1 := (integrable_inner_mul_inner (memLp_tailTranslate_airyAi s)
        (memLp_tailTranslate_airyAi s) (edgeDeriv s) f).const_mul (-1)
      have i2 := (integrable_airyAi_mul_inner (memLp_tailTranslate_airyAi s) f).const_mul
        (1 - edgeMean s)
      rw [real_inner_comm, inner_airyGram, inner_airySource, ← neg_one_mul, ← integral_const_mul,
        ← integral_const_mul, ← integral_sub i1 i2]
      congr with t
      rw [inner_deriv_w]
      ring
    rw [inner_sub_left, inner_edgeDeriv, h, inner_neg_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left]
    ring
  have h := congrArg ⇑(1 - airyGram s)⁻¹ʳ hG
  have h1 : (1 - airyGram s)⁻¹ʳ (edgeDeriv s - airyGram s (edgeDeriv s)) = edgeDeriv s := by
    simpa only [mul_apply_eq_comp, sub_apply, one_apply_eq_self] using
      congr($(Ring.inverse_mul_cancel _ (isUnit_one_sub_airyGram s)) (edgeDeriv s))
  rw [← h1, h]
  simp only [map_neg, map_add, map_smul]

private theorem hasDerivAt_w (s : ℝ) : HasDerivAt wᵣ (-edgeValue s • ψᵣ s) s := by
  refine (hasDerivAt_resolvent (hasDerivAt_airyPrimitiveSource s)).congr_deriv ?_
  rw [edgeValue, map_neg, map_smul]
  module

/-- `v(s)' = q(s) (1 - ∫ₛ^∞ Ai v)`. -/
private theorem hasDerivAt_edgeValue (s : ℝ) :
    HasDerivAt edgeValue (hastingsMcLeod s * edgeMean s) s := by
  refine (((superexponentialDecay_airyAi.hasDerivAt_integral_Ioi s).const_sub 1).add
    (HasDerivAt.inner ℝ (hasDerivAt_tailTranslate_airyAi s) (hasDerivAt_w s))).congr_deriv ?_
  have hq : hastingsMcLeod s = Real.airyAi s + ⟪𝐚 s, φᵣ s⟫ := rfl
  rw [real_inner_smul_right, inner_deriv_w s s, edgeDeriv_eq, inner_neg_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right]
  linear_combination -edgeMean s * hq

/-- `(1 - ∫ₛ^∞ Ai v)' = q(s) v(s)`. -/
private theorem hasDerivAt_edgeMean (s : ℝ) :
    HasDerivAt edgeMean (hastingsMcLeod s * edgeValue s) s := by
  have h1 : HasDerivAt (fun s ↦ ∫ t in Ioi s, (1 - Λ t) * Real.airyAi t)
      (-((1 - Λ s) * Real.airyAi s)) s :=
    (superexp_primitive_smul superexponentialDecay_airyAi).hasDerivAt_integral_Ioi s
  refine ((h1.const_sub 1).sub (HasDerivAt.inner ℝ (hasDerivAt_airySource s)
    (hasDerivAt_w s))).congr_deriv ?_
  rw [real_inner_smul_right, inner_neg_left, real_inner_smul_left]
  have hv : edgeValue s = 1 - Λ s + ⟪𝐚 s, wᵣ s⟫ := rfl
  linear_combination -edgeValue s * hastingsMcLeod_eq s - Real.airyAi s * hv

private theorem tendsto_w : Tendsto wᵣ atTop (𝓝 0) := by
  have h0 : Tendsto airyPrimitiveSource atTop (𝓝 0) := tendsto_integral_Ioi_zero tendsto_id
  simpa using tendsto_resolvent.smul h0

private theorem tendsto_edgeValue : Tendsto edgeValue atTop (𝓝 1) := by
  unfold edgeValue
  simpa using (superexp_tail.tendsto_zero.const_sub 1).add
    (superexponentialDecay_airyAi.tailTranslate.tendsto_zero.inner (𝕜 := ℝ) tendsto_w)

private theorem tendsto_edgeMean : Tendsto edgeMean atTop (𝓝 1) := by
  have h0 : Tendsto airySource atTop (𝓝 0) := tendsto_integral_Ioi_zero tendsto_id
  have h1 : Tendsto (fun s ↦ ∫ t in Ioi s, (1 - Λ t) * Real.airyAi t) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  unfold edgeMean
  simpa using (h1.const_sub 1).sub (h0.inner (𝕜 := ℝ) tendsto_w)

/-- The integral `∫ₛ^∞ q(x) dx` of the Hastings–McLeod function has derivative `-q(s)`. -/
theorem hasDerivAt_integral_hastingsMcLeod (s : ℝ) :
    HasDerivAt (fun s ↦ ∫ x in Ioi s, hastingsMcLeod x) (-hastingsMcLeod s) s :=
  superexponentialDecay_hastingsMcLeod.hasDerivAt_integral_Ioi s

private theorem edgeValue_eq_and_edgeMean_eq (s : ℝ) :
    edgeValue s = Real.exp (-∫ x in Ioi s, hastingsMcLeod x) ∧
      edgeMean s = Real.exp (-∫ x in Ioi s, hastingsMcLeod x) := by
  have hq := hasDerivAt_integral_hastingsMcLeod
  have hq0 := superexponentialDecay_hastingsMcLeod.integral_Ioi.tendsto_zero
  -- `(x + y) exp(∫ q)` and `(x - y) exp(-∫ q)` are constant for the system `x' = q y`, `y' = q x`.
  have hconst {f : ℝ → ℝ} {c : ℝ} (hd : ∀ s, HasDerivAt f 0 s) (hl : Tendsto f atTop (𝓝 c)) :
      f s = c :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun t ↦ is_const_of_hasDerivAt_zero hd s t) hl
  have hl1 := (tendsto_edgeValue.add tendsto_edgeMean).mul
    ((Real.continuous_exp.tendsto 0).comp hq0)
  have hl2 := (tendsto_edgeValue.sub tendsto_edgeMean).mul
    ((Real.continuous_exp.tendsto (-0)).comp hq0.neg)
  rw [one_add_one_eq_two, Real.exp_zero, mul_one] at hl1
  rw [sub_self, zero_mul] at hl2
  have h1 : (edgeValue s + edgeMean s) * Real.exp (∫ x in Ioi s, hastingsMcLeod x) = 2 :=
    hconst (fun s ↦ (((hasDerivAt_edgeValue s).add (hasDerivAt_edgeMean s)).mul
      (hq s).exp).congr_deriv (by simp only [Pi.add_apply]; ring)) hl1
  have h2 : (edgeValue s - edgeMean s) * Real.exp (-∫ x in Ioi s, hastingsMcLeod x) = 0 :=
    hconst (fun s ↦ (((hasDerivAt_edgeValue s).sub (hasDerivAt_edgeMean s)).mul
      (hq s).neg.exp).congr_deriv (by simp only [Pi.sub_apply, Pi.neg_apply]; ring)) hl2
  have h2' : edgeValue s = edgeMean s :=
    sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right (Real.exp_ne_zero _))
  rw [← h2'] at h1 ⊢
  rw [and_self, Real.exp_neg]
  exact eq_inv_of_mul_eq_one_left (by linarith)

/-- **The integral of the Hastings–McLeod function**: `exp(-∫ₛ^∞ q(x) dx)` is the value at `s` of
`v(t) = 1 - Λ(t) + ⟪a_t, (1 - G_s)⁻¹ ∫ₛ^∞ (1 - Λ(x)) a_x dx⟫`, where `Λ(t) = ∫ₜ^∞ Ai(x) dx`. This
formula extends the resolvent of the Airy kernel on `L²(s, ∞)` to the function `1 - Λ`, which is not
in `L²(s, ∞)`. -/
theorem exp_neg_integral_hastingsMcLeod_eq_add_inner (s : ℝ) :
    Real.exp (-∫ x in Ioi s, hastingsMcLeod x) = 1 - (∫ x in Ioi s, Real.airyAi x) +
      ⟪tailTranslate Real.airyAi s, (1 - airyGram s)⁻¹ʳ (airyPrimitiveSource s)⟫ :=
  (edgeValue_eq_and_edgeMean_eq s).1.symm

/-- **The integral of the Hastings–McLeod function**: `exp(-∫ₛ^∞ q(x) dx) = 1 - ∫ₛ^∞ Ai(t) v(t) dt`,
for the function `v` of `TauCeti.exp_neg_integral_hastingsMcLeod_eq_add_inner`. -/
theorem exp_neg_integral_hastingsMcLeod_eq_sub_inner (s : ℝ) :
    Real.exp (-∫ x in Ioi s, hastingsMcLeod x) =
      1 - (∫ t in Ioi s, (1 - ∫ x in Ioi t, Real.airyAi x) * Real.airyAi t) -
        ⟪airySource s, (1 - airyGram s)⁻¹ʳ (airyPrimitiveSource s)⟫ :=
  (edgeValue_eq_and_edgeMean_eq s).2.symm

end TauCeti
