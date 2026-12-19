/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import TauCeti.Analysis.ODE.CenterEquation.ExponentialRemainder
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Asymptotics.Lemmas

/-!
# Fold bounds for a trajectory on or near a center graph

Let `μ` be a gradient-like trajectory in a fixed chart `E` around a degenerate critical point `0`,
written `ι μ' + A μ + n(μ) = 0` with a linear part `A` and a nonlinearity `n` vanishing to second
order at `0`. Suppose that the linearization has a one-dimensional kernel along which a continuous
linear functional `ℓ` measures the *center amplitude*: `ℓ ∘ A = 0`. A *center graph* is a curve
`g : ℝ → E` through `g(0) = 0` with `ℓ (ι (g b)) = b`, such as `g(b) = b e + h(b)` for a kernel
vector `e` with `ℓ (ι e) = 1` and a transverse correction `h` vanishing to second order.

This file shows that a trajectory lying on a center graph, converging to the critical point and
not eventually equal to it, satisfies the **fold bounds**

`‖μ(s)‖ ≍ s⁻¹`, `‖μ'(s)‖ ≍ s⁻²`, `‖μ''(s)‖ ≍ s⁻³` as `s → +∞`,

provided the *fold coefficient* `κ = ℓ (D²n(0)(e, e)) / 2` is positive, where `e = g'(0)`. For
`n(x) = Q(x, x) + O(‖x‖³)` this is the projected quadratic coefficient `ℓ (Q(e, e))`. These are
the two-sided polynomial decay rates of a nonconstant trajectory approaching a birth-death
critical point; the bounds on `μ'` and `μ''` are the hypotheses of the degenerate tail weight
`TauCeti.tailWeight` (in `TauCeti.Analysis.ODE.CenterEquation.TailWeight`).

The argument has three steps.

* **Fold bounds from the amplitude.** If the amplitude `β` solves the scalar center equation
  `β' = -κ β² + o(β²)` (`TauCeti.IsCenterEquationSolution`), then `g ∘ β =Θ s⁻¹`
  (`TauCeti.IsCenterEquationSolution.isTheta_comp`) and its derivative `β' • g'(β) =Θ s⁻²`
  (`TauCeti.IsCenterEquationSolution.isTheta_smul_comp`). If moreover `β' = f(β)` is
  autonomous, the second derivative `(f'(β) f(β)) • g'(β) + f(β)² • g''(β)` is `Θ(s⁻³)`
  (`TauCeti.IsCenterEquationSolution.isTheta_smul_comp_add_smul_comp`).
* **The reduced vector field.** The amplitude of a trajectory on the center graph solves
  `β' = f(β)` with `f(b) = -ℓ (n (g b))` (`TauCeti.hasDerivAt_centerAmplitude`), and this `f`
  satisfies `f(0) = f'(0) = 0`, `f''(0) = -ℓ (D²n(0)(e, e))`.
  So the amplitude solves the center equation with fold coefficient `κ = ℓ (D²n(0)(e, e)) / 2`
  (`TauCeti.isCenterEquationSolution_centerAmplitude`).
* **The fold bounds** (`TauCeti.isTheta_of_centerGraph`) combine the two.

On the center graph, a trajectory whose amplitude is eventually zero is eventually the critical
point itself, so the nonvanishing hypothesis is exactly that of a nonzero center amplitude.

A general trajectory converging to the critical point need not lie on a center graph. In center
manifold theory it approaches one exponentially fast instead (Carr, Chapter 2):
`μ = g(ℓ (ι μ)) + z` with `z`, `z'` and `z''` all `O(e^{-c s})` for some `c > 0`. Such a
trajectory can approach the critical point along a transverse stable direction and decay
exponentially. The file shows that this is the only alternative to the fold bounds
(`TauCeti.isBigO_exp_or_isTheta_of_centerGraph_add`): either `μ`, `μ'` and `μ''` are all
`O(e^{-c s})`, or the fold bounds hold. The amplitude `β = ℓ (ι μ)` now
solves `β' = f(β) + O(e^{-c s})`, since `n` is Lipschitz near `0`, and the scalar dichotomy for
such equations (`TauCeti.isBigO_exp_or_isCenterEquationSolution`) separates the two cases. In the
polynomial case the second derivative is `β'' = f'(β) β' + O(e^{-c s})`, which is why `N = Dn` is
assumed strictly differentiable at `0`, as it is when `n` is `C²` near `0`.

## Main results

* `TauCeti.isCenterEquationSolution_centerAmplitude`: the amplitude of a trajectory on a center
  graph solves the center equation.
* `TauCeti.isTheta_of_centerGraph`: the fold bounds for a trajectory on a center graph.
* `TauCeti.isBigO_exp_or_isTheta_of_centerGraph_add`: a trajectory approaching a center graph
  exponentially in `C²` either decays exponentially or satisfies the fold bounds.

## References

* J. Carr, *Applications of Centre Manifold Theory*, Springer, 1981, Chapter 2: the reduced
  equation on a center manifold, and the exponential approach of solutions to it.
-/

public section

open Filter Topology Asymptotics

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Fold bounds from the center amplitude -/

namespace IsCenterEquationSolution

variable {κ : ℝ} {β β' : ℝ → ℝ} {g g' g'' : ℝ → E}

/-- **The fold bound `‖g(β(s))‖ ≍ s⁻¹`.** Let `κ > 0`, let `β` solve the center equation and not
be eventually zero, and let `g` be a curve with `g(0) = 0` and a nonzero velocity `v` at `0`. Then
`g ∘ β =Θ s⁻¹` at `+∞`. -/
theorem isTheta_comp (h : IsCenterEquationSolution κ β β') (hκ : 0 < κ) (hne : ¬β =ᶠ[atTop] 0)
    {v : E} (hg : HasDerivAt g v 0) (hv : v ≠ 0) (hg₀ : g 0 = 0) :
    (fun s ↦ g (β s)) =Θ[atTop] fun s ↦ s⁻¹ := by
  have hpair : Tendsto (fun s ↦ (β s, (0 : ℝ))) atTop (𝓝 0 ×ˢ pure 0) :=
    h.tendsto.prodMk (tendsto_pure.2 (Eventually.of_forall fun _ ↦ rfl))
  have hgβ : (fun s ↦ g (β s)) =Θ[atTop] β := by
    simpa [Function.comp_def, hg₀] using (hg.isTheta_sub hv).comp_tendsto hpair
  exact hgβ.trans (h.isTheta hκ hne)

/-- **The fold bound `‖β'(s) g'(β(s))‖ ≍ s⁻²`.** Let `κ > 0` and let `β` solve the center
equation with derivative `β'`, not eventually zero. If `g'` is continuous at `0` with
`g'(0) ≠ 0`, then `β' • g'(β) =Θ (s²)⁻¹` at `+∞`. When `g'` is the derivative of `g` near `0`,
this is the derivative of `g ∘ β` (`HasDerivAt.scomp`). -/
theorem isTheta_smul_comp (h : IsCenterEquationSolution κ β β') (hκ : 0 < κ)
    (hne : ¬β =ᶠ[atTop] 0) (hg' : ContinuousAt g' 0) (hv : g' 0 ≠ 0) :
    (fun s ↦ β' s • g' (β s)) =Θ[atTop] fun s ↦ (s ^ 2)⁻¹ :=
  ((hg'.tendsto.comp h.tendsto).isTheta_smul hv).trans (h.isTheta_deriv hκ hne)

variable {f f' : ℝ → ℝ}

/-- **The fold bound `‖(g ∘ β)''(s)‖ ≍ s⁻³`.** Let `κ > 0` and let `β` solve the autonomous center
equation `β' = f(β)`, not eventually zero, where `f'(0) = 0` and `f''(0) = -2κ`. If `g'` is
continuous at `0` with `g'(0) ≠ 0` and `g''` is bounded near `0`, then
`(f'(β) f(β)) • g'(β) + f(β)² • g''(β) =Θ (s³)⁻¹` at `+∞`. When `f'`, `g'` and `g''` are the
derivatives of `f`, `g` and `g'` near `0`, this is the second derivative of `g ∘ β`. -/
theorem isTheta_smul_comp_add_smul_comp (h : IsCenterEquationSolution κ β fun s ↦ f (β s))
    (hκ : 0 < κ) (hne : ¬β =ᶠ[atTop] 0) (hf'₀ : f' 0 = 0) (hf' : HasDerivAt f' (-(2 * κ)) 0)
    (hg' : ContinuousAt g' 0) (hv : g' 0 ≠ 0) (hg'' : g'' =O[𝓝 0] fun _ ↦ (1 : ℝ)) :
    (fun s ↦ (f' (β s) * f (β s)) • g' (β s) + f (β s) ^ 2 • g'' (β s)) =Θ[atTop]
      fun s ↦ (s ^ 3)⁻¹ := by
  -- The first term carries the rate `s⁻³` of `β''`; the second is `O(s⁻⁴)`.
  have h₁ : (fun s ↦ (f' (β s) * f (β s)) • g' (β s)) =Θ[atTop] fun s ↦ (s ^ 3)⁻¹ :=
    ((hg'.tendsto.comp h.tendsto).isTheta_smul hv).trans
      (h.isTheta_comp_mul_comp hκ hne hf'₀ hf')
  have h₂ : (fun s ↦ f (β s) ^ 2 • g'' (β s)) =o[atTop] fun s ↦ (s ^ 3)⁻¹ := by
    have hsq : (fun s ↦ f (β s) ^ 2) =O[atTop] fun s : ℝ ↦ ((s ^ 2)⁻¹) ^ 2 :=
      ((h.isTheta_deriv hκ hne).pow 2).isBigO
    have hrate : (fun s : ℝ ↦ ((s ^ 2)⁻¹) ^ 2) =o[atTop] fun s ↦ (s ^ 3)⁻¹ := by
      refine ((isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) (by norm_num : 3 < 4)).inv_rev
        (Eventually.of_forall fun s hs ↦ by simpa using hs)).congr'
        (Eventually.of_forall fun s ↦ by ring) EventuallyEq.rfl
    have hb : (fun s ↦ g'' (β s)) =O[atTop] fun _ ↦ (1 : ℝ) := hg''.comp_tendsto h.tendsto
    exact (hsq.smul hb).trans_isLittleO (by simpa using hrate)
  exact h₁.add_isLittleO h₂

end IsCenterEquationSolution

/-! ### The reduced vector field on a center graph -/

section ReducedVectorField

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : E → F} {N : E → E →L[ℝ] F} {D : E →L[ℝ] E →L[ℝ] F} {ℓ : F →L[ℝ] ℝ}
  {g g' g'' : ℝ → E}

/-- **The reduced vector field is differentiable.** If `n` has derivative `N x` near `0` and the
curve `g` through `g(0) = 0` has derivative `g' b` near `0`, then the reduced vector field
`b ↦ -ℓ (n (g b))` has derivative `-ℓ (N (g b) (g' b))` near `0`. -/
private theorem hasDerivAt_neg_clm_comp_comp (hn : ∀ᶠ x in 𝓝 0, HasFDerivAt n (N x) x)
    (hg : ∀ᶠ b in 𝓝 0, HasDerivAt g (g' b) b) (hg₀ : g 0 = 0) :
    ∀ᶠ b in 𝓝 0, HasDerivAt (fun b ↦ -ℓ (n (g b))) (-ℓ (N (g b) (g' b))) b := by
  have hcont : Tendsto g (𝓝 0) (𝓝 0) := by
    simpa [hg₀] using hg.self_of_nhds.continuousAt.tendsto
  filter_upwards [hg, hcont.eventually hn] with b hgb hnb
  exact HasDerivAt.neg (ℓ.hasFDerivAt.comp_hasDerivAt b (hnb.comp_hasDerivAt b hgb))

/-- **The fold coefficient of the reduced vector field.** If `N` vanishes at `0` and has
derivative `D` there, and `g'` has derivative `g'' 0` at `0`, then the derivative
`b ↦ -ℓ (N (g b) (g' b))` of the reduced vector field has derivative `-ℓ (D (g' 0) (g' 0))`
at `0`, written as `-(2 * κ)` with `κ = ℓ (D (g' 0) (g' 0)) / 2`. With `N = Dn` and
`D = D²n(0)`, the reduced vector field `f` thus has `f''(0) = -2κ` for the fold coefficient
`κ = ℓ (D²n(0)(e, e)) / 2`, `e = g'(0)`. -/
private theorem hasDerivAt_neg_clm_comp_apply_comp (hN₀ : N 0 = 0) (hN : HasFDerivAt N D 0)
    (hg : HasDerivAt g (g' 0) 0) (hg' : HasDerivAt g' (g'' 0) 0) (hg₀ : g 0 = 0) :
    HasDerivAt (fun b ↦ -ℓ (N (g b) (g' b))) (-(2 * (ℓ (D (g' 0) (g' 0)) / 2))) 0 := by
  have hNg : HasDerivAt (fun b ↦ N (g b)) (D (g' 0)) 0 :=
    (hg₀ ▸ hN : HasFDerivAt N D (g 0)).comp_hasDerivAt 0 hg
  have h := ℓ.hasFDerivAt.comp_hasDerivAt 0 (hNg.clm_apply hg')
  rw [hg₀, hN₀, zero_apply, add_zero] at h
  rw [mul_div_cancel₀ _ two_ne_zero]
  exact h.neg

/-- **The amplitude of a trajectory on a center graph solves the reduced equation.** Let
`ι : E →L[ℝ] F` and let `A : E →ₗ[ℝ] F` be a linear map killed by `ℓ`. Let `μ` solve
`ι μ' + A μ + n(μ) = 0` near `+∞` and lie on the center graph `g`, `μ(s) = g(β(s))`, where
`ℓ (ι (g b)) = b` near `0` and `β → 0`. Then the amplitude `β` solves `β' = -ℓ (n (g β))` near
`+∞`. -/
theorem hasDerivAt_centerAmplitude {ι : E →L[ℝ] F} {A : E →ₗ[ℝ] F} {μ μ' : ℝ → E} {β : ℝ → ℝ}
    (hA : ∀ x, ℓ (A x) = 0) (hμ : ∀ᶠ s in atTop, HasDerivAt μ (μ' s) s)
    (heq : ∀ᶠ s in atTop, ι (μ' s) + A (μ s) + n (μ s) = 0)
    (hgr : ∀ᶠ s in atTop, μ s = g (β s)) (hℓg : ∀ᶠ b in 𝓝 0, ℓ (ι (g b)) = b)
    (hβ : Tendsto β atTop (𝓝 0)) :
    ∀ᶠ s in atTop, HasDerivAt β (-ℓ (n (g (β s)))) s := by
  -- Eventually `β = ℓ ∘ ι ∘ μ` on a half-line, hence near every point far enough out.
  obtain ⟨a, ha⟩ := eventually_atTop.1 (hgr.and (hβ.eventually hℓg))
  filter_upwards [hμ, heq, hgr, eventually_gt_atTop a] with s hs hes hgs has
  have hloc : β =ᶠ[𝓝 s] fun t ↦ ℓ (ι (μ t)) := by
    filter_upwards [Ioi_mem_nhds has] with t ht
    rw [(ha t ht.le).1, (ha t ht.le).2]
  have hd := (ℓ.hasFDerivAt.comp_hasDerivAt s
    (ι.hasFDerivAt.comp_hasDerivAt s hs)).congr_of_eventuallyEq hloc
  convert hd using 1
  have hℓ := congrArg ℓ hes
  rw [map_add, map_add, hA, add_zero, map_zero] at hℓ
  rw [← hgs]
  linarith

/-- A curve `g` with `ℓ (ι (g b)) = b` near `0` has velocity `g'(0)` with `ℓ (ι (g'(0))) = 1`;
in particular `g'(0) ≠ 0`. -/
private theorem clm_apply_clm_apply_eq_one_of_hasDerivAt {ι : E →L[ℝ] F}
    (hg : HasDerivAt g (g' 0) 0) (hℓg : ∀ᶠ b in 𝓝 0, ℓ (ι (g b)) = b) : ℓ (ι (g' 0)) = 1 :=
  (ℓ.hasFDerivAt.comp_hasDerivAt 0 (ι.hasFDerivAt.comp_hasDerivAt 0 hg)).unique
    ((hasDerivAt_id 0).congr_of_eventuallyEq hℓg)

/-- **The amplitude of a trajectory on a center graph solves the center equation.** Let
`ι : E →L[ℝ] F`, let `A : E →ₗ[ℝ] F` be killed by `ℓ`, and let `n : E → F` vanish at `0` with
derivative `N x` near `0`, where `N 0 = 0` and `N` has derivative `D` at `0`. Let `g` be a
center graph: `g(0) = 0`, `ℓ (ι (g b)) = b` near `0`, with derivative `g'` near `0` and `g'`
differentiable at `0`. Let `μ` be a trajectory, `ι μ' + A μ + n(μ) = 0` near `+∞`, which lies on
the center graph, `μ = g (ℓ (ι μ))`, and tends to `0`. Then the amplitude `β = ℓ ∘ ι ∘ μ` solves
the scalar center equation `β' = -κ β² + o(β²)` with derivative `β' = -ℓ (n (g β))` and fold
coefficient `κ = ℓ (D (g' 0) (g' 0)) / 2`. -/
theorem isCenterEquationSolution_centerAmplitude {ι : E →L[ℝ] F} {A : E →ₗ[ℝ] F} {μ μ' : ℝ → E}
    {w : E} (hn : ∀ᶠ x in 𝓝 0, HasFDerivAt n (N x) x) (hn₀ : n 0 = 0) (hN₀ : N 0 = 0)
    (hN : HasFDerivAt N D 0) (hg : ∀ᶠ b in 𝓝 0, HasDerivAt g (g' b) b)
    (hg' : HasDerivAt g' w 0) (hg₀ : g 0 = 0) (hℓg : ∀ᶠ b in 𝓝 0, ℓ (ι (g b)) = b)
    (hA : ∀ x, ℓ (A x) = 0) (hμ : ∀ᶠ s in atTop, HasDerivAt μ (μ' s) s)
    (heq : ∀ᶠ s in atTop, ι (μ' s) + A (μ s) + n (μ s) = 0)
    (hgr : ∀ᶠ s in atTop, μ s = g (ℓ (ι (μ s)))) (hlim : Tendsto μ atTop (𝓝 0)) :
    IsCenterEquationSolution (ℓ (D (g' 0) (g' 0)) / 2) (fun s ↦ ℓ (ι (μ s)))
      fun s ↦ -ℓ (n (g (ℓ (ι (μ s))))) := by
  have hβ : Tendsto (fun s ↦ ℓ (ι (μ s))) atTop (𝓝 0) :=
    ((ℓ.continuous.comp ι.continuous).tendsto' 0 0 (by simp)).comp hlim
  exact isCenterEquationSolution_comp (hasDerivAt_neg_clm_comp_comp hn hg hg₀)
    (by simp [hg₀, hn₀]) (by simp [hg₀, hN₀])
    (hasDerivAt_neg_clm_comp_apply_comp (g'' := fun _ ↦ w) hN₀ hN hg.self_of_nhds hg' hg₀)
    (hasDerivAt_centerAmplitude hA hμ heq hgr hℓg hβ) hβ

/-- **The fold bounds.** Let `ι : E →L[ℝ] F`, let `A : E →ₗ[ℝ] F` be killed by `ℓ`, and let
`n : E → F` vanish at `0` with derivative `N x` near `0`, where `N 0 = 0` and `N` has derivative
`D` at `0`. Let `g` be a twice-differentiable center graph: `g(0) = 0`, `ℓ (ι (g b)) = b` near
`0`, with derivatives `g'` and `g''` near `0` and `g''` bounded near `0`, and suppose that
`ℓ (D (g' 0) (g' 0))`, twice the fold coefficient `κ`, is positive.

Let `μ` be a trajectory, `ι μ' + A μ + n(μ) = 0` near `+∞`, with derivatives `μ'` and `μ''` near
`+∞`, which lies on the center graph, `μ = g (ℓ (ι μ))`, tends to `0` and is not eventually `0`.
Then `μ =Θ s⁻¹`, `μ' =Θ (s²)⁻¹` and `μ'' =Θ (s³)⁻¹` at `+∞`. -/
theorem isTheta_of_centerGraph {ι : E →L[ℝ] F} {A : E →ₗ[ℝ] F} {μ μ' μ'' : ℝ → E}
    (hn : ∀ᶠ x in 𝓝 0, HasFDerivAt n (N x) x) (hn₀ : n 0 = 0) (hN₀ : N 0 = 0)
    (hN : HasFDerivAt N D 0) (hg : ∀ᶠ b in 𝓝 0, HasDerivAt g (g' b) b)
    (hg' : ∀ᶠ b in 𝓝 0, HasDerivAt g' (g'' b) b) (hg'' : g'' =O[𝓝 0] fun _ ↦ (1 : ℝ))
    (hg₀ : g 0 = 0) (hℓg : ∀ᶠ b in 𝓝 0, ℓ (ι (g b)) = b) (hκ : 0 < ℓ (D (g' 0) (g' 0)))
    (hA : ∀ x, ℓ (A x) = 0) (hμ : ∀ᶠ s in atTop, HasDerivAt μ (μ' s) s)
    (hμ' : ∀ᶠ s in atTop, HasDerivAt μ' (μ'' s) s)
    (heq : ∀ᶠ s in atTop, ι (μ' s) + A (μ s) + n (μ s) = 0)
    (hgr : ∀ᶠ s in atTop, μ s = g (ℓ (ι (μ s)))) (hlim : Tendsto μ atTop (𝓝 0))
    (hne : ¬μ =ᶠ[atTop] 0) :
    μ =Θ[atTop] (fun s ↦ s⁻¹) ∧ μ' =Θ[atTop] (fun s ↦ (s ^ 2)⁻¹) ∧
      μ'' =Θ[atTop] fun s ↦ (s ^ 3)⁻¹ := by
  -- The amplitude `β = ℓ ∘ ι ∘ μ` solves the autonomous center equation `β' = f(β)`.
  have hsol := isCenterEquationSolution_centerAmplitude hn hn₀ hN₀ hN hg hg'.self_of_nhds hg₀
    hℓg hA hμ heq hgr hlim
  set β : ℝ → ℝ := fun s ↦ ℓ (ι (μ s))
  set f : ℝ → ℝ := fun b ↦ -ℓ (n (g b)) with hfdef
  set f' : ℝ → ℝ := fun b ↦ -ℓ (N (g b) (g' b)) with hf'def
  have hβ : Tendsto β atTop (𝓝 0) := hsol.tendsto
  have hne' : ¬β =ᶠ[atTop] 0 := fun h0 ↦ hne <| by
    filter_upwards [hgr, h0] with s hs h0s
    have h0s' : ℓ (ι (μ s)) = 0 := by simpa [β] using h0s
    rw [hs, h0s', hg₀, Pi.zero_apply]
  have hβd : ∀ᶠ s in atTop, HasDerivAt β (f (β s)) s := hsol.hasDerivAt
  have hf := hasDerivAt_neg_clm_comp_comp hn hg hg₀ (ℓ := ℓ)
  have hf'' : HasDerivAt f' (-(2 * (ℓ (D (g' 0) (g' 0)) / 2))) 0 :=
    hasDerivAt_neg_clm_comp_apply_comp hN₀ hN hg.self_of_nhds hg'.self_of_nhds hg₀
  have hκ' : 0 < ℓ (D (g' 0) (g' 0)) / 2 := half_pos hκ
  have hv : g' 0 ≠ 0 := fun h0 ↦ by
    simpa [h0] using clm_apply_clm_apply_eq_one_of_hasDerivAt hg.self_of_nhds hℓg
  have hg'c : ContinuousAt g' 0 := hg'.self_of_nhds.continuousAt
  -- Far out, `μ = g ∘ β` on a half-line, so `μ'` and `μ''` are the derivatives of `g ∘ β`.
  obtain ⟨a, ha⟩ := eventually_atTop.1 <| hgr.and <| hμ.and <| hμ'.and <| hβd.and <|
    (hβ.eventually hg).and <| (hβ.eventually hg').and (hβ.eventually hf)
  have hμ'eq : ∀ t > a, μ' t = f (β t) • g' (β t) := fun t ht ↦ by
    obtain ⟨-, hμt, -, hβt, hgt, -⟩ := ha t ht.le
    refine hμt.unique ((hgt.scomp t hβt).congr_of_eventuallyEq ?_)
    filter_upwards [Ioi_mem_nhds ht] with u hu using (ha u hu.le).1
  have hμ''eq : ∀ t > a,
      μ'' t = (f' (β t) * f (β t)) • g' (β t) + f (β t) ^ 2 • g'' (β t) := fun t ht ↦ by
    obtain ⟨-, -, hμ't, hβt, -, hg't, hft⟩ := ha t ht.le
    refine hμ't.unique (((hft.comp t hβt).smul (hg't.scomp t hβt)).congr_of_eventuallyEq ?_)
      |>.trans ?_
    · filter_upwards [Ioi_mem_nhds ht] with u hu using hμ'eq u hu
    · simp only [Function.comp_apply, hfdef, hf'def]
      module
  have e₀ : μ =ᶠ[atTop] fun t ↦ g (β t) :=
    (eventually_gt_atTop a).mono fun t ht ↦ (ha t ht.le).1
  have e₁ : μ' =ᶠ[atTop] fun t ↦ f (β t) • g' (β t) := (eventually_gt_atTop a).mono hμ'eq
  have e₂ : μ'' =ᶠ[atTop]
      fun t ↦ (f' (β t) * f (β t)) • g' (β t) + f (β t) ^ 2 • g'' (β t) :=
    (eventually_gt_atTop a).mono hμ''eq
  refine ⟨e₀.trans_isTheta (hsol.isTheta_comp hκ' hne' hg.self_of_nhds hv hg₀),
    e₁.trans_isTheta (hsol.isTheta_smul_comp hκ' hne' hg'c hv),
    e₂.trans_isTheta (hsol.isTheta_smul_comp_add_smul_comp hκ' hne' ?_ hf'' hg'c hv hg'')⟩
  simp [f', hg₀, hN₀]

/-! ### Trajectories approaching a center graph exponentially -/

/-- `e^{-c s} = o((s ^ k)⁻¹)` at `+∞` for `c > 0`. -/
private theorem isLittleO_exp_inv_pow {c : ℝ} (hc : 0 < c) (k : ℕ) :
    (fun s ↦ Real.exp (-c * s)) =o[atTop] fun s ↦ (s ^ k)⁻¹ :=
  (isLittleO_exp_neg_mul_rpow_atTop hc (-k)).congr' EventuallyEq.rfl
    ((eventually_gt_atTop 0).mono fun s hs ↦ by simp [Real.rpow_neg hs.le, Real.rpow_natCast])

/-- **The amplitude of a trajectory and its derivatives.** If `μ` solves
`ι μ' + A μ + n(μ) = 0` near `+∞` with `ℓ ∘ A = 0`, then `β = ℓ ∘ ι ∘ μ` has derivative
`ℓ (ι μ') = -ℓ (n(μ))`, and that has derivative `ℓ (ι μ'') = -ℓ (N(μ) μ')` once `μ → 0` and `n` has
derivative `N x` near `0`. -/
private theorem centerAmplitude_derivs {ι : E →L[ℝ] F} {A : E →ₗ[ℝ] F} {μ μ' μ'' : ℝ → E}
    (hn : ∀ᶠ x in 𝓝 0, HasFDerivAt n (N x) x) (hA : ∀ x, ℓ (A x) = 0)
    (hμ : ∀ᶠ s in atTop, HasDerivAt μ (μ' s) s) (hμ' : ∀ᶠ s in atTop, HasDerivAt μ' (μ'' s) s)
    (heq : ∀ᶠ s in atTop, ι (μ' s) + A (μ s) + n (μ s) = 0) (hlim : Tendsto μ atTop (𝓝 0)) :
    (∀ᶠ s in atTop, HasDerivAt (fun s ↦ ℓ (ι (μ s))) (ℓ (ι (μ' s))) s) ∧
      (∀ᶠ s in atTop, HasDerivAt (fun s ↦ ℓ (ι (μ' s))) (ℓ (ι (μ'' s))) s) ∧
      (∀ᶠ s in atTop, ℓ (ι (μ' s)) = -ℓ (n (μ s))) ∧
      ∀ᶠ s in atTop, ℓ (ι (μ'' s)) = -ℓ (N (μ s) (μ' s)) := by
  have hd : ∀ {μ μ' : ℝ → E} {s : ℝ}, HasDerivAt μ (μ' s) s →
      HasDerivAt (fun s ↦ ℓ (ι (μ s))) (ℓ (ι (μ' s))) s := fun h ↦
    ℓ.hasFDerivAt.comp_hasDerivAt _ (ι.hasFDerivAt.comp_hasDerivAt _ h)
  have hβ' : ∀ᶠ s in atTop, ℓ (ι (μ' s)) = -ℓ (n (μ s)) := heq.mono fun s hs ↦ by
    have hℓ := congrArg ℓ hs
    rw [map_add, map_add, hA, add_zero, map_zero] at hℓ
    linarith
  refine ⟨hμ.mono fun s ↦ hd, hμ'.mono fun s ↦ hd, hβ', ?_⟩
  -- Far out, `ℓ ∘ ι ∘ μ' = -ℓ ∘ n ∘ μ` on a half-line, so their derivatives agree.
  obtain ⟨a, ha⟩ := eventually_atTop.1 hβ'
  filter_upwards [hμ, hμ', hlim.eventually hn, eventually_gt_atTop a] with s hs hs' hns has
  refine (hd hs').unique (((ℓ.hasFDerivAt.comp_hasDerivAt s (hns.comp_hasDerivAt s hs)).neg
    ).congr_of_eventuallyEq ?_)
  filter_upwards [Ioi_mem_nhds has] with t ht using ha t ht.le

/-- **Derivatives of a curve near a center graph.** If `μ = g ∘ β + z` near `+∞`, then
`μ' = β' • g'(β) + z'` and `μ'' = β'' • g'(β) + β'² • g''(β) + z''` near `+∞`. -/
private theorem eventually_derivs_eq_of_eventuallyEq_add {β β' β'' : ℝ → ℝ}
    {μ μ' μ'' z z' z'' : ℝ → E} (hg : ∀ᶠ b in 𝓝 0, HasDerivAt g (g' b) b)
    (hg' : ∀ᶠ b in 𝓝 0, HasDerivAt g' (g'' b) b) (hβ : ∀ᶠ s in atTop, HasDerivAt β (β' s) s)
    (hβ' : ∀ᶠ s in atTop, HasDerivAt β' (β'' s) s) (hβlim : Tendsto β atTop (𝓝 0))
    (hμ : ∀ᶠ s in atTop, HasDerivAt μ (μ' s) s) (hμ' : ∀ᶠ s in atTop, HasDerivAt μ' (μ'' s) s)
    (hz : ∀ᶠ s in atTop, HasDerivAt z (z' s) s) (hz' : ∀ᶠ s in atTop, HasDerivAt z' (z'' s) s)
    (hμz : ∀ᶠ s in atTop, μ s = g (β s) + z s) :
    (∀ᶠ s in atTop, μ' s = β' s • g' (β s) + z' s) ∧
      ∀ᶠ s in atTop, μ'' s = β'' s • g' (β s) + β' s ^ 2 • g'' (β s) + z'' s := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 <| hμz.and <| hμ.and <| hμ'.and <| hz.and <| hz'.and <|
    hβ.and <| hβ'.and <| (hβlim.eventually hg).and (hβlim.eventually hg')
  have h₁ : ∀ t > a, μ' t = β' t • g' (β t) + z' t := fun t ht ↦ by
    obtain ⟨-, hμt, -, hzt, -, hβt, -, hgt, -⟩ := ha t ht.le
    refine hμt.unique (((hgt.scomp t hβt).add hzt).congr_of_eventuallyEq ?_)
    filter_upwards [Ioi_mem_nhds ht] with u hu using (ha u hu.le).1
  refine ⟨(eventually_gt_atTop a).mono h₁, (eventually_gt_atTop a).mono fun t ht ↦ ?_⟩
  obtain ⟨-, -, hμ't, -, hz't, hβt, hβ't, -, hg't⟩ := ha t ht.le
  refine (hμ't.unique (((hβ't.smul (hg't.scomp t hβt)).add hz't).congr_of_eventuallyEq ?_)).trans
    ?_
  · filter_upwards [Ioi_mem_nhds ht] with u hu using h₁ u hu
  · simp only [Function.comp_apply]
    module

/-- A family of operators that is `O(a)`, applied to a family of vectors that is `O(b)`, is
`O(a b)`. -/
private theorem isBigO_apply {L : ℝ → E →L[ℝ] F} {v : ℝ → E} {a b : ℝ → ℝ}
    (hL : L =O[atTop] a) (hv : v =O[atTop] b) :
    (fun s ↦ L s (v s)) =O[atTop] fun s ↦ a s * b s :=
  isBoundedBilinearMap_apply.isBigO_comp.trans (hL.norm_left.mul hv.norm_left)

/-- **The exponential branch.** If `μ = g ∘ β + z` near `+∞`, where the amplitude `β` and its
derivative `β'` are `O(e^{-c s})`, `β'' = -ℓ (N(μ) μ')` with `N(μ) → 0`, and `z`, `z'`, `z''` are
`O(e^{-c s})`, then so are `μ`, `μ'` and `μ''`. -/
private theorem isBigO_exp_of_isBigO_exp_centerAmplitude {c : ℝ} (hc : 0 < c)
    {β β' β'' : ℝ → ℝ} {μ μ' μ'' z z' z'' : ℝ → E} (hg : HasDerivAt g (g' 0) 0)
    (hg'c : ContinuousAt g' 0) (hg'' : g'' =O[𝓝 0] fun _ ↦ (1 : ℝ)) (hg₀ : g 0 = 0)
    (hN : Tendsto (fun s ↦ N (μ s)) atTop (𝓝 0)) (hβlim : Tendsto β atTop (𝓝 0))
    (hβO : β =O[atTop] fun s ↦ Real.exp (-c * s))
    (hβ'O : β' =O[atTop] fun s ↦ Real.exp (-c * s))
    (hβ'' : ∀ᶠ s in atTop, β'' s = -ℓ (N (μ s) (μ' s)))
    (hμz : ∀ᶠ s in atTop, μ s = g (β s) + z s)
    (hμ'eq : ∀ᶠ s in atTop, μ' s = β' s • g' (β s) + z' s)
    (hμ''eq : ∀ᶠ s in atTop, μ'' s = β'' s • g' (β s) + β' s ^ 2 • g'' (β s) + z'' s)
    (hz₀ : z =O[atTop] fun s ↦ Real.exp (-c * s)) (hz₁ : z' =O[atTop] fun s ↦ Real.exp (-c * s))
    (hz₂ : z'' =O[atTop] fun s ↦ Real.exp (-c * s)) :
    μ =O[atTop] (fun s ↦ Real.exp (-c * s)) ∧ μ' =O[atTop] (fun s ↦ Real.exp (-c * s)) ∧
      μ'' =O[atTop] fun s ↦ Real.exp (-c * s) := by
  have he : Tendsto (fun s ↦ Real.exp (-c * s)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hc))
  have hg'1 : (fun s ↦ g' (β s)) =O[atTop] fun _ ↦ (1 : ℝ) :=
    (hg'c.tendsto.comp hβlim).isBigO_one ℝ
  have h₀ : μ =O[atTop] fun s ↦ Real.exp (-c * s) := by
    have hgβ : (fun s ↦ g (β s)) =O[atTop] β := by
      simpa [hg₀, Function.comp_def] using hg.isBigO_sub.comp_tendsto hβlim
    exact ((hgβ.trans hβO).add hz₀).congr' (hμz.mono fun s hs ↦ hs.symm) EventuallyEq.rfl
  have h₁ : μ' =O[atTop] fun s ↦ Real.exp (-c * s) :=
    (((hβ'O.smul hg'1).congr_right fun s ↦ by simp).add hz₁).congr'
      (hμ'eq.mono fun s hs ↦ hs.symm) EventuallyEq.rfl
  -- `β'' = -ℓ (N(μ) μ') = O(μ')`, since `N(μ) → 0`.
  have hβ''O : β'' =O[atTop] fun s ↦ Real.exp (-c * s) :=
    (((ℓ.isBigO_comp _ _).trans (isBigO_apply (hN.isBigO_one ℝ) h₁)).neg_left.congr'
      (hβ''.mono fun s hs ↦ hs.symm) (Eventually.of_forall fun s ↦ one_mul _))
  -- `β'² g''(β) = O(β')`, since `β' → 0` and `g''` is bounded near `0`.
  have hβ'2 : (fun s ↦ β' s ^ 2 • g'' (β s)) =O[atTop] fun s ↦ Real.exp (-c * s) :=
    (((hβ'O.mul ((hβ'O.trans_tendsto he).isBigO_one ℝ)).smul
      (hg''.comp_tendsto hβlim)).congr' (Eventually.of_forall fun s ↦ by simp [sq])
      (Eventually.of_forall fun s ↦ by simp))
  exact ⟨h₀, h₁, ((((hβ''O.smul hg'1).congr_right fun s ↦ by simp).add hβ'2).add hz₂).congr'
    (hμ''eq.mono fun s hs ↦ hs.symm) EventuallyEq.rfl⟩

/-- **The second derivative of the amplitude.** If `β'' = -ℓ (N(μ) μ')`, where `μ = g ∘ β + z`
and `μ' = β' • g'(β) + z'` near `+∞` with `z`, `z'` both `O(e^{-c s})` and `μ'` bounded, and `N` is
strictly differentiable at `0`, then `β''` is `f'(β) β'` up to `O(e^{-c s})`, where
`f'(b) = -ℓ (N(g b) (g' b))` is the derivative of the reduced vector field. -/
private theorem isBigO_exp_sub_mul_centerAmplitude {c : ℝ} {β β' β'' : ℝ → ℝ} {μ μ' z z' : ℝ → E}
    (hN : HasStrictFDerivAt N D 0) (hlim : Tendsto μ atTop (𝓝 0))
    (hgβ : Tendsto (fun s ↦ g (β s)) atTop (𝓝 0)) (hμ'1 : μ' =O[atTop] fun _ ↦ (1 : ℝ))
    (hβ'' : ∀ᶠ s in atTop, β'' s = -ℓ (N (μ s) (μ' s)))
    (hμz : ∀ᶠ s in atTop, μ s = g (β s) + z s)
    (hμ'eq : ∀ᶠ s in atTop, μ' s = β' s • g' (β s) + z' s)
    (hz₀ : z =O[atTop] fun s ↦ Real.exp (-c * s)) (hz₁ : z' =O[atTop] fun s ↦ Real.exp (-c * s)) :
    (fun s ↦ β'' s - -ℓ (N (g (β s)) (g' (β s))) * β' s) =O[atTop]
      fun s ↦ Real.exp (-c * s) := by
  -- `N(μ) - N(g β) = O(μ - g β) = O(z)`, and `N(g β)` is bounded.
  have hNd : (fun s ↦ N (μ s) - N (g (β s))) =O[atTop] fun s ↦ Real.exp (-c * s) :=
    (hN.isBigO_sub.comp_tendsto (hlim.prodMk_nhds hgβ)).trans
      (hz₀.congr' (hμz.mono fun s hs ↦ by simp [hs]) EventuallyEq.rfl)
  have hN1 : (fun s ↦ N (g (β s))) =O[atTop] fun _ ↦ (1 : ℝ) :=
    ((hN.continuousAt.tendsto.comp hgβ).isBigO_one ℝ)
  -- `β'' - f'(β) β' = -ℓ ((N(μ) - N(g β)) μ' + N(g β) z')`.
  refine ((ℓ.isBigO_comp _ _).trans (((isBigO_apply hNd hμ'1).congr_right fun s ↦ mul_one _).add
    ((isBigO_apply hN1 hz₁).congr_right fun s ↦ one_mul _))).neg_left.congr' ?_ EventuallyEq.rfl
  filter_upwards [hβ'', hμ'eq] with s hs hs'
  rw [hs, hs']
  simp only [map_add, map_smul, sub_apply, map_sub, smul_eq_mul]
  ring

/-- `(s⁴)⁻¹ = o((s³)⁻¹)` at `+∞`, written as `(s²)⁻¹ (s²)⁻¹ = o((s³)⁻¹)`. -/
private theorem isLittleO_inv_sq_mul_inv_sq :
    (fun s : ℝ ↦ (s ^ 2)⁻¹ * (s ^ 2)⁻¹ * 1) =o[atTop] fun s ↦ (s ^ 3)⁻¹ :=
  (((isLittleO_one_iff ℝ).2 tendsto_inv_atTop_zero).mul_isBigO
    (isBigO_refl (fun s : ℝ ↦ (s ^ 3)⁻¹) atTop)).congr' (Eventually.of_forall fun s ↦ by ring)
    (Eventually.of_forall fun s ↦ one_mul _)

/-- **The second derivative of the amplitude in the polynomial branch.** If `β` solves the center
equation with `κ > 0`, is not eventually zero, and `β'' = f'(β) β' + O(e^{-c s})`, where `f'(0) = 0`
and `f''(0) = -2κ`, then `β'' =Θ (s³)⁻¹`. -/
private theorem IsCenterEquationSolution.isTheta_of_isBigO_exp_sub_mul {c κ : ℝ} (hc : 0 < c)
    (hκ : 0 < κ) {β β' β'' f' : ℝ → ℝ} (h : IsCenterEquationSolution κ β β')
    (hne : ¬β =ᶠ[atTop] 0) (hf'₀ : f' 0 = 0) (hf' : HasDerivAt f' (-(2 * κ)) 0)
    (hR : (fun s ↦ β'' s - f' (β s) * β' s) =O[atTop] fun s ↦ Real.exp (-c * s)) :
    β'' =Θ[atTop] fun s ↦ (s ^ 3)⁻¹ := by
  -- `f'(β) ~ -2κ β ~ -2κ (κ s)⁻¹` and `β' ~ -(κ s²)⁻¹`, so `f'(β) β' ~ 2 (κ s³)⁻¹`.
  have hf'eq : f' ~[𝓝 0] fun x ↦ -(2 * κ) * x := by
    simpa [hf'₀, Function.comp_def, mul_comm] using
      hf'.isEquivalent_sub (neg_ne_zero.2 (by positivity))
  have h₁ : (fun s ↦ f' (β s)) ~[atTop] fun s ↦ -(2 * κ) * (κ * s)⁻¹ :=
    (hf'eq.comp_tendsto h.tendsto).trans
      ((IsEquivalent.refl (u := fun _ ↦ -(2 * κ))).mul (h.isEquivalent hκ hne))
  have h₂ : (fun s ↦ f' (β s) * β' s) =Θ[atTop] fun s ↦ (s ^ 3)⁻¹ :=
    (h₁.mul (h.isEquivalent_deriv hκ hne)).isTheta.trans <|
      EventuallyEq.trans_isTheta (f₂ := fun s ↦ 2 * κ⁻¹ * (s ^ 3)⁻¹)
        (.of_forall fun s ↦ by simp only [Pi.mul_apply]; field_simp)
        ((isTheta_const_mul_left (mul_ne_zero two_ne_zero (inv_ne_zero hκ.ne'))).2
          (isTheta_refl _ _))
  have e : β'' =ᶠ[atTop] (fun s ↦ f' (β s) * β' s) + fun s ↦ β'' s - f' (β s) * β' s :=
    .of_forall fun s ↦ by simp
  exact e.trans_isTheta (h₂.add_isLittleO (hR.trans_isLittleO (isLittleO_exp_inv_pow hc 3)))

/-- **The polynomial branch.** If `μ = g ∘ β + z` near `+∞`, where `β` solves the center equation
with `κ > 0` and is not eventually zero, `β'' =Θ (s³)⁻¹`, and `z`, `z'`, `z''` are `O(e^{-c s})`,
then `μ =Θ s⁻¹`, `μ' =Θ (s²)⁻¹` and `μ'' =Θ (s³)⁻¹`. -/
private theorem isTheta_of_isCenterEquationSolution_centerAmplitude {c κ : ℝ} (hc : 0 < c)
    (hκ : 0 < κ) {β β' β'' : ℝ → ℝ} {μ μ' μ'' z z' z'' : ℝ → E} (hg : HasDerivAt g (g' 0) 0)
    (hg'c : ContinuousAt g' 0) (hv : g' 0 ≠ 0) (hg'' : g'' =O[𝓝 0] fun _ ↦ (1 : ℝ))
    (hg₀ : g 0 = 0) (h : IsCenterEquationSolution κ β β') (hne : ¬β =ᶠ[atTop] 0)
    (hβ'' : β'' =Θ[atTop] fun s ↦ (s ^ 3)⁻¹)
    (hμz : ∀ᶠ s in atTop, μ s = g (β s) + z s)
    (hμ'eq : ∀ᶠ s in atTop, μ' s = β' s • g' (β s) + z' s)
    (hμ''eq : ∀ᶠ s in atTop, μ'' s = β'' s • g' (β s) + β' s ^ 2 • g'' (β s) + z'' s)
    (hz₀ : z =O[atTop] fun s ↦ Real.exp (-c * s)) (hz₁ : z' =O[atTop] fun s ↦ Real.exp (-c * s))
    (hz₂ : z'' =O[atTop] fun s ↦ Real.exp (-c * s)) :
    μ =Θ[atTop] (fun s ↦ s⁻¹) ∧ μ' =Θ[atTop] (fun s ↦ (s ^ 2)⁻¹) ∧
      μ'' =Θ[atTop] fun s ↦ (s ^ 3)⁻¹ := by
  have hg'β : Tendsto (fun s ↦ g' (β s)) atTop (𝓝 (g' 0)) := hg'c.tendsto.comp h.tendsto
  have e₀ : μ =ᶠ[atTop] (fun s ↦ g (β s)) + z := hμz
  have e₁ : μ' =ᶠ[atTop] (fun s ↦ β' s • g' (β s)) + z' := hμ'eq
  have e₂ : μ'' =ᶠ[atTop] (fun s ↦ β'' s • g' (β s)) + (fun s ↦ β' s ^ 2 • g'' (β s)) + z'' :=
    hμ''eq
  refine ⟨e₀.trans_isTheta ((h.isTheta_comp hκ hne hg hv hg₀).add_isLittleO
      (hz₀.trans_isLittleO (by simpa using isLittleO_exp_inv_pow hc 1))),
    e₁.trans_isTheta ((h.isTheta_smul_comp hκ hne hg'c hv).add_isLittleO
      (hz₁.trans_isLittleO (isLittleO_exp_inv_pow hc 2))),
    e₂.trans_isTheta ((((hg'β.isTheta_smul hv).trans hβ'').add_isLittleO ?_).add_isLittleO
      (hz₂.trans_isLittleO (isLittleO_exp_inv_pow hc 3)))⟩
  -- `β'² g''(β) = O((s⁴)⁻¹)`, since `β' = O((s²)⁻¹)` and `g''` is bounded near `0`.
  have hβ' := (h.isTheta_deriv hκ hne).isBigO
  exact (((hβ'.mul hβ').smul (hg''.comp_tendsto h.tendsto)).congr'
    (Eventually.of_forall fun s ↦ by simp [sq]) EventuallyEq.rfl).trans_isLittleO
    isLittleO_inv_sq_mul_inv_sq

/-- **The forcing of the amplitude.** If `μ = g ∘ β + z` near `+∞` with `z = O(e^{-c s})`, where
`μ` and `g ∘ β` tend to `0`, and `n` has derivative `N x` near `0` with `N` continuous at `0`, then
`ℓ (n(g β)) - ℓ (n(μ)) = O(e^{-c s})`. -/
private theorem isBigO_exp_sub_clm_comp {c : ℝ} {β : ℝ → ℝ} {μ z : ℝ → E}
    (hn : ∀ᶠ x in 𝓝 0, HasFDerivAt n (N x) x) (hNc : ContinuousAt N 0)
    (hlim : Tendsto μ atTop (𝓝 0)) (hgβ : Tendsto (fun s ↦ g (β s)) atTop (𝓝 0))
    (hμz : ∀ᶠ s in atTop, μ s = g (β s) + z s) (hz₀ : z =O[atTop] fun s ↦ Real.exp (-c * s)) :
    (fun s ↦ ℓ (n (g (β s))) - ℓ (n (μ s))) =O[atTop] fun s ↦ Real.exp (-c * s) :=
  -- `n` is strictly differentiable at `0`, so `n(g β) - n(μ) = O(g β - μ) = O(z)`.
  ((ℓ.isBigO_comp _ _).trans (((hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt hn
    hNc).isBigO_sub.comp_tendsto (hgβ.prodMk_nhds hlim)).trans
      (hz₀.neg_left.congr' (hμz.mono fun s hs ↦ by simp [hs]) EventuallyEq.rfl))).congr'
    (.of_forall fun s ↦ by simp) EventuallyEq.rfl

/-- **Exponential decay or the fold bounds near a center graph.** Let `ι : E →L[ℝ] F`, let
`A : E →ₗ[ℝ] F` be killed by `ℓ`, and let `n : E → F` vanish at `0` with derivative `N x` near `0`,
where `N 0 = 0` and `N` is strictly differentiable at `0` with derivative `D`. Let `g` be a
twice-differentiable center graph: `g(0) = 0`, `ℓ (ι (g b)) = b` near `0`, with derivatives `g'` and
`g''` near `0` and `g''` bounded near `0`, and suppose that `ℓ (D (g' 0) (g' 0))`, twice the fold
coefficient `κ`, is positive.

Let `μ` be a trajectory, `ι μ' + A μ + n(μ) = 0` near `+∞`, with derivatives `μ'` and `μ''` near
`+∞`, which tends to `0` and approaches the center graph exponentially in `C²`: near `+∞`,
`μ = g (ℓ (ι μ)) + z` where `z`, its derivative `z'` and its second derivative `z''` are
`O(e^{-c s})` for some `c > 0`. Then either `μ`, `μ'` and `μ''` are all `O(e^{-c s})`, or
`μ =Θ s⁻¹`, `μ' =Θ (s²)⁻¹` and `μ'' =Θ (s³)⁻¹` at `+∞`.

The first case occurs for a trajectory approaching the critical point along a transverse stable
direction; the trajectories on the center graph itself, `z = 0`, are those of
`TauCeti.isTheta_of_centerGraph`. -/
theorem isBigO_exp_or_isTheta_of_centerGraph_add {c : ℝ} (hc : 0 < c) {ι : E →L[ℝ] F}
    {A : E →ₗ[ℝ] F} {μ μ' μ'' z z' z'' : ℝ → E} (hn : ∀ᶠ x in 𝓝 0, HasFDerivAt n (N x) x)
    (hn₀ : n 0 = 0) (hN₀ : N 0 = 0) (hN : HasStrictFDerivAt N D 0)
    (hg : ∀ᶠ b in 𝓝 0, HasDerivAt g (g' b) b) (hg' : ∀ᶠ b in 𝓝 0, HasDerivAt g' (g'' b) b)
    (hg'' : g'' =O[𝓝 0] fun _ ↦ (1 : ℝ)) (hg₀ : g 0 = 0) (hℓg : ∀ᶠ b in 𝓝 0, ℓ (ι (g b)) = b)
    (hκ : 0 < ℓ (D (g' 0) (g' 0))) (hA : ∀ x, ℓ (A x) = 0)
    (hμ : ∀ᶠ s in atTop, HasDerivAt μ (μ' s) s) (hμ' : ∀ᶠ s in atTop, HasDerivAt μ' (μ'' s) s)
    (heq : ∀ᶠ s in atTop, ι (μ' s) + A (μ s) + n (μ s) = 0) (hlim : Tendsto μ atTop (𝓝 0))
    (hz : ∀ᶠ s in atTop, HasDerivAt z (z' s) s) (hz' : ∀ᶠ s in atTop, HasDerivAt z' (z'' s) s)
    (hμz : ∀ᶠ s in atTop, μ s = g (ℓ (ι (μ s))) + z s)
    (hz₀ : z =O[atTop] fun s ↦ Real.exp (-c * s)) (hz₁ : z' =O[atTop] fun s ↦ Real.exp (-c * s))
    (hz₂ : z'' =O[atTop] fun s ↦ Real.exp (-c * s)) :
    (μ =O[atTop] (fun s ↦ Real.exp (-c * s)) ∧ μ' =O[atTop] (fun s ↦ Real.exp (-c * s)) ∧
        μ'' =O[atTop] fun s ↦ Real.exp (-c * s)) ∨
      (μ =Θ[atTop] (fun s ↦ s⁻¹) ∧ μ' =Θ[atTop] (fun s ↦ (s ^ 2)⁻¹) ∧
        μ'' =Θ[atTop] fun s ↦ (s ^ 3)⁻¹) := by
  set β : ℝ → ℝ := fun s ↦ ℓ (ι (μ s))
  obtain ⟨hβd, hβd', hβ', hβ''⟩ := centerAmplitude_derivs (ℓ := ℓ) hn hA hμ hμ' heq hlim
  have hβlim : Tendsto β atTop (𝓝 0) :=
    ((ℓ.continuous.comp ι.continuous).tendsto' 0 0 (by simp)).comp hlim
  have hgβ : Tendsto (fun s ↦ g (β s)) atTop (𝓝 0) := by
    have h := hg.self_of_nhds.continuousAt.tendsto.comp hβlim
    rwa [hg₀] at h
  obtain ⟨hμ'eq, hμ''eq⟩ :=
    eventually_derivs_eq_of_eventuallyEq_add hg hg' hβd hβd' hβlim hμ hμ' hz hz' hμz
  -- The amplitude solves `β' = f(β) + ε` with `f(b) = -ℓ (n(g b))` and `ε = O(z) = O(e^{-c s})`.
  have hε := isBigO_exp_sub_clm_comp (ℓ := ℓ) hn hN.hasFDerivAt.continuousAt hlim hgβ hμz hz₀
  have hr : (fun s ↦ ℓ (ι (μ' s)) + ℓ (D (g' 0) (g' 0)) / 2 * β s ^ 2 -
      (ℓ (n (g (β s))) - ℓ (n (μ s)))) =o[atTop] fun s ↦ β s ^ 2 :=
    ((isLittleO_add_mul_sq_nhds_zero (hasDerivAt_neg_clm_comp_comp hn hg hg₀)
      (by simp [hg₀, hn₀]) (by simp [hg₀, hN₀]) (hasDerivAt_neg_clm_comp_apply_comp hN₀
        hN.hasFDerivAt hg.self_of_nhds hg'.self_of_nhds hg₀)).comp_tendsto hβlim).congr'
      (hβ'.mono fun s hs ↦ by simp only [Function.comp_apply, hs]; ring) EventuallyEq.rfl
  have hg'c : ContinuousAt g' 0 := hg'.self_of_nhds.continuousAt
  rcases isBigO_exp_or_isCenterEquationSolution (half_pos hκ) hc hβd hr hε hβlim with
    ⟨hβO, hβ'O⟩ | ⟨hsol, hpos⟩
  · exact Or.inl (isBigO_exp_of_isBigO_exp_centerAmplitude hc hg.self_of_nhds hg'c hg'' hg₀
      (by have h := hN.continuousAt.tendsto.comp hlim; rwa [hN₀] at h) hβlim hβO hβ'O hβ'' hμz hμ'eq
      hμ''eq hz₀ hz₁ hz₂)
  · have hne : ¬β =ᶠ[atTop] 0 := fun h0 ↦ by
      obtain ⟨s, hs, hs0⟩ := (hpos.and h0).exists
      exact hs.ne' hs0
    have hv : g' 0 ≠ 0 := fun h0 ↦ by
      simpa [h0] using clm_apply_clm_apply_eq_one_of_hasDerivAt hg.self_of_nhds hℓg
    -- `μ' = β' • g'(β) + z'` is bounded, since `β' → 0`.
    have hμ'1 : μ' =O[atTop] fun _ ↦ (1 : ℝ) := by
      have hβ'0 : Tendsto (fun s ↦ ℓ (ι (μ' s))) atTop (𝓝 0) :=
        (hsol.isTheta_deriv (half_pos hκ) hne).isBigO.trans_tendsto
          (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero))
      refine ((hβ'0.smul (hg'c.tendsto.comp hβlim)).add (hz₁.trans_tendsto
        (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hc))))
        |>.isBigO_one ℝ).congr' (hμ'eq.mono fun s hs ↦ hs.symm) EventuallyEq.rfl
    exact Or.inr (isTheta_of_isCenterEquationSolution_centerAmplitude hc (half_pos hκ)
      hg.self_of_nhds hg'c hv hg'' hg₀ hsol hne
      (hsol.isTheta_of_isBigO_exp_sub_mul hc (half_pos hκ) hne
        (f' := fun b ↦ -ℓ (N (g b) (g' b))) (by simp [hg₀, hN₀])
        (hasDerivAt_neg_clm_comp_apply_comp hN₀ hN.hasFDerivAt hg.self_of_nhds
          hg'.self_of_nhds hg₀)
        (isBigO_exp_sub_mul_centerAmplitude hN hlim hgβ hμ'1 hβ'' hμz hμ'eq hz₀ hz₁))
      hμz hμ'eq hμ''eq hz₀ hz₁ hz₂)

end ReducedVectorField

end TauCeti
