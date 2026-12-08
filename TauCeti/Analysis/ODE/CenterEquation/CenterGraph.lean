/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import TauCeti.Analysis.ODE.CenterEquation
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Asymptotics.Lemmas

/-!
# Fold bounds for a trajectory on a center graph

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
point itself, so the nonvanishing hypothesis is exactly that of a nonzero center amplitude. A
trajectory approaching the critical point along a transverse stable direction can instead decay
exponentially; it does not lie on the center graph and is not covered here.

## References

* J. Carr, *Applications of Centre Manifold Theory*, Springer, 1981, Chapter 2: the reduced
  equation on a center manifold.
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
at `0`. With `N = Dn` and `D = D²n(0)`, the reduced vector field `f` thus has
`f''(0) = -ℓ (D²n(0)(e, e))` for `e = g'(0)`, that is `-2κ` for the fold coefficient
`κ = ℓ (D²n(0)(e, e)) / 2`. -/
private theorem hasDerivAt_neg_clm_comp_apply_comp (hN₀ : N 0 = 0) (hN : HasFDerivAt N D 0)
    (hg : HasDerivAt g (g' 0) 0) (hg' : HasDerivAt g' (g'' 0) 0) (hg₀ : g 0 = 0) :
    HasDerivAt (fun b ↦ -ℓ (N (g b) (g' b))) (-ℓ (D (g' 0) (g' 0))) 0 := by
  have hNg : HasDerivAt (fun b ↦ N (g b)) (D (g' 0)) 0 :=
    (hg₀ ▸ hN : HasFDerivAt N D (g 0)).comp_hasDerivAt 0 hg
  have h := ℓ.hasFDerivAt.comp_hasDerivAt 0 (hNg.clm_apply hg')
  rw [hg₀, hN₀, zero_apply, add_zero] at h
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
  have hf'' : HasDerivAt (fun b ↦ -ℓ (N (g b) (g' b))) (-(2 * (ℓ (D (g' 0) (g' 0)) / 2))) 0 := by
    rw [mul_div_cancel₀ _ two_ne_zero]
    exact hasDerivAt_neg_clm_comp_apply_comp (g'' := fun _ ↦ w) hN₀ hN hg.self_of_nhds hg' hg₀
  exact isCenterEquationSolution_comp (hasDerivAt_neg_clm_comp_comp hn hg hg₀)
    (by simp [hg₀, hn₀]) (by simp [hg₀, hN₀]) hf''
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
    rw [hs, show ℓ (ι (μ s)) = 0 from h0s, hg₀, Pi.zero_apply]
  have hβd : ∀ᶠ s in atTop, HasDerivAt β (f (β s)) s := hsol.hasDerivAt
  have hf := hasDerivAt_neg_clm_comp_comp hn hg hg₀ (ℓ := ℓ)
  have hf'' : HasDerivAt f' (-(2 * (ℓ (D (g' 0) (g' 0)) / 2))) 0 := by
    rw [mul_div_cancel₀ _ two_ne_zero]
    exact hasDerivAt_neg_clm_comp_apply_comp hN₀ hN hg.self_of_nhds hg'.self_of_nhds hg₀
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

end ReducedVectorField

end TauCeti
