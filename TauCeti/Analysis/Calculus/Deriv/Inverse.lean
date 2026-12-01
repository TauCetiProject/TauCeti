/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.MonotoneContinuity
import TauCeti.Order.Monotone.InvFunOn
import TauCeti.Topology.Order.IntermediateValue

/-!
# Derivative of the inverse of a strictly monotone real function

Let `f : ℝ → ℝ` be continuous and strictly monotone on a neighbourhood `s` of `x`, with nonzero
derivative `f'` at `x`. Then `f '' s` is a neighbourhood of `f x`
(`StrictMonoOn.image_mem_nhds`), so the inverse
`invFunOn f s` is continuous at `f x` and has derivative `f'⁻¹` there
(`StrictMonoOn.hasDerivAt_invFunOn`).

Conversely, a function with a left inverse near the point, differentiable at its value, has
nonzero derivative, by the chain rule (`HasDerivAt.ne_zero_of_leftInverse`). A differentiable
real function with a differentiable left inverse that is the identity to the left of some point
is strictly increasing, so its derivative is positive everywhere
(`Differentiable.deriv_pos_of_leftInverse`).
-/

public section

open Filter Function Set Topology

/-- The inverse `invFunOn f s` of a function `f : ℝ → ℝ` that is continuous and strictly monotone
on a neighbourhood `s` of `x`, with nonzero derivative `f'` at `x`, has derivative `f'⁻¹` at
`f x`. -/
theorem StrictMonoOn.hasDerivAt_invFunOn {f : ℝ → ℝ} {s : Set ℝ} {f' x : ℝ}
    (hf : StrictMonoOn f s) (hcont : ContinuousOn f s) (hs : s ∈ 𝓝 x) (hderiv : HasDerivAt f f' x)
    (hf' : f' ≠ 0) : HasDerivAt (Function.invFunOn f s) f'⁻¹ (f x) := by
  have hx : x ∈ s := mem_of_mem_nhds hs
  have hinv : LeftInvOn (Function.invFunOn f s) f s := hf.injOn.leftInvOn_invFunOn
  have hnhds : f '' s ∈ 𝓝 (f x) := hf.image_mem_nhds hcont hs
  refine HasDerivAt.of_local_left_inverse ?_ (by rwa [hinv hx]) hf' ?_
  · refine hf.invFunOn.continuousAt_of_image_mem_nhds hnhds ?_
    rwa [hinv.image_image, hinv hx]
  · filter_upwards [hnhds]
    rintro _ ⟨y, hy, rfl⟩
    rw [hinv hy]

/-- A function `f` with a left inverse `g` near `x`, differentiable at `f x`, has nonzero
derivative at `x`: by the chain rule, `g ∘ f`, which equals `id` near `x`, has derivative
`g' (f x) * f'` at `x`, which must be `1`. -/
theorem HasDerivAt.ne_zero_of_leftInverse {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {f g : 𝕜 → 𝕜} {f' x : 𝕜} (hf : HasDerivAt f f' x) (hg : DifferentiableAt 𝕜 g (f x))
    (hgf : g ∘ f =ᶠ[𝓝 x] id) : f' ≠ 0 := by
  intro h0
  have h := (hg.hasDerivAt.comp x hf).congr_of_eventuallyEq hgf.symm
  rw [h0, mul_zero] at h
  exact zero_ne_one (h.unique (hasDerivAt_id x))

/-- A differentiable function `F : ℝ → ℝ` with a differentiable left inverse `G`, equal to the
identity to the left of some point `a`, has positive derivative everywhere: it is a continuous
injection that increases far to the left, hence strictly increasing, so its derivative is
nonnegative, and the derivative never vanishes by `HasDerivAt.ne_zero_of_leftInverse`. -/
theorem Differentiable.deriv_pos_of_leftInverse {F G : ℝ → ℝ} {a : ℝ} (hF : Differentiable ℝ F)
    (hG : Differentiable ℝ G) (hGF : LeftInverse G F) (hfix : ∀ x < a, F x = x) (x : ℝ) :
    0 < deriv F x := by
  have hmono : StrictMono F := by
    refine (hF.continuous.strictMono_of_inj hGF.injective).resolve_right fun hanti ↦ ?_
    have h := hanti (show a - 2 < a - 1 by linarith)
    rw [hfix _ (by linarith), hfix _ (by linarith)] at h
    linarith
  exact hmono.monotone.deriv_nonneg.lt_of_ne
    ((hF x).hasDerivAt.ne_zero_of_leftInverse (hG _) (.of_forall hGF)).symm
