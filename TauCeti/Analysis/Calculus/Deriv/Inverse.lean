/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Topology.Order.MonotoneContinuity
import TauCeti.Analysis.Calculus.Deriv.InjOn
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Order.Monotone.InvFunOn
import TauCeti.Topology.Maps.IsInducing
import TauCeti.Topology.Order.IntermediateValue

/-!
# Derivatives of inverses of functions of one variable

Over any nontrivially normed field, if `g` inverts `f` on the left on a set containing `x` within
which derivatives at `x` are unique, `f` is differentiable at `x` and `g` is differentiable at
`f x`, then these two derivatives are inverse to each other
(`Set.LeftInvOn.deriv_mul_deriv_eq_one`). In particular this holds if `g` inverts `f` near `x`
(`TauCeti.deriv_mul_deriv_eq_one_of_eventually_leftInverse`).

Over a complete field, a function `h` with nonzero strict derivative `h'` at `x` is invertible near
`x`, so `f ∘ h` is differentiable at `x` exactly when `f` is differentiable at `h x`
(`HasStrictDerivAt.differentiableAt_comp_iff`). The chain rule `(f ∘ h)′(x) = h' f′(h x)` then holds
for every `f` (`HasStrictDerivAt.deriv_scomp_of_ne_zero`).

The other results are about real functions.

Let `f : ℝ → ℝ` be continuous and strictly monotone on a neighbourhood `s` of `x`, with nonzero
derivative `f'` at `x`. Then `f '' s` is a neighbourhood of `f x`
(`StrictMonoOn.image_mem_nhds`), so the inverse
`invFunOn f s` is continuous at `f x` and has derivative `f'⁻¹` there
(`StrictMonoOn.hasDerivAt_invFunOn`).

For a continuous injection on an interval, the reciprocal formula also holds within the
image at included endpoints (`Set.InjOn.hasDerivWithinAt_invFunOn`). The derivative need
only be nonzero at the preimage of the point in question.

A surjective real function whose derivative never vanishes has a differentiable two-sided
inverse (`Function.Surjective.exists_inverse_hasDerivAt`). This applies in either orientation.

A differentiable function `f : ℝ → ℝ` with a differentiable left inverse has a derivative that
never vanishes, by the chain rule. By Darboux's theorem it keeps one sign, so it is positive
everywhere as soon as it is positive at one point (`Function.LeftInverse.deriv_pos`). For a map
`x ↦ x + d x` inverted by `x ↦ x + d' x` this says `0 < 1 + deriv d x` everywhere as soon as it
holds at one point (`Function.LeftInverse.one_add_deriv_pos`).
-/

public section

open Filter Function Set Topology

/-- **The derivative of a left inverse.** If `g` is a left inverse of `f` on a set `s` containing
`x`, within which derivatives at `x` are unique, and `f` is differentiable at `x` and `g` at `f x`,
then the two derivatives are inverse to each other. The set `s` need not be a neighbourhood of `x`:
over `ℝ`, `x` can be an endpoint of a nondegenerate interval. -/
theorem Set.LeftInvOn.deriv_mul_deriv_eq_one {𝕜 : Type*} [NontriviallyNormedField 𝕜] {f g : 𝕜 → 𝕜}
    {s : Set 𝕜} {x : 𝕜} (hgf : LeftInvOn g f s) (hs : UniqueDiffWithinAt 𝕜 s x) (hx : x ∈ s)
    (hg : DifferentiableAt 𝕜 g (f x)) (hf : DifferentiableAt 𝕜 f x) :
    deriv g (f x) * deriv f x = 1 := by
  have h := congr($(TauCeti.fderiv_comp_fderiv_eq_id_of_eqOn_comp_id hs hf hg hgf.eqOn hx) 1)
  simpa [fderiv_eq_smul_deriv, mul_comm] using h

/-- If `g (f y) = y` for `y` near `x`, and `f` is differentiable at `x` and `g` at `f x`, then the
two derivatives are inverse to each other. -/
theorem TauCeti.deriv_mul_deriv_eq_one_of_eventually_leftInverse {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] {f g : 𝕜 → 𝕜} {x : 𝕜} (hgf : ∀ᶠ y in 𝓝 x, g (f y) = y)
    (hg : DifferentiableAt 𝕜 g (f x)) (hf : DifferentiableAt 𝕜 f x) :
    deriv g (f x) * deriv f x = 1 :=
  LeftInvOn.deriv_mul_deriv_eq_one (s := {y | g (f y) = y}) (fun _ hy => hy)
    (uniqueDiffWithinAt_of_mem_nhds hgf) hgf.self_of_nhds hg hf

section StrictDeriv

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] {h : 𝕜 → 𝕜} {h' x : 𝕜}

/-- Composition on the right with a function that has a nonzero strict derivative at `x` neither
creates nor destroys differentiability at the point. -/
theorem HasStrictDerivAt.differentiableAt_comp_iff (hh : HasStrictDerivAt h h' x) (h0 : h' ≠ 0)
    {f : 𝕜 → F} : DifferentiableAt 𝕜 (f ∘ h) x ↔ DifferentiableAt 𝕜 f (h x) := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ hf.comp x hh.hasDerivAt.differentiableAt⟩
  set g := hh.localInverse h h' x h0
  have hgx : g (h x) = x := (hh.eventually_left_inverse h0).self_of_nhds
  rw [← hgx] at hf
  refine (hf.comp (h x)
    (hh.to_localInverse h0).hasDerivAt.differentiableAt).congr_of_eventuallyEq ?_
  filter_upwards [hh.eventually_right_inverse h0] with y hy
  exact congrArg f hy.symm

/-- **The chain rule for a locally invertible inner function.** If `h` has a nonzero strict
derivative `h'` at `x`, then `(f ∘ h)′(x) = h' • f′(h x)` for every `f`: if `f` is not
differentiable at `h x`, then `f ∘ h` is not differentiable at `x` and both sides are `0`. -/
theorem HasStrictDerivAt.deriv_scomp_of_ne_zero (hh : HasStrictDerivAt h h' x) (h0 : h' ≠ 0)
    (f : 𝕜 → F) : deriv (f ∘ h) x = h' • deriv f (h x) := by
  by_cases hf : DifferentiableAt 𝕜 f (h x)
  · exact (hf.hasDerivAt.scomp x hh.hasDerivAt).deriv
  · rw [deriv_zero_of_not_differentiableAt hf, smul_zero,
      deriv_zero_of_not_differentiableAt (mt (hh.differentiableAt_comp_iff h0).1 hf)]

end StrictDeriv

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

/-- If a continuous injection on a real interval has a nonzero within derivative at a
preimage, its inverse has the reciprocal derivative within the image. This applies to both
increasing and decreasing functions, including at endpoints. -/
theorem Set.InjOn.hasDerivWithinAt_invFunOn {f : ℝ → ℝ} {s : Set ℝ} {f' y : ℝ}
    (hf : InjOn f s) (hc : ContinuousOn f s) (hs : s.OrdConnected) (hy : y ∈ f '' s)
    (hd : HasDerivWithinAt f f' s (invFunOn f s y)) (hne : f' ≠ 0) :
    HasDerivWithinAt (invFunOn f s) f'⁻¹ (f '' s) y := by
  have hcont := (hf.isEmbedding_domRestrict hc hs).isInducing.continuousOn_invFunOn
  -- Over ℝ this equivalence and its inverse are the linear maps for f' and its reciprocal.
  let L := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hne)
  exact HasFDerivWithinAt.of_local_left_inverse (f' := L)
    ((hcont y hy).tendsto_nhdsWithin (surjOn_image f s).mapsTo_invFunOn) hd hy
    (eventually_mem_nhdsWithin.mono fun _ hz ↦ invFunOn_eq hz)

/-- A surjective real function with nowhere vanishing derivative has a two-sided inverse with
derivative `1 / f' (g y)` at each `y`. Injectivity holds in either orientation. -/
theorem Function.Surjective.exists_inverse_hasDerivAt {f f' : ℝ → ℝ} (hs : Surjective f)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hne : ∀ x, f' x ≠ 0) :
    ∃ g : ℝ → ℝ, LeftInverse g f ∧ RightInverse g f ∧ ∀ y, HasDerivAt g (f' (g y))⁻¹ y := by
  have hc : Continuous f := continuous_iff_continuousAt.2 fun x ↦ (hf x).continuousAt
  have hinj : Injective f := injOn_univ.mp <| ordConnected_univ.injOn_of_deriv_ne_zero
    fun x _ ↦ by rw [(hf x).deriv]; exact hne x
  let e := Equiv.ofBijective f ⟨hinj, hs⟩
  refine ⟨e.symm, e.leftInverse_symm, e.rightInverse_symm, fun y ↦ ?_⟩
  exact HasDerivAt.of_local_left_inverse
    (Continuous.continuous_symm_of_orderTopology (e := e) hc).continuousAt
    (hf _) (hne _) (Eventually.of_forall e.rightInverse_symm)

/-- A differentiable real function `f` with a differentiable left inverse `g` has positive
derivative everywhere as soon as its derivative is positive at one point: the chain rule for
`g ∘ f = id` shows that the derivative of `f` never vanishes, and by Darboux's theorem it keeps its
sign. -/
theorem Function.LeftInverse.deriv_pos {f g : ℝ → ℝ} (hgf : LeftInverse g f)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) {x₀ : ℝ} (h₀ : 0 < deriv f x₀) (x : ℝ) :
    0 < deriv f x := by
  have hne (u : ℝ) : deriv f u ≠ 0 :=
    right_ne_zero_of_mul_eq_one <| (hgf.leftInvOn univ).deriv_mul_deriv_eq_one
      uniqueDiffWithinAt_univ (mem_univ u) (hg _) (hf u)
  exact TauCeti.deriv_pos_of_deriv_ne_zero hne h₀ x

/-- If `x ↦ x + d x` is inverted on the left by `x ↦ x + d' x`, for differentiable real functions
`d` and `d'`, then `0 < 1 + deriv d x` everywhere as soon as this holds at one point. -/
theorem Function.LeftInverse.one_add_deriv_pos {d d' : ℝ → ℝ}
    (hinv : LeftInverse (fun x ↦ x + d' x) fun x ↦ x + d x) (hd : Differentiable ℝ d)
    (hd' : Differentiable ℝ d') {x₀ : ℝ} (h₀ : 0 < 1 + deriv d x₀) (x : ℝ) :
    0 < 1 + deriv d x := by
  have hderiv (u : ℝ) : deriv (fun x ↦ x + d x) u = 1 + deriv d u :=
    ((hasDerivAt_id u).add (hd u).hasDerivAt).deriv
  simpa only [hderiv] using hinv.deriv_pos (differentiable_id.add hd)
    (differentiable_id.add hd') (x₀ := x₀) (by rwa [hderiv]) x
