/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Topology.Order.MonotoneContinuity
import TauCeti.Order.Monotone.InvFunOn
import TauCeti.Topology.Maps.IsInducing
import TauCeti.Topology.Order.IntermediateValue

/-!
# Derivatives of inverses of real functions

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
  let : Inhabited s := ⟨⟨_, invFunOn_mem hy⟩⟩
  have him : (range (s.domRestrict f)).OrdConnected := by
    rw [Set.range_domRestrict]
    exact (hs.isPreconnected.image _ hc).ordConnected
  have he : IsEmbedding (s.domRestrict f) := by
    rcases hc.domRestrict.strictMono_of_inj hf.injective with hm | ha
    · exact hm.isEmbedding_of_ordConnected him
    · exact ha.dual_left.isEmbedding_of_ordConnected him
  have hcont := he.isInducing.continuousOn_invFunOn
  -- Over ℝ this equivalence and its inverse are the linear maps for f' and its reciprocal.
  let L := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hne)
  exact HasFDerivWithinAt.of_local_left_inverse (f' := L)
    ((hcont y hy).tendsto_nhdsWithin (surjOn_image f s).mapsTo_invFunOn) hd hy
    (eventually_mem_nhdsWithin.mono fun _ hz ↦ invFunOn_eq hz)

/-- A surjective real function with nowhere vanishing derivative has a two-sided inverse with
derivative `1 / f' (g y)` at each `y`. Rolle's theorem gives injectivity in either orientation. -/
theorem Function.Surjective.exists_inverse_hasDerivAt {f f' : ℝ → ℝ} (hs : Surjective f)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hne : ∀ x, f' x ≠ 0) :
    ∃ g : ℝ → ℝ, LeftInverse g f ∧ RightInverse g f ∧ ∀ y, HasDerivAt g (f' (g y))⁻¹ y := by
  have hc : Continuous f := continuous_iff_continuousAt.2 fun x ↦ (hf x).continuousAt
  have hsep {x y : ℝ} (hlt : x < y) (hxy : f x = f y) : False := by
    obtain ⟨z, -, hz⟩ := exists_hasDerivAt_eq_zero hlt hc.continuousOn hxy (fun z _ ↦ hf z)
    exact hne z hz
  have hinj : Injective f := fun _ _ hxy ↦
    le_antisymm (le_of_not_gt fun h ↦ hsep h hxy.symm) (le_of_not_gt fun h ↦ hsep h hxy)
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
  have hne (u : ℝ) : deriv f u ≠ 0 := by
    have hcomp := (hg (f u)).hasDerivAt.comp u (hf u).hasDerivAt
    have hid : HasDerivAt (g ∘ f) 1 u := by
      rw [hgf.comp_eq_id]
      exact hasDerivAt_id u
    intro h0
    rw [h0, mul_zero] at hcomp
    exact zero_ne_one (hcomp.unique hid)
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne convex_univ
    (fun u _ ↦ (hf u).hasDerivAt.hasDerivWithinAt) (fun u _ ↦ hne u) with h | h
  · exact absurd h₀ (h x₀ (mem_univ _)).not_gt
  · exact h x (mem_univ _)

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
