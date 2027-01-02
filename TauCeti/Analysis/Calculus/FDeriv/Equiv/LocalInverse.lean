/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-!
# First derivatives and local inverses

If `g ∘ f` is the identity near `x` and both maps are differentiable at the corresponding
points, then `Dg(f x)` undoes `Df(x)` on vectors
(`DifferentiableAt.fderiv_apply_fderiv_of_eventually_leftInverse`).

Precomposition by an open partial homeomorphism with invertible derivative preserves
differentiability in both directions. Thus the chain rule for `fderiv` holds for every outer
function, including at points where both derivatives vanish by convention
(`OpenPartialHomeomorph.fderiv_comp_of_isInvertible`).
-/

public section

open Filter Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A differentiable local left inverse cancels the derivative of the original map on vectors. -/
theorem DifferentiableAt.fderiv_apply_fderiv_of_eventually_leftInverse
    {f : E → F} {g : F → E} {x : E}
    (hf : DifferentiableAt 𝕜 f x) (hg : DifferentiableAt 𝕜 g (f x))
    (hi : g ∘ f =ᶠ[𝓝 x] id) (v : E) : fderiv 𝕜 g (f x) (fderiv 𝕜 f x v) = v := by
  have h := TauCeti.fderiv_comp_fderiv_eq_id_of_eqOn_comp_id
    (uniqueDiffWithinAt_of_mem_nhds hi) hf hg (fun _ h ↦ h) hi.eq_of_nhds
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
    DFunLike.congr_fun h v

/-- The chain rule for a chart with invertible derivative holds for every outer map.
If the outer map fails to be differentiable, both sides vanish. -/
theorem OpenPartialHomeomorph.fderiv_comp_of_isInvertible
    {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (t : OpenPartialHomeomorph E F) {x : E}
    (hx : x ∈ t.source) (hi : (fderiv 𝕜 t x).IsInvertible) (K : F → G) :
    fderiv 𝕜 (K ∘ t) x = (fderiv 𝕜 K (t x)).comp (fderiv 𝕜 t x) := by
  have ht := differentiableAt_of_isInvertible_fderiv hi
  by_cases h : DifferentiableAt 𝕜 K (t x)
  · exact fderiv_comp x h ht
  obtain ⟨A, hA⟩ := hi
  have hd : HasFDerivAt t (A : E →L[𝕜] F) (t.symm (t x)) := by
    rw [hA, t.left_inv hx]
    exact ht.hasFDerivAt
  have ht' := (t.hasFDerivAt_symm (t.map_source hx) hd).differentiableAt
  have hn : ¬ DifferentiableAt 𝕜 (K ∘ t) x := by
    intro hd
    apply h
    have hc : DifferentiableAt 𝕜 (K ∘ t) (t.symm (t x)) := by rwa [t.left_inv hx]
    exact (hc.comp (t x) ht').congr_of_eventuallyEq ((t.eventually_right_inverse' hx).mono
      fun y hy ↦ (congrArg K hy).symm)
  rw [fderiv_zero_of_not_differentiableAt hn, fderiv_zero_of_not_differentiableAt h,
    ContinuousLinearMap.zero_comp]
