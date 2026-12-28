/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.FrechetSubdifferential
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Convex.Subgradient.Image

/-!
# Differentiability of convex functions through Fréchet differentials

On a finite-dimensional real inner product space, a function convex on a neighbourhood of `x` is
differentiable at `x` exactly when its Fréchet subdifferential `D⁻u(x)` has at most one element,
and a concave function exactly when its Fréchet superdifferential `D⁺u(x)` does. This is
Rockafellar's criterion `TauCeti.differentiableAt_toReal_iff_subsingleton_subdifferential`,
applied to `u` extended by `⊤` outside the neighbourhood: every convex subgradient `a` of the
extension gives the Fréchet subgradient `⟪a, ·⟫` of `u`.

## Main results

* `ConvexOn.differentiableAt_iff_subsingleton_frechetSubdifferential`: a convex function is
  differentiable at an interior point of its domain exactly when `D⁻u(x)` is a subsingleton.
* `ConcaveOn.differentiableAt_iff_subsingleton_frechetSuperdifferential`: a concave function is
  differentiable at an interior point of its domain exactly when `D⁺u(x)` is a subsingleton.

## References

* R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970, Theorem 25.1.
-/

public section

open Filter Set
open scoped Topology InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {s : Set E} {u : E → ℝ} {x : E}

/-- **Differentiability of convex functions.** A function convex on a neighbourhood `s` of `x` in a
finite-dimensional real inner product space is differentiable at `x` exactly when its Fréchet
subdifferential at `x` has at most one element. This is Rockafellar's criterion
`TauCeti.differentiableAt_toReal_iff_subsingleton_subdifferential` for `u` extended by `⊤`. -/
theorem _root_.ConvexOn.differentiableAt_iff_subsingleton_frechetSubdifferential
    (hu : ConvexOn ℝ s u) (hs : s ∈ 𝓝 x) :
    DifferentiableAt ℝ u x ↔ (frechetSubdifferential u x).Subsingleton := by
  classical
  refine ⟨fun h ↦ h.frechetSubdifferential_eq ▸ subsingleton_singleton, fun h ↦ ?_⟩
  have hsub : (subdifferential (innerₗ E) (fun y ↦ if y ∈ s then (u y : EReal) else ⊤)
      x).Subsingleton := by
    -- A convex subgradient `a` of the extension gives the Fréchet subgradient `⟪a, ·⟫` of `u`.
    have hsl : ∀ a ∈ subdifferential (innerₗ E) (fun y ↦ if y ∈ s then (u y : EReal) else ⊤) x,
        innerSL ℝ a ∈ frechetSubdifferential u x := fun a ha ↦ by
      replace ha := (mem_subdifferential_ite_iff (innerₗ E) (mem_of_mem_nhds hs)).1 ha
      refine (hu.mem_frechetSubdifferential_iff hs).2 fun y hy ↦ ?_
      simpa only [innerₗ_apply_apply, innerSL_apply_apply, real_inner_comm a] using ha y hy
    intro a ha b hb
    have hab := h (hsl a ha) (hsl b hb)
    exact ext_inner_right ℝ fun w ↦ by
      simpa only [innerSL_apply_apply] using congrArg (fun ℓ : E →L[ℝ] ℝ ↦ ℓ w) hab
  have hd := (differentiableAt_toReal_iff_subsingleton_subdifferential
    (convexOn_iff_convex_epigraph_ite.1 hu) ite_ne_bot
    (by rw [setOf_ite_ne_top]; exact mem_interior_iff_mem_nhds.2 hs)).2 hsub
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hs] with y hy
  simp [hy]

/-- **Differentiability of concave functions.** A function concave on a neighbourhood `s` of `x` in
a finite-dimensional real inner product space is differentiable at `x` exactly when its Fréchet
superdifferential at `x` has at most one element. -/
theorem _root_.ConcaveOn.differentiableAt_iff_subsingleton_frechetSuperdifferential
    (hu : ConcaveOn ℝ s u) (hs : s ∈ 𝓝 x) :
    DifferentiableAt ℝ u x ↔ (frechetSuperdifferential u x).Subsingleton := by
  have hu' : ConvexOn ℝ s fun y ↦ -u y := hu.neg
  rw [← differentiableAt_neg_iff, Pi.neg_def,
    hu'.differentiableAt_iff_subsingleton_frechetSubdifferential hs, frechetSubdifferential_neg]
  exact ⟨fun h a ha b hb ↦ neg_inj.1 (h (Set.neg_mem_neg.2 ha) (Set.neg_mem_neg.2 hb)),
    fun h a ha b hb ↦ neg_inj.1 (h ha hb)⟩

end TauCeti
