/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.NormalCone
import TauCeti.Analysis.Convex.EffectiveDomain.Basic

/-!
# Closed proper convex functions

An extended-real function `g : E → EReal` is *closed proper convex* when its real epigraph
`{(x, r) | g x ≤ r}` is convex, `g` is lower semicontinuous, `g` never takes the value `⊥`, and
`g` is finite somewhere. On a real Hilbert space, the subdifferential of such a function is maximal
monotone, and its penalized functions `u ↦ g u + ‖u - x‖² / (2η)` with `η > 0` have unique
minimizers. `TauCeti.ClosedProperConvex` bundles the four conditions.

The two basic examples are the indicator `ι_C` of a set, which is closed proper convex exactly
when `C` is nonempty, closed and convex (`TauCeti.closedProperConvex_constraintIndicator_iff`),
and the lower semicontinuous convex real functions (`ConvexOn.closedProperConvex_coe`).

## References

* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., CMS Books in Mathematics, Springer, 2017, Chapter 9.
* R. T. Rockafellar, *Convex Analysis*, Princeton Mathematical Series 28, 1970, §§4 and 7.
-/

public section

open Set

namespace TauCeti

/-- `g : E → EReal` is *closed proper convex*: its real epigraph is convex, it is lower
semicontinuous, it never takes the value `⊥`, and it is finite somewhere. -/
structure ClosedProperConvex {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [SMul ℝ E]
    (g : E → EReal) : Prop where
  /-- The real epigraph `{(x, r) | g x ≤ r}` is convex. -/
  convex_epigraph : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2}
  /-- The function is lower semicontinuous. -/
  lowerSemicontinuous : LowerSemicontinuous g
  /-- The function never takes the value `⊥`. -/
  ne_bot : ∀ x, g x ≠ ⊥
  /-- The function is finite somewhere. -/
  exists_ne_top : ∃ x, g x ≠ ⊤

variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]

/-- The indicator `ι_C` is closed proper convex exactly when `C` is nonempty, closed and
convex. -/
theorem closedProperConvex_constraintIndicator_iff {C : Set E} :
    ClosedProperConvex (constraintIndicator C) ↔ C.Nonempty ∧ IsClosed C ∧ Convex ℝ C := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨hne, hcl, hcv⟩ ↦ ⟨convex_epigraph_constraintIndicator hcv,
    lowerSemicontinuous_constraintIndicator hcl, constraintIndicator_ne_bot C, ?_⟩⟩
  · simpa [Set.Nonempty] using h.exists_ne_top
  · -- `C` is the sublevel set of `ι_C` at height `0`.
    simpa [preimage, Iic] using h.lowerSemicontinuous.isClosed_preimage 0
  · -- `C` is the slice of the epigraph of `ι_C` at height `0`.
    simpa [preimage] using h.convex_epigraph.linear_preimage (LinearMap.inl ℝ E ℝ)
  · simpa [Set.Nonempty] using hne

/-- A lower semicontinuous convex real function is closed proper convex. -/
theorem _root_.ConvexOn.closedProperConvex_coe {f : E → ℝ} (hf : ConvexOn ℝ univ f)
    (hlsc : LowerSemicontinuous f) : ClosedProperConvex fun x ↦ (f x : EReal) where
  convex_epigraph := hf.convex_epigraph_coe
  lowerSemicontinuous :=
    continuous_coe_real_ereal.comp_lowerSemicontinuous hlsc EReal.coe_strictMono.monotone
  ne_bot _ := EReal.coe_ne_bot _
  exists_ne_top := ⟨0, EReal.coe_ne_top _⟩

end TauCeti
