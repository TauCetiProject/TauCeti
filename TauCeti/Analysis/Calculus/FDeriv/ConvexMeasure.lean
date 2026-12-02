/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import TauCeti.Analysis.Convex.Measure

/-!
# Within derivatives on convex sets up to Haar-null sets

An additive Haar measure restricted to a convex set is carried by the interior. Consequently
the within derivative of a function on that set agrees almost everywhere with the ambient
derivative of any function that coincides with it there.
-/

public section

open MeasureTheory Set
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set E} {f g : E → F}

/-- On a convex set equipped with restricted additive Haar measure, the within derivative of a
function equals the ambient derivative of any function agreeing with it on the set, almost
everywhere. This also covers convex sets with empty interior. -/
theorem Convex.ae_eq_fderivWithin_fderiv_of_eqOn (hs : Convex ℝ s) (hfg : EqOn f g s) :
    fderivWithin ℝ f s =ᵐ[μ.restrict s] fderiv ℝ g := by
  rw [hs.restrict_eq_restrict_interior μ]
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hx
  rw [fderivWithin_congr' hfg (interior_subset hx),
    fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hx)]
