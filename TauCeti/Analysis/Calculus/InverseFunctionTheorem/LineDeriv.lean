/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Openness of a map from its line derivatives

A strictly differentiable map between Banach spaces whose derivative at a point is surjective is
open at that point (`HasStrictFDerivAt.map_nhds_eq_of_surj`). In applications the derivative is
often known only through the derivatives of the map along lines. This file states the result in that
form (`HasStrictFDerivAt.map_nhds_eq_of_hasLineDerivAt`).
-/

public section

open Filter
open scoped Topology

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- **Openness from surjective line derivatives.** If a map `f` between Banach spaces is strictly
differentiable at `x` and its line derivatives `d v` at `x`, in the directions `v`, take every
value, then `f` maps the neighbourhoods of `x` onto the neighbourhoods of `f x`. -/
theorem HasStrictFDerivAt.map_nhds_eq_of_hasLineDerivAt {f : E → F} {f' : E →L[𝕜] F} {x : E}
    (hf : HasStrictFDerivAt f f' x) {d : E → F} (hd : ∀ v, HasLineDerivAt 𝕜 f (d v) x v)
    (hsurj : Function.Surjective d) : map f (𝓝 x) = 𝓝 (f x) :=
  hf.map_nhds_eq_of_surj <| LinearMap.range_eq_top.2 fun z ↦ (hsurj z).imp fun v hv ↦
    ((hf.hasFDerivAt.hasLineDerivAt v).unique (hd v)).trans hv
