/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Factor
public import TauCeti.RepresentationTheory.Continuous.LpKoopman.Pullback
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv

/-!
# Factor maps and the `Lᵖ` pullback representation

Let `π : X → Y` be a factor map from a measure-preserving `M`-action on `(X, μ)` to one on
`(Y, ν)` (`TauCeti.IsFactorMapSMul`). Pulling back along `π` intertwines the pullback
representations `TauCeti.lpPullback` on `Lᵖ(ν; E)` and `Lᵖ(μ; E)`, so it sends invariant vectors
to invariant vectors.

## Main results

* `TauCeti.IsFactorMapSMul.lpPullback_compMeasurePreserving`: `C_m (f ∘ π) = (C_m f) ∘ π`.
* `TauCeti.IsFactorMapSMul.compMeasurePreserving_mem_invariants`: pulling back along a factor map
  sends invariant vectors to invariant vectors.
-/

public section

namespace TauCeti

open MeasureTheory
open scoped ENNReal

variable {M X Y 𝕜 E : Type*} [Monoid M] [MulAction M X] [MeasurableSpace X] [MulAction M Y]
  [MeasurableSpace Y] [NormedRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure X} {hμ : ∀ m : M, MeasurePreserving (m • ·) μ μ}
  {ν : Measure Y} {π : X → Y}

namespace IsFactorMapSMul

/-- **Factor compatibility.** Pulling back along a factor map `π` of the actions intertwines the
pullback representations: `C_m (f ∘ π) = (C_m f) ∘ π`. -/
theorem lpPullback_compMeasurePreserving (h : IsFactorMapSMul M π μ ν)
    (hν : ∀ m : M, MeasurePreserving (m • ·) ν ν) (m : Mᵐᵒᵖ) (f : Lp E p ν) :
    lpPullback 𝕜 E p μ hμ m (Lp.compMeasurePreserving π h.measurePreserving f) =
      Lp.compMeasurePreserving π h.measurePreserving (lpPullback 𝕜 E p ν hν m f) := by
  rw [lpPullback_apply, lpPullback_apply, ← Lp.compMeasurePreserving_comp_apply,
    ← Lp.compMeasurePreserving_comp_apply,
    Lp.compMeasurePreserving_congr _ _ (h.comp_smul_ae_eq m.unop)]

/-- Pulling back an invariant vector along a factor map of the actions gives an invariant
vector. -/
theorem compMeasurePreserving_mem_invariants (h : IsFactorMapSMul M π μ ν)
    {hν : ∀ m : M, MeasurePreserving (m • ·) ν ν} {f : Lp E p ν}
    (hf : f ∈ (lpPullback 𝕜 E p ν hν).invariants) :
    Lp.compMeasurePreserving π h.measurePreserving f ∈ (lpPullback 𝕜 E p μ hμ).invariants :=
  (ContRepresentation.mem_invariants _).2 fun m ↦ by
    rw [h.lpPullback_compMeasurePreserving hν, (ContRepresentation.mem_invariants _).1 hf m]

end IsFactorMapSMul

end TauCeti
