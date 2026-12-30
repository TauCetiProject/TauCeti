/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Fractional.Boundary
public import TauCeti.Analysis.Sobolev.LipschitzDomain.C2Domain.Basic
import TauCeti.Analysis.Normed.Lp.ProdLp

/-!
# The outer unit normal and the surface measure of a `C²` domain

The outer unit normal `ν` of a `C²` domain `Ω` is continuous and of norm one on the boundary, so it
is an essentially bounded vector field for the surface measure `TauCeti.boundaryMeasure Ω`. The
boundary need not be compact.

## Main results

* `Set.IsC2Domain.integrable_smul_outerUnitNormal`: the product `φ ν` of an integrable density `φ`
  with the outer unit normal is integrable over the boundary.
-/

public section

open MeasureTheory Set TauCeti

namespace Set.IsC2Domain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {Ω : Set (WithLp 2 (ℝ × E))}

/-- On a `C²` domain, the dipole density `φ ν` of an integrable density `φ` and the outer unit
normal `ν` is integrable over the boundary. -/
theorem integrable_smul_outerUnitNormal (hΩ : Ω.IsC2Domain) {φ : WithLp 2 (ℝ × E) → ℝ}
    (hφ : Integrable φ (boundaryMeasure Ω)) :
    Integrable (fun y ↦ φ y • Ω.outerUnitNormal y) (boundaryMeasure Ω) := by
  refine hφ.smul_of_top_left ?_
  rw [boundaryMeasure_def]
  have hm := isClosed_frontier (s := Ω).measurableSet
  exact memLp_top_of_bound (hΩ.continuousOn_outerUnitNormal.aestronglyMeasurable hm) 1
    ((ae_restrict_mem hm).mono fun _ hy ↦ (hΩ.norm_outerUnitNormal hy).le)

end Set.IsC2Domain
