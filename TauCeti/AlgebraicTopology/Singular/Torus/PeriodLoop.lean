/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Torus.Lattice
public import Mathlib.Analysis.Convex.PathConnected

/-!
# Period loops in additive quotients

A period `l` of `E / L` gives a loop by projecting the segment from `b` to `b + l`.
Its first singular homology class corresponds to `l` under the lattice equivalence, for every
choice of `b`.

## Main declarations

* `AddSubgroup.orbitRelQuotientPeriodLoop`: the projected segment from `b` to `b + l`.
* `AddSubgroup.orbitRelQuotientFirstHomologyEquiv_symm_apply_eq_loopClass`: the class of the
  period loop, with any lift of its base point.
-/

public section

noncomputable section

open TauCeti TauCeti.HurewiczOne unitInterval

namespace AddSubgroup

variable {E : Type} [AddCommGroup E] [TopologicalSpace E]
  [Module ℝ E] [ContinuousSMul ℝ E] (L : AddSubgroup E)

section Segment

variable [ContinuousAdd E]

/-- The projection of the straight segment from `b` to `b + l` is a loop based at `[b]`. -/
def orbitRelQuotientPeriodLoop (b : E) (l : L) :
    Path (Quotient.mk (AddAction.orbitRel L E) b) (Quotient.mk (AddAction.orbitRel L E) b) :=
  ((Path.segment b (b + (l : E))).map continuous_quotient_mk').cast rfl
    (Quotient.sound (AddAction.mem_orbit_iff.mpr ⟨l, add_comm (l : E) b⟩)).symm

/-- The period loop is obtained by applying the quotient projection pointwise to the segment. -/
@[simp]
theorem orbitRelQuotientPeriodLoop_apply (b : E) (l : L) (t : I) :
    L.orbitRelQuotientPeriodLoop b l t =
      Quotient.mk (AddAction.orbitRel L E) (Path.segment b (b + (l : E)) t) :=
  (rfl)

end Segment

variable [IsTopologicalAddGroup E] [SimplyConnectedSpace E] [DiscreteTopology L]

/-- Under the lattice equivalence, the first homology class of the period loop at `[b]`
corresponds to the period `l`. -/
theorem orbitRelQuotientFirstHomologyEquiv_symm_apply_eq_loopClass (b : E) (l : L) :
    L.orbitRelQuotientFirstHomologyEquiv.symm l =
      H₁AddEquivHomology ℤ _ (loopClass ℤ (L.orbitRelQuotientPeriodLoop b l)) := by
  rw [LinearEquiv.symm_apply_eq]
  apply Subtype.ext
  rw [L.orbitRelQuotientFirstHomologyEquiv_loopClass _
    (Path.segment b (b + (l : E))).toContinuousMap
    (funext fun t ↦ (L.orbitRelQuotientPeriodLoop_apply b l t).symm)]
  simp

end AddSubgroup
