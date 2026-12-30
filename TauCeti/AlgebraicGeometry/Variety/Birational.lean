/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Variety.Invariants
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.RationalMap

/-!
# Birational invariance of Hodge numbers of type `(p, 0)`

Birational smooth proper integral schemes over a field have the same Hodge numbers of
type `(p, 0)`, by pullback of global differential forms along the birational map.
-/

public section

open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

universe u

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
  [IsIntegral X] [IsIntegral Y] [Smooth (X ↘ Spec (.of k))] [Smooth (Y ↘ Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] [IsProper (Y ↘ Spec (.of k))]

/-- The Hodge numbers `h^{p,0}` are invariant under birational maps over the base field. -/
theorem BirationalMap.hodgeNumberZero_eq (f : X.BirationalMap Y)
    [f.IsOver (X ↘ Spec (.of k)) (Y ↘ Spec (.of k))] (p : ℕ) :
    X.hodgeNumberZero k p = Y.hodgeNumberZero k p := by
  rw [Scheme.hodgeNumberZero_def, Scheme.hodgeNumberZero_def]
  exact ((cohomologyZeroBaseLinearEquiv k X _).trans
    ((f.differentialFormsPullbackEquiv k p).symm.trans
      (cohomologyZeroBaseLinearEquiv k Y _).symm)).finrank_eq

/-- In particular, an isomorphism between dense opens of smooth proper integral schemes
over a field gives equality of their Hodge numbers `h^{p,0}`. -/
theorem PartialIso.hodgeNumberZero_eq (f : X.PartialIso Y)
    (hf : f.IsOver (X ↘ Spec (.of k)) (Y ↘ Spec (.of k))) (p : ℕ) :
    X.hodgeNumberZero k p = Y.hodgeNumberZero k p := by
  have := f.isOver_toBirationalMap _ _ hf
  exact f.toBirationalMap.hodgeNumberZero_eq k p

end AlgebraicGeometry.Scheme
