/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Quotient
public import TauCeti.Analysis.QuantumMetric.ExtendedLipschitzSeminorm

/-!
# Lip-norms

For an `ExtendedLipschitzSeminorm`, the predicate `IsLipNorm` expresses total boundedness
of its unit sublevel after quotienting by the scalar line.
-/

public section

open scoped ENNReal Pointwise

namespace TauCeti.ExtendedLipschitzSeminorm

/-- An extended Lipschitz seminorm `L` is a Lip-norm if the image of its unit sublevel in
`E ⧸ (ℝ ∙ e)` is totally bounded for the quotient seminorm
(Rieffel, *Metrics on states from actions of compact groups*, Theorem 1.8). -/
def IsLipNorm {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E] {e : E}
    (L : ExtendedLipschitzSeminorm e) : Prop :=
  TotallyBounded (Submodule.Quotient.mk (p := ℝ ∙ e) '' {a | L a ≤ 1})

/-- The Lip-norm condition is total boundedness of the quotient unit sublevel. -/
theorem isLipNorm_iff_totallyBounded {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E] {e : E}
    (L : ExtendedLipschitzSeminorm e) :
    L.IsLipNorm ↔ TotallyBounded (Submodule.Quotient.mk (p := ℝ ∙ e) '' {a | L a ≤ 1}) := Iff.rfl

end TauCeti.ExtendedLipschitzSeminorm
