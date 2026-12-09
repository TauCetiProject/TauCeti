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

The predicate `IsLipNorm` uses total boundedness of the quotient unit sublevel as its
definition. This is Rieffel’s criterion for the state metric to metrize the weak-star topology
on the state space.
-/

public section

open scoped ENNReal Pointwise

namespace TauCeti.ExtendedLipschitzSeminorm

/-- The image of the unit sublevel of `L` in `E ⧸ (ℝ ∙ e)` is totally bounded for the
quotient seminorm. This is condition (b) of Rieffel’s Theorem 1.8 in
*Metrics on states from actions of compact groups* (1998), where it is equivalent to the
state metric being finite and inducing the weak-star topology on the state space. That
equivalence is not proved here. -/
def IsLipNorm {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E] {e : E}
    (L : ExtendedLipschitzSeminorm e) : Prop :=
  TotallyBounded (Submodule.Quotient.mk (p := ℝ ∙ e) '' {a | L a ≤ 1})

-- Use this equivalence explicitly so that `simp` leaves the Lip-norm predicate intact.
/-- The Lip-norm condition is total boundedness of the quotient unit sublevel. -/
theorem isLipNorm_iff_totallyBounded {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E] {e : E}
    (L : ExtendedLipschitzSeminorm e) :
    L.IsLipNorm ↔ TotallyBounded (Submodule.Quotient.mk (p := ℝ ∙ e) '' {a | L a ≤ 1}) := Iff.rfl

end TauCeti.ExtendedLipschitzSeminorm
