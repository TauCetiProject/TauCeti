/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Quasicommutator

/-!
# Continuity of the quasicommutator expansion

Between normed spaces, the quasicommutator expansion `T ↦ ∑ₙ cₙ ∑_{k < n} Aᵏ T Bⁿ⁻¹⁻ᵏ` of a
polynomial (`Polynomial.quasicommutatorExpansion`) at a fixed `T` depends continuously on `(A, B)`
in operator norm, since it is a finite sum of products of powers. Combined with lower
semicontinuity of an operator gauge, this passes a bound on the expansion at approximating
operators to the limit.

## Main results

* `Polynomial.continuous_quasicommutatorExpansion`: `(A, B) ↦ q.quasicommutatorExpansion A B T`
  is continuous.
-/

public section

namespace Polynomial

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The quasicommutator expansion of a polynomial at a fixed operator depends continuously on the
pair `(A, B)` in operator norm. -/
theorem continuous_quasicommutatorExpansion (q : 𝕜[X]) (T : E →L[𝕜] F) :
    Continuous fun AB : (F →L[𝕜] F) × (E →L[𝕜] E) ↦ q.quasicommutatorExpansion AB.1 AB.2 T := by
  simp only [quasicommutatorExpansion_apply, Polynomial.sum_def]
  fun_prop

end Polynomial
