/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.Normed.Field.NormalizedTrace.Basic
public import TauCeti.Analysis.Normed.Unbundled.SpectralNorm.Completion

import TauCeti.Analysis.Normed.Unbundled.SpectralNorm.Basic

/-!
# Galois invariance of completed normalized traces

Over a complete ultrametric field, algebraic automorphisms are isometries and extend to
completions. These completed automorphisms preserve the bounded normalized trace.
-/

public section

open UniformSpace

namespace Algebra

variable (K L : Type*) [NormedField K] [CompleteSpace K] [CharZero K]
  [NormedField L] [NormedAlgebra K L] [Algebra.IsIntegral K L]
  (C : ℝ) (h : ∀ x : L, ‖normalizedTrace K L x‖ ≤ C * ‖x‖)

/-- The completed normalized trace is invariant under completed algebra automorphisms. -/
@[simp]
theorem normalizedTraceCompletion_completion_eq_self [IsUltrametricDist K]
    (σ : L ≃ₐ[K] L) (x : Completion L) :
    normalizedTraceCompletion K L C h (σ.completion x) =
      normalizedTraceCompletion K L C h x := by
  simpa only [Completion.coe_mapAlgHom, AlgEquiv.coe_toAlgHom, AlgEquiv.completion_apply] using
    normalizedTraceCompletion_mapAlgHom K L C h C h σ.toAlgHom
      (AlgHom.isometry σ.toAlgHom).continuous x

end Algebra
