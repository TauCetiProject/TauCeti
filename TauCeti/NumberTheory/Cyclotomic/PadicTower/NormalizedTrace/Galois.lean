/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.NumberTheory.Cyclotomic.PadicTower.NormalizedTrace.Basic
public import TauCeti.Analysis.Normed.Field.NormalizedTrace.Galois

/-!
# Galois invariance of the completed cyclotomic normalized trace

Tate's completed trace is invariant under every completed automorphism of the full cyclotomic
tower, including its finite torsion action. This specializes the invariance of bounded completed
normalized traces over a complete ultrametric base.
-/

public section

open UniformSpace Completion Algebra

namespace TauCeti

variable (p : ℕ) [Fact p.Prime]

local notation "F" => cyclotomicTower p ℚ_[p] (PadicAlgCl p)
local notation "Fhat" => Completion F

/-- The completed trace is invariant under every cyclotomic Galois automorphism. -/
@[simp]
theorem cyclotomicCompletionNormalizedTrace_completion_eq_self
    (σ : F ≃ₐ[ℚ_[p]] F) (x : Fhat) :
    cyclotomicCompletionNormalizedTrace p (σ.completion x) =
      cyclotomicCompletionNormalizedTrace p x := by
  have htrace : (cyclotomicCompletionNormalizedTrace p : Fhat → ℚ_[p]) =
      (normalizedTraceCompletion ℚ_[p] F p (norm_normalizedTrace_cyclotomicTower_le p) :
        Fhat → ℚ_[p]) :=
    eq_normalizedTraceCompletion_of_continuous ℚ_[p] F p
      (norm_normalizedTrace_cyclotomicTower_le p) (cyclotomicCompletionNormalizedTrace p).continuous
      (cyclotomicCompletionNormalizedTrace_coe p)
  simpa only [htrace] using normalizedTraceCompletion_completion_eq_self ℚ_[p] F p
    (norm_normalizedTrace_cyclotomicTower_le p) σ x

end TauCeti
