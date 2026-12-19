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
normalized traces over a complete ultrametric base. At every finite level the corresponding
normalized trace is invariant under the automorphisms fixing the root of that level.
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

namespace padicCyclotomicField

local notation "Ω" => PadicAlgCl p
local notation "K" => padicCyclotomicField p Ω

/-- A cyclotomic automorphism fixing the root at level `n` preserves the
completed normalized trace to that level. -/
theorem normalizedTraceCompletionToLevel_completion_eq_of_apply_compatibleCyclotomicRoot_eq_self
    (n : ℕ) {σ : Ω ≃ₐ[ℚ_[p]] Ω}
    (hfix : σ (compatibleCyclotomicRoot p Ω n) = compatibleCyclotomicRoot p Ω n)
    (x : UniformSpace.Completion F) :
    normalizedTraceCompletionToLevel p n ((σ.restrictNormal F).completion x) =
      normalizedTraceCompletionToLevel p n x := by
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x =>
    rw [AlgEquiv.completion_coe, normalizedTraceCompletionToLevel_coe,
      normalizedTraceCompletionToLevel_coe]
    rw [AlgEquiv.restrictNormal_apply]
    exact normalizedTrace_apply_eq_of_apply_compatibleCyclotomicRoot_eq_self p n hfix x

end padicCyclotomicField

end TauCeti
