/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.PiLp.Basic

/-!
# Coordinatewise linear isometries on finite Lᵖ products

A family of linear isometries induces a linear isometry on the corresponding finite
Lᵖ products. The coordinate maps may have different domains and codomains. This extends
the coordinatewise equivalence construction to isometric embeddings.
-/

public noncomputable section

open scoped ENNReal

namespace LinearIsometry

variable {𝕜 ι : Type*} [Semiring 𝕜] [Fintype ι] {E F : ι → Type*}
  [∀ i, SeminormedAddCommGroup (E i)] [∀ i, SeminormedAddCommGroup (F i)]
  [∀ i, Module 𝕜 (E i)] [∀ i, Module 𝕜 (F i)]

/-- Coordinatewise linear isometries induce a linear isometry on finite `Lᵖ` products. -/
noncomputable def piLpMap (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : ∀ i, E i →ₗᵢ[𝕜] F i) :
    PiLp p E →ₗᵢ[𝕜] PiLp p F where
  toLinearMap := (WithLp.linearEquiv p 𝕜 _).symm.toLinearMap |>.comp
    ((LinearMap.piMap fun i ↦ (T i).toLinearMap).comp
      (WithLp.linearEquiv p 𝕜 _).toLinearMap)
  norm_map' x := PiLp.norm_eq_of_forall_norm_eq fun i ↦ (T i).norm_map (x i)

/-- The coordinatewise isometry acts on each coordinate by the chosen isometry. -/
@[simp] theorem piLpMap_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : ∀ i, E i →ₗᵢ[𝕜] F i)
    (x : PiLp p E) (i : ι) : piLpMap p T x i = T i (x i) := (rfl)

end LinearIsometry
