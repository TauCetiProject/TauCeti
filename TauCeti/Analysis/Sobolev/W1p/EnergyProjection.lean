/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Zero
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.Sobolev.W1p.ConnectedComponents

/-!
# Exact variational corrections as gradient projections

For a subspace of `H¹₀(Ω)` whose gradient image admits an orthogonal projection, the exact
Poisson energy correction is characterized by that projection. In positive dimension the
correction exists uniquely, since the weak gradient is injective on `H¹₀(Ω)`. In particular,
this applies to finite-dimensional local and coarse finite element spaces without requiring
a Poincaré constant or boundary regularity.

This is the energy-projection interpretation of exact subspace solves in Toselli–Widlund,
*Domain Decomposition Methods*, §§2.2 and 3.1–3.3.
-/

public section

open MeasureTheory TopologicalSpace
open scoped InnerProductSpace ENNReal

namespace TauCeti

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {V : Submodule ℝ (W1p0 μ Ω 2)}
  [(V.map (W1p.gradient.toLinearMap.comp (W1p0 μ Ω 2).subtype)).HasOrthogonalProjection]

/-- A correction in `V` solves the variational problem exactly when its gradient is the
orthogonal projection of the input gradient onto the gradient image of `V`. -/
theorem W1p0.gradient_eq_starProjection_iff {u : W1p μ Ω 2} {w : W1p0 μ Ω 2} (hw : w ∈ V) :
    W1p.gradient (w : W1p μ Ω 2) =
        (V.map (W1p.gradient.toLinearMap.comp (W1p0 μ Ω 2).subtype)).starProjection
          (W1p.gradient u) ↔
      ∀ v ∈ V, ⟪W1p.gradient (u - (w : W1p μ Ω 2)),
        W1p.gradient (v : W1p μ Ω 2)⟫_ℝ = 0 := by
  constructor
  · intro h v hv
    rw [map_sub, h]
    exact (V.map _).starProjection_inner_eq_zero _ _ ⟨v, hv, rfl⟩
  · intro h
    symm
    apply (V.map _).eq_starProjection_of_mem_of_inner_eq_zero ⟨w, hw, rfl⟩
    rintro g ⟨v, hv, rfl⟩
    simpa only [map_sub, LinearMap.comp_apply, Submodule.subtype_apply,
      ContinuousLinearMap.coe_coe] using h v hv

/-- In positive dimension the exact energy correction in a zero-boundary subspace exists
uniquely whenever its gradient image admits an orthogonal projection. -/
theorem W1p.existsUnique_energyCorrection [Nontrivial E] (u : W1p μ Ω 2) :
    ∃! w : W1p0 μ Ω 2, w ∈ V ∧
      ∀ v ∈ V, ⟪W1p.gradient (u - (w : W1p μ Ω 2)),
        W1p.gradient (v : W1p μ Ω 2)⟫_ℝ = 0 := by
  obtain ⟨w, hw, heq⟩ :=
    (V.map (W1p.gradient.toLinearMap.comp (W1p0 μ Ω 2).subtype)).starProjection_apply_mem
      (W1p.gradient u)
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, ContinuousLinearMap.coe_coe] at heq
  refine ExistsUnique.intro w ⟨hw, (W1p0.gradient_eq_starProjection_iff hw).mp heq⟩ ?_
  intro z hz
  have hzproj := (W1p0.gradient_eq_starProjection_iff hz.1).mpr hz.2
  apply sub_eq_zero.mp
  apply W1p0.eq_zero_of_gradient_eq_zero (by simp : (2 : ℝ≥0∞) ≠ ∞)
  simp only [Submodule.coe_sub, map_sub, hzproj, heq, sub_self]

end TauCeti
