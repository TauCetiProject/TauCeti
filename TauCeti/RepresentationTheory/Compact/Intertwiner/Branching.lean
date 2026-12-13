/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Compact.Intertwiner.Basic
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Schur averaging for a multiplicity-one summand

If `e : V → W` is an isometric intertwiner and generates the intertwiner space, then pairing a
matrix coefficient of `W` with one of `V` only sees their components along the summand `e(V)`.
The adjoint of `e` reads those components in the coordinates of `V`. This is the compact-group
calculation used for pairings of scalar automorphic forms after restriction of their types.
The proof uses the Haar averaging and trace argument of Schur orthogonality (Bump, *Lie Groups*,
2nd ed., Chapter 2), with `ContRepresentation.averageIntertwiner` for the two different types.
-/

public section

open scoped InnerProductSpace

namespace ContRepresentation

variable {𝕜 H V W : Type*} [RCLike 𝕜] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [MeasurableSpace H] [BorelSpace H]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [CompleteSpace W]

/-- If all intertwiners into `ρ` are scalar multiples of the isometric embedding `e`, then the
Haar pairing of a coefficient of `π` with a coefficient of `ρ`, multiplied by `dim V`, is the
product of two pairings obtained by projecting the vectors of `ρ` along the adjoint of `e`. -/
theorem schur_orthogonality_branching (π : ContRepresentation 𝕜 H V) (hπ : Continuous π)
    (ρ : ContRepresentation 𝕜 H W) (hρ : Continuous ρ) (hunitary : ρ.IsUnitary)
    (e : ContIntertwiningMap π ρ) (he : Isometry e)
    (hmul : ∀ f : ContIntertwiningMap π ρ, ∃ c : 𝕜, f = c • e)
    (v x : V) (w y : W) :
    (Module.finrank 𝕜 V : 𝕜) *
        ⟪matrixCoeffLp π hπ v x, matrixCoeffLp ρ hρ w y⟫_𝕜 =
      ⟪w, e v⟫_𝕜 * ⟪e x, y⟫_𝕜 := by
  let : CompleteSpace V := FiniteDimensional.completeSpace 𝕜 V
  let : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ 𝕜 V
  let : NormedSpace ℝ W := NormedSpace.restrictScalars ℝ 𝕜 W
  have hπ' (z : V) : Continuous fun g ↦ π g z := hπ.clm_apply continuous_const
  have hρ' (z : W) : Continuous fun g ↦ ρ g z := hρ.clm_apply continuous_const
  let E := e.toContinuousLinearMap
  let T := InnerProductSpace.rankOne 𝕜 y x
  have hE : E.adjoint.comp E = ContinuousLinearMap.id 𝕜 V :=
    (ContinuousLinearMap.isometry_iff_adjoint_comp_self E).mp he
  have hnorm (z : V) : ‖e z‖ = ‖z‖ := by simpa using he.dist_eq z 0
  have hπu : π.IsUnitary := (π.isUnitary_iff_norm_map).mpr fun g z ↦ by
    rw [← hnorm (π g z), e.isIntertwining, hunitary.norm_map, hnorm]
  let D := e.adjoint hπu hunitary
  obtain ⟨c, hc⟩ := hmul (averageIntertwiner π hπ' ρ hρ' T)
  have havg : averageOperator π hπ' ρ hρ' T = c • E := by
    simpa only [toContinuousLinearMap_averageIntertwiner,
      ContIntertwiningMap.toContinuousLinearMap_smul, E] using
        congrArg ContIntertwiningMap.toContinuousLinearMap hc
  -- Composing with the adjoint brings the average back to an endomorphism with a trace.
  have hcomp : E.adjoint.comp (averageOperator π hπ' ρ hρ' T) =
      averageOperator π hπ' π hπ' (E.adjoint.comp T) := by
    simpa only [D, E, ContIntertwiningMap.toContinuousLinearMap_adjoint] using
      D.comp_averageOperator (hπ := hπ') (hρ := hρ') hπ' T
  have htrace_id : (c • ContinuousLinearMap.id 𝕜 V).trace 𝕜 V =
      c * (Module.finrank 𝕜 V : 𝕜) := by
    simp only [ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id, map_smul,
      LinearMap.trace_id, smul_eq_mul]
  have htrace_rankOne : (E.adjoint.comp T).trace 𝕜 V = ⟪e x, y⟫_𝕜 := calc
    _ = ⟪x, E.adjoint y⟫_𝕜 := by
      rw [InnerProductSpace.comp_rankOne y x E.adjoint, InnerProductSpace.trace_rankOne]
    _ = _ := by
      simpa only [E, ContIntertwiningMap.toContinuousLinearMap_apply] using
        E.adjoint_inner_right x y
  have hscalar : c * (Module.finrank 𝕜 V : 𝕜) = ⟪e x, y⟫_𝕜 := by
    have h := trace_averageOperator π hπ' (E.adjoint.comp T)
    rwa [← hcomp, havg, ContinuousLinearMap.comp_smul, hE, htrace_id, htrace_rankOne] at h
  rw [inner_matrixCoeffLp_eq_inner_averageOperator π hπ ρ hρ hunitary, havg]
  simp only [smul_apply, inner_smul_right, E]
  linear_combination ⟪w, e v⟫_𝕜 * hscalar

end ContRepresentation
