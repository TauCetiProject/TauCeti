/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Compact.Intertwiner.Basic
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic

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

open MeasureTheory TauCeti
open scoped InnerProductSpace

namespace ContRepresentation

variable {H V W : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [MeasurableSpace H] [BorelSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- If all intertwiners into `ρ` are scalar multiples of the isometric embedding `e`, then the
Haar pairing of a coefficient of `π` with a coefficient of `ρ`, multiplied by `dim V`, is the
product of two pairings obtained by projecting the vectors of `ρ` along the adjoint of `e`. -/
theorem schur_orthogonality_branching (π : ContRepresentation ℂ H V) (hπ : Continuous π)
    (ρ : ContRepresentation ℂ H W) (hρ : Continuous ρ) (hunitary : ρ.IsUnitary)
    (e : ContIntertwiningMap π ρ) (he : Isometry e)
    (hmul : ∀ f : ContIntertwiningMap π ρ, ∃ c : ℂ, f = c • e)
    (v x : V) (w y : W) :
    (Module.finrank ℂ V : ℂ) *
        ⟪matrixCoeffLp π hπ v x, matrixCoeffLp ρ hρ w y⟫_ℂ =
      ⟪w, e v⟫_ℂ * ⟪e x, y⟫_ℂ := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  let E := e.toContinuousLinearMap
  let T := InnerProductSpace.rankOne ℂ y x
  have hE : E.adjoint.comp E = ContinuousLinearMap.id ℂ V :=
    (ContinuousLinearMap.isometry_iff_adjoint_comp_self E).mp he
  have hnorm (z : V) : ‖e z‖ = ‖z‖ := by simpa using he.dist_eq z 0
  have hπu : π.IsUnitary := (π.isUnitary_iff_norm_map).mpr fun g z ↦ by
    rw [← hnorm (π g z), e.isIntertwining, hunitary.norm_map, hnorm]
  let D := e.adjoint hπu hunitary
  obtain ⟨c, hc⟩ := hmul (averageIntertwiner π hπ ρ hρ T)
  have havg : averageOperator π hπ ρ hρ T = c • E := by
    simpa only [toContinuousLinearMap_averageIntertwiner,
      ContIntertwiningMap.toContinuousLinearMap_smul, E] using
        congrArg ContIntertwiningMap.toContinuousLinearMap hc
  -- Composing with the adjoint brings the average back to an endomorphism with a trace.
  have hcomp : E.adjoint.comp (averageOperator π hπ ρ hρ T) =
      averageOperator π hπ π hπ (E.adjoint.comp T) := by
    ext z
    simp only [ContinuousLinearMap.comp_apply, averageOperator_apply]
    have hcont : Continuous fun g ↦ ρ g⁻¹ (T (π g z)) :=
      (hρ.comp continuous_inv).clm_apply (T.continuous.comp (hπ.clm_apply continuous_const))
    have hint := hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      (μ := haarProb H)
    rw [← E.adjoint.integral_comp_comm hint]
    apply integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    simpa only [D, E, ContIntertwiningMap.adjoint_apply] using D.isIntertwining g⁻¹ (T (π g z))
  have hT : E.adjoint.comp T = InnerProductSpace.rankOne ℂ (E.adjoint y) x := by
    ext z
    simp [T, InnerProductSpace.rankOne_apply]
  have hscalar : c * (Module.finrank ℂ V : ℂ) = ⟪e x, y⟫_ℂ := by
    have h := trace_averageOperator π hπ (E.adjoint.comp T)
    rw [← hcomp, havg, ContinuousLinearMap.comp_smul, hE, hT] at h
    simpa only [ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id, map_smul,
      LinearMap.trace_id, smul_eq_mul, InnerProductSpace.trace_rankOne,
      ContinuousLinearMap.adjoint_inner_right, E, ContIntertwiningMap.toContinuousLinearMap_apply]
      using h
  rw [inner_matrixCoeffLp_eq_inner_averageOperator π hπ ρ hρ hunitary, havg]
  simp only [smul_apply, inner_smul_right, E]
  linear_combination ⟪w, e v⟫_ℂ * hscalar

end ContRepresentation
