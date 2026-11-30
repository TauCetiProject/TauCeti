/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Rectifiable.Integral

/-!
# Local mass minimization for integral currents

A locally integral current minimizes locally when compactly supported integral boundary
perturbations cannot decrease its mass in the comparison region. This file defines that
comparison and proves restriction to smaller minimization regions, together with lower
semicontinuity of regional mass under weak convergence.
-/

public section

open ContinuousLinearMap Filter Set TestFunction TopologicalSpace
open scoped Distributions ENNReal Topology

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {k : ℕ}

local notation "𝒞[" k "]" => 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ

/-- A locally integral current minimizes mass on `U` if adding the boundary of a compactly
supported integral current in a relatively compact open comparison region cannot decrease mass
there. -/
@[expose] def IsLocallyMassMinimizingOn (T : 𝒞[k]) (U : Set E) : Prop :=
  IsLocallyIntegral T ∧
    ∀ W : Set E, IsOpen W → IsCompact (closure W) → closure W ⊆ U ∩ (Ω : Set E) →
      ∀ Q : 𝒞[k + 1], IsCompactlySupportedIntegralCurrent Q → dsupport Q ⊆ W →
        localMass T W ≤ localMass (T + Q ∘L extDerivCLM) W

/-- A local mass minimizer is locally integral. -/
theorem IsLocallyMassMinimizingOn.isLocallyIntegral {T : 𝒞[k]} {U : Set E}
    (hT : IsLocallyMassMinimizingOn T U) : IsLocallyIntegral T :=
  hT.1

/-- Restricting the comparison regions preserves local minimization. -/
theorem IsLocallyMassMinimizingOn.mono {T : 𝒞[k]} {U U' : Set E}
    (hT : IsLocallyMassMinimizingOn T U') (h : U ⊆ U') : IsLocallyMassMinimizingOn T U :=
  ⟨hT.1, fun W hWo hWc hW ↦ hT.2 W hWo hWc (hW.trans (inter_subset_inter_left _ h))⟩

/-- The zero locally integral current minimizes mass on every set. -/
theorem isLocallyMassMinimizingOn_zero (U : Set E) :
    IsLocallyMassMinimizingOn (0 : 𝒞[k]) U := by
  refine ⟨isLocallyIntegral_zero, fun W _ _ _ Q _ _ ↦ ?_⟩
  simp only [FunLike.coe_zero, localMass_zero, zero_le]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Local mass is lower semicontinuous under convergence against the smooth test forms. -/
theorem localMass_le_liminf_of_tendsto_apply {T : 𝒞[k]} {Tn : ℕ → 𝒞[k]}
    (W : Set E) (hT : ∀ φ, Tendsto (fun i ↦ Tn i φ) atTop (𝓝 (T φ))) :
    localMass T W ≤ liminf (fun i ↦ localMass (Tn i) W) atTop := by
  calc
    localMass T W ≤ liminf (fun S : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) → ℝ ↦ localMass S W)
        (𝓝 (T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) → ℝ)) :=
      LowerSemicontinuousAt.le_liminf (lowerSemicontinuous_localMass W T)
    _ ≤ liminf (fun S ↦ localMass S W) (map (fun i ↦ ⇑(Tn i)) atTop) :=
      liminf_le_liminf_of_le (tendsto_pi_nhds.2 hT)
    _ = _ := (liminf_comp _ _ _).symm

end Distribution
