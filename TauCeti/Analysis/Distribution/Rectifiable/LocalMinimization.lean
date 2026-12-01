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
comparison and proves restriction to smaller minimization regions, vanishing of locally
minimizing boundaries with compact integral fillings, and lower semicontinuity of regional
mass under weak convergence.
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

/-- A locally minimizing boundary vanishes if it has a compactly supported integral filling
whose support lies in the interior of the minimization region. -/
theorem IsLocallyMassMinimizingOn.eq_zero_of_boundary {Q : 𝒞[k + 1]} {U : Set E}
    (hT : IsLocallyMassMinimizingOn (Q ∘L extDerivCLM) U)
    (hQ : IsCompactlySupportedIntegralCurrent Q) (hQU : dsupport Q ⊆ interior U) :
    Q ∘L extDerivCLM = 0 := by
  obtain ⟨W, hWo, hQW, hWU, hWc⟩ := exists_open_between_and_isCompact_closure
    hQ.isCompact_dsupport (isOpen_interior.inter Ω.isOpen)
    (subset_inter hQU hQ.dsupport_subset)
  have hmass := hT.2 W hWo hWc (hWU.trans (inter_subset_inter_left _ interior_subset))
    (-Q) hQ.neg (by simpa only [FunLike.coe_neg, dsupport_neg] using hQW)
  have hzero : localMass (Q ∘L extDerivCLM) W = 0 := by
    simpa only [neg_comp, add_neg_cancel, FunLike.coe_zero, localMass_zero, nonpos_iff_eq_zero]
      using hmass
  have hdisj := ((localMass_eq_zero_iff_isVanishingOn _ _).1 hzero).disjoint_dsupport hWo
  apply eq_zero_of_dsupport_subset_empty
  intro x hx
  exact (Set.disjoint_left.1 hdisj (hQW (dsupport_comp_extDerivCLM_subset Q hx)) hx).elim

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
