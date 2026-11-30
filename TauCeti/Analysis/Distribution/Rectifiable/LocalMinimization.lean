/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Rectifiable.Integral

/-!
# Local minimization and recovery of mass for integral currents

A locally integral current minimizes locally when compactly supported integral boundary
perturbations cannot decrease its mass in the comparison region. In a weak limit, recovering
the limit current up to a small-mass residual by such perturbations gives convergence of the
local masses and passes minimization to the limit.

The integral perturbations used in the comparison retain their support in the chosen open
region. The construction of these perturbations by slicing and filling is geometric input.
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

/-- A recovery decomposition by integral boundary perturbations gives convergence of the mass
on a comparison region. The residuals are required to tend to zero in local mass there. -/
theorem tendsto_localMass_of_tendsto_apply_of_add_boundary_eq
    {T : 𝒞[k]} {Tn : ℕ → 𝒞[k]} {U W : Set E}
    (hTn : ∀ i, IsLocallyMassMinimizingOn (Tn i) U)
    (hT : ∀ φ, Tendsto (fun i ↦ Tn i φ) atTop (𝓝 (T φ)))
    (hWo : IsOpen W) (hWc : IsCompact (closure W)) (hW : closure W ⊆ U ∩ (Ω : Set E))
    {Q : ℕ → 𝒞[k + 1]} {R : ℕ → 𝒞[k]}
    (hQ : ∀ i, IsCompactlySupportedIntegralCurrent (Q i))
    (hQW : ∀ i, dsupport (Q i) ⊆ W)
    (hdecomp : ∀ i, Tn i + Q i ∘L extDerivCLM = T + R i)
    (hR : Tendsto (fun i ↦ localMass (R i) W) atTop (𝓝 0)) :
    Tendsto (fun i ↦ localMass (Tn i) W) atTop (𝓝 (localMass T W)) := by
  have hupper (i : ℕ) : localMass (Tn i) W ≤ localMass T W + localMass (R i) W := by
    calc
      localMass (Tn i) W ≤ localMass (Tn i + Q i ∘L extDerivCLM) W :=
        (hTn i).2 W hWo hWc hW (Q i) (hQ i) (hQW i)
      _ ≤ localMass T W + localMass (R i) W := hdecomp i ▸ localMass_add_le
  have ht : Tendsto (fun i ↦ localMass T W + localMass (R i) W) atTop
      (𝓝 (localMass T W)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hR
  refine tendsto_of_le_liminf_of_limsup_le (localMass_le_liminf_of_tendsto_apply W hT) ?_
  rw [← ht.limsup_eq]
  exact limsup_le_limsup (Eventually.of_forall hupper)

/-- Once recovery decompositions have been obtained in the relatively compact comparison
regions, weak convergence of local minimizers preserves minimization. -/
theorem isLocallyMassMinimizingOn_of_tendsto_apply_of_integral_recovery
    {T : 𝒞[k]} {Tn : ℕ → 𝒞[k]} {U : Set E}
    (hTn : ∀ i, IsLocallyMassMinimizingOn (Tn i) U) (hT : IsLocallyIntegral T)
    (hweak : ∀ φ, Tendsto (fun i ↦ Tn i φ) atTop (𝓝 (T φ)))
    (hrecovery : ∀ W : Set E, IsOpen W → IsCompact (closure W) →
      closure W ⊆ U ∩ (Ω : Set E) →
      ∃ (Q : ℕ → 𝒞[k + 1]) (R : ℕ → 𝒞[k]),
        (∀ i, IsCompactlySupportedIntegralCurrent (Q i)) ∧ (∀ i, dsupport (Q i) ⊆ W) ∧
        (∀ i, Tn i + Q i ∘L extDerivCLM = T + R i) ∧
        Tendsto (fun i ↦ localMass (R i) W) atTop (𝓝 0)) :
    IsLocallyMassMinimizingOn T U := by
  refine ⟨hT, fun W hWo hWc hW S hS hSW ↦ ?_⟩
  obtain ⟨Q, R, hQ, hQW, hdecomp, hR⟩ := hrecovery W hWo hWc hW
  have hmass := tendsto_localMass_of_tendsto_apply_of_add_boundary_eq hTn hweak
    hWo hWc hW hQ hQW hdecomp hR
  have hupper (i : ℕ) :
      localMass (Tn i) W ≤ localMass (T + S ∘L extDerivCLM) W + localMass (R i) W := by
    have hsupport : dsupport (Q i + S) ⊆ W := by
      simpa only [FunLike.coe_add] using
        (dsupport_add_subset (⇑(Q i)) ⇑S).trans (union_subset (hQW i) hSW)
    calc
      localMass (Tn i) W ≤ localMass (Tn i + (Q i + S) ∘L extDerivCLM) W :=
        (hTn i).2 W hWo hWc hW (Q i + S) ((hQ i).add hS) hsupport
      _ = localMass (T + S ∘L extDerivCLM + R i) W := by
        rw [add_comp, ← add_assoc, hdecomp i]
        congr 1
        abel_nf
      _ ≤ _ := localMass_add_le
  have ht : Tendsto (fun i ↦ localMass (T + S ∘L extDerivCLM) W + localMass (R i) W)
      atTop (𝓝 (localMass (T + S ∘L extDerivCLM) W)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hR
  exact le_of_tendsto_of_tendsto hmass ht (Eventually.of_forall hupper)

end Distribution
