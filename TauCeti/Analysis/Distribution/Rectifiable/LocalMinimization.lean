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
homological comparison and proves that minimization restricts to smaller regions and that a
locally minimizing boundary with a compactly supported integral filling vanishes.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, Definition 33.1. We use a homological
  variant allowing only boundaries of integral currents supported in the comparison region.
* H. Federer, *Geometric Measure Theory*, §5.4 (mass-minimizing currents).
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
there. This is a homological variant of Simon's Definition 33.1: the filling current itself
must be supported in the comparison region, so arbitrary compactly supported cycles are not
admissible perturbations. -/
def IsLocallyMassMinimizingOn (T : 𝒞[k]) (U : Set E) : Prop :=
  IsLocallyIntegral T ∧
    ∀ W : Set E, IsOpen W → IsCompact (closure W) → closure W ⊆ U ∩ (Ω : Set E) →
      ∀ Q : 𝒞[k + 1], IsCompactlySupportedIntegralCurrent Q → dsupport Q ⊆ W →
        localMass T W ≤ localMass (T + Q ∘L extDerivCLM) W

/-- Construct a local mass minimizer from local integrality and the comparison inequalities. -/
theorem IsLocallyMassMinimizingOn.of_le {T : 𝒞[k]} {U : Set E}
    (hT : IsLocallyIntegral T)
    (hle : ∀ W : Set E, IsOpen W → IsCompact (closure W) → closure W ⊆ U ∩ (Ω : Set E) →
      ∀ Q : 𝒞[k + 1], IsCompactlySupportedIntegralCurrent Q → dsupport Q ⊆ W →
        localMass T W ≤ localMass (T + Q ∘L extDerivCLM) W) :
    IsLocallyMassMinimizingOn T U :=
  ⟨hT, hle⟩

/-- A compact integral boundary perturbation in a comparison region cannot decrease its mass. -/
theorem IsLocallyMassMinimizingOn.localMass_le {T : 𝒞[k]} {U W : Set E}
    (hT : IsLocallyMassMinimizingOn T U) (hWo : IsOpen W) (hWc : IsCompact (closure W))
    (hW : closure W ⊆ U ∩ (Ω : Set E)) {Q : 𝒞[k + 1]}
    (hQ : IsCompactlySupportedIntegralCurrent Q) (hQW : dsupport Q ⊆ W) :
    localMass T W ≤ localMass (T + Q ∘L extDerivCLM) W :=
  hT.2 W hWo hWc hW Q hQ hQW

/-- A local mass minimizer is locally integral. -/
theorem IsLocallyMassMinimizingOn.isLocallyIntegral {T : 𝒞[k]} {U : Set E}
    (hT : IsLocallyMassMinimizingOn T U) : IsLocallyIntegral T :=
  hT.1

/-- Restricting the comparison regions preserves local minimization. -/
theorem IsLocallyMassMinimizingOn.mono {T : 𝒞[k]} {U U' : Set E}
    (hT : IsLocallyMassMinimizingOn T U') (h : U ⊆ U') : IsLocallyMassMinimizingOn T U :=
  .of_le hT.isLocallyIntegral fun _ hWo hWc hW _ hQ hQW ↦
    hT.localMass_le hWo hWc (hW.trans (inter_subset_inter_left _ h)) hQ hQW

/-- The zero locally integral current minimizes mass on every set. -/
@[simp]
theorem isLocallyMassMinimizingOn_zero (U : Set E) :
    IsLocallyMassMinimizingOn (0 : 𝒞[k]) U := by
  refine .of_le isLocallyIntegral_zero fun W _ _ _ Q _ _ ↦ ?_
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
  have hmass := hT.localMass_le hWo hWc (hWU.trans (inter_subset_inter_left _ interior_subset))
    hQ.neg (by simpa only [FunLike.coe_neg, dsupport_neg] using hQW)
  have hzero : localMass (Q ∘L extDerivCLM) W = 0 := by
    simpa only [neg_comp, add_neg_cancel, FunLike.coe_zero, localMass_zero, nonpos_iff_eq_zero]
      using hmass
  have hdisj := ((localMass_eq_zero_iff_isVanishingOn _ _).1 hzero).disjoint_dsupport hWo
  apply eq_zero_of_dsupport_subset_empty
  intro x hx
  exact (Set.disjoint_left.1 hdisj (hQW (dsupport_comp_extDerivCLM_subset Q hx)) hx).elim

end Distribution
