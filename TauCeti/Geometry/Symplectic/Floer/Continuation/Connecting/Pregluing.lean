/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Connecting
public import TauCeti.Geometry.Symplectic.Floer.Pregluing
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Ends

/-!
# Pre-gluing Floer cylinders with a common end

Let `u` be a Floer cylinder from `x₀` to `x` and `v` a Floer cylinder from `x` to `x₁`, possibly for
different domain-dependent data, where `x` is an orbit of a smooth Hamiltonian. This file records
that the pre-glued maps `w_R` of `u` and `v` (`TauCeti.Floer.preglue`) are smooth, jointly with the
gluing parameter `R`
(`TauCeti.SymplecticForm.contDiff_uncurry_preglue_of_mem_connectingCylinderSet`), and of period one
in `t` (`TauCeti.SymplecticForm.periodic_preglue_of_mem_connectingCylinderSet`).

This covers both a pair of continuation cylinders of consecutive homotopies and a connecting
trajectory followed by a continuation cylinder, since connecting trajectories are the Floer
cylinders for data that do not depend on `s`
(`TauCeti.SymplecticForm.mem_connectingCylinderSet_comp_snd_iff`).

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), 143–229, Lecture 3, on gluing.
-/

public section

open Filter Function

namespace TauCeti.SymplecticForm

open Floer

section Smooth

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J₁ J₂ : ℝ × ℝ → V → AlmostComplexStructure V}
  {Ks₁ Kt₁ Ks₂ Kt₂ : ℝ × ℝ → V → ℝ} {H : ℝ → V → ℝ} {B₁ B₂ : Set V} {x₀ x x₁ : ℝ → V}
  {u v : ℝ × ℝ → V}

/-- **Pre-glued Floer cylinders are smooth**, jointly with the gluing parameter, when the loop at
which the two cylinders meet is an orbit of a smooth Hamiltonian. -/
theorem contDiff_uncurry_preglue_of_mem_connectingCylinderSet
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hu : u ∈ ω.connectingCylinderSet J₁ Ks₁ Kt₁ B₁ x₀ x)
    (hv : v ∈ ω.connectingCylinderSet J₂ Ks₂ Kt₂ B₂ x x₁) :
    ContDiff ℝ (⊤ : ℕ∞) (uncurry (preglue x u v)) := by
  obtain ⟨⟨_, huE⟩, -, -⟩ := mem_connectingCylinderSet.1 hu
  obtain ⟨⟨_, hvE⟩, -, -⟩ := mem_connectingCylinderSet.1 hv
  have hxs : ContDiff ℝ (⊤ : ℕ∞) x :=
    (ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := ⊤) (by simpa using hH) hx).of_le
      (by simp)
  exact contDiff_iff_contDiffAt.2 fun _ ↦ contDiffAt_uncurry_preglue hxs.contDiffAt
    (contDiff_of_mem_floerCylinderSet huE).contDiffAt
    (contDiff_of_mem_floerCylinderSet hvE).contDiffAt

end Smooth

section Periodic

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J₁ J₂ : ℝ × ℝ → V → AlmostComplexStructure V}
  {Ks₁ Kt₁ Ks₂ Kt₂ : ℝ × ℝ → V → ℝ} {B₁ B₂ : Set V} {x₀ x x₁ : ℝ → V} {u v : ℝ × ℝ → V}

/-- Pre-glued Floer cylinders have period one in `t`. -/
theorem periodic_preglue_of_mem_connectingCylinderSet
    (hu : u ∈ ω.connectingCylinderSet J₁ Ks₁ Kt₁ B₁ x₀ x)
    (hv : v ∈ ω.connectingCylinderSet J₂ Ks₂ Kt₂ B₂ x x₁) (R s : ℝ) :
    Periodic (fun t ↦ preglue x u v R (s, t)) 1 := by
  obtain ⟨⟨_, huE⟩, -, hup⟩ := mem_connectingCylinderSet.1 hu
  obtain ⟨⟨_, hvE⟩, -, -⟩ := mem_connectingCylinderSet.1 hv
  exact periodic_preglue (periodic_of_tendsto_of_mem_floerCylinderSet huE hup.tendsto_at)
    (periodic_of_mem_floerCylinderSet huE) (periodic_of_mem_floerCylinderSet hvE) s

end Periodic

end TauCeti.SymplecticForm
