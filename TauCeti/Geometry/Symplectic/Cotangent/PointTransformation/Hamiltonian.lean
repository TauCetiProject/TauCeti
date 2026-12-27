/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.PointTransformation.Transition
public import TauCeti.Geometry.Symplectic.Cotangent.PointTransformation.Form
public import TauCeti.Geometry.Symplectic.Hamiltonian.Transport
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Const

/-!
# Hamiltonian densities in a phase chart

For two local representatives related by the density multiplier, the phase
derivative carries one Hamiltonian vector to the other. The Poisson bracket
of two such representatives transforms as a density. These statements concern
a single fibre, with no claim about inversion on a space of sections.
-/

public section

noncomputable section

open TauCeti Filter Topology

namespace OpenPartialHomeomorph

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable (e : OpenPartialHomeomorph E F) {r : ℝ} (hr : r ≠ 0)
  (he : ContDiffOn ℝ 1 e e.source) (hg : ContDiffOn ℝ 1 e.symm e.target)
  {z : E × StrongDual ℝ E} (hz : z.1 ∈ e.source)
  (hA : DifferentiableAt ℝ (fderiv ℝ e.symm) (e z.1))
  {H : E × StrongDual ℝ E → ℝ} {K : F × StrongDual ℝ F → ℝ}

include hz hA

/-- Change of the differential, including at a point where both totalized derivatives
are zero by failure of differentiability. -/
theorem fderiv_comp_cotangentLift
    (h : K ∘ e.cotangentLift r hr he hg =ᶠ[𝓝 z] r • H)
    (v : E × StrongDual ℝ E) :
    let T := e.cotangentLift r hr he hg
    fderiv ℝ K (T z) (fderiv ℝ T z v) = r * fderiv ℝ H z v := by
  let t := e.cotangentLift r hr he hg
  have hzt : z ∈ t.source := by rwa [cotangentLift_source]
  have hi := e.isInvertible_fderiv_cotangentLift r hr he hg hz hA
  have hd := t.fderiv_comp_of_isInvertible hzt hi K
  rw [h.fderiv_eq, fderiv_const_smul_field] at hd
  exact DFunLike.congr_fun hd.symm v

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Hamiltonian vectors map to Hamiltonian vectors, with the scale factors in the
two-form and the Hamiltonian cancelling. -/
theorem fderiv_cotangentLift_hamiltonianVectorField
    (h : K ∘ e.cotangentLift r hr he hg =ᶠ[𝓝 z] r • H) :
    let T := e.cotangentLift r hr he hg
    fderiv ℝ T z (strongDualCotangentSymplecticForm.hamiltonianVectorField H z) =
      strongDualCotangentSymplecticForm.hamiltonianVectorField K (T z) := by
  obtain ⟨hf, hg'⟩ := e.differentiableAt_and_differentiableAt_symm_of_contDiffOn
    he hg one_ne_zero hz
  have hi := e.isInvertible_fderiv_cotangentLift r hr he hg hz hA
  refine SymplecticForm.map_hamiltonianVectorField_of_surjective hi.surjective ?_
    (e.fderiv_comp_cotangentLift hr he hg hz hA h)
  rw [coe_cotangentLift]
  exact strongDualCotangentSymplecticForm_fderiv_cotangentPointTransform r hf hg' hA
    (e.eventually_left_inverse hz)

/-- The bracket of two local Hamiltonian densities acquires one density multiplier. -/
theorem poissonBracket_cotangentLift
    {H' : E × StrongDual ℝ E → ℝ} {K' : F × StrongDual ℝ F → ℝ}
    (h : K ∘ e.cotangentLift r hr he hg =ᶠ[𝓝 z] r • H)
    (h' : K' ∘ e.cotangentLift r hr he hg =ᶠ[𝓝 z] r • H') :
    strongDualCotangentSymplecticForm.poissonBracket K K'
      (e.cotangentLift r hr he hg z) =
      r * strongDualCotangentSymplecticForm.poissonBracket H H' z := by
  obtain ⟨hf, hg'⟩ := e.differentiableAt_and_differentiableAt_symm_of_contDiffOn
    he hg one_ne_zero hz
  have hi := e.isInvertible_fderiv_cotangentLift r hr he hg hz hA
  refine SymplecticForm.poissonBracket_eq_mul_of_surjective hi.surjective ?_
    (e.fderiv_comp_cotangentLift hr he hg hz hA h)
    (e.fderiv_comp_cotangentLift hr he hg hz hA h')
  rw [coe_cotangentLift]
  exact strongDualCotangentSymplecticForm_fderiv_cotangentPointTransform r hf hg' hA
    (e.eventually_left_inverse hz)

end OpenPartialHomeomorph
