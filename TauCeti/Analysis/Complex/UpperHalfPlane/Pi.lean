/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Holomorphy on finite products of upper half-planes

The coordinatewise inclusion of a finite product of upper half-planes into complex coordinate
space is holomorphic. Its inverse on the open product half-plane is coordinatewise
`UpperHalfPlane.ofComplex`. Consequently a function on the product is holomorphic exactly when
its extension by this inverse is complex differentiable on that open set.

This is the finite-product counterpart of Mathlib's `UpperHalfPlane.mdifferentiable_iff`.
It lets analytic constructions on a polyhalf-plane use the product manifold structure without
choosing an ordering of the coordinates.
-/

public section

open scoped UpperHalfPlane Manifold

namespace UpperHalfPlane

variable {ι : Type*} [Fintype ι]

/-- The coordinatewise inclusion of the product upper half-plane is holomorphic. -/
theorem mdifferentiable_pi_coe :
    MDifferentiable (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℂ)) 𝓘(ℂ, ι → ℂ)
      (fun z : ι → ℍ ↦ fun i ↦ (z i : ℂ)) := by
  exact mdifferentiable_pi_space_iff.mpr fun _ ↦
    mdifferentiable_coe.comp mdifferentiable_apply

/-- Coordinatewise `ofComplex` is holomorphic where every coordinate has positive imaginary
part. -/
theorem mdifferentiableAt_pi_ofComplex {z : ι → ℂ} (hz : ∀ i, 0 < (z i).im) :
    MDifferentiableAt 𝓘(ℂ, ι → ℂ) (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℂ))
      (fun z : ι → ℂ ↦ fun i ↦ ofComplex (z i)) z := by
  exact mdifferentiableAt_pi_iff.mpr fun i ↦
    (mdifferentiableAt_ofComplex (hz i)).comp z (differentiableAt_apply i z).mdifferentiableAt

/-- Holomorphy on the product manifold agrees with complex differentiability of the
coordinatewise `ofComplex` extension on the open product half-plane. -/
theorem mdifferentiable_pi_iff_differentiableOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : (ι → ℍ) → E} :
    MDifferentiable (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℂ)) 𝓘(ℂ, E) f ↔
      DifferentiableOn ℂ (fun z : ι → ℂ ↦ f (fun i ↦ ofComplex (z i)))
        {z | ∀ i, 0 < (z i).im} := by
  have hU : IsOpen {z : ι → ℂ | ∀ i, 0 < (z i).im} := by
    simpa [Set.pi, upperHalfPlaneSet] using
      isOpen_set_pi Set.finite_univ (fun (_ : ι) _ ↦ isOpen_upperHalfPlaneSet)
  constructor
  · intro hf z hz
    exact (mdifferentiableAt_iff_differentiableAt.mp
      ((hf _).comp z (mdifferentiableAt_pi_ofComplex hz))).differentiableWithinAt
  · intro hf z
    have hz : (fun i ↦ (z i : ℂ)) ∈ {z : ι → ℂ | ∀ i, 0 < (z i).im} :=
      fun i ↦ (z i).im_pos
    have hd := (hf _ hz).differentiableAt (hU.mem_nhds hz)
    simpa only [Function.comp_def, ofComplex_apply] using
      hd.mdifferentiableAt.comp z (mdifferentiable_pi_coe z)

end UpperHalfPlane
