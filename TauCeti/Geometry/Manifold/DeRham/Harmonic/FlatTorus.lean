/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Harmonic.TopDegree
public import TauCeti.Geometry.Manifold.Riemannian.FlatTorus.CoordinateForm

/-!
# Harmonic constant area forms on the flat two-torus

On the flat torus `T² = ℝ² / ℤ²` (`TauCeti.FlatTorus 2`), with its flat metric and the standard
orientation (`TauCeti.FlatTorus.orientation`), the constant multiples `c dx₀ ∧ dx₁`
(`TauCeti.FlatTorus.funVolumeForm` of a constant function) have vanishing Hodge Laplacian, by
`TauCeti.FlatTorus.hodgeLaplacian_funVolumeForm`. So they are harmonic
(`TauCeti.FlatTorus.funVolumeForm_const_mem_harmonicForms`), and each is its own harmonic
projection (`TauCeti.FlatTorus.harmonicProjectionTop_funVolumeForm_const`), for the harmonic
projection of `TauCeti.Geometry.Manifold.DeRham.Harmonic.TopDegree`.

## Main results

* `TauCeti.FlatTorus.funVolumeForm_const_mem_harmonicForms`,
  `TauCeti.FlatTorus.harmonicProjectionTop_funVolumeForm_const`: `c dx₀ ∧ dx₁` is harmonic.

## References

* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer (1983), §6.10 (the Green operator).
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti

local notation "ℝ^" n => EuclideanSpace ℝ (Fin n)

namespace FlatTorus

/-- `c dx₀ ∧ dx₁` is harmonic on the flat torus. -/
theorem funVolumeForm_const_mem_harmonicForms (c : ℝ) :
    funVolumeForm (fun _ ↦ c) contDiff_const (fun _ ↦ rfl) ∈
      harmonicForms (orientation 2) (by norm_num : 1 + 1 + 0 = 2) := by
  rw [mem_harmonicForms, hodgeLaplacian_funVolumeForm _ _ contDiff_const (fun _ ↦ rfl)
      contDiff_const (fun _ ↦ rfl) (deriv_const' c) (deriv_const' (0 : ℝ)), neg_eq_zero,
    funVolumeForm_eq_smul _ _ contDiff_const (fun _ ↦ rfl) 0 fun _ ↦ (zero_mul (1 : ℝ)).symm,
    zero_smul]

/-- `c dx₀ ∧ dx₁` is its own harmonic projection. -/
theorem harmonicProjectionTop_funVolumeForm_const (c : ℝ) :
    (harmonicProjectionTop (orientation 2) (by norm_num : 1 + 1 + 0 = 2)
        (funVolumeForm (fun _ ↦ c) contDiff_const (fun _ ↦ rfl)) :
        SmoothForm 𝓘(ℝ, ℝ^2) (FlatTorus 2) ℝ 2) =
      funVolumeForm (fun _ ↦ c) contDiff_const (fun _ ↦ rfl) :=
  coe_harmonicProjectionTop_of_mem _ _ (funVolumeForm_const_mem_harmonicForms c)

end FlatTorus

end TauCeti
