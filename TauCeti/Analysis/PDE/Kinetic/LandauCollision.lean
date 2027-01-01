/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Kinetic.LandauKernel
public import TauCeti.Dynamics.HardSphere.Maxwellian

/-!
# Maxwellian equilibria of the Landau collision operator

In the strong divergence form of the Landau equation, the flux between two velocities
vanishes for Maxwellians with common mean and inverse temperature. The derivative bracket
is parallel to the relative velocity, which the Landau kernel annihilates.

## References

* N. Guillen and L. Silvestre, *The Landau equation does not blow up*, (1.1)–(1.2).
-/

public section

open Matrix MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace

namespace TauCeti

/-- Directional derivative of a Maxwellian with arbitrary mass factor. -/
theorem HardSphere.fderiv_const_mul_maxwellian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (m β : ℝ) (u v x : E) :
    fderiv ℝ (fun y => m * HardSphere.maxwellian β u y) v x =
      -β * (m * HardSphere.maxwellian β u v) * ⟪v - u, x⟫ := by
  simp only [HardSphere.maxwellian_apply, div_eq_mul_inv]
  have h := ((hasFDerivAt_sub_const (𝕜 := ℝ) (x := v) u).norm_sq.const_mul (-β)).mul_const (2 : ℝ)⁻¹
  have hd := h.exp.const_mul
    ((β * (2 * Real.pi)⁻¹) ^ ((Module.finrank ℝ E : ℝ) * (2 : ℝ)⁻¹))
  rw [(hd.const_mul m).fderiv]
  simp [inner_sub_left]
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Pairwise flux in the Landau collision operator, before integration in the partner velocity. -/
noncomputable def landauFlux (α : ℝ → ℝ) (g h : EuclideanSpace ℝ ι → ℝ)
    (v w : EuclideanSpace ℝ ι) : ι → ℝ :=
  landauKernel α (v - w) *ᵥ fun j =>
    g w * fderiv ℝ h v (EuclideanSpace.single j 1) -
      h v * fderiv ℝ g w (EuclideanSpace.single j 1)

/-- The strong Landau collision operator, the velocity divergence of the integrated flux.
Its classical interpretation requires convergence and differentiability of the integrals. -/
noncomputable def landauCollision (α : ℝ → ℝ) (g h : EuclideanSpace ℝ ι → ℝ)
    (v : EuclideanSpace ℝ ι) : ℝ :=
  ∑ i, fderiv ℝ (fun y => ∫ w, landauFlux α g h y w i) v (EuclideanSpace.single i 1)

open HardSphere

/-- Common drift and inverse temperature give zero pairwise flux, even for distinct masses. -/
theorem landauFlux_maxwellian (α : ℝ → ℝ) (m n β : ℝ) (u v w : EuclideanSpace ℝ ι) :
    landauFlux α (fun y => m * maxwellian β u y) (fun y => n * maxwellian β u y) v w = 0 := by
  let c := -β * (m * maxwellian β u w) * (n * maxwellian β u v)
  unfold landauFlux
  trans landauKernel α (v - w) *ᵥ (c • (⇑(v - w)))
  · congr 1
    funext j
    simp [fderiv_const_mul_maxwellian, EuclideanSpace.inner_single_right, c]
    ring
  · rw [mulVec_smul, landauKernel_mulVec_self, smul_zero]

/-- Maxwellians with common drift and inverse temperature are Landau equilibria. -/
theorem landauCollision_maxwellian (α : ℝ → ℝ) (m n β : ℝ) (u v : EuclideanSpace ℝ ι) :
    landauCollision α (fun y => m * maxwellian β u y) (fun y => n * maxwellian β u y) v = 0 := by
  simp [landauCollision, landauFlux_maxwellian]

end TauCeti
