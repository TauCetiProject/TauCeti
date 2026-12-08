/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.Antisymmetric
public import TauCeti.Analysis.PDE.Spectrum.Box
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.W1p.ContDiff

/-!
# A constant antisymmetric coefficient on the unit square

The principal coefficient `a = [[1, -1], [1, 1]] = 1 + J`, with `J = [[0, -1], [1, 0]]` the rotation
by a right angle, has the quadratic form `ξ · a ξ = ‖ξ‖²` of the Laplacian, and on
`H¹(Ω) × H¹₀(Ω)` its energy form is the Dirichlet form, which is symmetric
(`TauCeti.PDE.energyFormH1_one_add_const_smul_skew`). On `H¹(Ω) × H¹(Ω)` it is not: on the open
unit square `(0, 1)²`, the coordinate functions `x₀` and `x₁` have
`B(x₀, x₁) = ∫ ∇x₁ · a ∇x₀ = a₁₀ = 1` and `B(x₁, x₀) = a₀₁ = -1`, where
`B(u, v) = ∫_Ω ∇v · a ∇u` (`TauCeti.Examples.SkewUnitSquare.energyFormH1_eq_one_and_eq_neg_one`).
The constant antisymmetric part `J` contributes the boundary term `∫_Ω ∇v · J ∇u`, which vanishes
when `v` vanishes on the boundary, but not for the coordinate functions; in any dimension a nonzero
constant matrix added to the principal coefficient is seen this way
(`TauCeti.PDE.exists_energyFormH1_add_const_ne`).

## Main declarations

* `TauCeti.Examples.SkewUnitSquare.energyFormH1_eq_one_and_eq_neg_one`: the coordinate functions
  `x₀`, `x₁` on `(0, 1)²` have `B(x₀, x₁) = 1` and `B(x₁, x₀) = -1` for `a = [[1, -1], [1, 1]]`.
-/

public section

namespace TauCeti.Examples.SkewUnitSquare

open MeasureTheory PDE
open scoped Gradient

/-- The open unit square `(0, 1)²` has volume `1`. -/
private theorem volume_real_boxDomain_zero_one :
    volume.real (boxDomain (0 : Fin 2 → ℝ) 1 : Set (EuclideanSpace ℝ (Fin 2))) = 1 := by
  simp [Measure.real, volume_boxDomain]

/-- **On `H¹(Ω) × H¹(Ω)` a constant antisymmetric part leaves a boundary term.** On the open unit
square `(0, 1)²` with `a = [[1, -1], [1, 1]]` and `b = c = 0`, the elements `u, v ∈ H¹((0, 1)²)`
represented by the coordinate functions `x₀` and `x₁` satisfy `B(u, v) = 1` and `B(v, u) = -1`. So
the energy form is not symmetric on `H¹((0, 1)²)`, although on `H¹ × H¹₀` it is the Dirichlet
form (`TauCeti.PDE.energyFormH1_one_add_const_smul_skew`). -/
theorem energyFormH1_eq_one_and_eq_neg_one {u v : W1p volume (boxDomain (0 : Fin 2 → ℝ) 1) 2}
    (hu : W1p.value u =ᵐ[volume.restrict
      (boxDomain (0 : Fin 2 → ℝ) 1 : Set (EuclideanSpace ℝ (Fin 2)))] fun x ↦ x 0)
    (hv : W1p.value v =ᵐ[volume.restrict
      (boxDomain (0 : Fin 2 → ℝ) 1 : Set (EuclideanSpace ℝ (Fin 2)))] fun x ↦ x 1) :
    energyFormH1 (fun _ ↦ !![1, -1; 1, 1]) 0 0 u v = 1 ∧
      energyFormH1 (fun _ ↦ !![1, -1; 1, 1]) 0 0 v u = -1 := by
  have hcoord : ∀ i : Fin 2, ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i)
      (boxDomain (0 : Fin 2 → ℝ) 1) := fun i ↦
    (by fun_prop : ContDiff ℝ 1 fun x : EuclideanSpace ℝ (Fin 2) ↦ x i).contDiffOn
  have hgrad : ∀ i : Fin 2, ∇ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) =
      fun _ ↦ EuclideanSpace.single i 1 := fun i ↦
    funext fun x ↦ (hasGradientAt_euclideanSpace_apply i x).gradient
  have hu' := W1p.gradient_ae_eq_of_contDiffOn u (hcoord 0) hu
  have hv' := W1p.gradient_ae_eq_of_contDiffOn v (hcoord 1) hv
  rw [hgrad] at hu' hv'
  rw [energyFormH1_const_zero_zero_of_gradient_ae_eq _ hu' hv',
    energyFormH1_const_zero_zero_of_gradient_ae_eq _ hv' hu', volume_real_boxDomain_zero_one]
  simp

end TauCeti.Examples.SkewUnitSquare
