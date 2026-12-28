/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Topology.ContinuousMap.ZeroAtInftyUnitization
public import TauCeti.Analysis.Matrix.BottProjection
public import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.Unitization.Basic
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Star
import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.Order

/-!
# The Bott class of the plane

The Bott projection `p(z) = (1 + |z|²)⁻¹ [[|z|², z], [conj z, 1]]` tends to `diag(1, 0)` as
`z → ∞`, so it is a projection in `M₂(C₀(ℂ)⁺)` with scalar part `diag(1, 0)`
(`TauCeti.unitizationBottProjection`). The **Bott class** is `β = [p] - [diag(1, 0)] ∈ K₀(C₀(ℂ))`
(`TauCeti.bottClass`).

That `β` generates `K₀(C₀(ℂ))`, and is the image of `[1]` under Bott periodicity, is proved in
`TauCeti.Analysis.CStarAlgebra.Cone.Bott.BottClass`.

## Main definitions

* `TauCeti.unitizationBottProjection`: the Bott projection as a matrix over `C₀(ℂ)⁺`.
* `TauCeti.bottClass`: the Bott class `β ∈ K₀(C₀(ℂ))`.

## Main statements

* `TauCeti.isStarProjection_unitizationBottProjection`: the Bott projection is a projection.
* `TauCeti.coe_bottClass`: in `K₀(C₀(ℂ)⁺)`, the Bott class is `[p] - [1]`.
* `TauCeti.coe_map_bottClass`: the image of the Bott class under a star homomorphism.

## References

* B. Blackadar, *K-Theory for Operator Algebras*, second edition, Mathematical Sciences Research
  Institute Publications 5, Cambridge University Press (1998), Section 9.2.
* M. Rørdam, F. Larsen and N. Laustsen, *An Introduction to K-Theory for C⋆-Algebras*, London
  Mathematical Society Student Texts 49, Cambridge University Press (2000), Chapter 11.
-/

public section

noncomputable section

open Matrix OnePoint
open Algebra (GrothendieckAddGroup)
open scoped ZeroAtInfty

namespace TauCeti

/-! ## The Bott projection over the unitization of `C₀(ℂ)` -/

/-- **The Bott projection** `p(z) = (1 + |z|²)⁻¹ [[|z|², z], [conj z, 1]]` as a matrix over the
unitization of `C₀(ℂ)`. Its scalar part is the value `diag(1, 0)` at infinity
(`TauCeti.unitizationBottProjection_map_fst`), and its value at `z` is `TauCeti.bottProjection z`
(`TauCeti.unitizationBottProjection_fst_add_snd`). -/
def unitizationBottProjection : Matrix (Fin 2) (Fin 2) (Unitization ℂ C₀(ℂ, ℂ)) :=
  Matrix.of fun i j ↦ (ZeroAtInftyContinuousMap.unitizationEquiv ℂ ℂ).symm
    ⟨fun x ↦ Projectivization.hermitianProjector (OnePoint.equivProjectivization ℂ x) i j,
      (continuous_apply_apply i j).comp (Projectivization.continuous_hermitianProjector.comp
        OnePoint.continuous_equivProjectivization)⟩

private theorem unitizationEquiv_unitizationBottProjection (i j : Fin 2) (x : OnePoint ℂ) :
    ZeroAtInftyContinuousMap.unitizationEquiv ℂ ℂ (unitizationBottProjection i j) x =
      Projectivization.hermitianProjector (OnePoint.equivProjectivization ℂ x) i j := by
  simp only [unitizationBottProjection, Matrix.of_apply, Equiv.apply_symm_apply,
    ContinuousMap.coe_mk]

/-- The scalar part of the Bott projection is its value `diag(1, 0)` at infinity. -/
@[simp]
theorem unitizationBottProjection_map_fst :
    unitizationBottProjection.map (fun a ↦ a.fst) = !![1, 0; 0, 0] := by
  rw [← Projectivization.hermitianProjector_equivProjectivization_infty]
  ext i j
  rw [← unitizationEquiv_unitizationBottProjection]
  simp

/-- The value of the Bott projection at a point of the plane. -/
theorem unitizationBottProjection_fst_add_snd (i j : Fin 2) (z : ℂ) :
    (unitizationBottProjection i j).fst + (unitizationBottProjection i j).snd z =
      bottProjection z i j := by
  rw [bottProjection_eq_hermitianProjector, ← unitizationEquiv_unitizationBottProjection]
  simp

/-- The Bott projection over the unitization of `C₀(ℂ)` is a projection. -/
theorem isStarProjection_unitizationBottProjection :
    IsStarProjection unitizationBottProjection := by
  let e := ZeroAtInftyContinuousMap.unitizationStarAlgEquiv ℂ ℂ ℂ
  have he (i j) (x : OnePoint ℂ) : e (unitizationBottProjection i j) x =
      Projectivization.hermitianProjector (OnePoint.equivProjectivization ℂ x) i j := by
    rw [ZeroAtInftyContinuousMap.coe_unitizationStarAlgEquiv,
      unitizationEquiv_unitizationBottProjection]
  have hp (x : OnePoint ℂ) := (mem_hermitianProjectorLocus.1
    (Projectivization.hermitianProjector_mem_hermitianProjectorLocus
      (OnePoint.equivProjectivization ℂ x))).1
  refine ⟨?_, ?_⟩ <;>
    refine Matrix.ext fun i j ↦ EquivLike.injective e (ContinuousMap.ext fun x ↦ ?_)
  · simpa [Matrix.mul_apply, he] using congr_fun₂ (hp x).isIdempotentElem i j
  · simpa [star_eq_conjTranspose, map_star, he] using congr_fun₂ (hp x).isSelfAdjoint i j

/-! ## The Bott class -/

/-- **The Bott class** `β = [p] - [diag(1, 0)]` in `K₀(C₀(ℂ))`, where `p` is the Bott projection
`p(z) = (1 + |z|²)⁻¹ [[|z|², z], [conj z, 1]]` and `diag(1, 0)` its value at infinity. -/
def bottClass : UnitizationKZero ℂ C₀(ℂ, ℂ) :=
  ⟨_, UnitizationKZero.of_mk_sub_inl_of_mk_mem isStarProjection_unitizationBottProjection
    isStarProjection_diagonal_one_zero unitizationBottProjection_map_fst⟩

/-- In `K₀(C₀(ℂ)⁺)`, the Bott class is `[p] - [1]`, with `1` the unit of `C₀(ℂ)⁺`. -/
theorem coe_bottClass : (bottClass : ProjectionKZero (Unitization ℂ C₀(ℂ, ℂ))) =
    GrothendieckAddGroup.of
        (ProjectionMonoid.mk _ isStarProjection_unitizationBottProjection) -
      GrothendieckAddGroup.of (ProjectionMonoid.mk
        (1 : Matrix (Fin 1) (Fin 1) (Unitization ℂ C₀(ℂ, ℂ))) (.one _)) := by
  have h : UnitizationKZero.inl ℂ C₀(ℂ, ℂ)
      (GrothendieckAddGroup.of (ProjectionMonoid.mk _ isStarProjection_diagonal_one_zero)) =
      GrothendieckAddGroup.of (ProjectionMonoid.mk
        (1 : Matrix (Fin 1) (Fin 1) (Unitization ℂ C₀(ℂ, ℂ))) (.one _)) := by
    rw [ProjectionMonoid.mk_diagonal_one_zero, UnitizationKZero.inl_def,
      ← ProjectionKZero.orderUnit_def, ← ProjectionKZero.orderUnit_def,
      ProjectionKZero.map_orderUnit _ (by simp)]
  rw [← h, bottClass]

/-- **Pullbacks of the Bott class.** The image of the Bott class under a star homomorphism
`ψ : C₀(ℂ) → A` is `[ψ⁺(p)] - [1]` in `K₀(A⁺)`. -/
theorem coe_map_bottClass {A : Type*} [NonUnitalSemiring A] [StarRing A] [Module ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A] (ψ : C₀(ℂ, ℂ) →⋆ₙₐ[ℂ] A) :
    (UnitizationKZero.map ψ bottClass : ProjectionKZero (Unitization ℂ A)) =
      GrothendieckAddGroup.of
          (ProjectionMonoid.mk (unitizationBottProjection.map (Unitization.starMap ψ))
            (isStarProjection_unitizationBottProjection.matrix_map _)) -
        GrothendieckAddGroup.of
          (ProjectionMonoid.mk (1 : Matrix (Fin 1) (Fin 1) (Unitization ℂ A)) (.one _)) := by
  rw [UnitizationKZero.coe_map, coe_bottClass, map_sub, ← ProjectionKZero.orderUnit_def,
    ← ProjectionKZero.orderUnit_def, ProjectionKZero.map_orderUnit _ (by simp),
    ProjectionKZero.map_of_mk]
  simp only [NonUnitalStarRingHom.coe_ofClass]

end TauCeti
