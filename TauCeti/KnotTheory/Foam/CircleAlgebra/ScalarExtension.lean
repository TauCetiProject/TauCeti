/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.KnotTheory.Foam.CircleAlgebra.Trace
public import TauCeti.KnotTheory.Foam.CircleAlgebra.GradedSpecialization
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Schur bases and top coefficients after specialization

The rectangular Schur basis survives arbitrary coefficient specialization. The top
coefficient functional commutes with this specialization, as does the normalized sphere
trace when the normalization unit is mapped along the coefficient homomorphism.
These statements concern the presented circle algebra and need no flatness hypothesis.

The scalar-extension comparison is `baseChangeEquiv`, built from Mathlib's tensor
quotient equivalence. The Schur representatives and trace convention follow H. Wu,
*Equivariant colored sl(N)-homology for links*, arXiv:1002.2662v2, §2.3, and
M. Ehrig, D. Tubbenhauer and P. Wedrich, *Functoriality of colored link homologies*,
arXiv:1703.06691v2, Example 2.5 and Remark 2.24.
-/

public section

noncomputable section

namespace TauCeti.CircleAlgebra

open MvPolynomial
open scoped TensorProduct

variable (R S : Type*) [CommRing R] [CommRing S] (N a : ℕ)
  [Algebra (MvPolynomial (Fin N) R) S] (ha : a ≤ N)

namespace Specialization

/-- The rectangular Schur basis of the specialized Chern presentation.
It is obtained by scalar extension of the integral equivariant basis. -/
def schurBasis :
    Module.Basis (Set.Iic (YoungDiagram.rect a (N - a))) S
      (Specialization a (fun i : Fin N ↦ algebraMap (MvPolynomial (Fin N) R) S (X i))) :=
  ((CircleAlgebra.schurBasis R N a ha).baseChange S).map
    (baseChangeSLinearEquiv (R := R) (S := S) (a := a))

/-- Scalar extension retains the specified Schur classes themselves as basis vectors. -/
@[simp] theorem schurBasis_apply (μ : Set.Iic (YoungDiagram.rect a (N - a))) :
    schurBasis R S N a ha μ =
      schur a (fun i : Fin N ↦ algebraMap (MvPolynomial (Fin N) R) S (X i)) μ := by
  simp [schurBasis]

/-- Coordinates of a scalar multiple of a specialized class are the specialized coordinates
multiplied by that scalar. -/
theorem schurBasis_repr_baseChangeEquiv_tmul (s : S) (z : CircleAlgebra R N a)
    (μ : Set.Iic (YoungDiagram.rect a (N - a))) :
    (schurBasis R S N a ha).repr (baseChangeEquiv (s ⊗ₜ z)) μ =
      algebraMap (MvPolynomial (Fin N) R) S ((CircleAlgebra.schurBasis R N a ha).repr z μ) * s := by
  simp [schurBasis, Module.Basis.map_repr, Algebra.smul_def]

/-- The top rectangular coefficient in a specialized circle algebra. -/
def topSchurCoeff :
    Specialization a (fun i : Fin N ↦ algebraMap (MvPolynomial (Fin N) R) S (X i)) →ₗ[S] S :=
  (schurBasis R S N a ha).coord ⟨YoungDiagram.rect a (N - a), by simp⟩

open Classical in
/-- Specialization preserves the delta values defining the top coefficient. -/
@[simp] theorem topSchurCoeff_schur (μ : Set.Iic (YoungDiagram.rect a (N - a))) :
    topSchurCoeff R S N a ha
      (schur a (fun i : Fin N ↦ algebraMap (MvPolynomial (Fin N) R) S (X i)) μ) =
      if μ.val = YoungDiagram.rect a (N - a) then 1 else 0 := by
  classical
  rw [topSchurCoeff, ← schurBasis_apply R S N a ha μ, Module.Basis.coord_apply,
    Module.Basis.repr_self]
  simp only [Finsupp.single_apply, Subtype.ext_iff, eq_comm]

open Classical in
/-- The top coefficient is uniquely specified by its rectangular Schur values. -/
theorem eq_topSchurCoeff_iff
    (f : Specialization a
      (fun i : Fin N ↦ algebraMap (MvPolynomial (Fin N) R) S (X i)) →ₗ[S] S) :
    f = topSchurCoeff R S N a ha ↔ ∀ μ : Set.Iic (YoungDiagram.rect a (N - a)),
      f (schur a (fun i : Fin N ↦ algebraMap (MvPolynomial (Fin N) R) S (X i)) μ) =
        if μ.val = YoungDiagram.rect a (N - a) then 1 else 0 := by
  constructor
  · rintro rfl
    exact topSchurCoeff_schur R S N a ha
  · intro h
    apply (schurBasis R S N a ha).ext
    simpa only [schurBasis_apply, topSchurCoeff_schur] using h

/-- The top coefficient commutes with base change on every pure tensor. -/
@[simp] theorem topSchurCoeff_baseChangeEquiv_tmul (s : S) (z : CircleAlgebra R N a) :
    topSchurCoeff R S N a ha (baseChangeEquiv (s ⊗ₜ z)) =
      algebraMap (MvPolynomial (Fin N) R) S (CircleAlgebra.topSchurCoeff R N a ha z) * s := by
  simpa only [topSchurCoeff, Module.Basis.coord_apply, CircleAlgebra.topSchurCoeff_apply] using
    schurBasis_repr_baseChangeEquiv_tmul R S N a ha s z
      ⟨YoungDiagram.rect a (N - a), by simp⟩

/-- Coefficient substitution commutes with extraction of the top Schur coefficient. -/
@[simp] theorem topSchurCoeff_specialize (z : CircleAlgebra R N a) :
    topSchurCoeff R S N a ha
      (RingHom.specializeCircleAlgebra (algebraMap (MvPolynomial (Fin N) R) S) z) =
      algebraMap (MvPolynomial (Fin N) R) S (CircleAlgebra.topSchurCoeff R N a ha z) := by
  rw [← baseChangeEquiv_one_tmul, topSchurCoeff_baseChangeEquiv_tmul, mul_one]

/-- The normalized sphere functional after coefficient specialization. -/
def sphereTrace (σ : Sˣ) :
    Specialization a (fun i : Fin N ↦ algebraMap (MvPolynomial (Fin N) R) S (X i)) →ₗ[S] S :=
  ((-1 : S) ^ (a * (a - 1) / 2) * (σ : S) ^ a) • topSchurCoeff R S N a ha

/-- The specialized trace has the same signed top-coordinate formula. -/
theorem sphereTrace_apply (σ : Sˣ)
    (z : Specialization a (fun i : Fin N ↦ algebraMap (MvPolynomial (Fin N) R) S (X i))) :
    sphereTrace R S N a ha σ z =
      (-1 : S) ^ (a * (a - 1) / 2) * (σ : S) ^ a * topSchurCoeff R S N a ha z := (rfl)

/-- Sphere trace commutes with an arbitrary scalar specialization and its mapped unit. -/
@[simp] theorem sphereTrace_specialize (σ : (MvPolynomial (Fin N) R)ˣ)
    (z : CircleAlgebra R N a) :
    sphereTrace R S N a ha (Units.map (algebraMap (MvPolynomial (Fin N) R) S) σ)
      (RingHom.specializeCircleAlgebra (algebraMap (MvPolynomial (Fin N) R) S) z) =
      algebraMap (MvPolynomial (Fin N) R) S (CircleAlgebra.sphereTrace R N a ha σ z) := by
  simp [sphereTrace_apply, CircleAlgebra.sphereTrace_apply]

section Grading

universe u

variable {k B : Type u} [CommRing k] [CommRing B] [Algebra k B]
  [Algebra (MvPolynomial (Fin N) k) B] [IsScalarTower k (MvPolynomial (Fin N) k) B]
  (𝒮 : ℤ → Submodule k B) [GradedAlgebra 𝒮]
  (hf : ∀ ⦃d : ℤ⦄ ⦃p : MvPolynomial (Fin N) k⦄,
    p ∈ coefficientGrading k N d → algebraMap (MvPolynomial (Fin N) k) B p ∈ 𝒮 d)

/-- Under a graded coefficient map the specialized top coefficient retains its quantum degree. -/
theorem isHomogeneous_topSchurCoeff :
    LinearMap.IsHomogeneous (topSchurCoeff k B N a ha)
      (grading (R := k) (S := B) (a := a) 𝒮 hf).piece
      𝒮 (-(2 * (a : ℤ) * (N - a : ℕ))) := by
  simpa only [topSchurCoeff, InternalGrading.ofDecomposition_piece,
    YoungDiagram.card_rect, Nat.cast_mul, mul_assoc] using
    (schurBasis k B N a ha).isHomogeneous_coord_of_mem 𝒮 (grading 𝒮 hf)
      (d := fun μ ↦ 2 * (μ.val.card : ℤ)) (fun μ ↦ by
        rw [schurBasis_apply]
        exact schur_mem_grading 𝒮 hf μ (YoungDiagram.le_rect_iff.mp μ.property).2)
      ⟨YoungDiagram.rect a (N - a), by simp⟩

end Grading

end Specialization
end TauCeti.CircleAlgebra
