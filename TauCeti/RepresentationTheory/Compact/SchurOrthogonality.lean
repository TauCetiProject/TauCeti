/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Compact.Intertwiner.Basic
public import TauCeti.RepresentationTheory.Continuous.Schur
public import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.RepresentationTheory.Irreducible

/-!
# Schur orthogonality for irreducible compact-group representations

This file proves the first Schur orthogonality relation for matrix coefficients of a
finite-dimensional irreducible strongly continuous representation of a compact group. Haar-averaging
a rank-one operator produces a self-intertwiner. Schur's lemma makes that intertwiner scalar, and
preservation of the trace determines the scalar to be the reciprocal of the dimension. Both the
dual form for arbitrary linear forms (requiring no inner product or unitarity) and the
inner-product form for unitary representations are proved.

The coordinate-free unitary result is accompanied by its orthonormal-basis form. The latter fixes
both the order of the Kronecker deltas and the placement of complex conjugation in Mathlib's
convention that the inner product is conjugate-linear in its first argument.

The second relation, for a pair of representations, is proved in
`TauCeti/RepresentationTheory/Compact/Intertwiner/Basic.lean` from the vanishing of the intertwiners
between them (both in unitary `L²` form and in dual arbitrary-linear-form versions); the
`Inequivalent` and `DualInequivalent` sections here package those two versions with the hypothesis
Schur's lemma actually discharges, namely that the two irreducibles are inequivalent (with no
algebraic closedness assumption, and in the dual form no inner product or unitarity).

## Main statements

* `ContRepresentation.averageOperator_eq_finrank_inv_mul_trace_smul_id`: the average of a
  self-map is its normalized trace times the identity.
* `ContRepresentation.integral_mul_eq_finrank_inv_mul`: dual Schur orthogonality for one
  irreducible representation, for arbitrary linear forms with no inner-product or unitarity
  assumption.
* `ContRepresentation.integral_apply_conj_eq_finrank_inv_mul_trace`: the mean of a matrix
  coefficient over a conjugacy class is a multiple of the character.
* `ContRepresentation.schur_orthogonality_self`: the coordinate-free first Schur
  orthogonality relation.
* `ContRepresentation.schur_orthogonality_basis`: the corresponding Kronecker-delta
  formula in an orthonormal basis.
* `ContRepresentation.integral_mul_eq_zero`: dual Schur orthogonality for two inequivalent
  irreducible representations, with no inner-product, unitarity, or algebraic closedness
  assumption.
* `ContRepresentation.schur_orthogonality`: the second Schur orthogonality relation, for
  a pair of inequivalent irreducible unitary representations.

The basis identity follows from the coordinate-free statement, in the same inner-product
convention. The mathematical argument follows Daniel Bump, *Lie Groups*, second edition, Chapter 2.
-/

public section

open MeasureTheory
open scoped InnerProductSpace
open scoped MonoidAlgebra

open TauCeti

namespace ContRepresentation

section Average

variable {𝕜 G V : Type*} [RCLike 𝕜] [IsAlgClosed 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V] [SMulCommClass ℝ 𝕜 V]
  [FiniteDimensional 𝕜 V]

local instance instCompleteSpaceSchurAverage : CompleteSpace V :=
  FiniteDimensional.completeSpace 𝕜 V

variable (π : ContRepresentation 𝕜 G V) (hπ : ∀ v, Continuous fun g ↦ π g v)

/-! ### The scalar selected by Haar averaging -/

/-- On an irreducible finite-dimensional representation, the Haar average of a self-map is its
normalized trace times the identity. -/
theorem averageOperator_eq_finrank_inv_mul_trace_smul_id
    (hirr : Representation.IsIrreducible π.toRepresentation) (T : V →L[𝕜] V) :
    averageOperator π hπ π hπ T =
      ((Module.finrank 𝕜 V : 𝕜)⁻¹ * LinearMap.trace 𝕜 V (T : V →ₗ[𝕜] V)) •
        ContinuousLinearMap.id 𝕜 V := by
  have hdim : (Module.finrank 𝕜 V : 𝕜) ≠ 0 :=
    Representation.IsIrreducible.natCast_finrank_ne_zero hirr
  have h := π.eq_finrank_inv_mul_trace_smul_id_of_isIrreducible hdim hirr
    (averageIntertwiner π hπ π hπ T)
  rwa [toContinuousLinearMap_averageIntertwiner, trace_averageOperator] at h

end Average

section DualSelf

variable {𝕜 G V : Type*} [RCLike 𝕜] [IsAlgClosed 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]

local instance instCompleteSpaceDualSelf : CompleteSpace V :=
  FiniteDimensional.completeSpace 𝕜 V

/-- **Dual Schur orthogonality for one irreducible representation.** For a finite-dimensional
irreducible continuous representation `π` of a compact group `G` over an algebraically closed
`RCLike` field `𝕜` (with no inner product or unitarity assumption), any linear forms
`ℓ φ : V →ₗ[𝕜] 𝕜`, and any `b c : V`,
`∫ g, ℓ (π g c) * φ (π g⁻¹ b) ∂haarProb G = (finrank 𝕜 V)⁻¹ * φ c * ℓ b`. -/
theorem integral_mul_eq_finrank_inv_mul (π : ContRepresentation 𝕜 G V)
    (hπ : ∀ v, Continuous fun g ↦ π g v) (hirr : Representation.IsIrreducible π.toRepresentation)
    (ℓ φ : V →ₗ[𝕜] 𝕜) (b c : V) :
    ∫ g, ℓ (π g c) * φ (π g⁻¹ b) ∂haarProb G =
      (Module.finrank 𝕜 V : 𝕜)⁻¹ * φ c * ℓ b := by
  let : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ 𝕜 V
  have h := congrArg (fun T : V →L[𝕜] V ↦ φ.toContinuousLinearMap (T c))
    (π.averageOperator_eq_finrank_inv_mul_trace_smul_id hπ hirr
      (ℓ.toContinuousLinearMap.smulRight b))
  rw [apply_averageOperator_apply] at h
  have htr : LinearMap.trace 𝕜 V
      ((ℓ.toContinuousLinearMap.smulRight b : V →L[𝕜] V) : V →ₗ[𝕜] V) = ℓ b := by
    simp [LinearMap.trace_smulRight]
  simp only [ContinuousLinearMap.smulRight_apply, map_smul, smul_apply,
    ContinuousLinearMap.id_apply, htr, LinearMap.coe_toContinuousLinearMap', smul_eq_mul] at h
  exact h.trans (by ring)

/-- **The conjugation mean of a matrix coefficient.** For a finite-dimensional irreducible
continuous representation `π` of a compact group over an algebraically closed `RCLike` field, the
mean of the coefficient `x ↦ φ (π x v)` over the conjugates of `g` is `(finrank 𝕜 V)⁻¹ * φ v` times
the character of `π` at `g`. No inner product or unitarity is assumed. -/
theorem integral_apply_conj_eq_finrank_inv_mul_trace (π : ContRepresentation 𝕜 G V)
    (hπ : ∀ v, Continuous fun g ↦ π g v) (hirr : Representation.IsIrreducible π.toRepresentation)
    (φ : V →ₗ[𝕜] 𝕜) (v : V) (g : G) :
    ∫ y, φ (π (y⁻¹ * g * y) v) ∂haarProb G =
      (Module.finrank 𝕜 V : 𝕜)⁻¹ * φ v * LinearMap.trace 𝕜 V (π g : V →ₗ[𝕜] V) := by
  let : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ 𝕜 V
  -- The average of the operator `π g` is a scalar, with the trace of `π g`.
  have h := apply_averageOperator_apply π hπ π hπ φ.toContinuousLinearMap (π g) v
  rw [π.averageOperator_eq_finrank_inv_mul_trace_smul_id hπ hirr] at h
  simp only [smul_apply, ContinuousLinearMap.id_apply, map_smul, smul_eq_mul,
    LinearMap.coe_toContinuousLinearMap'] at h
  simp only [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  rw [← h]
  ring

end DualSelf

section Orthogonality

variable {𝕜 G V : Type*} [RCLike 𝕜] [IsAlgClosed 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [NormedSpace ℝ V] [SMulCommClass ℝ 𝕜 V]
  [FiniteDimensional 𝕜 V]

local instance instCompleteSpaceSchurOrthogonality : CompleteSpace V :=
  FiniteDimensional.completeSpace 𝕜 V

variable (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)

/-! ### The first Schur orthogonality relation -/

/-- **Schur orthogonality for one irreducible representation, in coordinate-free form.**

For a unitary irreducible representation of dimension `d`, the `L²` inner product of the matrix
coefficients determined by `(v₁, w₁)` and `(v₂, w₂)` is
`d⁻¹ * conj ⟪v₁, v₂⟫ * ⟪w₁, w₂⟫`. The conjugation on the first vector factor is forced by Mathlib's
inner-product convention. -/
theorem schur_orthogonality_self (hunitary : IsUnitary π)
    (hirr : Representation.IsIrreducible π.toRepresentation) (v₁ w₁ v₂ w₂ : V) :
    ⟪matrixCoeffLp π hπ v₁ w₁, matrixCoeffLp π hπ v₂ w₂⟫_𝕜 =
      (Module.finrank 𝕜 V : 𝕜)⁻¹ *
        ((starRingEnd 𝕜) ⟪v₁, v₂⟫_𝕜 * ⟪w₁, w₂⟫_𝕜) := by
  rw [inner_matrixCoeffLp_eq_inner_averageOperator π hπ π hπ hunitary,
    averageOperator_eq_finrank_inv_mul_trace_smul_id π (fun _ ↦ hπ.clm_apply continuous_const)
      hirr,
    smul_apply, ContinuousLinearMap.id_apply, InnerProductSpace.trace_rankOne, inner_smul_right]
  rw [← inner_conj_symm v₂ v₁]
  ring

/-- **Schur orthogonality in an orthonormal basis.** If
`πᵢⱼ(g) = ⟪π(g)eⱼ, eᵢ⟫`, then
`⟪πᵢⱼ, πₖₗ⟫_{L²} = d⁻¹ δⱼₗ δᵢₖ`.

This is the convention check for `schur_orthogonality_self`: Kronecker deltas are real, so the
coordinate-free conjugation becomes invisible here, while the order of all four indices remains
explicit. -/
theorem schur_orthogonality_basis (hunitary : IsUnitary π)
    (hirr : Representation.IsIrreducible π.toRepresentation)
    {d : ℕ} (e : OrthonormalBasis (Fin d) 𝕜 V) (i j k l : Fin d) :
    ⟪matrixCoeffLp π hπ (e j) (e i), matrixCoeffLp π hπ (e l) (e k)⟫_𝕜 =
      (d : 𝕜)⁻¹ *
        ((if j = l then (1 : 𝕜) else 0) * (if i = k then (1 : 𝕜) else 0)) := by
  rw [schur_orthogonality_self π hπ hunitary hirr]
  rw [Module.finrank_eq_card_basis e.toBasis, Fintype.card_fin]
  simp only [orthonormal_iff_ite.mp e.orthonormal]
  split_ifs <;> simp_all

end Orthogonality

section Inequivalent

variable {𝕜 G V W : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [NormedSpace ℝ W] [SMulCommClass ℝ 𝕜 W]
  [CompleteSpace W]

/-- **The second Schur orthogonality relation.** Matrix coefficients of inequivalent
finite-dimensional irreducible representations of a compact group are `L²`-orthogonal, provided the
second one is unitary.

This is `ContRepresentation.schur_orthogonality_distinct` with its hypothesis discharged:
the vanishing half of Schur's lemma turns inequivalence into the vanishing of every continuous
intertwiner `π → ρ`. Algebraic closedness is not needed, since only the vanishing half of Schur's
lemma is used. -/
theorem schur_orthogonality (π : ContRepresentation 𝕜 G V)
    (hπ : Continuous π) (ρ : ContRepresentation 𝕜 G W) (hρ : Continuous ρ) (hunitary : IsUnitary ρ)
    (hirrπ : Representation.IsIrreducible π.toRepresentation)
    (hirrρ : Representation.IsIrreducible ρ.toRepresentation)
    (hne : IsEmpty (_root_.ContRepresentation.Equiv π ρ)) (v w : V) (v' w' : W) :
    ⟪matrixCoeffLp π hπ v w, matrixCoeffLp ρ hρ v' w'⟫_𝕜 = 0 :=
  schur_orthogonality_distinct π hπ ρ hρ hunitary
    (fun f ↦ by simp [ContRepresentation.eq_zero_of_isEmpty_equiv hirrπ hirrρ hne f]) v w v' w'

end Inequivalent

section DualInequivalent

variable {𝕜 G V W : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] [FiniteDimensional 𝕜 W]

local instance instCompleteSpaceDualInequivalentW : CompleteSpace W :=
  FiniteDimensional.completeSpace 𝕜 W

/-- **Dual Schur orthogonality for two inequivalent irreducible representations.** For
finite-dimensional inequivalent irreducible continuous representations `π` and `ρ` of a compact
group `G` over an `RCLike` field `𝕜` (with no inner product, unitarity, or algebraic closedness
assumption), any linear forms `ℓ : V →ₗ[𝕜] 𝕜` and `φ : W →ₗ[𝕜] 𝕜`, and any `b : W`, `c : V`,
`∫ g, ℓ (π g c) * φ (ρ g⁻¹ b) ∂haarProb G = 0`. -/
theorem integral_mul_eq_zero (π : ContRepresentation 𝕜 G V)
    (hπ : ∀ v, Continuous fun g ↦ π g v) (ρ : ContRepresentation 𝕜 G W)
    (hρ : ∀ w, Continuous fun g ↦ ρ g w)
    (hirrπ : Representation.IsIrreducible π.toRepresentation)
    (hirrρ : Representation.IsIrreducible ρ.toRepresentation)
    (hne : IsEmpty (_root_.ContRepresentation.Equiv π ρ))
    (ℓ : V →ₗ[𝕜] 𝕜) (φ : W →ₗ[𝕜] 𝕜) (b : W) (c : V) :
    ∫ g, ℓ (π g c) * φ (ρ g⁻¹ b) ∂haarProb G = 0 :=
  integral_mul_eq_zero_of_forall_intertwiner_eq_zero π hπ ρ hρ
    (fun f ↦ by simp [ContRepresentation.eq_zero_of_isEmpty_equiv hirrπ hirrρ hne f])
    ℓ.toContinuousLinearMap φ.toContinuousLinearMap b c

end DualInequivalent

end ContRepresentation
