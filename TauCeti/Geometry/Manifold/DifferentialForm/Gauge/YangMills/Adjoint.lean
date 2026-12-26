/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.YangMills.Current
public import TauCeti.LinearAlgebra.Matrix.Module.Units

/-!
# Metric identification and the Yang–Mills formal adjoint

Let `ρ` represent the positive coordinate density and `g` the inverse metric. Only
invertibility is needed for the comparison, so both are given as units over smooth
functions. No choice of signature is made. The Green identities retain the boundary
terms and determine the sign of the adjoint for a fixed nondegenerate invariant pairing.
The raising map uses Mathlib’s `Matrix.Module` action on tuples of module elements.
-/

public section

noncomputable section

open Bundle VectorField
open scoped Manifold ContDiff

namespace TauCeti.YangMills

open SmoothForm ContMDiffMap

variable {E H M 𝔨 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [NormedAddCommGroup 𝔨] [NormedSpace ℝ 𝔨]

open scoped Matrix.Module

variable {ι : Type*} [Fintype ι]
variable (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
variable (β : 𝔨 →L[ℝ] 𝔨 →L[ℝ] 𝔨) (κ : 𝔨 →L[ℝ] 𝔨 →L[ℝ] ℝ)
variable [DecidableEq ι]
variable (ρ : (C^∞⟮I, M; ℝ⟯)ˣ) (g : (Matrix ι ι C^∞⟮I, M; ℝ⟯)ˣ)
variable (A : SmoothForm I M 𝔨 1)

/-- Raise the index of a one-form and multiply by the density. The inverse lowers the
index and divides by the density. -/
def densityEquiv :
    (ι → C^∞⟮I, M; 𝓘(ℝ, 𝔨), 𝔨⟯) ≃ₗ[C^∞⟮I, M; ℝ⟯] (ι → C^∞⟮I, M; 𝓘(ℝ, 𝔨), 𝔨⟯) :=
  (Matrix.Module.unitsSmulEquiv g).trans (DistribMulAction.toLinearEquiv _ _ ρ)

omit [IsManifold I ∞ M] in
theorem densityEquiv_apply (v : ι → C^∞⟮I, M; 𝓘(ℝ, 𝔨), 𝔨⟯) (i : ι) :
    densityEquiv ρ g v i = ρ.val • ∑ j, g.val i j • v j :=
  congrArg (ρ.val • ·) (Matrix.Module.unitsSmulEquiv_apply g v i)

omit [IsManifold I ∞ M] in
/-- Recover covariant components using the inverse matrix and reciprocal density. -/
theorem densityEquiv_symm_apply (v : ι → C^∞⟮I, M; 𝓘(ℝ, 𝔨), 𝔨⟯) (i : ι) :
    (densityEquiv ρ g).symm v i = ∑ j, (g⁻¹).val i j • ((ρ⁻¹).val • v j) :=
  Matrix.Module.unitsSmulEquiv_symm_apply g ((ρ⁻¹).val • v) i

/-- Formal adjoint on one-forms in covariant components. -/
def adjointOne (v : ι → C^∞⟮I, M; 𝓘(ℝ, 𝔨), 𝔨⟯) : C^∞⟮I, M; 𝓘(ℝ, 𝔨), 𝔨⟯ :=
  (ρ⁻¹).val • gaugeTranspose X β A (densityEquiv ρ g v)

theorem adjointOne_def (v : ι → C^∞⟮I, M; 𝓘(ℝ, 𝔨), 𝔨⟯) :
    adjointOne X β ρ g A v = (ρ⁻¹).val • gaugeTranspose X β A (densityEquiv ρ g v) :=
  (rfl)

local instance : IsScalarTower ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; 𝓘(ℝ, 𝔨), 𝔨⟯ where
  smul_assoc c f u := by
    ext x
    exact smul_assoc c (f x) (u x)

@[simp]
theorem adjointOne_add (v w : ι → C^∞⟮I, M; 𝓘(ℝ, 𝔨), 𝔨⟯) :
    adjointOne X β ρ g A (v + w) = adjointOne X β ρ g A v + adjointOne X β ρ g A w := by
  rw [adjointOne_def, map_add, gaugeTranspose_add, smul_add, adjointOne_def,
    adjointOne_def]

@[simp]
theorem adjointOne_smul (c : ℝ) (v : ι → C^∞⟮I, M; 𝓘(ℝ, 𝔨), 𝔨⟯) :
    adjointOne X β ρ g A (c • v) = c • adjointOne X β ρ g A v := by
  rw [adjointOne_def, LinearMapClass.map_smul_of_tower, gaugeTranspose_smul, adjointOne_def]
  ext x
  simp only [ContMDiffMap.coe_smul', Pi.smul_apply', ContMDiffMap.coe_smul, Pi.smul_apply]
  exact smul_comm _ _ _

theorem density_smul_adjointOne (v : ι → C^∞⟮I, M; 𝓘(ℝ, 𝔨), 𝔨⟯) :
    ρ.val • adjointOne X β ρ g A v = gaugeTranspose X β A (densityEquiv ρ g v) := by
  rw [adjointOne, ← mul_smul, Units.mul_inv, one_smul]

/-- Formal adjoint on two-forms, with its index lowered and the density divided out. -/
def adjointTwo (F : SmoothForm I M 𝔨 2) : ι → C^∞⟮I, M; 𝓘(ℝ, 𝔨), 𝔨⟯ :=
  -(densityEquiv ρ g).symm (divergence X β ρ.val g.val A F)

theorem adjointTwo_def (F : SmoothForm I M 𝔨 2) :
    adjointTwo X β ρ g A F = -(densityEquiv ρ g).symm (divergence X β ρ.val g.val A F) :=
  (rfl)

@[simp]
theorem adjointTwo_add (F G : SmoothForm I M 𝔨 2) :
    adjointTwo X β ρ g A (F + G) = adjointTwo X β ρ g A F + adjointTwo X β ρ g A G := by
  rw [adjointTwo_def, divergence_add X β ρ.val g.val A, map_add, neg_add,
    adjointTwo_def, adjointTwo_def]

@[simp]
theorem adjointTwo_smul (c : ℝ) (F : SmoothForm I M 𝔨 2) :
    adjointTwo X β ρ g A (c • F) = c • adjointTwo X β ρ g A F := by
  rw [adjointTwo_def, divergence_smul X β ρ.val g.val A, LinearMapClass.map_smul_of_tower,
    adjointTwo_def, smul_neg]

theorem densityEquiv_adjointTwo (F : SmoothForm I M 𝔨 2) :
    densityEquiv ρ g (adjointTwo X β ρ g A F) = -divergence X β ρ.val g.val A F := by
  rw [adjointTwo, map_neg, LinearEquiv.apply_symm_apply]

variable (hX : ∀ i j x, mlieBracket I (X i) (X j) x = 0)
  (hκ : ∀ a u v, κ (β a u) v + κ u (β a v) = 0)

include hκ in
/-- Green's formula for the adjoint of the gauge differential on functions. -/
theorem green_adjointOne (v : ι → C^∞⟮I, M; 𝓘(ℝ, 𝔨), 𝔨⟯) (ε : C^∞⟮I, M; 𝓘(ℝ, 𝔨), 𝔨⟯) :
    (∑ i, pair κ (densityEquiv ρ g v i) (covDeriv (X i) β A ε)) =
      ρ.val * pair κ (adjointOne X β ρ g A v) ε +
        ∑ i, vectorFieldDerivation (X i) (pair κ (densityEquiv ρ g v i) ε) := by
  rw [green_one X β κ A ε hκ, ← density_smul_adjointOne X β ρ g A v, map_smul,
    LinearMap.smul_apply, smul_eq_mul]

include hX hκ in
/-- Green's formula for the adjoint on two-forms, using the exterior power pairing. -/
theorem green_adjointTwo (F : SmoothForm I M 𝔨 2) (b : SmoothForm I M 𝔨 1) :
    (1 / 2 : ℝ) • contraction X κ ρ.val g.val F (gaugeCovariantExtDeriv β A b) =
      (∑ j, pair κ (densityEquiv ρ g (adjointTwo X β ρ g A F) j) (evalFields b ![X j])) -
        ∑ i, vectorFieldDerivation (X i) (boundary X κ ρ.val g.val F b i) := by
  have h := green_two X β κ ρ.val g.val A F b hX hκ
  rw [neg_div, neg_smul, neg_eq_iff_eq_neg] at h
  simp only [densityEquiv_adjointTwo, Pi.neg_apply, map_neg, LinearMap.neg_apply,
    Finset.sum_neg_distrib, h]
  abel

/-- The metric-identified Euler one-form is `-D_A† F_A`, including the sign. -/
theorem euler_eq_densityEquiv :
    euler X β ρ.val g.val A =
      densityEquiv ρ g (-adjointTwo X β ρ g A (gaugeCurvature β A)) := by
  rw [map_neg, densityEquiv_adjointTwo, neg_neg]
  exact funext (euler_def X β ρ.val g.val A)

/-- Density-dual components evaluated against a smooth fibre vector, for instance a
constant basis vector. -/
theorem pair_euler (i : ι) (v : C^∞⟮I, M; 𝓘(ℝ, 𝔨), 𝔨⟯) :
    pair κ (euler X β ρ.val g.val A i) v =
      ρ.val * ∑ j, g.val i j * pair κ ((-adjointTwo X β ρ g A (gaugeCurvature β A)) j) v := by
  rw [euler_eq_densityEquiv, densityEquiv_apply]
  simp only [map_smul, LinearMap.smul_apply, map_sum, LinearMap.sum_apply, smul_eq_mul]

include hX in
/-- The adjoint annihilates the Euler one-form off shell. -/
theorem adjointOne_neg_adjointTwo_curvature (hβ : ∀ u v, β u v = -β v u)
    (hg : ∀ i j, g.val i j = g.val j i)
    (hJ : ∀ a u v, β a (β u v) = β (β a u) v + β u (β a v)) :
    adjointOne X β ρ g A (-adjointTwo X β ρ g A (gaugeCurvature β A)) = 0 := by
  rw [adjointOne, ← euler_eq_densityEquiv,
    gaugeTranspose_euler X β ρ.val g.val A hX hβ hg hJ, smul_zero]

end TauCeti.YangMills
