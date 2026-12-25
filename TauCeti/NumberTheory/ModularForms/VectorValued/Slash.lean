/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Growth
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.NumberTheory.ModularForms.SlashActions
import Mathlib.Analysis.Normed.Operator.Asymptotics
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Slash actions on vector-valued modular forms

The right slash action, covariance under a coefficient representation and exponential growth
on bounded vertical strips at the rational cusps.
-/

public noncomputable section

open Asymptotics Complex Filter Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open scoped Manifold MatrixGroups

namespace TauCeti.VectorValuedModularForm

open TauCeti.UpperHalfPlane

section Algebraic

variable {V : Type*} [AddCommMonoid V] [Module ℂ V]

/-- Unnormalised vector slash for a real invertible matrix. -/
def vslashGL (k : ℤ) (f : ℍ → V) (g : GL (Fin 2) ℝ) : ℍ → V :=
  fun τ ↦ (UpperHalfPlane.denom g τ ^ (-k)) • f (g • τ)

/-- The weight-`k` right slash translate of a vector-valued function by an integral
determinant-one matrix. The coefficient representation enters only in the covariance equation. -/
def vslash (k : ℤ) (f : ℍ → V) (γ : SL(2, ℤ)) : ℍ → V :=
  vslashGL k f (γ : GL (Fin 2) ℝ)

local notation:100 f " ∣ᵥ[" k "] " γ:100 => vslash k f γ

/-- Real slash multiplies the translate by the weight factor. -/
theorem vslashGL_apply (k : ℤ) (f : ℍ → V) (g : GL (Fin 2) ℝ) (τ : ℍ) :
    vslashGL k f g τ = (UpperHalfPlane.denom g τ) ^ (-k) • f (g • τ) := by
  rfl

/-- The auxiliary real-matrix slash is a right action when the second matrix has positive
determinant.  Positivity removes the conjugation branch in the extended `GL₂(ℝ)` action; every
matrix in the scaled-cusp factorization has positive determinant. -/
theorem vslashGL_mul_of_det_pos (k : ℤ) (f : ℍ → V) (A B : GL (Fin 2) ℝ)
    (hB : 0 < B.det.val) :
    vslashGL k f (A * B) = vslashGL k (vslashGL k f A) B := by
  ext τ
  have hden : UpperHalfPlane.denom (A * B) τ =
      UpperHalfPlane.denom A (↑(B • τ) : ℂ) * UpperHalfPlane.denom B τ := by
    rw [UpperHalfPlane.denom_cocycle_σ]
    have hB' : 0 < (B : Matrix (Fin 2) (Fin 2) ℝ).det := by simpa using hB
    simp [UpperHalfPlane.σ, hB']
  rw [vslashGL, vslashGL, vslashGL, hden, mul_zpow]
  simp only [mul_smul, mul_smul]
  exact smul_comm _ _ _

/-- A coefficient linear map commutes with the auxiliary real-matrix slash. -/
@[simp]
theorem linearMap_vslashGL {W : Type*} [AddCommMonoid W] [Module ℂ W]
    (k : ℤ) (L : V →ₗ[ℂ] W) (f : ℍ → V) (g : GL (Fin 2) ℝ) :
    vslashGL k (fun τ ↦ L (f τ)) g = fun τ ↦ L (vslashGL k f g τ) := by
  ext τ
  simp [vslashGL]

/-- The vector-valued slash action evaluates using the weight automorphy factor. -/
@[simp]
theorem vslash_apply (k : ℤ) (f : ℍ → V) (γ : SL(2, ℤ)) (τ : ℍ) :
    (f ∣ᵥ[k] γ) τ = (UpperHalfPlane.denom γ τ ^ (-k)) • f (γ • τ) := by rfl

/-- The slash action preserves the zero coefficient-valued function. -/
@[simp]
theorem zero_vslash (k : ℤ) (γ : SL(2, ℤ)) :
    ((0 : ℍ → V) ∣ᵥ[k] γ) = 0 := by
  ext τ
  simp [vslash_apply]

/-- The slash action preserves addition of coefficient-valued functions. -/
@[simp]
theorem add_vslash (k : ℤ) (f₁ f₂ : ℍ → V) (γ : SL(2, ℤ)) :
    ((f₁ + f₂) ∣ᵥ[k] γ) = f₁ ∣ᵥ[k] γ + f₂ ∣ᵥ[k] γ := by
  ext τ
  simp [vslash_apply, smul_add]

/-- The slash action commutes with complex scalar multiplication. -/
@[simp]
theorem smul_vslash (k : ℤ) (c : ℂ) (f : ℍ → V) (γ : SL(2, ℤ)) :
    ((c • f) ∣ᵥ[k] γ) = c • (f ∣ᵥ[k] γ) := by
  ext τ
  simp only [vslash_apply, Pi.smul_apply]
  exact smul_comm _ _ _

/-- A complex coefficient linear map commutes with the vector-valued slash action. -/
@[simp]
theorem linearMap_vslash {W : Type*} [AddCommMonoid W] [Module ℂ W]
    (k : ℤ) (L : V →ₗ[ℂ] W) (f : ℍ → V) (γ : SL(2, ℤ)) :
    (fun τ ↦ L (f τ)) ∣ᵥ[k] γ = fun τ ↦ L ((f ∣ᵥ[k] γ) τ) :=
  linearMap_vslashGL k L f γ

/-- The identity group element acts trivially under the vector-valued slash action. -/
@[simp]
theorem vslash_one (k : ℤ) (f : ℍ → V) : f ∣ᵥ[k] (1 : SL(2, ℤ)) = f := by
  ext τ
  simp [vslash_apply, UpperHalfPlane.denom]

/-- Associativity of the vector-valued slash, with the order appropriate for a right action. -/
theorem vslash_mul (k : ℤ) (f : ℍ → V) (γ δ : SL(2, ℤ)) :
    f ∣ᵥ[k] (γ * δ) = (f ∣ᵥ[k] γ) ∣ᵥ[k] δ := by
  simpa only [vslash, Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, map_mul] using
    vslashGL_mul_of_det_pos k f (mapGL ℝ γ) (mapGL ℝ δ) (by simp)

/-- Covariance of a vector-valued function under a subgroup representation. -/
def IsSlashCovariant (k : ℤ) (Γ : Subgroup SL(2, ℤ))
    (ρ : Representation ℂ Γ V) (f : ℍ → V) : Prop :=
  ∀ γ : Γ, f ∣ᵥ[k] (γ : SL(2, ℤ)) = fun τ ↦ ρ γ (f τ)

/-- Slash covariance identifies each right slash translate with the coefficient action. -/
theorem isSlashCovariant_iff {k : ℤ} {Γ : Subgroup SL(2, ℤ)}
    {ρ : Representation ℂ Γ V} {f : ℍ → V} :
    IsSlashCovariant k Γ ρ f ↔
      ∀ γ : Γ, f ∣ᵥ[k] (γ : SL(2, ℤ)) = fun τ ↦ ρ γ (f τ) := by
  rfl

/-- Slash covariance at a fixed weight and representation is closed under addition. -/
theorem IsSlashCovariant.add (k : ℤ) (Γ : Subgroup SL(2, ℤ))
    (ρ : Representation ℂ Γ V) (f g : ℍ → V)
    (hf : IsSlashCovariant k Γ ρ f) (hg : IsSlashCovariant k Γ ρ g) :
    IsSlashCovariant k Γ ρ (f + g) := by
  rw [isSlashCovariant_iff] at hf hg ⊢
  intro γ
  rw [add_vslash, hf γ, hg γ]
  funext τ
  exact ((ρ γ).map_add _ _).symm

/-- Slash covariance at a fixed weight and representation is closed under scalar multiplication. -/
theorem IsSlashCovariant.smul (k : ℤ) (Γ : Subgroup SL(2, ℤ))
    (ρ : Representation ℂ Γ V) (c : ℂ) (f : ℍ → V)
    (hf : IsSlashCovariant k Γ ρ f) : IsSlashCovariant k Γ ρ (c • f) := by
  rw [isSlashCovariant_iff] at hf ⊢
  intro γ
  rw [smul_vslash, hf γ]
  funext τ
  exact ((ρ γ).map_smul c (f τ)).symm

end Algebraic

section Analytic

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Vector-valued slash translation preserves holomorphy. -/
theorem mdifferentiable_vslash (k : ℤ) (f : ℍ → V) (γ : SL(2, ℤ))
    (hf : MDiff f) : MDiff (vslash k f γ) := by
  have hγ : 0 < (((γ : SL(2, ℤ)) : GL (Fin 2) ℝ).det : ℝ) := by simp
  let L : ℂ →L[ℂ] V →L[ℂ] V := ContinuousLinearMap.lsmul ℂ ℂ
  have hs : MDiff fun τ : ℍ ↦ L (UpperHalfPlane.denom γ τ ^ (-k)) :=
    Differentiable.comp_mdifferentiable L.differentiable
      (UpperHalfPlane.mdifferentiable_denom_zpow (γ : GL (Fin 2) ℝ) (-k))
  unfold vslash vslashGL
  simpa only [L, ContinuousLinearMap.lsmul_apply, Function.comp_apply] using
    MDifferentiable.clm_apply hs (hf.comp (UpperHalfPlane.mdifferentiable_smul hγ))

/-- Upper-triangular real slash preserves exponential growth on bounded strips. -/
theorem vslashGL_hasStripExponentialGrowth_of_upperTriangular (k : ℤ) (f : ℍ → V)
    (g : GL (Fin 2) ℝ) (hg : g 1 0 = 0) (hC : HasStripExponentialGrowth f) :
    HasStripExponentialGrowth (vslashGL k f g) := by
  rw [hasStripExponentialGrowth_iff]
  intro a b
  obtain ⟨C, h⟩ := hasStripExponentialGrowth_iff.mp (hC.comp_smul_upperTriangular g hg) a b
  refine ⟨C, ?_⟩
  rw [show vslashGL k f g = (g 1 1 : ℂ) ^ (-k) • (fun τ ↦ f (g • τ)) by
    funext τ
    simp [vslashGL_apply, UpperHalfPlane.denom, hg]]
  exact h.const_smul_left _

/-- Every integral slash translate has exponential growth on each bounded vertical strip. -/
def HasCuspExponentialGrowth (k : ℤ) (f : ℍ → V) : Prop :=
  ∀ g : SL(2, ℤ), HasStripExponentialGrowth (vslash k f g)

/-- Cusp growth gives a bound on each strip for every integral slash translate. -/
theorem hasCuspExponentialGrowth_iff {k : ℤ} {f : ℍ → V} :
    HasCuspExponentialGrowth k f ↔
      ∀ g : SL(2, ℤ), HasStripExponentialGrowth (vslash k f g) := by
  rfl

/-- Rational-cusp exponential growth is closed under addition. -/
theorem HasCuspExponentialGrowth.add (k : ℤ) {f g : ℍ → V}
    (hf : HasCuspExponentialGrowth k f) (hg : HasCuspExponentialGrowth k g) :
    HasCuspExponentialGrowth k (f + g) := by
  simp only [hasCuspExponentialGrowth_iff, hasStripExponentialGrowth_iff] at hf hg ⊢
  intro γ a b
  obtain ⟨C, hC⟩ := hf γ a b
  obtain ⟨C', hC'⟩ := hg γ a b
  refine ⟨max C C', ?_⟩
  rw [add_vslash]
  exact (TauCeti.UpperHalfPlane.isBigO_exp_mul_im_of_le (le_max_left C C') hC).add
    (TauCeti.UpperHalfPlane.isBigO_exp_mul_im_of_le (le_max_right C C') hC')

/-- Rational-cusp exponential growth is closed under complex scalar multiplication. -/
theorem HasCuspExponentialGrowth.smul (k : ℤ) {f : ℍ → V}
    (hf : HasCuspExponentialGrowth k f) (c : ℂ) :
    HasCuspExponentialGrowth k (c • f) := by
  simp only [hasCuspExponentialGrowth_iff, hasStripExponentialGrowth_iff] at hf ⊢
  intro γ a b
  obtain ⟨C, hC⟩ := hf γ a b
  refine ⟨C, ?_⟩
  rw [smul_vslash]
  exact hC.const_smul_left c

end Analytic

end TauCeti.VectorValuedModularForm
