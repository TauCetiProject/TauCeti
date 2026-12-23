/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.Differential.Analytic
import TauCeti.Geometry.Manifold.Instances.UnitsOfNormedAlgebra

/-!
# The differential of a rational representation and conjugation

Let `ρ` be a rational representation of `GLₙ(ℂ)` with differential `dρ : 𝔤𝔩ₙ(ℂ) → End W`. This file
proves the covariance `ρ(g) dρ(X) = dρ(g X g⁻¹) ρ(g)`, by differentiating
`ρ(g h g⁻¹) = ρ(g) ρ(h) ρ(g)⁻¹` in `h` at `h = 1`.

The matrix coefficients of `ρ` are functions on the open set of invertible matrices. They are
extended by a junk value to functions on all matrices, analytic at every invertible matrix, so that
the chain rule for functions on a normed space applies.

## Main results

* `TauCeti.IsRationalRep.exists_forall_eq_and_contDiffAt_and_fderiv_eq`: a matrix coefficient is the
  restriction of a function on the matrices that is analytic at invertible matrices, with derivative
  at `1` the matrix coefficient of the algebraic differential.
* `TauCeti.IsRationalRep.apply_differential_apply`: `ρ(g) dρ(X) w = dρ(g X g⁻¹) ρ(g) w`.
-/

public section

open scoped ContDiff Manifold Matrix.Norms.Operator
open Matrix Manifold

attribute [local instance] Matrix.linftyOpTopologicalSpace
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.IsRationalRep

variable {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ (GL (Fin n) ℂ) W}

/-- A matrix coefficient `g ↦ φ (ρ g w)` of a rational representation is the restriction of a
function on the space of matrices that is analytic at every invertible matrix, and whose derivative
at `1` is `X ↦ φ (dρ X w)`. -/
theorem exists_forall_eq_and_contDiffAt_and_fderiv_eq (hρ : IsRationalRep ρ) (φ : Module.Dual ℂ W)
    (w : W) :
    ∃ F : Matrix (Fin n) (Fin n) ℂ → ℂ, (∀ g : GL (Fin n) ℂ, F g = φ (ρ g w)) ∧
      (∀ g : GL (Fin n) ℂ, ContDiffAt ℂ ω F g) ∧
      ∀ X, fderiv ℂ F 1 X = φ (hρ.differential X w) := by
  have he : Topology.IsOpenEmbedding (Units.val : GL (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) :=
    Units.isOpenEmbedding_val
  let F : Matrix (Fin n) (Fin n) ℂ → ℂ := fun A ↦
    φ (ρ ((he.toOpenPartialHomeomorph Units.val).symm A) w)
  have hF (g : GL (Fin n) ℂ) : F g = φ (ρ g w) := by
    simp only [F]
    rw [he.toOpenPartialHomeomorph_left_inv]
  have hFd (g : GL (Fin n) ℂ) : ContDiffAt ℂ ω F g :=
    (contMDiffOn_iff_contDiffOn.1 ((hρ.contMDiff_dual_apply φ w).comp_contMDiffOn
      (contMDiffOn_isOpenEmbedding_symm he))).contDiffAt (he.isOpen_range.mem_nhds ⟨g, rfl⟩)
  refine ⟨F, hF, hFd, fun X ↦ ?_⟩
  have h1 : HasFDerivAt F (fderiv ℂ F 1) ((1 : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) :=
    ((hFd 1).differentiableAt (by simp)).hasFDerivAt
  have h2 := h1.hasMFDerivAt.comp (1 : GL (Fin n) ℂ) (Units.hasMFDerivAt_val 1)
  have hcomp : F ∘ Units.val = fun g : GL (Fin n) ℂ ↦ φ (ρ g w) := funext hF
  rw [hcomp] at h2
  rw [← hρ.mvfderiv_dual_apply_one φ w X]
  exact (DFunLike.congr_fun h2.mfderiv X).symm

/-- **The differential is covariant for conjugation**: `ρ(g) dρ(X) w = dρ(g X g⁻¹) ρ(g) w`. -/
theorem apply_differential_apply (hρ : IsRationalRep ρ) (g : GL (Fin n) ℂ)
    (X : Matrix (Fin n) (Fin n) ℂ) (w : W) :
    ρ g (hρ.differential X w) =
      hρ.differential ((g : Matrix (Fin n) (Fin n) ℂ) * X * (g⁻¹ : GL (Fin n) ℂ)) (ρ g w) := by
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 (fun φ ↦ ?_) |> sub_eq_zero.1
  rw [map_sub, sub_eq_zero]
  obtain ⟨F, hF, -, hF1⟩ := hρ.exists_forall_eq_and_contDiffAt_and_fderiv_eq (φ ∘ₗ ρ g) w
  obtain ⟨F', hF', hFd', hF1'⟩ := hρ.exists_forall_eq_and_contDiffAt_and_fderiv_eq φ (ρ g w)
  -- `F` and `A ↦ F' (g A g⁻¹)` agree at the invertible matrices, a neighbourhood of `1`.
  let c : Matrix (Fin n) (Fin n) ℂ →L[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    (LinearMap.mulLeftRight ℂ ((g : Matrix (Fin n) (Fin n) ℂ),
      ((g⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ))).toContinuousLinearMap
  have hc (A : Matrix (Fin n) (Fin n) ℂ) :
      c A = (g : Matrix (Fin n) (Fin n) ℂ) * A * (g⁻¹ : GL (Fin n) ℂ) := by
    simp [c]
  have hc1 : c 1 = 1 := by simp [hc]
  have heq : F =ᶠ[nhds 1] F' ∘ c := by
    filter_upwards [Units.isOpenEmbedding_val.isOpen_range.mem_nhds
      ⟨(1 : GL (Fin n) ℂ), Units.val_one⟩]
    rintro _ ⟨h, rfl⟩
    have := hF' (g * h * g⁻¹)
    rw [Function.comp_apply, hc, hF, LinearMap.comp_apply, ← Units.val_mul, ← Units.val_mul, this]
    simp [← mul_apply_eq_comp, ← map_mul]
  have hd : HasFDerivAt F' (fderiv ℂ F' 1) (c 1) := by
    rw [hc1]
    exact ((hFd' 1).differentiableAt (by simp)).hasFDerivAt
  have := (hd.comp 1 c.hasFDerivAt).fderiv
  rw [← heq.fderiv_eq] at this
  simpa [hF1, hF1', hc] using DFunLike.congr_fun this X

end TauCeti.IsRationalRep
