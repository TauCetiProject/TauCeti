/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Unitary

/-!
# Equivariance from compressed matrix coefficients

Given a linear map `P` into a unitary representation `ρ`, write `C(g) = P† ρ(g) P`.
Right covariance of `C` at the two test elements `1` and `t⁻¹` already forces `ρ(t) P = P A`
for the proposed source operator `A`. This does not require `P` to be injective. For a unitary
source action of a subgroup, adjoints give left covariance, which is inherited by the residual
obtained by subtracting the source action extended by zero.

The compression and residual identities correspond to `rep_comp_eq_comp_besselTranslate`
and `adjoint_comp_rep_mul_left` in `New/Spanning/Unfolding/Moments.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src).
-/

public section

open LinearMap Module
open scoped InnerProductSpace

namespace Representation

variable {𝕜 G S T : Type*} [RCLike 𝕜] [Group G]
  [NormedAddCommGroup S] [InnerProductSpace 𝕜 S] [FiniteDimensional 𝕜 S]
  [NormedAddCommGroup T] [InnerProductSpace 𝕜 T] [FiniteDimensional 𝕜 T]

/-- The covariance of a compressed action at the identity and at the inverse of `t`
characterizes intertwining at `t`. No injectivity of `P` or isometry property for the proposed
source operator is needed. -/
theorem comp_eq_comp_iff_adjoint_comp {ρ : Representation 𝕜 G T}
    {t : G} (hρ : ∀ y, ‖ρ t y‖ = ‖y‖) (P : S →ₗ[𝕜] T) (A : End 𝕜 S) :
    ρ t ∘ₗ P = P ∘ₗ A ↔
      P.adjoint ∘ₗ ρ t ∘ₗ P = (P.adjoint ∘ₗ P) ∘ₗ A ∧
      P.adjoint ∘ₗ P = (P.adjoint ∘ₗ ρ t⁻¹ ∘ₗ P) ∘ₗ A := by
  let Q := ρ t ∘ₗ P
  let U : T →ₗᵢ[𝕜] T := ⟨ρ t, hρ⟩
  have hadj : (ρ t).adjoint = ρ t⁻¹ := by
    refine (LinearMap.eq_adjoint_iff _ _).mpr (fun x y ↦ ?_) |>.symm
    calc
      _ = ⟪U (ρ t⁻¹ x), U y⟫_𝕜 := by simpa only [U] using (U.inner_map_map (ρ t⁻¹ x) y).symm
      _ = _ := by simp [U, ← mul_apply_eq_comp, ← map_mul]
  have hGram : Q.adjoint ∘ₗ Q = P.adjoint ∘ₗ P := by
    simp only [Q, adjoint_comp, hadj, comp_assoc]
    rw [← comp_assoc P (ρ t) (ρ t⁻¹), ← End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one,
      End.one_eq_id, id_comp]
  have hcross : Q.adjoint ∘ₗ (P ∘ₗ A) = (P.adjoint ∘ₗ ρ t⁻¹ ∘ₗ P) ∘ₗ A := by
    simp [Q, adjoint_comp, hadj, comp_assoc]
  constructor
  · intro h
    have hQ : Q = P ∘ₗ A := h
    exact ⟨by simpa only [Q, comp_assoc] using congrArg (P.adjoint ∘ₗ ·) hQ,
      hGram.symm.trans ((congrArg (Q.adjoint ∘ₗ ·) hQ).trans hcross)⟩
  · rintro ⟨h₁, h₂⟩
    -- The two tests make the defect orthogonal to the ranges of both `P` and `Q`.
    set D := Q - P ∘ₗ A with hDdef
    have hP : P.adjoint ∘ₗ D = 0 := by
      rw [hDdef, comp_sub, sub_eq_zero]
      simpa only [Q, comp_assoc] using h₁
    have hQ : Q.adjoint ∘ₗ D = 0 := by
      rw [hDdef, comp_sub, hGram, hcross, ← h₂, sub_self]
    have hAdj : D.adjoint = Q.adjoint - A.adjoint ∘ₗ P.adjoint := by
      simp only [hDdef, map_sub, adjoint_comp]
    have hD : D.adjoint ∘ₗ D = 0 := by
      simp only [hAdj, sub_comp, comp_assoc, hQ, hP, comp_zero, sub_zero]
    have hker : D.ker = ⊤ := by
      rw [← ker_adjoint_comp_self D, hD, ker_zero]
    exact sub_eq_zero.mp (ker_eq_top.mp hker)

/-- An intertwiner of unitary actions on a subgroup gives left covariance of the
compressed operators, even at translates outside that subgroup. -/
theorem adjoint_comp_mul_eq_of_intertwines (ρ : Representation 𝕜 G T)
    {H : Type*} [Group H] (φ : H →* G) (σ : Representation 𝕜 H S)
    (hρ : ∀ h y, ‖ρ (φ h) y‖ = ‖y‖) (hσ : ∀ h x, ‖σ h x‖ = ‖x‖)
    (P : S →ₗ[𝕜] T) (hP : ∀ h, ρ (φ h) ∘ₗ P = P ∘ₗ σ h) (h : H) (g : G) :
    P.adjoint ∘ₗ ρ (φ h * g) ∘ₗ P = σ h ∘ₗ (P.adjoint ∘ₗ ρ g ∘ₗ P) := by
  let τ : Representation 𝕜 H T := ρ.comp φ
  have hInv : (ρ (φ h⁻¹)).adjoint = ρ (φ h) := by
    simpa only [τ, MonoidHom.comp_apply, inv_inv] using τ.adjoint_eq_inv hρ h⁻¹
  have hAdj : P.adjoint ∘ₗ ρ (φ h) = σ h ∘ₗ P.adjoint := by
    simpa only [adjoint_comp, hInv, σ.adjoint_eq_inv hσ, inv_inv]
      using congrArg LinearMap.adjoint (hP h⁻¹)
  simp only [map_mul, End.mul_eq_comp, ← comp_assoc]
  rw [hAdj]

/-- Subtracting the zero extension of the subgroup model from the compressed family preserves
left covariance. Here `C` is the compression minus that zero extension. -/
theorem compression_sub_extend_mul_eq (ρ : Representation 𝕜 G T) (H : Subgroup G)
    (σ : Representation 𝕜 H S) (hρ : ∀ h : H, ∀ y, ‖ρ h y‖ = ‖y‖)
    (hσ : ∀ h x, ‖σ h x‖ = ‖x‖)
    (P : S →ₗ[𝕜] T) (hP : ∀ h : H, ρ h ∘ₗ P = P ∘ₗ σ h) (h : H) (g : G) :
    let C (g : G) := P.adjoint ∘ₗ ρ g ∘ₗ P - Function.extend ((↑) : H → G) σ 0 g
    C (h * g) = σ h ∘ₗ C g := by
  classical
  dsimp only
  have hcomp := ρ.adjoint_comp_mul_eq_of_intertwines H.subtype σ hρ hσ P hP h g
  rw [Subgroup.coe_subtype] at hcomp
  rw [hcomp, comp_sub]
  congr 1
  by_cases hg : g ∈ H
  · let g' : H := ⟨g, hg⟩
    have hg' : (g' : G) = g := rfl
    rw [← hg', ← Subgroup.coe_mul, Subtype.coe_injective.extend_apply,
      Subtype.coe_injective.extend_apply, map_mul, End.mul_eq_comp]
  · have hhg : (h : G) * g ∉ H := mt (H.mul_mem_cancel_left h.property).1 hg
    have hext (x : G) (hx : x ∉ H) : Function.extend ((↑) : H → G) σ 0 x = 0 := by
      rw [Function.extend_apply' _ _ _ (by simpa using hx), Pi.zero_apply]
    rw [hext _ hhg, hext _ hg, comp_zero]

end Representation
