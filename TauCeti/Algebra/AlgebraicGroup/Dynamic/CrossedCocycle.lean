/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Parabolic
public import TauCeti.Algebra.Group.End
public import TauCeti.GroupTheory.CrossedCocycle.Basic

/-!
# Dynamic limits of crossed cocycles

An action on the points of an affine group that comes from coordinate maps fixing a
cocharacter preserves its dynamic parabolic. A crossed cocycle in that parabolic has
a Levi degeneration. For Levi-valued cocycles, parabolic gauge reduces to Levi gauge.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  proof of Proposition VIII.3.2, dynamic limit step.
* B. Conrad, O. Gabber and G. Prasad, *Pseudo-reductive Groups*, §2.1.
-/

public section

open TauCeti TauCeti.Cocharacter

namespace MonoidHom

variable {R H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
variable {A : Type*} [CommSemiring A] [Algebra R A]
variable {l : H →ₐc[R] LaurentPolynomial R}

section Action

variable {Γ : Type*} [Monoid Γ] (α : Γ →* MulAut (WithConv (H →ₐ[R] A)))
variable (φ : Γ → (H →ₐc[R] H)) (hφ : ∀ γ, l.comp (φ γ) = l)
variable (hα : ∀ γ x, α γ x = BialgHom.mapDomain (φ γ) x)

include hφ hα

/-- An action fixing the cocharacter preserves its dynamic parabolic. -/
theorem act_mem_parabolic (γ : Γ) {x : WithConv (H →ₐ[R] A)} (hx : x ∈ parabolic A l) :
    α γ x ∈ parabolic A l := by
  rw [hα]
  exact BialgHom.mapDomain_mem_parabolic_of_comp_eq _ (hφ γ) hx

end Action

variable {Γ : Type*} [Group Γ] (α : Γ →* MulAut (WithConv (H →ₐ[R] A)))
variable (hP : ∀ γ {x}, x ∈ parabolic A l → α γ x ∈ parabolic A l)

variable (φ : Γ → (H →ₐc[R] H)) (hφ : ∀ γ, l.comp (φ γ) = l)
variable (hα : ∀ γ x, α γ x = BialgHom.mapDomain (φ γ) x)


include hφ hα in
/-- The limit intertwines the parabolic action and the ambient action. -/
theorem limit_parabolicAction (γ : Γ) (p : parabolic A l) :
    limit A l (α.restrictMulAut (parabolic A l) hP γ p) = α γ (limit A l p) := by
  rw [hα, BialgHom.mapDomain_limit_of_comp_eq _ (hφ γ)]
  apply congrArg (limit A l)
  apply Subtype.ext
  rw [MonoidHom.restrictMulAut_apply_coe, hα]

include hφ hα in
/-- Two Levi-valued crossed cocycles related by parabolic gauge are related by Levi gauge.
The gauge element in the Levi is the dynamic limit of the original gauge element. -/
theorem exists_levi_smul_eq_of_parabolic
    (c d : CrossedCocycle (α.restrictMulAut (parabolic A l) hP))
    (hc : ∀ γ, (c γ).val ∈ levi A l) (hd : ∀ γ, (d γ).val ∈ levi A l)
    (p : parabolic A l) (hp : p • c = d) :
    ∃ q : parabolic A l, q.val ∈ levi A l ∧ q • c = d := by
  let q : parabolic A l := ⟨limit A l p, levi_le_parabolic (limit_mem_levi p)⟩
  refine ⟨q, limit_mem_levi p, CrossedCocycle.ext fun γ ↦ Subtype.ext ?_⟩
  have he := limit_parabolicAction α hP φ hφ hα
  have h := CrossedCocycle.map_smul (limit A l) he p c
  rw [hp] at h
  have hγ := DFunLike.congr_fun h.symm γ
  rw [CrossedCocycle.smul_apply, CrossedCocycle.map_apply, CrossedCocycle.map_apply] at hγ
  rw [CrossedCocycle.smul_apply, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_mul,
    MonoidHom.restrictMulAut_apply_coe]
  exact (congrArg (fun z ↦ limit A l p * z * (α γ (limit A l p))⁻¹)
    (limit_of_mem_levi (hc γ)).symm).trans (hγ.trans (limit_of_mem_levi (hd γ)))

end MonoidHom

end
