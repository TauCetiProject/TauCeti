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
a Levi degeneration, compatible with gauge by parabolic points.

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

/-- Restrict the action to the dynamic parabolic. Inversion in the acting group supplies the
inverse maps on the subgroup. -/
noncomputable def parabolicAction : Γ →* MulAut (parabolic A l) :=
  α.restrictMulAut (parabolic A l) hP

/-- The restricted action agrees with the ambient one. -/
@[simp]
theorem coe_parabolicAction_apply (γ : Γ) (p : parabolic A l) :
    (parabolicAction α hP γ p).val = α γ p.val :=
  MonoidHom.restrictMulAut_apply_coe α (parabolic A l) hP γ p

/-- The inverse restricted action agrees with the inverse ambient action. -/
@[simp]
theorem coe_parabolicAction_symm_apply (γ : Γ) (p : parabolic A l) :
    ((parabolicAction α hP γ).symm p).val = (α γ).symm p.val :=
  MonoidHom.restrictMulAut_symm_apply_coe α (parabolic A l) hP γ p

variable (φ : Γ → (H →ₐc[R] H)) (hφ : ∀ γ, l.comp (φ γ) = l)
variable (hα : ∀ γ x, α γ x = BialgHom.mapDomain (φ γ) x)


include hφ hα in
/-- The limit intertwines the parabolic action and the ambient action. -/
theorem limit_parabolicAction (γ : Γ) (p : parabolic A l) :
    limit A l (parabolicAction α hP γ p) = α γ (limit A l p) := by
  rw [hα, BialgHom.mapDomain_limit_of_comp_eq _ (hφ γ)]
  apply congrArg (limit A l)
  apply Subtype.ext
  rw [coe_parabolicAction_apply, hα]

variable (hlim : ∀ γ (p : parabolic A l), limit A l (parabolicAction α hP γ p) = α γ (limit A l p))

variable (c : CrossedCocycle (parabolicAction α hP))

/-- The limit cocycle takes values in the Levi subgroup. -/
theorem limitCocycle_mem_levi (γ : Γ) : c.map (limit A l) hlim γ ∈ levi A l := by
  rw [CrossedCocycle.map_apply]
  exact limit_mem_levi (c γ)

/-- The limit fixes each value that belongs to the Levi subgroup. -/
theorem limitCocycle_of_mem_levi (γ : Γ) (hc : (c γ).val ∈ levi A l) :
    c.map (limit A l) hlim γ = (c γ).val := by
  rw [CrossedCocycle.map_apply]
  exact limit_of_mem_levi hc

end MonoidHom

end
