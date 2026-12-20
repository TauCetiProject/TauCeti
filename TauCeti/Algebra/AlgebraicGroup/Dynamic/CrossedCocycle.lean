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
theorem act_mem_parabolic (γ : Γ) (p : parabolic A l) : α γ p.val ∈ parabolic A l := by
  rw [hα]
  exact BialgHom.mapDomain_mem_parabolic_of_comp_eq _ (hφ γ) p.property

end Action

variable {Γ : Type*} [Group Γ] (α : Γ →* MulAut (WithConv (H →ₐ[R] A)))
variable (φ : Γ → (H →ₐc[R] H)) (hφ : ∀ γ, l.comp (φ γ) = l)
variable (hα : ∀ γ x, α γ x = BialgHom.mapDomain (φ γ) x)

include hφ hα

/-- Restrict the action to the dynamic parabolic. Inversion in the acting group supplies the
inverse maps on the subgroup. -/
noncomputable def parabolicAction : Γ →* MulAut (parabolic A l) :=
  α.restrictMulAut (parabolic A l) (fun γ _ hx ↦ act_mem_parabolic α φ hφ hα γ ⟨_, hx⟩)

/-- The restricted action agrees with the ambient one. -/
@[simp]
theorem coe_parabolicAction_apply (γ : Γ) (p : parabolic A l) :
    (parabolicAction α φ hφ hα γ p).val = α γ p.val :=
  MonoidHom.restrictMulAut_apply_coe α (parabolic A l)
    (fun δ _ hx ↦ act_mem_parabolic α φ hφ hα δ ⟨_, hx⟩) γ p

/-- The inverse restricted action agrees with the inverse ambient action. -/
@[simp]
theorem coe_parabolicAction_symm_apply (γ : Γ) (p : parabolic A l) :
    ((parabolicAction α φ hφ hα γ).symm p).val = (α γ).symm p.val :=
  MonoidHom.restrictMulAut_symm_apply_coe α (parabolic A l)
    (fun δ _ hx ↦ act_mem_parabolic α φ hφ hα δ ⟨_, hx⟩) γ p

/-- The limit intertwines the parabolic action and the ambient action. -/
@[simp]
theorem limit_parabolicAction (γ : Γ) (p : parabolic A l) :
    limit A l (parabolicAction α φ hφ hα γ p) = α γ (limit A l p) := by
  rw [hα, BialgHom.mapDomain_limit_of_comp_eq _ (hφ γ)]
  apply congrArg (limit A l)
  apply Subtype.ext
  rw [coe_parabolicAction_apply, hα]

/-- Degenerate a parabolic crossed cocycle along the fixed cocharacter. -/
noncomputable def limitCocycle (c : CrossedCocycle (parabolicAction α φ hφ hα)) :
    CrossedCocycle α :=
  c.map (limit A l) (limit_parabolicAction α φ hφ hα)

variable (c : CrossedCocycle (parabolicAction α φ hφ hα))

/-- The limit cocycle evaluates to the dynamic limit. -/
@[simp]
theorem limitCocycle_apply (γ : Γ) :
    limitCocycle α φ hφ hα c γ = limit A l (c γ) :=
  CrossedCocycle.map_apply _ (limit_parabolicAction α φ hφ hα) c γ

/-- The limit of the trivial cocycle is trivial. -/
@[simp]
theorem limitCocycle_one : limitCocycle α φ hφ hα 1 = 1 :=
  CrossedCocycle.map_one _ (limit_parabolicAction α φ hφ hα)

/-- The limit cocycle takes values in the Levi subgroup. -/
theorem limitCocycle_mem_levi (γ : Γ) : limitCocycle α φ hφ hα c γ ∈ levi A l := by
  rw [limitCocycle_apply]
  exact limit_mem_levi (c γ)

/-- The limit fixes each value that belongs to the Levi subgroup. -/
theorem limitCocycle_of_mem_levi (γ : Γ) (hc : (c γ).val ∈ levi A l) :
    limitCocycle α φ hφ hα c γ = (c γ).val := by
  rw [limitCocycle_apply]
  exact limit_of_mem_levi hc

/-- Gauge by a parabolic point `p` changes the limit by gauge with its Levi limit. -/
@[simp]
theorem limitCocycle_smul (p : parabolic A l) :
    limitCocycle α φ hφ hα (p • c) = (limit A l p) • limitCocycle α φ hφ hα c :=
  CrossedCocycle.map_smul _ (limit_parabolicAction α φ hφ hα) p c

end MonoidHom

end
