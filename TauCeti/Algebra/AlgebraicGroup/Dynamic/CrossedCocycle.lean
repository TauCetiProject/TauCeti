/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Parabolic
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

namespace TauCeti.Cocharacter

variable {R H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
variable {A : Type*} [CommSemiring A] [Algebra R A]
variable {l : H →ₐc[R] LaurentPolynomial R}

section Action

variable {Γ : Type*} [Group Γ] (α : Γ →* MulAut (WithConv (H →ₐ[R] A)))
variable (φ : Γ → (H →ₐc[R] H)) (hφ : ∀ γ, l.comp (φ γ) = l)
variable (hα : ∀ γ x, α γ x = BialgHom.mapDomain (φ γ) x)

include hφ hα

/-- An action fixing the cocharacter preserves its dynamic parabolic. -/
theorem act_mem_parabolic (γ : Γ) (p : parabolic A l) : α γ p.val ∈ parabolic A l := by
  rw [hα]
  exact BialgHom.mapDomain_mem_parabolic_of_comp_eq _ (hφ γ) p.property

/-- Restrict the action to the dynamic parabolic. Inversion in the acting group supplies the
inverse maps on the subgroup. -/
noncomputable def parabolicAction : Γ →* MulAut (parabolic A l) where
  toFun γ :=
    { toFun := fun p ↦ ⟨α γ p.val, act_mem_parabolic α φ hφ hα γ p⟩
      invFun := fun p ↦ ⟨α γ⁻¹ p.val, act_mem_parabolic α φ hφ hα γ⁻¹ p⟩
      left_inv := fun p ↦ Subtype.ext (show α γ⁻¹ (α γ p.val) = p.val by simp)
      right_inv := fun p ↦ Subtype.ext (show α γ (α γ⁻¹ p.val) = p.val by simp)
      map_mul' := fun p q ↦ Subtype.ext (map_mul (α γ) p.val q.val) }
  map_one' := MulEquiv.ext fun p ↦ Subtype.ext (show α 1 p.val = p.val by simp)
  map_mul' γ δ := MulEquiv.ext fun p ↦
    Subtype.ext (show α (γ * δ) p.val = α γ (α δ p.val) by rw [map_mul]; rfl)

/-- The restricted action agrees with the ambient one. -/
@[simp]
theorem parabolicAction_apply (γ : Γ) (p : parabolic A l) :
    (parabolicAction α φ hφ hα γ p).val = α γ p.val := (rfl)

/-- The limit intertwines the parabolic action and the ambient action. -/
theorem parabolicAction_limit (γ : Γ) (p : parabolic A l) :
    limit A l (parabolicAction α φ hφ hα γ p) = α γ (limit A l p) := by
  rw [hα, BialgHom.mapDomain_limit_of_comp_eq _ (hφ γ)]
  exact congrArg (limit A l) (Subtype.ext (hα γ p.val))

end Action

variable {Γ : Type*} [Monoid Γ] {α : Γ →* MulAut (WithConv (H →ₐ[R] A))}
variable {β : Γ →* MulAut (parabolic A l)}
variable (he : ∀ γ p, limit A l (β γ p) = α γ (limit A l p))

/-- The Levi degeneration of a parabolic crossed cocycle by change of coefficients. -/
noncomputable def limitCocycle (c : CrossedCocycle β) : CrossedCocycle α :=
  c.map (limit A l) he

/-- The limit cocycle evaluates to the dynamic limit. -/
@[simp]
theorem limitCocycle_apply (c : CrossedCocycle β) (γ : Γ) :
    limitCocycle he c γ = limit A l (c γ) :=
  CrossedCocycle.map_apply _ he c γ

/-- The limit of the trivial cocycle is trivial. -/
@[simp]
theorem limitCocycle_one : limitCocycle he 1 = 1 :=
  CrossedCocycle.map_one _ he

/-- The limit cocycle takes values in the Levi subgroup. -/
theorem limitCocycle_mem_levi (c : CrossedCocycle β) (γ : Γ) :
    limitCocycle he c γ ∈ levi A l := by
  rw [limitCocycle_apply]
  exact limit_mem_levi (c γ)

/-- The limit fixes every value of a Levi-valued cocycle. -/
theorem limitCocycle_of_mem_levi (c : CrossedCocycle β) (hc : ∀ γ, (c γ).val ∈ levi A l)
    (γ : Γ) : limitCocycle he c γ = (c γ).val := by
  rw [limitCocycle_apply]
  exact limit_of_mem_levi (hc γ)

/-- Gauge by a parabolic point `p` changes the limit by gauge with its Levi limit. -/
theorem limitCocycle_smul (c : CrossedCocycle β) (p : parabolic A l) :
    limitCocycle he (p • c) = (limit A l p) • limitCocycle he c :=
  CrossedCocycle.map_smul _ he p c

end TauCeti.Cocharacter

end
