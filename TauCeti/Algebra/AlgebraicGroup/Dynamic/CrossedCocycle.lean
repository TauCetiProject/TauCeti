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
-/

public section

namespace TauCeti.Cocharacter

variable {R H Γ : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H] [Group Γ]
variable (A : Type*) [CommSemiring A] [Algebra R A]
variable (l : H →ₐc[R] LaurentPolynomial R)
variable (α : Γ →* MulAut (WithConv (H →ₐ[R] A))) (φ : Γ → (H →ₐc[R] H))
variable (hφ : ∀ γ, l.comp (φ γ) = l)
variable (hα : ∀ γ x, α γ x = BialgHom.mapDomain (φ γ) x)

include hφ hα

/-- An action fixing the cocharacter preserves its dynamic parabolic. -/
theorem act_mem_parabolic (γ : Γ) (p : parabolic A l) : α γ p.val ∈ parabolic A l := by
  simpa only [hφ γ, ← hα γ] using BialgHom.mapDomain_mem_parabolic (φ γ) l p.property

/-- The dynamic limit commutes with the action fixing the cocharacter. -/
theorem act_limit (γ : Γ) (p : parabolic A l) :
    α γ (limit A l p) = limit A l ⟨α γ p.val, act_mem_parabolic A l α φ hφ hα γ p⟩ := by
  have aux (l' : H →ₐc[R] LaurentPolynomial R) (e : l' = l)
      (x : WithConv (H →ₐ[R] A)) (hx : x ∈ parabolic A l') :
      limit A l' ⟨x, hx⟩ = limit A l ⟨x, e ▸ hx⟩ := by
    subst l'
    rfl
  have hx := BialgHom.mapDomain_mem_parabolic (φ γ) l p.property
  calc
    α γ (limit A l p) = BialgHom.mapDomain (φ γ) (limit A l p) := hα γ _
    _ = limit A (l.comp (φ γ)) ⟨BialgHom.mapDomain (φ γ) p.val, hx⟩ :=
      BialgHom.mapDomain_limit (φ γ) l p
    _ = _ := by
      simpa only [hα γ] using aux (l.comp (φ γ)) (hφ γ) _ hx

/-- A crossed cocycle with values in the parabolic degenerates to its Levi limit. -/
noncomputable def limitCocycle (c : CrossedCocycle α) (hc : ∀ γ, c γ ∈ parabolic A l) :
    CrossedCocycle α where
  toFun γ := limit A l ⟨c γ, hc γ⟩
  map_mul' γ δ := by
    have he : (⟨c (γ * δ), hc _⟩ : parabolic A l) =
        ⟨c γ, hc γ⟩ * ⟨α γ (c δ), act_mem_parabolic A l α φ hφ hα γ ⟨c δ, hc δ⟩⟩ :=
      Subtype.ext (c.apply_mul γ δ)
    rw [he, map_mul, ← act_limit A l α φ hφ hα γ ⟨c δ, hc δ⟩]

/-- The limit cocycle evaluates to the dynamic limit at each group element. -/
@[simp]
theorem limitCocycle_apply (c : CrossedCocycle α) (hc : ∀ γ, c γ ∈ parabolic A l) (γ : Γ) :
    limitCocycle A l α φ hφ hα c hc γ = limit A l ⟨c γ, hc γ⟩ :=
  (rfl)

/-- The value of the limit cocycle belongs to the Levi subgroup. -/
theorem limitCocycle_mem_levi (c : CrossedCocycle α) (hc : ∀ γ, c γ ∈ parabolic A l)
    (γ : Γ) : limitCocycle A l α φ hφ hα c hc γ ∈ levi A l :=
  limit_mem_levi ⟨c γ, hc γ⟩

/-- Parabolic gauge preserves the parabolic-valued condition. -/
theorem smul_mem_parabolic (c : CrossedCocycle α) (hc : ∀ γ, c γ ∈ parabolic A l)
    (p : parabolic A l) (γ : Γ) : (p.val • c) γ ∈ parabolic A l := by
  rw [CrossedCocycle.smul_apply]
  exact (parabolic A l).mul_mem ((parabolic A l).mul_mem p.property (hc γ))
    ((parabolic A l).inv_mem (act_mem_parabolic A l α φ hφ hα γ p))

/-- Taking the dynamic limit commutes with gauge by a parabolic point. -/
theorem limitCocycle_smul (c : CrossedCocycle α) (hc : ∀ γ, c γ ∈ parabolic A l)
    (p : parabolic A l) :
    limitCocycle A l α φ hφ hα (p.val • c) (smul_mem_parabolic A l α φ hφ hα c hc p) =
      (limit A l p) • limitCocycle A l α φ hφ hα c hc := by
  apply CrossedCocycle.ext
  intro γ
  -- Expose both gauge actions so that the limit homomorphism acts on a parabolic product.
  change limit A l ⟨(p.val • c) γ, _⟩ =
    (limit A l p) * (limit A l ⟨c γ, hc γ⟩) * (α γ (limit A l p))⁻¹
  have he : (⟨(p.val • c) γ, smul_mem_parabolic A l α φ hφ hα c hc p γ⟩ : parabolic A l) =
      p * ⟨c γ, hc γ⟩ * (⟨α γ p.val, act_mem_parabolic A l α φ hφ hα γ p⟩ : parabolic A l)⁻¹ := by
    apply Subtype.ext
    exact CrossedCocycle.smul_apply p.val c γ
  rw [he, map_mul, map_mul, map_inv, ← act_limit A l α φ hφ hα γ p]

end TauCeti.Cocharacter

end
