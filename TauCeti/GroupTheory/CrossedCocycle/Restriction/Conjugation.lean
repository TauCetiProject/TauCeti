/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CrossedCocycle.Restriction.Basic
public import TauCeti.GroupTheory.CrossedCocycle.Splitting
public import TauCeti.GroupTheory.CrossedCocycle.Continuous
public import TauCeti.GroupTheory.CrossedCocycle.GaugeClass

/-!
# Restriction along conjugate homomorphisms

Let `α : Γ →* MulAut H` be an action and `f : Δ →* Γ`. Replacing `f` by
`δ ↦ γ⁻¹ * f δ * γ` changes the coefficient action. Applying `α γ` identifies the two
coefficient groups with their actions. Under this identification the restriction of a global
crossed cocycle `c` becomes the gauge transform of its original restriction by `(c γ)⁻¹`.
Consequently restriction on gauge classes is independent of inner conjugation, provided the
coefficient action is transported too.

This is the algebraic change-of-localization formula for sections of a semidirect product.
The associated homomorphisms are conjugate by the value of the global section at `γ`, and after
transport of the coefficient action the remaining conjugator belongs to `H`.
-/

public section

namespace TauCeti.CrossedCocycle

variable {Γ Δ H : Type*} [Group Γ] [Monoid Δ] [Group H]
  (α : Γ →* MulAut H) (f : Δ →* Γ) (γ : Γ)

/-- Transport coefficients by `α γ` from restriction along `γ⁻¹ f γ` to restriction along `f`.
The inverse transports by `α γ⁻¹`. -/
def conjComapEquiv :
    CrossedCocycle (α.comp ((MulAut.conj γ⁻¹ : Γ →* Γ).comp f)) ≃
      CrossedCocycle (α.comp f) :=
  mapEquiv (α γ) fun δ x ↦ by simp [← MulAut.mul_apply, ← map_mul, mul_assoc]

@[simp]
theorem conjComapEquiv_apply
    (c : CrossedCocycle (α.comp ((MulAut.conj γ⁻¹ : Γ →* Γ).comp f))) (δ : Δ) :
    conjComapEquiv α f γ c δ = α γ (c δ) :=
  mapEquiv_apply _ _ c δ

@[simp]
theorem conjComapEquiv_symm_apply (c : CrossedCocycle (α.comp f)) (δ : Δ) :
    (conjComapEquiv α f γ).symm c δ = α γ⁻¹ (c δ) := by
  rw [conjComapEquiv, mapEquiv_symm_apply, map_inv, MulAut.inv_apply]

/-- Transport carries gauge by `h` to gauge by `α γ h`. -/
@[simp]
theorem conjComapEquiv_smul (h : H)
    (c : CrossedCocycle (α.comp ((MulAut.conj γ⁻¹ : Γ →* Γ).comp f))) :
    conjComapEquiv α f γ (h • c) = α γ h • conjComapEquiv α f γ c :=
  mapEquiv_smul _ _ h c

/-- Changing a localization by inverse conjugation, then transporting the coefficient action,
changes the restricted cocycle by gauge with the inverse of its value at the conjugator. -/
theorem conjComapEquiv_comap (c : CrossedCocycle α) :
    conjComapEquiv α f γ (c.comap ((MulAut.conj γ⁻¹ : Γ →* Γ).comp f)) =
      (c γ)⁻¹ • c.comap f := by
  ext δ
  rw [conjComapEquiv_apply, comap_apply, smul_apply]
  simpa using c.action_apply_inv_mul_mul γ (f δ)

/-- The residual conjugation of the local section is by a point of the coefficient group. -/
theorem toSemidirectHom_conjComapEquiv_comap (c : CrossedCocycle α) (δ : Δ) :
    (conjComapEquiv α f γ
      (c.comap ((MulAut.conj γ⁻¹ : Γ →* Γ).comp f))).toSemidirectHom
        (β := α) (η := f) δ =
      SemidirectProduct.inl (c γ)⁻¹ *
        (c.comap f).toSemidirectHom (β := α) (η := f) δ *
          (SemidirectProduct.inl (c γ)⁻¹)⁻¹ := by
  rw [conjComapEquiv_comap]
  exact toSemidirectHom_smul _ _ δ

namespace GaugeClass

/-- The identification of gauge classes for conjugate restriction maps, transporting the
coefficient group by its given action. -/
def conjComapEquiv :
    GaugeClass (α.comp ((MulAut.conj γ⁻¹ : Γ →* Γ).comp f)) ≃ GaugeClass (α.comp f) :=
  mapEquiv (α γ) fun δ x ↦ by simp [← MulAut.mul_apply, ← map_mul, mul_assoc]

@[simp]
theorem conjComapEquiv_mk
    (c : CrossedCocycle (α.comp ((MulAut.conj γ⁻¹ : Γ →* Γ).comp f))) :
    conjComapEquiv α f γ (Quotient.mk'' c) =
      Quotient.mk'' (CrossedCocycle.conjComapEquiv α f γ c) :=
  mapEquiv_mk _ _ c

@[simp]
theorem conjComapEquiv_symm_mk (c : CrossedCocycle (α.comp f)) :
    (conjComapEquiv α f γ).symm (Quotient.mk'' c) =
      Quotient.mk'' ((CrossedCocycle.conjComapEquiv α f γ).symm c) :=
  mapEquiv_symm_mk _ _ c

/-- Restriction of a global gauge class is unchanged by conjugating the localization map and
transporting the coefficient action. -/
@[simp]
theorem conjComapEquiv_comap (x : GaugeClass α) :
    conjComapEquiv α f γ (x.comap ((MulAut.conj γ⁻¹ : Γ →* Γ).comp f)) = x.comap f := by
  induction x using Quotient.inductionOn with
  | h c =>
    rw [comap_mk, conjComapEquiv_mk, CrossedCocycle.conjComapEquiv_comap, comap_mk]
    exact MulAction.orbitRel.Quotient.quotient_smul_eq

end GaugeClass

section Topology

variable [TopologicalSpace H]

/-- Transport of a local cocycle preserves continuity if the coefficient automorphism is
continuous. No continuity of the action as a function of `Γ` is needed. -/
theorem continuous_conjComapEquiv [TopologicalSpace Δ]
    {c : CrossedCocycle (α.comp ((MulAut.conj γ⁻¹ : Γ →* Γ).comp f))}
    (hc : Continuous c) (hγ : Continuous (α γ)) :
    Continuous (conjComapEquiv α f γ c) := by
  rw [funext (conjComapEquiv_apply α f γ c)]
  exact hγ.comp hc

/-- If the action of `γ` is a homeomorphism, coefficient transport preserves and reflects
continuity of local cocycles. -/
theorem continuous_conjComapEquiv_iff [TopologicalSpace Δ]
    {c : CrossedCocycle (α.comp ((MulAut.conj γ⁻¹ : Γ →* Γ).comp f))}
    (hγ : Continuous (α γ)) (hγinv : Continuous (α γ⁻¹)) :
    Continuous (conjComapEquiv α f γ c) ↔ Continuous c :=
  continuous_mapEquiv_iff _ hγ (by simpa [map_inv] using hγinv)

end Topology

end TauCeti.CrossedCocycle
