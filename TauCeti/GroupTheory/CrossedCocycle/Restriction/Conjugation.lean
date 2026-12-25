/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CrossedCocycle.Restriction.Basic
public import TauCeti.GroupTheory.CrossedCocycle.Splitting
public import TauCeti.GroupTheory.CrossedCocycle.Continuous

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
      CrossedCocycle (α.comp f) where
  toFun c := c.map (α γ : H →* H) fun δ x ↦ by
    simp only [MonoidHom.comp_apply]
    simp [map_mul, MulAut.mul_apply]
  invFun c := c.map (α γ⁻¹ : H →* H) fun δ x ↦ by
    simp only [MonoidHom.comp_apply]
    simp [map_mul, MulAut.mul_apply]
  left_inv c := by
    ext δ
    rw [map_apply, map_apply]
    simp
  right_inv c := by
    ext δ
    rw [map_apply, map_apply]
    simp

@[simp]
theorem conjComapEquiv_apply
    (c : CrossedCocycle (α.comp ((MulAut.conj γ⁻¹ : Γ →* Γ).comp f))) (δ : Δ) :
    conjComapEquiv α f γ c δ = α γ (c δ) :=
  map_apply _ _ c δ

@[simp]
theorem conjComapEquiv_symm_apply (c : CrossedCocycle (α.comp f)) (δ : Δ) :
    (conjComapEquiv α f γ).symm c δ = α γ⁻¹ (c δ) :=
  map_apply _ _ c δ

/-- Transport carries gauge by `h` to gauge by `α γ h`. -/
@[simp]
theorem conjComapEquiv_smul (h : H)
    (c : CrossedCocycle (α.comp ((MulAut.conj γ⁻¹ : Γ →* Γ).comp f))) :
    conjComapEquiv α f γ (h • c) = α γ h • conjComapEquiv α f γ c :=
  map_smul _ _ h c

/-- The value of a cocycle on an inverse conjugate, transported by the action of the
conjugating element. -/
theorem apply_conj (c : CrossedCocycle α) (x : Γ) :
    α γ (c (γ⁻¹ * x * γ)) = (c γ)⁻¹ * c x * α x (c γ) := by
  simp [c.apply_mul, c.apply_inv, map_mul, mul_assoc]

/-- Changing a localization by inverse conjugation, then transporting the coefficient action,
changes the restricted cocycle by gauge with the inverse of its value at the conjugator. -/
theorem conjComapEquiv_comap (c : CrossedCocycle α) :
    conjComapEquiv α f γ (c.comap ((MulAut.conj γ⁻¹ : Γ →* Γ).comp f)) =
      (c γ)⁻¹ • c.comap f := by
  ext δ
  rw [conjComapEquiv_apply, comap_apply, smul_apply]
  simpa using apply_conj α γ c (f δ)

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
  MulAction.orbitRelQuotientCongr (α γ) (CrossedCocycle.conjComapEquiv α f γ)
    (CrossedCocycle.conjComapEquiv_smul α f γ)

@[simp]
theorem conjComapEquiv_mk
    (c : CrossedCocycle (α.comp ((MulAut.conj γ⁻¹ : Γ →* Γ).comp f))) :
    conjComapEquiv α f γ (Quotient.mk'' c) =
      Quotient.mk'' (CrossedCocycle.conjComapEquiv α f γ c) :=
  MulAction.orbitRelQuotientCongr_mk _ _ _ c

@[simp]
theorem conjComapEquiv_symm_mk (c : CrossedCocycle (α.comp f)) :
    (conjComapEquiv α f γ).symm (Quotient.mk'' c) =
      Quotient.mk'' ((CrossedCocycle.conjComapEquiv α f γ).symm c) :=
  MulAction.orbitRelQuotientCongr_symm_mk _ _ _ c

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
    Continuous (conjComapEquiv α f γ c) :=
  continuous_map _ hc hγ

/-- If the action of `γ` is a homeomorphism, coefficient transport preserves and reflects
continuity of local cocycles. -/
theorem continuous_conjComapEquiv_iff [TopologicalSpace Δ]
    {c : CrossedCocycle (α.comp ((MulAut.conj γ⁻¹ : Γ →* Γ).comp f))}
    (hγ : Continuous (α γ)) (hγinv : Continuous (α γ⁻¹)) :
    Continuous (conjComapEquiv α f γ c) ↔ Continuous c := by
  refine ⟨fun hc ↦ ?_, fun hc ↦ continuous_conjComapEquiv α f γ hc hγ⟩
  have h := hγinv.comp hc
  simpa only [Function.comp_def, conjComapEquiv_apply, ← MulAut.mul_apply,
    ← map_mul, inv_mul_cancel, MonoidHom.map_one, MulAut.one_apply] using h

end Topology

end TauCeti.CrossedCocycle
