/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Groupoid.Action

/-!
# Equivariant bijections of groupoid actions

Let a category `C` act on the maps `p : X → C` and `p' : Y → C`, and let `φ : X → Y` be
equivariant (`TauCeti.GroupoidAction.IsEquivariant`). Its restriction to the fibres over an object
`ξ` commutes with the inclusions of the fibres, and the map `[x] ↦ [φ x]` it induces on the orbit
spaces of the isotropy actions (`TauCeti.GroupoidAction.IsEquivariant.isotropyQuotientMap`)
commutes with the orbit projections. This file records these two squares as equalities of maps, the
form in which smoothness and pullbacks of differential forms use them.

The inverse of an equivariant bijection is equivariant
(`TauCeti.GroupoidAction.IsEquivariant.symm`), so an equivariant bijection induces bijections of the
orbit spaces (`TauCeti.GroupoidAction.IsEquivariant.isotropyQuotientCongr`).

## Main definitions

* `TauCeti.GroupoidAction.IsEquivariant.isotropyQuotientCongr`: the bijection of orbit spaces
  induced by an equivariant bijection.

## Main results

* `TauCeti.GroupoidAction.IsEquivariant.coe_comp_fiberRestrict`,
  `TauCeti.GroupoidAction.IsEquivariant.isotropyQuotientMap_comp_quotientMk`: the squares formed
  by an equivariant map with the inclusions of the fibres and with the orbit projections.
* `TauCeti.GroupoidAction.IsEquivariant.symm`: the inverse of an equivariant bijection is
  equivariant.

## References

* K. C. H. Mackenzie, *General Theory of Lie Groupoids and Lie Algebroids*, London Math. Soc.
  Lecture Note Ser. 213, Cambridge University Press (2005), Section 1.6 (groupoid actions).
-/

public section

noncomputable section

universe u v w w'

open CategoryTheory

namespace TauCeti

namespace GroupoidAction

namespace IsEquivariant

variable {C : Type u} [Category.{v} C] {X : Type w} {Y : Type w'} {p : X → C} {p' : Y → C}
  [GroupoidAction C p] [GroupoidAction C p']

/-! ### The squares of an equivariant map -/

/-- The restriction of an equivariant map `φ` to the fibres over `m` commutes with the inclusions
of the fibres: `i' ∘ φ_m = φ ∘ i`. -/
theorem coe_comp_fiberRestrict {φ : X → Y} (hφ : IsEquivariant p p' φ) (m : C) :
    Subtype.val ∘ hφ.fiberRestrict m = φ ∘ (Subtype.val : {x : X // p x = m} → X) :=
  funext (hφ.coe_fiberRestrict m)

/-- The map of orbit spaces induced by an equivariant map commutes with the orbit projections:
`φ_ξ ∘ q = q' ∘ φ|_{p⁻¹(ξ)}`. -/
theorem isotropyQuotientMap_comp_quotientMk [IsGroupoid C] {φ : X → Y}
    (hφ : IsEquivariant p p' φ) (ξ : C) :
    hφ.isotropyQuotientMap ξ ∘ (Quotient.mk'' : {x : X // p x = ξ} → IsotropyQuotient C p ξ) =
      (Quotient.mk'' : {y : Y // p' y = ξ} → IsotropyQuotient C p' ξ) ∘ hφ.fiberRestrict ξ :=
  funext hφ.isotropyQuotientMap_mk

/-! ### Equivariant bijections -/

variable {e : X ≃ Y}

/-- The inverse of an equivariant bijection is equivariant. -/
protected theorem symm (he : IsEquivariant p p' e) : IsEquivariant p' p e.symm where
  p_comp y := by rw [← he.p_comp, e.apply_symm_apply]
  map_act a y h := by
    rw [e.symm_apply_eq, he.map_act]
    exact act_congr rfl (e.apply_symm_apply y).symm _ _

variable [IsGroupoid C]

/-- **Equivariant bijections induce bijections of orbit spaces.** An equivariant bijection `e`
induces the bijection `[x] ↦ [e x]` between the orbit spaces of the isotropy actions at `ξ`, with
inverse induced by `e⁻¹`. -/
def isotropyQuotientCongr (he : IsEquivariant p p' e) (ξ : C) :
    IsotropyQuotient C p ξ ≃ IsotropyQuotient C p' ξ where
  toFun := he.isotropyQuotientMap ξ
  invFun := he.symm.isotropyQuotientMap ξ
  left_inv q := by
    obtain ⟨x, rfl⟩ := Quotient.mk''_surjective q
    rw [isotropyQuotientMap_mk, isotropyQuotientMap_mk]
    exact congrArg _ (Subtype.ext (by simp only [coe_fiberRestrict, e.symm_apply_apply]))
  right_inv q := by
    obtain ⟨y, rfl⟩ := Quotient.mk''_surjective q
    rw [isotropyQuotientMap_mk, isotropyQuotientMap_mk]
    exact congrArg _ (Subtype.ext (by simp only [coe_fiberRestrict, e.apply_symm_apply]))

/-- The bijection of orbit spaces induced by an equivariant bijection is the map `[x] ↦ [e x]`. -/
@[simp]
theorem coe_isotropyQuotientCongr (he : IsEquivariant p p' e) (ξ : C) :
    ⇑(he.isotropyQuotientCongr ξ) = he.isotropyQuotientMap ξ :=
  (rfl)

/-- The inverse of the bijection of orbit spaces induced by `e` is induced by `e⁻¹`. -/
@[simp]
theorem isotropyQuotientCongr_symm (he : IsEquivariant p p' e) (ξ : C) :
    (he.isotropyQuotientCongr ξ).symm = he.symm.isotropyQuotientCongr ξ :=
  Equiv.ext fun _ ↦ rfl

end IsEquivariant

end GroupoidAction

end TauCeti
