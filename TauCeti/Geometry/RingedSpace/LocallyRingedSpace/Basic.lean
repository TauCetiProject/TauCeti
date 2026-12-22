/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.RingedSpace.LocallyRingedSpace
import TauCeti.Geometry.RingedSpace.PresheafedSpace.Basic

/-!
# Basic properties of locally ringed spaces and their morphisms

A morphism `f : X ⟶ Y` of locally ringed spaces which is surjective on points and whose maps on
sections `Γ(Y, U) ⟶ Γ(X, f⁻¹ U)` are all monomorphisms is an epimorphism
(`AlgebraicGeometry.LocallyRingedSpace.epi_of_base_surjective_of_c_app_mono`), deduced from the
presheafed-space criterion `AlgebraicGeometry.PresheafedSpace.epi_of_base_surjective_of_c_app_mono`.
We also record left/right cancellation of global-section maps of an isomorphism
(`iso_inv_c_app_top_comp_hom`, `iso_hom_c_app_top_comp_inv`) and stalk locality inherited from a
factorization (`isLocalHom_stalkMap_of_comp_eq`). The range on points of a composite is the image
of the range of the first morphism (`range_comp_base`), so it lies in the range of the second one
(`range_comp_base_subset`). The points of `X` sent into an open subset by a composite are described
through the factors (`range_base_subset_map_iff`, `base_mem_iff_of_comp_eq`). Descent along quotient maps is in
`TauCeti.Geometry.RingedSpace.LocallyRingedSpace.Descent`.
-/

public section

open CategoryTheory Opposite TopologicalSpace

namespace AlgebraicGeometry

namespace LocallyRingedSpace

/-- The range on points of a composite `f ≫ g` of morphisms of locally ringed spaces is the image
under `g` of the range of `f`. -/
theorem range_comp_base {X Y Z : LocallyRingedSpace} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Set.range (f ≫ g).base = g.base '' Set.range f.base := by
  rw [comp_base, TopCat.coe_comp, Set.range_comp]

/-- The range on points of a composite `f ≫ g` of morphisms of locally ringed spaces lies in the
range of `g`. -/
theorem range_comp_base_subset {X Y Z : LocallyRingedSpace} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Set.range (f ≫ g).base ⊆ Set.range g.base := by
  rw [range_comp_base]
  exact Set.image_subset_range _ _

/-- The range on points of `f` lies in the preimage under `g` of an open subset `W` exactly when
the range of `f ≫ g` lies in `W`. -/
theorem range_base_subset_map_iff {X Y Z : LocallyRingedSpace} {f : X ⟶ Y} {g : Y ⟶ Z}
    {W : Opens Z} :
    Set.range f.base ⊆ ((Opens.map g.base).obj W : Set Y) ↔
      Set.range (f ≫ g).base ⊆ (W : Set Z) := by
  rw [range_comp_base, Opens.map_coe, Set.image_subset_iff]

/-- If `f ≫ g = h`, then `g` sends the image of a point under `f` into `W` exactly when `h` sends
the point into `W`. -/
theorem base_mem_iff_of_comp_eq {X Y Z : LocallyRingedSpace} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (e : f ≫ g = h) {W : Opens Z} {x : X} : g.base (f.base x) ∈ W ↔ h.base x ∈ W := by
  rw [← e, comp_base, ConcreteCategory.comp_apply]

/-- **A morphism of locally ringed spaces which is surjective on points and a monomorphism on
sections is an epimorphism.** -/
theorem epi_of_base_surjective_of_c_app_mono {X Y : LocallyRingedSpace} (f : X ⟶ Y)
    (h₁ : Function.Surjective f.base) (h₂ : ∀ U, Mono (f.c.app U)) : Epi f := by
  apply Functor.epi_of_epi_map LocallyRingedSpace.forgetToSheafedSpace
  apply Functor.epi_of_epi_map SheafedSpace.forgetToPresheafedSpace
  exact PresheafedSpace.epi_of_base_surjective_of_c_app_mono _ h₁ h₂

/-- Global-section maps of an isomorphism of locally ringed spaces cancel on the left. -/
@[reassoc (attr := simp)]
theorem iso_inv_c_app_top_comp_hom {Y₁ Y₂ : LocallyRingedSpace.{_}} (e : Y₁ ≅ Y₂) :
    (e.inv.c.app (op ⊤) : Y₁.presheaf.obj (op ⊤) ⟶ Y₂.presheaf.obj (op ⊤)) ≫ e.hom.c.app (op ⊤) =
      𝟙 (Y₁.presheaf.obj (op ⊤)) :=
  (LocallyRingedSpace.Γ.map_comp e.inv.op e.hom.op).symm.trans <| by
    rw [← op_comp, e.hom_inv_id, op_id, LocallyRingedSpace.Γ.map_id]; rfl

/-- Global-section maps of an isomorphism of locally ringed spaces cancel on the right. -/
@[reassoc (attr := simp)]
theorem iso_hom_c_app_top_comp_inv {Y₁ Y₂ : LocallyRingedSpace.{_}} (e : Y₁ ≅ Y₂) :
    (e.hom.c.app (op ⊤) : Y₂.presheaf.obj (op ⊤) ⟶ Y₁.presheaf.obj (op ⊤)) ≫ e.inv.c.app (op ⊤) =
      𝟙 (Y₂.presheaf.obj (op ⊤)) := iso_inv_c_app_top_comp_hom e.symm

/-- If `c : X ⟶ Y` and `g : Y.toPresheafedSpace ⟶ Z.toPresheafedSpace` compose to the underlying
morphism of `f : X ⟶ Z` and `c.base x' = x`, then the stalk map of `g` at `x` is local. -/
theorem isLocalHom_stalkMap_of_comp_eq {X Y Z : LocallyRingedSpace.{_}}
    (c : X ⟶ Y) (g : Y.toPresheafedSpace ⟶ Z.toPresheafedSpace) (f : X ⟶ Z)
    (hcomp : c.toHom ≫ g = f.toHom) {x' : X} {x : Y} (hx : c.base x' = x) :
    IsLocalHom (g.stalkMap x).hom := by
  subst hx
  have hloc : IsLocalHom ((c.toHom ≫ g).stalkMap x').hom := by
    rw [PresheafedSpace.stalkMap.congr_hom _ _ hcomp x', CommRingCat.hom_comp]
    have := isLocalHom_of_isIso (eqToHom (hcomp ▸ rfl :
      Z.presheaf.stalk ((c.toHom ≫ g).base x') = Z.presheaf.stalk (f.base x')))
    have := f.prop x'
    exact CommRingCat.isLocalHom_comp _ _
  rw [PresheafedSpace.stalkMap.comp] at hloc
  -- `rw [CommRingCat.hom_comp] at hloc` fails: `g.stalkMap (c.base x')` has domain at
  -- `(c.toHom ≫ g).base x'`, only definitionally equal to `g.base (c.base x')`.
  have : IsLocalHom ((c.toHom.stalkMap x').hom.comp (g.stalkMap (c.base x')).hom) := hloc
  exact isLocalHom_of_comp _ (c.toHom.stalkMap x').hom

end LocallyRingedSpace

end AlgebraicGeometry
