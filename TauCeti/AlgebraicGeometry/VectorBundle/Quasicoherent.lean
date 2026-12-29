/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree

/-!
# Finite locally free sheaves as quasicoherent sheaves

Finite locally free sheaves on a scheme embed fully faithfully into the symmetric monoidal
category of quasicoherent sheaves by a symmetric monoidal functor, compatibly with pullback.

## Main declarations

* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.toQuasicoherent`: the fully faithful
  symmetric monoidal inclusion, with its braided monoidal structure
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.toQuasicoherentBraided`, whose unit and tensor
  comparisons are identities of the underlying sheaves of modules;
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackToQuasicoherentIso`: the inclusion
  commutes with pullback;
* `TauCeti.AlgebraicGeometry.QuasicoherentSheaf.isFiniteLocallyFree`: the property of a
  quasicoherent sheaf of being finite locally free;
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable (X : Scheme.{u})

namespace FiniteLocallyFreeSheaf

/-- The fully faithful symmetric monoidal inclusion of finite locally free sheaves into
quasicoherent sheaves. Its monoidal structure is `toQuasicoherentBraided`. -/
abbrev toQuasicoherent : FiniteLocallyFreeSheaf X ⥤ QuasicoherentSheaf X :=
  ObjectProperty.ιOfLE fun E hE ↦ E.isQuasicoherent_of_isFiniteLocallyFree hE

instance : (toQuasicoherent X).Full :=
  ObjectProperty.full_ιOfLE _

instance : (toQuasicoherent X).Faithful :=
  ObjectProperty.faithful_ιOfLE _

/-- The inclusion of finite locally free sheaves into quasicoherent sheaves is additive. In
particular it preserves finite biproducts, and so finite products and coproducts. -/
-- `CategoryTheory.ObjectProperty.ιOfLE_additive` does not apply: the two full subcategories are
-- taken in `X.Modules` and in `SheafOfModules X.ringCatSheaf`, which instance search does not
-- identify.
instance : (toQuasicoherent X).Additive where
  map_add := rfl

-- Quasi-coherence is a monoidal property for the category structure of `X.Modules`, which
-- instance search does not find through `QuasicoherentSheaf X`, so it is passed explicitly.
/-- The inclusion of finite locally free sheaves into quasicoherent sheaves is braided monoidal. -/
instance toQuasicoherentBraided : (toQuasicoherent X).Braided :=
  @ObjectProperty.instBraidedFullSubcategoryιOfLE X.Modules _ _ _ _ _ _
    (Scheme.Modules.isMonoidal_isQuasicoherent X)
    fun E hE ↦ E.isQuasicoherent_of_isFiniteLocallyFree hE

@[simp]
theorem toQuasicoherent_obj_obj (E : FiniteLocallyFreeSheaf X) :
    ((toQuasicoherent X).obj E).obj = E.obj :=
  rfl

@[simp]
theorem toQuasicoherent_map_hom {E F : FiniteLocallyFreeSheaf X} (f : E ⟶ F) :
    ((toQuasicoherent X).map f).hom = f.hom :=
  rfl

-- Mathlib's `ObjectProperty.ιOfLE_ε`, `ιOfLE_η`, `ιOfLE_μ` and `ιOfLE_δ` do not rewrite the
-- following comparisons, for the reason given at `toQuasicoherentBraided`.
/-- The unit comparison of `toQuasicoherent X` is the identity of `𝒪_X`. -/
@[simp]
theorem toQuasicoherent_ε_hom :
    (Functor.LaxMonoidal.ε (toQuasicoherent X)).hom = 𝟙 (𝟙_ X.Modules) :=
  rfl

/-- The inverse unit comparison of `toQuasicoherent X` is the identity of `𝒪_X`. -/
@[simp]
theorem toQuasicoherent_η_hom :
    (Functor.OplaxMonoidal.η (toQuasicoherent X)).hom = 𝟙 (𝟙_ X.Modules) :=
  rfl

/-- The tensor comparison of `toQuasicoherent X` is the identity of the underlying tensor
product. -/
@[simp]
theorem toQuasicoherent_μ_hom (E F : FiniteLocallyFreeSheaf X) :
    (Functor.LaxMonoidal.μ (toQuasicoherent X) E F).hom = 𝟙 (E.obj ⊗ F.obj) :=
  rfl

/-- The inverse tensor comparison of `toQuasicoherent X` is the identity of the underlying tensor
product. -/
@[simp]
theorem toQuasicoherent_δ_hom (E F : FiniteLocallyFreeSheaf X) :
    (Functor.OplaxMonoidal.δ (toQuasicoherent X) E F).hom = 𝟙 (E.obj ⊗ F.obj) :=
  rfl

variable {X} in
/-- Pulling back a finite locally free sheaf and viewing it as a quasicoherent sheaf is pulling
back the underlying quasicoherent sheaf. -/
def pullbackToQuasicoherentIso {Y : Scheme.{u}} (f : X ⟶ Y) :
    pullback f ⋙ toQuasicoherent X ≅ toQuasicoherent Y ⋙ QuasicoherentSheaf.pullback f :=
  NatIso.ofComponents
    (fun E ↦ ObjectProperty.isoMk _ (eqToIso ((pullback_obj_obj f E).trans
      (QuasicoherentSheaf.pullback_obj_obj f ((toQuasicoherent Y).obj E)).symm)))
    -- The term below unfolds functor composition, full-subcategory composition, `isoMk`,
    -- `homMk`, `eqToIso` and `toQuasicoherent` on morphisms to apply module naturality.
    -- Definitional reduction bridges the `X.Modules` / `SheafOfModules _` instances,
    -- which `simp` does not identify in these composites.
    fun {E F} g ↦ ObjectProperty.hom_ext _
      (QuasicoherentSheaf.comp_eqToHom_eq_eqToHom_comp_pullback_map_hom f
        ((toQuasicoherent Y).map g) (pullback_obj_obj f E) (pullback_obj_obj f F) _
        (pullback_map_hom f g))

variable {X} in
/-- The components of `pullbackToQuasicoherentIso` are identities of underlying sheaves, up to
the identifications of both pullbacks with the pullback of modules. -/
@[simp]
theorem pullbackToQuasicoherentIso_hom_app_hom {Y : Scheme.{u}} (f : X ⟶ Y)
    (E : FiniteLocallyFreeSheaf Y) :
    ((pullbackToQuasicoherentIso f).hom.app E).hom =
      eqToHom ((pullback_obj_obj f E).trans
        (QuasicoherentSheaf.pullback_obj_obj f ((toQuasicoherent Y).obj E)).symm) :=
  (rfl)

variable {X} in
/-- The inverse components of `pullbackToQuasicoherentIso` are identities of underlying
sheaves, up to the identifications of both pullbacks with the pullback of modules. -/
@[simp]
theorem pullbackToQuasicoherentIso_inv_app_hom {Y : Scheme.{u}} (f : X ⟶ Y)
    (E : FiniteLocallyFreeSheaf Y) :
    ((pullbackToQuasicoherentIso f).inv.app E).hom =
      eqToHom ((QuasicoherentSheaf.pullback_obj_obj f ((toQuasicoherent Y).obj E)).trans
        (pullback_obj_obj f E).symm) :=
  (rfl)

end FiniteLocallyFreeSheaf

/-- A quasicoherent sheaf is finite locally free when its underlying `𝒪_X`-module is locally free
and finitely presented. -/
abbrev QuasicoherentSheaf.isFiniteLocallyFree : ObjectProperty (QuasicoherentSheaf X) :=
  (SheafOfModules.isFiniteLocallyFree X.ringCatSheaf).inverseImage (ObjectProperty.ι _)

end


end AlgebraicGeometry

end TauCeti
