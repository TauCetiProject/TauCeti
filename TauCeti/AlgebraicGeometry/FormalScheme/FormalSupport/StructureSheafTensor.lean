/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.FormalSupport
public import TauCeti.AlgebraicGeometry.FormalScheme.Morphisms.ClosedImmersion

/-!
# The structure sheaf of an intersection of closed formal subschemes

Let `i : Y ⟶ X` and `j : Z ⟶ X` be closed immersions of formal schemes; that their ideal sheaves
are of finite type is not needed. The structure maps
`𝒪_X ⟶ i_* 𝒪_Y` and `𝒪_X ⟶ j_* 𝒪_Z` give a morphism `𝒪_X ⟶ i_* 𝒪_Y ⊗ j_* 𝒪_Z`
(`TauCeti.FormalScheme.Modules.unitToTensorPushforward`). It becomes an isomorphism after inverse
image along every morphism `k : W ⟶ X` that factors through both `Y` and `Z`, so
`k^* (i_* 𝒪_Y ⊗ j_* 𝒪_Z) ≅ 𝒪_W`. If `k` is the closed immersion of the intersection `Y ∩ Z`, that
is, if moreover `ker k ≤ ker i ⊔ ker j`, then `i_* 𝒪_Y ⊗ j_* 𝒪_Z` is a direct image from `W`, and we
get the isomorphism

`i_* 𝒪_Y ⊗ j_* 𝒪_Z ≅ k_* 𝒪_{Y ∩ Z}`

of `𝒪_X`-modules under `𝒪_X`. This is the global form of `R ⧸ I ⊗ R ⧸ J ≅ R ⧸ (I + J)`.

## Main definitions

* `TauCeti.FormalScheme.Modules.unitToTensorPushforward`: the morphism
  `𝒪_X ⟶ i_* 𝒪_Y ⊗ j_* 𝒪_Z`.
* `TauCeti.FormalScheme.Modules.pullbackTensorPushforwardUnitIso`: the isomorphism
  `k^* (i_* 𝒪_Y ⊗ j_* 𝒪_Z) ≅ 𝒪_W` for `k` factoring through `Y` and `Z`.
* `TauCeti.FormalScheme.Modules.tensorPushforwardUnitIso`: the isomorphism
  `i_* 𝒪_Y ⊗ j_* 𝒪_Z ≅ k_* 𝒪_W` for `W = Y ∩ Z`.

## Main results

* `TauCeti.FormalScheme.Modules.isIso_pullback_map_unitToTensorPushforward`: the inverse image of
  `𝒪_X ⟶ i_* 𝒪_Y ⊗ j_* 𝒪_Z` along `k` is an isomorphism.
* `TauCeti.FormalScheme.Modules.unitToTensorPushforward_comp_tensorPushforwardUnitIso_hom`: the
  isomorphism `i_* 𝒪_Y ⊗ j_* 𝒪_Z ≅ k_* 𝒪_W` is compatible with the structure maps from `𝒪_X`.

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique I*, 10.14, for closed formal
  subschemes.
* [Stacks Project, Tag 01JU](https://stacks.math.columbia.edu/tag/01JU), for the intersection of
  closed subschemes as a fibre product.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry

namespace TauCeti.FormalScheme.Modules

variable {X Y Z W : FormalScheme.{u}} (i : Y ⟶ X) (j : Z ⟶ X)

/-- The morphism `𝒪_X ⟶ i_* 𝒪_Y ⊗ j_* 𝒪_Z` given by the structure maps of `i` and `j`. -/
noncomputable def unitToTensorPushforward : 𝟙_ X.Modules ⟶
    (pushforward i).obj (𝟙_ Y.Modules) ⊗ (pushforward j).obj (𝟙_ Z.Modules) :=
  (λ_ (𝟙_ X.Modules)).inv ≫ (unitToPushforwardObjUnit i ⊗ₘ unitToPushforwardObjUnit j)

theorem unitToTensorPushforward_eq : unitToTensorPushforward i j =
    (λ_ (𝟙_ X.Modules)).inv ≫ (unitToPushforwardObjUnit i ⊗ₘ unitToPushforwardObjUnit j) :=
  (rfl)

variable {i j} {p : W ⟶ Y} {q : W ⟶ Z} {k : W ⟶ X}

section

variable [LocallyRingedSpace.IsClosedImmersion i.hom] [LocallyRingedSpace.IsClosedImmersion j.hom]
  (hp : p ≫ i = k) (hq : q ≫ j = k)

include hp hq in
/-- If `k` factors through `Y` and `Z`, the inverse image along `k` of the morphism
`𝒪_X ⟶ i_* 𝒪_Y ⊗ j_* 𝒪_Z` is an isomorphism. -/
theorem isIso_pullback_map_unitToTensorPushforward :
    IsIso ((pullback k).map (unitToTensorPushforward i j)) := by
  have := isIso_pullback_map_unitToPushforwardObjUnit i hp
  have := isIso_pullback_map_unitToPushforwardObjUnit j hq
  rw [unitToTensorPushforward, Functor.map_comp, Functor.Monoidal.map_tensor]
  infer_instance

/-- **The inverse image of `i_* 𝒪_Y ⊗ j_* 𝒪_Z`** along a morphism `k : W ⟶ X` that factors through
the closed formal subschemes `Y` and `Z` is `𝒪_W`. -/
noncomputable def pullbackTensorPushforwardUnitIso :
    (pullback k).obj ((pushforward i).obj (𝟙_ Y.Modules) ⊗ (pushforward j).obj (𝟙_ Z.Modules)) ≅
      𝟙_ W.Modules :=
  have := isIso_pullback_map_unitToTensorPushforward hp hq
  (asIso ((pullback k).map (unitToTensorPushforward i j))).symm ≪≫ pullbackObjUnitIso k

/-- The isomorphism `k^* (i_* 𝒪_Y ⊗ j_* 𝒪_Z) ≅ 𝒪_W` is compatible with the morphisms from
`k^* 𝒪_X`. -/
@[reassoc (attr := simp)]
theorem map_unitToTensorPushforward_comp_pullbackTensorPushforwardUnitIso_hom :
    (pullback k).map (unitToTensorPushforward i j) ≫ (pullbackTensorPushforwardUnitIso hp hq).hom =
      (pullbackObjUnitIso k).hom := by
  rw [pullbackTensorPushforwardUnitIso, Iso.trans_hom, Iso.symm_hom, asIso_inv,
    IsIso.hom_inv_id_assoc]

end

section Intersection

variable [LocallyRingedSpace.IsClosedImmersion k.hom]
  (hW : IdealSheafData.ker k ≤ IdealSheafData.ker i ⊔ IdealSheafData.ker j)

include hW in
/-- If the closed formal subscheme `W` contains the intersection of `Y` and `Z`, then
`i_* 𝒪_Y ⊗ j_* 𝒪_Z` is a direct image from `W`: the unit of the adjunction is an isomorphism. -/
theorem isIso_unit_app_tensor_pushforward (F : Y.Modules) (G : Z.Modules) :
    IsIso ((pullbackPushforwardAdjunction k).unit.app
      ((pushforward i).obj F ⊗ (pushforward j).obj G)) := by
  have hmem : (pushforward k).essImage ((pushforward i).obj F ⊗ (pushforward j).obj G) :=
    (essImage_pushforward_iff k).2 (hW.trans (sup_le
      ((IdealSheafData.ker_le_annihilator_pushforward i _).trans
        (SheafOfModules.annihilator_le_annihilator_tensorObj_left (R := X.sheaf) _ _))
      ((IdealSheafData.ker_le_annihilator_pushforward j _).trans
        (SheafOfModules.annihilator_le_annihilator_tensorObj_right (R := X.sheaf) _ _))))
  exact (pullbackPushforwardAdjunction k).isIso_unit_app_of_iso hmem.getIso.symm

variable [LocallyRingedSpace.IsClosedImmersion i.hom] [LocallyRingedSpace.IsClosedImmersion j.hom]
  (hp : p ≫ i = k) (hq : q ≫ j = k)

/-- **The structure sheaf of an intersection.** For closed formal subschemes `Y` and `Z` of `X` with
intersection `W`, the tensor product `i_* 𝒪_Y ⊗ j_* 𝒪_Z` is the structure sheaf of `W`. -/
noncomputable def tensorPushforwardUnitIso :
    (pushforward i).obj (𝟙_ Y.Modules) ⊗ (pushforward j).obj (𝟙_ Z.Modules) ≅
      (pushforward k).obj (𝟙_ W.Modules) :=
  have := isIso_unit_app_tensor_pushforward hW (𝟙_ Y.Modules) (𝟙_ Z.Modules)
  asIso ((pullbackPushforwardAdjunction k).unit.app _) ≪≫
    (pushforward k).mapIso (pullbackTensorPushforwardUnitIso hp hq)

/-- The isomorphism `i_* 𝒪_Y ⊗ j_* 𝒪_Z ≅ k_* 𝒪_W` is compatible with the structure maps from
`𝒪_X`. -/
@[reassoc (attr := simp)]
theorem unitToTensorPushforward_comp_tensorPushforwardUnitIso_hom :
    unitToTensorPushforward i j ≫ (tensorPushforwardUnitIso hW hp hq).hom =
      unitToPushforwardObjUnit k := by
  have hn := (pullbackPushforwardAdjunction k).unit.naturality (unitToTensorPushforward i j)
  rw [Functor.id_map, Functor.comp_map] at hn
  rw [← homEquiv_pullbackObjUnitIso_hom, Adjunction.homEquiv_unit, tensorPushforwardUnitIso,
    Iso.trans_hom, asIso_hom, Functor.mapIso_hom, reassoc_of% hn, ← Functor.map_comp,
    map_unitToTensorPushforward_comp_pullbackTensorPushforwardUnitIso_hom]
  -- the unit object `𝟙_ X.Modules` is by definition the unit module `𝒪_X`
  rfl

end Intersection

end TauCeti.FormalScheme.Modules
