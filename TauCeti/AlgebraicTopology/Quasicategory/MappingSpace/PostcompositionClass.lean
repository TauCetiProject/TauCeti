/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.Orthogonality

/-!
# Postcomposition on mapping spaces in the homotopy category of spaces

A map of representable right fibrations acts by postcomposition with its value
on the identity. We use the right-fibration Yoneda lemma to make this action
functorial in the homotopy category of spaces.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial TauCeti

universe u

namespace SSet.rightMappingSpace

open HomotopyCategory

variable {X : SSet.{u}} [X.Quasicategory] {x x' y z w : X _⦋0⦌}

/-- A map of representable right fibrations over the identity acts on components
of its fibres by postcomposition with the image of the identity. -/
theorem π₀Equiv_mapπ₀_fiberMap
    (k : (sliceModel X y : SSet.{u}) ⟶ sliceModel X z)
    (hk : k ≫ sliceModelπ X z = sliceModelπ X y ≫ 𝟙 X)
    (s : (X.rightMappingSpace y z : SSet.{u}) _⦋0⦌)
    (hs : (toSliceModel y z).app _ s = k.app _ (sliceModelVertex y))
    (c : π₀ (X.rightMappingSpace x y : SSet.{u})) :
    π₀Equiv x z (mapπ₀ (fiberMap x k (𝟙 X) hk) c) = π₀Equiv x y c ≫ homMk (obj₀Equiv s) := by
  obtain ⟨e, he⟩ := homMk_surjective (π₀Equiv x y c)
  let d := obj₀Equiv.symm (Edge.id y)
  have hd : (fiberMap y k (𝟙 X) hk).app _ d = s := by
    apply injective_of_mono ((toSliceModel y z).app _)
    erw [← NatTrans.comp_app_apply, fiberMap_toSliceModel, NatTrans.comp_app_apply, hs]
    rw [show (toSliceModel y y).app _ d = sliceModelVertex y from
      toSliceModel_app_obj₀Equiv_symm_id y]
  have hc : mapπ₀ (precomp y e) (π₀.mk d) = c := by
    apply (π₀Equiv x y).injective
    rw [π₀Equiv_mapπ₀_precomp]
    simp [d, he]
  obtain ⟨H⟩ := homotopy_precomp_fiberMap k (𝟙 X) hk e
  have h := congrFun H.mapπ₀_eq (π₀.mk d)
  rw [mapπ₀_comp_apply, mapπ₀_comp_apply, hc, mapπ₀_mk, hd] at h
  rw [← h, π₀Equiv_mapπ₀_precomp, π₀Equiv_mk]
  exact congrArg (· ≫ homMk (obj₀Equiv s)) he

private structure SliceLift (f : mk y ⟶ mk z) where
  map : (sliceModel X y : SSet.{u}) ⟶ sliceModel X z
  over : map ≫ sliceModelπ X z = sliceModelπ X y ≫ 𝟙 X
  vertex : (X.rightMappingSpace y z : SSet.{u}) _⦋0⦌
  app : (toSliceModel y z).app _ vertex = map.app _ (sliceModelVertex y)
  rep : homMk (obj₀Equiv vertex) = f

namespace SliceLift

private theorem exists_lift (f : HomotopyCategory.mk y ⟶ HomotopyCategory.mk z) :
    Nonempty (SliceLift f) := by
  obtain ⟨e, rfl⟩ := homMk_surjective f
  obtain ⟨k, s, hk, hs, he⟩ := exists_sliceModel_postcomp e
  exact ⟨k, hk, s, hs, he⟩

private noncomputable def lift (f : HomotopyCategory.mk y ⟶ HomotopyCategory.mk z) : SliceLift f :=
  (exists_lift f).some

private noncomputable def id (y : X _⦋0⦌) : SliceLift (𝟙 (HomotopyCategory.mk y)) where
  map := 𝟙 _
  over := by simp
  vertex := obj₀Equiv.symm (Edge.id y)
  app := toSliceModel_app_obj₀Equiv_symm_id y
  rep := by simp

variable {f : HomotopyCategory.mk y ⟶ HomotopyCategory.mk z}
  {g : HomotopyCategory.mk z ⟶ HomotopyCategory.mk w}

private noncomputable def comp (a : SliceLift f) (b : SliceLift g) : SliceLift (f ≫ g) where
  map := a.map ≫ b.map
  over := by rw [Category.assoc, b.over, Category.comp_id, a.over]
  vertex := (fiberMap y b.map (𝟙 X) b.over).app _ a.vertex
  app := by
    erw [← NatTrans.comp_app_apply, fiberMap_toSliceModel, NatTrans.comp_app_apply,
      a.app, NatTrans.comp_app_apply]
  rep := by
    have h := π₀Equiv_mapπ₀_fiberMap b.map b.over b.vertex b.app (π₀.mk a.vertex)
    rw [mapπ₀_mk, π₀Equiv_mk, π₀Equiv_mk, a.rep, b.rep] at h
    exact h

private lemma homotopy (a b : SliceLift f) (x : X _⦋0⦌) :
    Nonempty (Homotopy (fiberMap x a.map (𝟙 X) a.over) (fiberMap x b.map (𝟙 X) b.over)) := by
  obtain ⟨T, hT⟩ := exists_homotopy_of_homMk_eq a.over b.over
    (by rw [Category.comp_id, sliceModelπ_app_sliceModelVertex]) a.app b.app
    (a.rep.trans b.rep.symm)
  refine nonempty_homotopy_of_toSliceModel (homotopyFiberMap a.over b.over T x) ?_
  rw [homotopyFiberMap_h, Category.assoc, hT, whiskerRight_fst_assoc, Category.comp_id,
    toSliceModel_sliceModelπ, comp_const]
  rfl

end SliceLift

/-- A right mapping space regarded as a Kan complex. -/
noncomputable abbrev space (x y : X _⦋0⦌) : SpacesΔ.{u} :=
  ⟨(X.rightMappingSpace x y : SSet.{u}), inferInstance⟩

open TauCeti.SimplicialHomotopyCategory

/-- Postcomposition by a morphism in the homotopy category, with values in
the homotopy category of spaces. -/
noncomputable def postcompClass (x : X _⦋0⦌) (f : mk y ⟶ mk z) :
    of (space x y) ⟶ of (space x z) :=
  SpacesΔ.homotopyClass (fiberMap x (SliceLift.lift f).map (𝟙 X) (SliceLift.lift f).over)

private lemma postcompClass_eq (x : X _⦋0⦌) {f : mk y ⟶ mk z} (a : SliceLift f) :
    postcompClass x f = SpacesΔ.homotopyClass (A := space x y) (B := space x z)
      (fiberMap x a.map (𝟙 X) a.over) :=
  SpacesΔ.homotopyClass_eq_iff.2 (SliceLift.homotopy _ a x)

@[simp]
theorem postcompClass_id (x y : X _⦋0⦌) : postcompClass x (𝟙 (mk y)) = 𝟙 _ := by
  rw [postcompClass_eq x (SliceLift.id y)]
  change SpacesΔ.homotopyClass (A := space x y) (B := space x y)
    (fiberMap x (𝟙 _) (𝟙 X) _) = _
  rw [fiberMap_id, SpacesΔ.homotopyClass_id]

@[simp]
theorem postcompClass_comp (x : X _⦋0⦌) (f : mk y ⟶ mk z) (g : mk z ⟶ mk w) :
    postcompClass x (f ≫ g) = postcompClass x f ≫ postcompClass x g := by
  let a := SliceLift.lift f
  let b := SliceLift.lift g
  rw [postcompClass_eq x (a.comp b), postcompClass_eq x a, postcompClass_eq x b,
    ← SpacesΔ.homotopyClass_comp]
  exact congrArg (SpacesΔ.homotopyClass (A := space x y) (B := space x w))
    (fiberMap_comp x a.map (𝟙 X) a.over b.map (𝟙 X) b.over)

/-- Precomposition commutes with postcomposition in the homotopy category of spaces. -/
theorem postcompClass_precomp (e : Edge x' x) (f : mk y ⟶ mk z) :
    postcompClass x f ≫ SpacesΔ.homotopyClass (A := space x z) (B := space x' z) (precomp z e) =
      SpacesΔ.homotopyClass (A := space x y) (B := space x' y) (precomp y e) ≫
        postcompClass x' f := by
  let a := SliceLift.lift f
  rw [postcompClass_eq x a, postcompClass_eq x' a, ← SpacesΔ.homotopyClass_comp,
    ← SpacesΔ.homotopyClass_comp]
  exact SpacesΔ.homotopyClass_eq_iff.2 (homotopy_precomp_fiberMap a.map (𝟙 X) a.over e)

end SSet.rightMappingSpace
