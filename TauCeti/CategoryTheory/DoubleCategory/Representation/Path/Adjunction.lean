/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Representation.Path.Pseudofunctor
public import TauCeti.CategoryTheory.DoubleCategory.Representation.Adjunction

/-!
# Reducing adjunctions between arbitrary paths

Recursive representation transfers specified adjunctions between arbitrary horizontal
paths to adjunctions between their representing generators. This is an equivalence on
the full unit and counit data, obtained from the locally fully faithful reduction
pseudofunctor. For singleton paths it agrees with `singletonAdjunctionEquiv`.

The formulas below describe both directions directly in globular cells. Identity
and composite adjunction comparisons are supplied by the general pseudofunctor API
`CategoryTheory.Pseudofunctor.mapAdjunctionIdIso` and
`CategoryTheory.Pseudofunctor.mapAdjunctionCompIso`; for composable path adjunctions
`adj₁ : f₁ ⊣ g₁` and `adj₂ : f₂ ⊣ g₂`, the forward composite comparison has left
component `(R.repCompIso f₁ f₂).hom` and right component `(R.repCompIso g₂ g₁).inv`.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied
  Categorical Structures **34** (2026), article 26; Proposition 2.7 and
  comparisons 2.9–2.10.

The construction reuses Mathlib's pseudofunctor action on adjunctions and Tau Ceti's
fully faithful reflection of specified adjunctions.
-/

public noncomputable section

universe s u h v

namespace TauCeti.StrictDoubleCategory.HorizontalRepresentation

open CategoryTheory CategoryTheory.Bicategory

variable {O : Type u} {H : Quiver.{h} O} {V : Category.{v} O}
  {D : StrictDoubleCategory.{s} O (pathCategory O H) V}
  (R : D.HorizontalRepresentation)

private theorem horizontalBicategory_comp_eq {x y : D.HorizontalBicategory}
    {p q r : x ⟶ y} (α : p ⟶ q) (β : q ⟶ r) :
    (α ≫ β : p ⟶ r) =
      @CategoryStruct.comp (D.HorizontalGlobular x.obj y.obj) _ p q r α β :=
  rfl

private theorem repIso_comp_edge {x y z : D.HorizontalBicategory} (u : x ⟶ y) (v : y ⟶ z) :
    R.repIso (u ≫ v).edge = R.repIso (u.edge.comp v.edge) := by
  have h : (u ≫ v).edge = u.edge.comp v.edge := HorizontalBicategory.comp_edge u v
  simpa only [eqToIso_refl, Iso.refl_trans, Iso.trans_refl] using R.repIso_congr h

private theorem repPseudofunctor_mapId_inv_comp_hom {x : D.HorizontalBicategory}
    {g : R.repPseudofunctor.obj x ⟶ R.repPseudofunctor.obj x}
    (α : R.repPseudofunctor.map (𝟙 x) ⟶ g) :
    ((R.repPseudofunctor.mapId x).inv ≫ α).hom = α.hom := by
  rw [InducedCategory.comp_hom, R.repPseudofunctor_mapId, Iso.refl_inv, InducedCategory.id_hom]
  exact Category.id_comp α.hom

private theorem repPseudofunctor_comp_mapId_hom_hom {x : D.HorizontalBicategory}
    {g : R.repPseudofunctor.obj x ⟶ R.repPseudofunctor.obj x}
    (α : g ⟶ R.repPseudofunctor.map (𝟙 x)) :
    (α ≫ (R.repPseudofunctor.mapId x).hom).hom = α.hom := by
  rw [InducedCategory.comp_hom, R.repPseudofunctor_mapId, Iso.refl_hom, InducedCategory.id_hom]
  exact Category.comp_id α.hom

private theorem repPseudofunctor_map₂_unit_comp_hom {x y : D.HorizontalBicategory}
    {u : x ⟶ y} {v : y ⟶ x} (α : 𝟙 x ⟶ u ≫ v) :
    (R.repPseudofunctor.map₂ α ≫ (R.repPseudofunctor.mapComp u v).hom).hom =
      ((R.unitIso x.obj).inv ≫ α ≫ (R.repIso (u.edge.comp v.edge)).hom) ≫
        (R.repIso (u.edge.comp v.edge)).inv ≫
          (D.hCompIso (R.repIso u.edge) (R.repIso v.edge)).hom ≫
            (R.mulIso (R.rep u.edge) (R.rep v.edge)).hom := by
  have hnil : (R.repIso (𝟙 x : x ⟶ x).edge).inv = (R.unitIso x.obj).inv :=
    congrArg Iso.inv (R.repIso_nil x.obj)
  have hedge : (R.repIso (u ≫ v).edge).hom = (R.repIso (u.edge.comp v.edge)).hom :=
    congrArg Iso.hom (R.repIso_comp_edge u v)
  have hmap : (R.repPseudofunctor.map₂ α).hom =
      (R.unitIso x.obj).inv ≫ α ≫ (R.repIso (u.edge.comp v.edge)).hom :=
    (R.repPseudofunctor_map₂_hom α).trans
      (congrArg₂ (· ≫ ·) hnil (congrArg (α ≫ ·) hedge))
  have hcomp : (R.repPseudofunctor.mapComp u v).hom.hom =
      (R.repIso (u.edge.comp v.edge)).inv ≫
        (D.hCompIso (R.repIso u.edge) (R.repIso v.edge)).hom ≫
          (R.mulIso (R.rep u.edge) (R.rep v.edge)).hom := by
    rw [R.repPseudofunctor_mapComp, R.repCompIso_hom_hom]
  exact (InducedCategory.comp_hom _ _).trans
    ((horizontalBicategory_comp_eq _ _).trans (congrArg₂ (· ≫ ·) hmap hcomp))

private theorem repPseudofunctor_mapComp_inv_comp_counit_hom {x y : D.HorizontalBicategory}
    {u : x ⟶ y} {v : y ⟶ x} (α : v ≫ u ⟶ 𝟙 y) :
    ((R.repPseudofunctor.mapComp v u).inv ≫ R.repPseudofunctor.map₂ α).hom =
      ((R.mulIso (R.rep v.edge) (R.rep u.edge)).inv ≫
          (D.hCompIso (R.repIso v.edge) (R.repIso u.edge)).inv ≫
            (R.repIso (v.edge.comp u.edge)).hom) ≫
        (R.repIso (v.edge.comp u.edge)).inv ≫ α ≫ (R.unitIso y.obj).hom := by
  have hnil : (R.repIso (𝟙 y : y ⟶ y).edge).hom = (R.unitIso y.obj).hom :=
    congrArg Iso.hom (R.repIso_nil y.obj)
  have hedge : (R.repIso (v ≫ u).edge).inv = (R.repIso (v.edge.comp u.edge)).inv :=
    congrArg Iso.inv (R.repIso_comp_edge v u)
  have hmap : (R.repPseudofunctor.map₂ α).hom =
      (R.repIso (v.edge.comp u.edge)).inv ≫ α ≫ (R.unitIso y.obj).hom :=
    (R.repPseudofunctor_map₂_hom α).trans
      (congrArg₂ (· ≫ ·) hedge (congrArg (α ≫ ·) hnil))
  have hcomp : (R.repPseudofunctor.mapComp v u).inv.hom =
      (R.mulIso (R.rep v.edge) (R.rep u.edge)).inv ≫
        (D.hCompIso (R.repIso v.edge) (R.repIso u.edge)).inv ≫
          (R.repIso (v.edge.comp u.edge)).hom := by
    rw [R.repPseudofunctor_mapComp, R.repCompIso_inv_hom]
  exact (InducedCategory.comp_hom _ _).trans
    ((horizontalBicategory_comp_eq _ _).trans (congrArg₂ (· ≫ ·) hcomp hmap))

private theorem rep_unit_inv_cancel {x y : D.HorizontalBicategory} {u : x ⟶ y} {v : y ⟶ x}
    (η : 𝟙 x ⟶ u ≫ v)
    {α : (⟨@Quiver.Hom.toPath O H x.obj x.obj (R.unit x.obj)⟩ : D.HorizontalGlobular x.obj x.obj) ⟶
      ⟨@Quiver.Hom.toPath O H x.obj x.obj (R.mul (R.rep u.edge) (R.rep v.edge))⟩}
    (h : α = (R.unitIso x.obj).inv ≫ η ≫
      (D.hCompIso (R.repIso u.edge) (R.repIso v.edge)).hom ≫
        (R.mulIso (R.rep u.edge) (R.rep v.edge)).hom) :
    η = (R.unitIso x.obj).hom ≫ α ≫
      (R.mulIso (R.rep u.edge) (R.rep v.edge)).inv ≫
        (D.hCompIso (R.repIso u.edge) (R.repIso v.edge)).inv := by
  rw [h]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

private theorem rep_counit_inv_cancel {x y : D.HorizontalBicategory} {u : x ⟶ y} {v : y ⟶ x}
    (ε : v ≫ u ⟶ 𝟙 y)
    {β : (⟨@Quiver.Hom.toPath O H y.obj y.obj (R.mul (R.rep v.edge) (R.rep u.edge))⟩ :
        D.HorizontalGlobular y.obj y.obj) ⟶
      ⟨@Quiver.Hom.toPath O H y.obj y.obj (R.unit y.obj)⟩}
    (h : β = (R.mulIso (R.rep v.edge) (R.rep u.edge)).inv ≫
      (D.hCompIso (R.repIso v.edge) (R.repIso u.edge)).inv ≫
        ε ≫ (R.unitIso y.obj).hom) :
    ε = (D.hCompIso (R.repIso v.edge) (R.repIso u.edge)).hom ≫
      (R.mulIso (R.rep v.edge) (R.rep u.edge)).hom ≫ β ≫
        (R.unitIso y.obj).inv := by
  rw [h]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

variable {a b : D.HorizontalBicategory} {p : a ⟶ b} {q : b ⟶ a}

/-- Reduction and fully faithful reflection give inverse transfers of specified
adjunctions between arbitrary paths and their representing generators. -/
def repAdjunctionEquiv : (p ⊣ q) ≃ (R.repPseudofunctor.map p ⊣ R.repPseudofunctor.map q) :=
  R.repPseudofunctor.adjunctionEquiv
    (fun a b ↦ Functor.FullyFaithful.ofFullyFaithful (R.repPseudofunctor.mapFunctor a b))

/-- The forward transfer is the action of coherent path reduction on adjunctions. -/
-- Use explicitly so simp retains the more specific unit, counit, and singleton formulas.
theorem repAdjunctionEquiv_apply (adj : p ⊣ q) :
    R.repAdjunctionEquiv adj = R.repPseudofunctor.mapAdjunction adj :=
  R.repPseudofunctor.adjunctionEquiv_apply _ adj

/-- The inverse transfer reflects a generator adjunction along the locally fully faithful
reduction pseudofunctor. -/
-- Use explicitly so simp retains the more specific reflected unit and counit formulas.
theorem repAdjunctionEquiv_symm_apply
    (adj : R.repPseudofunctor.map p ⊣ R.repPseudofunctor.map q) :
    R.repAdjunctionEquiv.symm adj =
      R.repPseudofunctor.liftAdjunction
        (fun a b ↦ Functor.FullyFaithful.ofFullyFaithful (R.repPseudofunctor.mapFunctor a b))
        adj :=
  R.repPseudofunctor.adjunctionEquiv_symm_apply _ adj

/-- The transferred unit reduces its composite boundary after conjugation by the
recursive path comparisons. -/
@[simp]
theorem repAdjunctionEquiv_unit_hom (adj : p ⊣ q) :
    (R.repAdjunctionEquiv adj).unit.hom =
      (R.unitIso a.obj).inv ≫ adj.unit ≫
        (D.hCompIso (R.repIso p.edge) (R.repIso q.edge)).hom ≫
          (R.mulIso (R.rep p.edge) (R.rep q.edge)).hom := by
  rw [R.repAdjunctionEquiv_apply, Pseudofunctor.mapAdjunction_unit,
    R.repPseudofunctor_mapId_inv_comp_hom, R.repPseudofunctor_map₂_unit_comp_hom]
  apply HorizontalGlobular.hom_ext
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- The transferred counit expands the represented composite, then applies the
original counit and the nullary comparison. -/
@[simp]
theorem repAdjunctionEquiv_counit_hom (adj : p ⊣ q) :
    (R.repAdjunctionEquiv adj).counit.hom =
      (R.mulIso (R.rep q.edge) (R.rep p.edge)).inv ≫
        (D.hCompIso (R.repIso q.edge) (R.repIso p.edge)).inv ≫
          adj.counit ≫ (R.unitIso b.obj).hom := by
  rw [R.repAdjunctionEquiv_apply, Pseudofunctor.mapAdjunction_counit,
    ← Category.assoc, R.repPseudofunctor_comp_mapId_hom_hom,
    R.repPseudofunctor_mapComp_inv_comp_counit_hom]
  apply HorizontalGlobular.hom_ext
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- Reflecting a generator adjunction inserts the nullary comparison at the source
and expands the represented composite back to the original composite path at the target. -/
@[simp]
theorem repAdjunctionEquiv_symm_unit
    (adj : R.repPseudofunctor.map p ⊣ R.repPseudofunctor.map q) :
    (R.repAdjunctionEquiv.symm adj).unit =
      (R.unitIso a.obj).hom ≫ adj.unit.hom ≫
        (R.mulIso (R.rep p.edge) (R.rep q.edge)).inv ≫
          (D.hCompIso (R.repIso p.edge) (R.repIso q.edge)).inv := by
  have h := R.repAdjunctionEquiv_unit_hom (R.repAdjunctionEquiv.symm adj)
  rw [Equiv.apply_symm_apply] at h
  exact R.rep_unit_inv_cancel (R.repAdjunctionEquiv.symm adj).unit h

/-- Reflecting a generator adjunction restores its original composite path
boundary in the counit. -/
@[simp]
theorem repAdjunctionEquiv_symm_counit
    (adj : R.repPseudofunctor.map p ⊣ R.repPseudofunctor.map q) :
    (R.repAdjunctionEquiv.symm adj).counit =
      (D.hCompIso (R.repIso q.edge) (R.repIso p.edge)).hom ≫
        (R.mulIso (R.rep q.edge) (R.rep p.edge)).hom ≫ adj.counit.hom ≫
          (R.unitIso b.obj).inv := by
  have h := R.repAdjunctionEquiv_counit_hom (R.repAdjunctionEquiv.symm adj)
  rw [Equiv.apply_symm_apply] at h
  exact R.rep_counit_inv_cancel (R.repAdjunctionEquiv.symm adj).counit h

/-- On singleton paths recursive adjunction reduction agrees with the original
singleton-to-generator transfer, on the entire specified adjunction. -/
@[simp]
theorem repAdjunctionEquiv_singleton {a b : R.GeneratorBicategory}
    {f : a ⟶ b} {g : b ⟶ a}
    (adj : R.singletonPseudofunctor.map f ⊣ R.singletonPseudofunctor.map g) :
    R.repAdjunctionEquiv adj = R.singletonAdjunctionEquiv adj := by
  ext
  · apply InducedCategory.hom_ext
    rw [R.repAdjunctionEquiv_apply, Pseudofunctor.mapAdjunction_unit,
      R.singletonAdjunctionEquiv_unit_hom, R.repPseudofunctor_mapId_inv_comp_hom,
      InducedCategory.comp_hom, R.repPseudofunctor_mapComp, R.repPseudofunctor_map₂_hom]
    have hcomp : R.repCompIso (R.singletonPseudofunctor.map f) (R.singletonPseudofunctor.map g) =
        @Iso.refl (D.HorizontalGenerator a.obj a.obj) inferInstance (R.mul f g) :=
      R.repCompIso_singleton f g
    have hnil : (R.repIso (𝟙 (R.singletonPseudofunctor.obj a) : _ ⟶ _).edge).inv =
        (R.unitIso a.obj).inv :=
      congrArg Iso.inv (R.repIso_nil a.obj)
    have hfg : (R.repIso (R.singletonPseudofunctor.map f ≫
          R.singletonPseudofunctor.map g).edge).hom =
        (R.mulIso f g).hom :=
      congrArg Iso.hom (R.repIso_cons_cons_nil f g)
    rw [hcomp, Iso.refl_hom, InducedCategory.id_hom, hnil, hfg]
    exact Category.comp_id _
  · apply InducedCategory.hom_ext
    rw [R.repAdjunctionEquiv_apply, Pseudofunctor.mapAdjunction_counit, ← Category.assoc,
      R.singletonAdjunctionEquiv_counit_hom, R.repPseudofunctor_comp_mapId_hom_hom,
      InducedCategory.comp_hom, R.repPseudofunctor_mapComp, R.repPseudofunctor_map₂_hom]
    have hcomp : R.repCompIso (R.singletonPseudofunctor.map g) (R.singletonPseudofunctor.map f) =
        @Iso.refl (D.HorizontalGenerator b.obj b.obj) inferInstance (R.mul g f) :=
      R.repCompIso_singleton g f
    have hnil : (R.repIso (𝟙 (R.singletonPseudofunctor.obj b) : _ ⟶ _).edge).hom =
        (R.unitIso b.obj).hom :=
      congrArg Iso.hom (R.repIso_nil b.obj)
    have hgf : (R.repIso (R.singletonPseudofunctor.map g ≫
          R.singletonPseudofunctor.map f).edge).inv =
        (R.mulIso g f).inv :=
      congrArg Iso.inv (R.repIso_cons_cons_nil g f)
    rw [hcomp, Iso.refl_inv, InducedCategory.id_hom, hnil, hgf]
    exact Category.id_comp _

end TauCeti.StrictDoubleCategory.HorizontalRepresentation
