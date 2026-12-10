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

private theorem repPseudofunctor_mapId_inv_comp_hom {x : D.HorizontalBicategory}
    {g : R.repPseudofunctor.obj x ⟶ R.repPseudofunctor.obj x}
    (α : R.repPseudofunctor.map (𝟙 x) ⟶ g) :
    ((R.repPseudofunctor.mapId x).inv ≫ α).hom = α.hom :=
  Category.id_comp α.hom

private theorem repPseudofunctor_comp_mapId_hom_hom {x : D.HorizontalBicategory}
    {g : R.repPseudofunctor.obj x ⟶ R.repPseudofunctor.obj x}
    (α : g ⟶ R.repPseudofunctor.map (𝟙 x)) :
    (α ≫ (R.repPseudofunctor.mapId x).hom).hom = α.hom :=
  Category.comp_id α.hom

private theorem repPseudofunctor_map₂_unit_comp_hom {x y : D.HorizontalBicategory}
    {u : x ⟶ y} {v : y ⟶ x} (α : 𝟙 x ⟶ u ≫ v) :
    (R.repPseudofunctor.map₂ α ≫ (R.repPseudofunctor.mapComp u v).hom).hom =
      ((R.unitIso x.obj).inv ≫ α ≫ (R.repIso (u.edge.comp v.edge)).hom) ≫
        (R.repIso (u.edge.comp v.edge)).inv ≫
          (D.hCompIso (R.repIso u.edge) (R.repIso v.edge)).hom ≫
            (R.mulIso (R.rep u.edge) (R.rep v.edge)).hom := by
  have hnil : (R.repIso (𝟙 x : x ⟶ x).edge).inv = (R.unitIso x.obj).inv :=
    congrArg Iso.inv (R.repIso_nil x.obj)
  have hmap : (R.repPseudofunctor.map₂ α).hom =
      (R.unitIso x.obj).inv ≫ α ≫ (R.repIso (u.edge.comp v.edge)).hom := by
    rw [R.repPseudofunctor_map₂_hom]
    exact congrArg (· ≫ _) hnil
  have hcomp : (R.repPseudofunctor.mapComp u v).hom.hom =
      (R.repIso (u.edge.comp v.edge)).inv ≫
        (D.hCompIso (R.repIso u.edge) (R.repIso v.edge)).hom ≫
          (R.mulIso (R.rep u.edge) (R.rep v.edge)).hom :=
    R.repCompIso_hom_hom u v
  exact (congrArg (· ≫ _) hmap).trans (congrArg (_ ≫ ·) hcomp)

private theorem repPseudofunctor_mapComp_inv_comp_counit_hom {x y : D.HorizontalBicategory}
    {u : x ⟶ y} {v : y ⟶ x} (α : v ≫ u ⟶ 𝟙 y) :
    ((R.repPseudofunctor.mapComp v u).inv ≫ R.repPseudofunctor.map₂ α).hom =
      ((R.mulIso (R.rep v.edge) (R.rep u.edge)).inv ≫
          (D.hCompIso (R.repIso v.edge) (R.repIso u.edge)).inv ≫
            (R.repIso (v.edge.comp u.edge)).hom) ≫
        (R.repIso (v.edge.comp u.edge)).inv ≫ α ≫ (R.unitIso y.obj).hom := by
  have hnil : (R.repIso (𝟙 y : y ⟶ y).edge).hom = (R.unitIso y.obj).hom :=
    congrArg Iso.hom (R.repIso_nil y.obj)
  have hmap : (R.repPseudofunctor.map₂ α).hom =
      (R.repIso (v.edge.comp u.edge)).inv ≫ α ≫ (R.unitIso y.obj).hom := by
    rw [R.repPseudofunctor_map₂_hom]
    exact congrArg (fun k ↦ _ ≫ _ ≫ k) hnil
  have hcomp : (R.repPseudofunctor.mapComp v u).inv.hom =
      (R.mulIso (R.rep v.edge) (R.rep u.edge)).inv ≫
        (D.hCompIso (R.repIso v.edge) (R.repIso u.edge)).inv ≫
          (R.repIso (v.edge.comp u.edge)).hom :=
    R.repCompIso_inv_hom v u
  exact (congrArg (· ≫ _) hcomp).trans (congrArg (_ ≫ ·) hmap)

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

private theorem hCompIso_repIso_singleton_hom {x y z : R.GeneratorBicategory}
    (f : x ⟶ y) (g : y ⟶ z) :
    (D.hCompIso (R.repIso (R.singletonPseudofunctor.map f).edge)
        (R.repIso (R.singletonPseudofunctor.map g).edge)).hom =
      𝟙 (R.singletonPseudofunctor.map f ≫ R.singletonPseudofunctor.map g) := by
  have hf : (R.repIso (R.singletonPseudofunctor.map f).edge).hom =
      𝟙 (⟨@Quiver.Hom.toPath O H x.obj y.obj f⟩ : D.HorizontalGlobular x.obj y.obj) :=
    congrArg Iso.hom (R.repIso_cons_nil f)
  have hg : (R.repIso (R.singletonPseudofunctor.map g).edge).hom =
      𝟙 (⟨@Quiver.Hom.toPath O H y.obj z.obj g⟩ : D.HorizontalGlobular y.obj z.obj) :=
    congrArg Iso.hom (R.repIso_cons_nil g)
  rw [D.hCompIso_hom]
  exact (congrArg₂ D.hCompHom hf hg).trans
    (D.id_hCompHom_id (@Quiver.Hom.toPath O H x.obj y.obj f)
      (@Quiver.Hom.toPath O H y.obj z.obj g))

private theorem hCompIso_repIso_singleton_inv {x y z : R.GeneratorBicategory}
    (f : x ⟶ y) (g : y ⟶ z) :
    (D.hCompIso (R.repIso (R.singletonPseudofunctor.map f).edge)
        (R.repIso (R.singletonPseudofunctor.map g).edge)).inv =
      𝟙 (R.singletonPseudofunctor.map f ≫ R.singletonPseudofunctor.map g) := by
  have hf : (R.repIso (R.singletonPseudofunctor.map f).edge).inv =
      𝟙 (⟨@Quiver.Hom.toPath O H x.obj y.obj f⟩ : D.HorizontalGlobular x.obj y.obj) :=
    congrArg Iso.inv (R.repIso_cons_nil f)
  have hg : (R.repIso (R.singletonPseudofunctor.map g).edge).inv =
      𝟙 (⟨@Quiver.Hom.toPath O H y.obj z.obj g⟩ : D.HorizontalGlobular y.obj z.obj) :=
    congrArg Iso.inv (R.repIso_cons_nil g)
  rw [D.hCompIso_inv]
  exact (congrArg₂ D.hCompHom hf hg).trans
    (D.id_hCompHom_id (@Quiver.Hom.toPath O H x.obj y.obj f)
      (@Quiver.Hom.toPath O H y.obj z.obj g))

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
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rfl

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
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rfl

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
    refine (R.repAdjunctionEquiv_unit_hom adj).trans ?_
    refine (congrArg (fun k ↦ (R.unitIso a.obj).inv ≫ adj.unit ≫ k ≫ (R.mulIso f g).hom)
      (R.hCompIso_repIso_singleton_hom f g)).trans ?_
    exact (congrArg ((R.unitIso a.obj).inv ≫ adj.unit ≫ ·) (Category.id_comp _)).trans
      (R.singletonAdjunctionEquiv_unit_hom adj).symm
  · apply InducedCategory.hom_ext
    refine (R.repAdjunctionEquiv_counit_hom adj).trans ?_
    refine (congrArg (fun k ↦ (R.mulIso g f).inv ≫ k ≫ adj.counit ≫ (R.unitIso b.obj).hom)
      (R.hCompIso_repIso_singleton_inv g f)).trans ?_
    exact (congrArg ((R.mulIso g f).inv ≫ ·) (Category.id_comp _)).trans
      (R.singletonAdjunctionEquiv_counit_hom adj).symm

end TauCeti.StrictDoubleCategory.HorizontalRepresentation
