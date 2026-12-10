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
`CategoryTheory.Pseudofunctor.mapAdjunctionCompIso`, with `repCompIso` as the latter's
left component and its reverse on right adjoints.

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
  {a b : D.HorizontalBicategory} {p : a ⟶ b} {q : b ⟶ a}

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

/-- The transferred unit reduces its composite boundary after conjugation by the
recursive path comparisons. -/
@[simp]
theorem repAdjunctionEquiv_unit_hom (adj : p ⊣ q) :
    (R.repAdjunctionEquiv adj).unit.hom =
      (R.unitIso a.obj).inv ≫ adj.unit ≫
        (D.hCompIso (R.repIso p.edge) (R.repIso q.edge)).hom ≫
          (R.mulIso (R.rep p.edge) (R.rep q.edge)).hom := by
  rw [R.repAdjunctionEquiv_apply, Pseudofunctor.mapAdjunction_unit]
  -- The hom-category on generators is induced from singleton globular cells.
  erw [Iso.refl_inv, Category.id_comp, InducedCategory.comp_hom,
    R.repPseudofunctor_map₂_hom, R.repCompIso_hom_hom]
  -- Normalize the induced-category endpoints to the explicit globular boundaries.
  erw [R.repIso_nil]
  change ((R.unitIso a.obj).inv ≫ adj.unit ≫ (R.repIso (p.edge.comp q.edge)).hom) ≫
      (R.repIso (p.edge.comp q.edge)).inv ≫
        (D.hCompIso (R.repIso p.edge) (R.repIso q.edge)).hom ≫
          (R.mulIso (R.rep p.edge) (R.rep q.edge)).hom =
    (R.unitIso a.obj).inv ≫ adj.unit ≫
      (D.hCompIso (R.repIso p.edge) (R.repIso q.edge)).hom ≫
        (R.mulIso (R.rep p.edge) (R.rep q.edge)).hom
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- The transferred counit expands the represented composite, then applies the
original counit and the nullary comparison. -/
@[simp]
theorem repAdjunctionEquiv_counit_hom (adj : p ⊣ q) :
    (R.repAdjunctionEquiv adj).counit.hom =
      (R.mulIso (R.rep q.edge) (R.rep p.edge)).inv ≫
        (D.hCompIso (R.repIso q.edge) (R.repIso p.edge)).inv ≫
          adj.counit ≫ (R.unitIso b.obj).hom := by
  rw [R.repAdjunctionEquiv_apply, Pseudofunctor.mapAdjunction_counit]
  -- Expand composition in the induced hom-category to cancel recursive comparisons.
  erw [Iso.refl_hom, Category.comp_id, InducedCategory.comp_hom,
    R.repPseudofunctor_map₂_hom, R.repCompIso_inv_hom]
  -- Normalize the induced-category endpoints to the explicit globular boundaries.
  erw [R.repIso_nil]
  change ((R.mulIso (R.rep q.edge) (R.rep p.edge)).inv ≫
      (D.hCompIso (R.repIso q.edge) (R.repIso p.edge)).inv ≫
        (R.repIso (q.edge.comp p.edge)).hom) ≫
      (R.repIso (q.edge.comp p.edge)).inv ≫ adj.counit ≫ (R.unitIso b.obj).hom =
    (R.mulIso (R.rep q.edge) (R.rep p.edge)).inv ≫
      (D.hCompIso (R.repIso q.edge) (R.repIso p.edge)).inv ≫
        adj.counit ≫ (R.unitIso b.obj).hom
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- Reflecting a generator adjunction recovers its unit after reduction and
removal of the concatenation comparison. -/
theorem repAdjunctionEquiv_symm_unit
    (adj : R.repPseudofunctor.map p ⊣ R.repPseudofunctor.map q) :
    (R.repAdjunctionEquiv.symm adj).unit =
      (R.unitIso a.obj).hom ≫ adj.unit.hom ≫
        (R.mulIso (R.rep p.edge) (R.rep q.edge)).inv ≫
          (D.hCompIso (R.repIso p.edge) (R.repIso q.edge)).inv := by
  have h := R.repAdjunctionEquiv_unit_hom (R.repAdjunctionEquiv.symm adj)
  rw [Equiv.apply_symm_apply] at h
  rw [h]
  -- Normalize the induced generator endpoints after substituting the forward formula.
  change (R.repAdjunctionEquiv.symm adj).unit =
    (R.unitIso a.obj).hom ≫
      ((R.unitIso a.obj).inv ≫ (R.repAdjunctionEquiv.symm adj).unit ≫
        (D.hCompIso (R.repIso p.edge) (R.repIso q.edge)).hom ≫
          (R.mulIso (R.rep p.edge) (R.rep q.edge)).hom) ≫
      (R.mulIso (R.rep p.edge) (R.rep q.edge)).inv ≫
        (D.hCompIso (R.repIso p.edge) (R.repIso q.edge)).inv
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

/-- Reflecting a generator adjunction restores its original composite path
boundary in the counit. -/
theorem repAdjunctionEquiv_symm_counit
    (adj : R.repPseudofunctor.map p ⊣ R.repPseudofunctor.map q) :
    (R.repAdjunctionEquiv.symm adj).counit =
      (D.hCompIso (R.repIso q.edge) (R.repIso p.edge)).hom ≫
        (R.mulIso (R.rep q.edge) (R.rep p.edge)).hom ≫ adj.counit.hom ≫
          (R.unitIso b.obj).inv := by
  have h := R.repAdjunctionEquiv_counit_hom (R.repAdjunctionEquiv.symm adj)
  rw [Equiv.apply_symm_apply] at h
  rw [h]
  -- Normalize the induced generator endpoints after substituting the forward formula.
  change (R.repAdjunctionEquiv.symm adj).counit =
    (D.hCompIso (R.repIso q.edge) (R.repIso p.edge)).hom ≫
      (R.mulIso (R.rep q.edge) (R.rep p.edge)).hom ≫
        ((R.mulIso (R.rep q.edge) (R.rep p.edge)).inv ≫
          (D.hCompIso (R.repIso q.edge) (R.repIso p.edge)).inv ≫
            (R.repAdjunctionEquiv.symm adj).counit ≫ (R.unitIso b.obj).hom) ≫
      (R.unitIso b.obj).inv
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

/-- On singleton paths recursive adjunction reduction agrees with the original
singleton-to-generator transfer, on the entire specified adjunction. -/
@[simp]
theorem repAdjunctionEquiv_singleton {a b : R.GeneratorBicategory}
    {f : a ⟶ b} {g : b ⟶ a}
    (adj : R.singletonPseudofunctor.map f ⊣ R.singletonPseudofunctor.map g) :
    R.repAdjunctionEquiv adj = R.singletonAdjunctionEquiv adj := by
  ext
  · apply InducedCategory.hom_ext
    rw [R.repAdjunctionEquiv_unit_hom, R.singletonAdjunctionEquiv_unit_hom]
    erw [R.repIso_cons_nil, R.repIso_cons_nil]
    -- Singleton inclusion's wrappers normalize to the original generator boundaries.
    change (R.unitIso a.obj).inv ≫ adj.unit ≫
        (D.hCompIso
          (Iso.refl (⟨@Quiver.Hom.toPath O H a.obj b.obj f⟩ : D.HorizontalGlobular a.obj b.obj))
          (Iso.refl
            (⟨@Quiver.Hom.toPath O H b.obj a.obj g⟩ : D.HorizontalGlobular b.obj a.obj))).hom ≫
          (R.mulIso f g).hom = (R.unitIso a.obj).inv ≫ adj.unit ≫ (R.mulIso f g).hom
    simp only [hCompIso_hom, Iso.refl_hom, D.id_hCompHom_id]
    erw [Category.id_comp]
  · apply InducedCategory.hom_ext
    rw [R.repAdjunctionEquiv_counit_hom, R.singletonAdjunctionEquiv_counit_hom]
    erw [R.repIso_cons_nil, R.repIso_cons_nil]
    -- Normalize the right-adjoint boundary first in the counit formula.
    change (R.mulIso g f).inv ≫
        (D.hCompIso
          (Iso.refl (⟨@Quiver.Hom.toPath O H b.obj a.obj g⟩ : D.HorizontalGlobular b.obj a.obj))
          (Iso.refl
            (⟨@Quiver.Hom.toPath O H a.obj b.obj f⟩ : D.HorizontalGlobular a.obj b.obj))).inv ≫
          adj.counit ≫ (R.unitIso b.obj).hom =
      (R.mulIso g f).inv ≫ adj.counit ≫ (R.unitIso b.obj).hom
    simp only [hCompIso_inv, Iso.refl_inv, D.id_hCompHom_id, Category.id_comp]

end TauCeti.StrictDoubleCategory.HorizontalRepresentation
