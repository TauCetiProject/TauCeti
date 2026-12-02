/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Equivalence
public import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.Restriction

/-!
# Restriction of flat modules along an additive equivalence

An additive equivalence `e : S ≌ C` between preadditive categories preserves and reflects
equational flatness under `CategoryTheory.Equivalence.restrictModCat`, and therefore induces
an equivalence `CategoryTheory.Equivalence.restrictFlat` between the full subcategories of
flat modules.
-/

public section

universe w v₁ v₂ u₁ u₂

open CategoryTheory Opposite BigOperators

namespace CategoryTheory.Equivalence

variable {S : Type u₁} [Category.{v₁} S] [Preadditive S]
  {C : Type u₂} [Category.{v₂} C] [Preadditive C]
  (e : S ≌ C) [e.functor.Additive]

private lemma restrictModCat_functor_obj_map_apply (F : TauCeti.ModCat.{w} C) {X Y : S} (g : X ⟶ Y)
    (x : F.obj.obj (Opposite.op (e.functor.obj Y))) :
    (e.restrictModCat.functor.obj F).obj.map g.op x = F.obj.map (e.functor.map g).op x :=
  -- Holds by `restrictModCat_functor_obj_obj`, since `(e.restrictModCat.functor.obj F).obj` is
  -- definitionally `e.op.functor ⋙ F.obj`.
  rfl

private theorem flat_restrictModCat_functor (F : TauCeti.ModCat.{w} C) [F.Flat] :
    (e.restrictModCat.functor.obj F).Flat where
  isTrivialRelation {X n Y} β y h := by
    have hF : ∑ j, F.obj.map (e.functor.map (β j)).op (y j) = 0 := by
      -- Transport `h` along `restrictModCat_functor_obj_obj`.
      exact (Finset.sum_congr rfl fun j _ ↦
        (e.restrictModCat_functor_obj_map_apply F (β j) (y j)).symm).trans h
    obtain ⟨m, Z, z, α, hy, hα⟩ :=
      TauCeti.ModCat.isTrivialRelation_def.mp
        (TauCeti.ModCat.Flat.isTrivialRelation (F := F) (fun j ↦ e.functor.map (β j)) y hF)
    let Z' (i : Fin m) : S := e.inverse.obj (Z i)
    let u (i : Fin m) : e.functor.obj (Z' i) ≅ Z i := e.counitIso.app (Z i)
    let α' (i : Fin m) (j : Fin n) : Y j ⟶ Z' i :=
      e.functor.preimage (α i j ≫ (u i).inv)
    let z' (i : Fin m) : F.obj.obj (Opposite.op (e.functor.obj (Z' i))) :=
      F.obj.map (u i).hom.op (z i)
    refine TauCeti.ModCat.isTrivialRelation_def.mpr ⟨m, Z', z', α', fun j ↦ ?_, fun i ↦ ?_⟩
    · rw [hy j]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [restrictModCat_functor_obj_map_apply]
      dsimp only [z', α']
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
        e.functor.map_preimage, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · apply e.functor.map_injective
      rw [Functor.map_sum, Functor.map_zero]
      have hsum : ∑ j, e.functor.map (β j ≫ α' i j) =
          (∑ j, e.functor.map (β j) ≫ α i j) ≫ (u i).inv := by
        rw [Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [α']
      rw [hsum, hα i, Limits.zero_comp]

/-- Restriction of a module along an additive equivalence preserves and reflects flatness. -/
theorem flat_restrictModCat_functor_iff (F : TauCeti.ModCat.{w} C) :
    (e.restrictModCat.functor.obj F).Flat ↔ F.Flat := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ flat_restrictModCat_functor e F⟩
  have : e.symm.functor.Additive := inferInstanceAs e.inverse.Additive
  have : ((e.restrictModCat.functor ⋙ e.restrictModCat.inverse).obj F).Flat :=
    flat_restrictModCat_functor e.symm (e.restrictModCat.functor.obj F)
  exact TauCeti.ModCat.Flat.of_iso (e.restrictModCat.unitIso.symm.app F)

/-- The inverse of restriction along an additive equivalence preserves and reflects flatness. -/
theorem flat_restrictModCat_inverse_iff (G : TauCeti.ModCat.{w} S) :
    (e.restrictModCat.inverse.obj G).Flat ↔ G.Flat := by
  rw [← flat_restrictModCat_functor_iff e]
  exact TauCeti.ModCat.flat_iff_of_iso (e.restrictModCat.counitIso.app G)

/-- An additive equivalence `S ≌ C` induces an equivalence between flat `C`-modules and
flat `S`-modules. -/
@[expose] noncomputable def restrictFlat :
    (TauCeti.ModCat.flat.{w} C).FullSubcategory ≌
      (TauCeti.ModCat.flat.{w} S).FullSubcategory :=
  e.restrictModCat.congrFullSubcategory (by
    ext F
    exact flat_restrictModCat_functor_iff e F)

@[simp]
lemma restrictFlat_functor_obj_obj (F : (TauCeti.ModCat.flat.{w} C).FullSubcategory) :
    (e.restrictFlat.functor.obj F).obj = e.restrictModCat.functor.obj F.obj :=
  rfl

@[simp]
lemma restrictFlat_functor_map_hom {F F' : (TauCeti.ModCat.flat.{w} C).FullSubcategory}
    (f : F ⟶ F') :
    (e.restrictFlat.functor.map f).hom = e.restrictModCat.functor.map f.hom :=
  rfl

@[simp]
lemma restrictFlat_inverse_obj_obj (G : (TauCeti.ModCat.flat.{w} S).FullSubcategory) :
    (e.restrictFlat.inverse.obj G).obj = e.restrictModCat.inverse.obj G.obj :=
  rfl

@[simp]
lemma restrictFlat_inverse_map_hom {G G' : (TauCeti.ModCat.flat.{w} S).FullSubcategory}
    (g : G ⟶ G') :
    (e.restrictFlat.inverse.map g).hom = e.restrictModCat.inverse.map g.hom :=
  rfl

/-- Restricting flat modules commutes with the full subcategory inclusions into `ModCat`. -/
noncomputable def restrictFlatFunctorCompιIso :
    e.restrictFlat.functor ⋙ (TauCeti.ModCat.flat.{w} S).ι ≅
      (TauCeti.ModCat.flat.{w} C).ι ⋙ e.restrictModCat.functor :=
  ObjectProperty.liftCompιIso _ _ _

/-- The inverse of `restrictFlat` commutes with the full subcategory inclusions into `ModCat`. -/
noncomputable def restrictFlatInverseCompιIso :
    e.restrictFlat.inverse ⋙ (TauCeti.ModCat.flat.{w} C).ι ≅
      (TauCeti.ModCat.flat.{w} S).ι ⋙ e.restrictModCat.inverse :=
  ObjectProperty.liftCompιIso _ _ _

end CategoryTheory.Equivalence
