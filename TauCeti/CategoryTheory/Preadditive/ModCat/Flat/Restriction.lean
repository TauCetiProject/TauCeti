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

private theorem flat_restrictModCat_functor (F : TauCeti.ModCat.{w} C) [F.Flat] :
    (e.restrictModCat.functor.obj F).Flat where
  isTrivialRelation {X n Y} β y h := by
    have hF : ∑ j, F.obj.map (e.functor.map (β j)).op (y j) = 0 := h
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
      have hact : F.obj.map (α i j).op (z i) =
          F.obj.map (e.functor.map (α' i j)).op (z' i) := by
        dsimp only [z']
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
        simp [α']
      exact hact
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
  refine ⟨fun h ↦ ?_, fun h ↦ flat_restrictModCat_functor e F⟩
  have : (e.restrictModCat.functor.obj F).Flat := h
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
noncomputable def restrictFlat :
    (TauCeti.ModCat.flat.{w} C).FullSubcategory ≌
      (TauCeti.ModCat.flat.{w} S).FullSubcategory :=
  e.restrictModCat.congrFullSubcategory (by
    ext F
    exact flat_restrictModCat_functor_iff e F)

@[simp]
lemma restrictFlat_functor_obj_obj (F : (TauCeti.ModCat.flat.{w} C).FullSubcategory) :
    (e.restrictFlat.functor.obj F).obj = e.restrictModCat.functor.obj F.obj := by
  rfl

@[simp]
lemma restrictFlat_inverse_obj_obj (G : (TauCeti.ModCat.flat.{w} S).FullSubcategory) :
    (e.restrictFlat.inverse.obj G).obj = e.restrictModCat.inverse.obj G.obj := by
  rfl

/-- Restricting flat modules commutes with the full subcategory inclusions into `ModCat`. -/
noncomputable def restrictFlatFunctorCompιIso :
    e.restrictFlat.functor ⋙ (TauCeti.ModCat.flat.{w} S).ι ≅
      (TauCeti.ModCat.flat.{w} C).ι ⋙ e.restrictModCat.functor :=
  NatIso.ofComponents (fun F ↦ eqToIso (e.restrictFlat_functor_obj_obj F)) (fun f ↦ by
    -- Unfold `restrictFlat` to identify both sides as `e.restrictModCat.functor.map f.hom`.
    change (e.restrictModCat.functor.map f.hom) ≫ 𝟙 _ = 𝟙 _ ≫ e.restrictModCat.functor.map f.hom
    simp)

/-- The inverse of `restrictFlat` commutes with the full subcategory inclusions into `ModCat`. -/
noncomputable def restrictFlatInverseCompιIso :
    e.restrictFlat.inverse ⋙ (TauCeti.ModCat.flat.{w} C).ι ≅
      (TauCeti.ModCat.flat.{w} S).ι ⋙ e.restrictModCat.inverse :=
  NatIso.ofComponents (fun G ↦ eqToIso (e.restrictFlat_inverse_obj_obj G)) (fun g ↦ by
    -- Unfold `restrictFlat` to identify both sides as `e.restrictModCat.inverse.map g.hom`.
    change (e.restrictModCat.inverse.map g.hom) ≫ 𝟙 _ = 𝟙 _ ≫ e.restrictModCat.inverse.map g.hom
    simp)

end CategoryTheory.Equivalence
