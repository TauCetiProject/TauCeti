/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.FiniteLerayHirsch
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.UliftCoeff
public import TauCeti.Algebra.Homology.Ext.Total
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic

/-!
# Raising coefficients on `Ext` out of a closed class

Let `Φ` be an exact functor between abelian categories. The objects `M` at which `Φ` is bijective
on `TotalExt (M, L)` form a closed class (`TotalExt.isClosedClass_bijective_map`), and a fully
faithful `Φ` is bijective out of a projective object that it sends to a projective object. For
the functor `uliftCoeff` raising the coefficients of functors to abelian groups to a higher
universe, the free functors on corepresentable functors are such projective objects, so raising
is bijective on `TotalExt (M, L)` for every `M` in the closed class they generate.

## Main results

* `CategoryTheory.Abelian.TotalExt.isClosedClass_bijective_map`: bijectivity of `TotalExt.map Φ`
  is a closed class.
* `CategoryTheory.Abelian.TotalExt.map_bijective_of_projective`: bijectivity out of projective
  objects for fully faithful `Φ`.
* `CategoryTheory.Abelian.TotalExt.map_uliftCoeff_bijective`: raising coefficients is bijective out
  of every `M` in every closed class containing the free functors on corepresentable functors.
-/

public section

open CategoryTheory Limits DirectSum

universe t t' w s w₁ w₂ v u v' u'

namespace CategoryTheory.Abelian.TotalExt

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w₁} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w₂} D]
  (Φ : C ⥤ D) [Φ.Additive] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]

/-- `TotalExt.map Φ` is the Leray–Hirsch map of `Φ` for the single class `1`. -/
lemma lerayHirsch_mk₀_id_eq (L M : C) :
    ⇑(lerayHirsch Φ (fun _ : Unit ↦ mk₀ (𝟙 (Φ.obj L))) M) =
      ⇑(map Φ (X := M) (Y := L)) ∘ DirectSum.id _ Unit := by
  refine funext fun x ↦ ?_
  obtain ⟨y, rfl⟩ := (DirectSum.id (TotalExt M L) Unit).symm.surjective x
  simp [lerayHirsch_of, comp_mk₀_id]

/-- The objects `M` at which an exact functor `Φ` is bijective on `TotalExt (M, L)` form a closed
class. -/
instance isClosedClass_bijective_map (L : C) :
    ObjectProperty.IsClosedClass fun M ↦ Function.Bijective (map Φ (X := M) (Y := L)) := by
  have h : (fun M ↦ Function.Bijective (map Φ (X := M) (Y := L))) =
      fun M ↦ Function.Bijective (lerayHirsch Φ (fun _ : Unit ↦ mk₀ (𝟙 (Φ.obj L))) M) :=
    funext fun M ↦ propext <| by
      rw [lerayHirsch_mk₀_id_eq]
      exact (Function.Bijective.of_comp_iff _ (DirectSum.id (TotalExt M L) Unit).bijective).symm
  rw [h]
  infer_instance

/-- A fully faithful exact functor is bijective on `TotalExt` out of a projective object that it
sends to a projective object. -/
lemma map_bijective_of_projective [Φ.Full] [Φ.Faithful] (M L : C) [Projective M]
    [Projective (Φ.obj M)] : Function.Bijective (map Φ (X := M) (Y := L)) := by
  have h : ⇑(map Φ (X := M) (Y := L)) =
      addEquivOfProjective ∘ Φ.map ∘ (addEquivOfProjective (X := M) (Y := L)).symm := by
    refine funext fun x ↦ ?_
    obtain ⟨f, rfl⟩ := addEquivOfProjective.surjective x
    rw [Function.comp_apply, Function.comp_apply, AddEquiv.symm_apply_apply,
      addEquivOfProjective_apply, addEquivOfProjective_apply, map_mk₀]
  rw [h]
  exact addEquivOfProjective.bijective.comp
    ((Function.Bijective.comp ⟨Φ.map_injective, Φ.map_surjective⟩
      addEquivOfProjective.symm.bijective))

end CategoryTheory.Abelian.TotalExt

namespace CategoryTheory.Abelian.TotalExt

variable {C : Type u} [Category.{v} C] [HasExt.{t} (C ⥤ AddCommGrpCat.{s})]
  [HasExt.{t'} (C ⥤ AddCommGrpCat.{max s w})]

/-- Raising coefficients is bijective on `TotalExt (M, L)` for every `M` in every closed class that
contains the free functors on corepresentable functors. -/
theorem map_uliftCoeff_bijective (L : C ⥤ AddCommGrpCat.{s}) {M : C ⥤ AddCommGrpCat.{s}}
    (hM : ∀ (P : ObjectProperty (C ⥤ AddCommGrpCat.{s})) [P.IsClosedClass],
      (∀ Y : C ⥤ Type s, Y.IsCorepresentable → P (Y ⋙ AddCommGrpCat.free)) → P M) :
    Function.Bijective (map (Functor.uliftCoeff.{w} C) (X := M) (Y := L)) :=
  hM (fun M ↦ Function.Bijective (map (Functor.uliftCoeff.{w} C) (X := M) (Y := L)))
    fun Y _ ↦
      have : Projective ((Functor.uliftCoeff.{w} C).obj (Y ⋙ AddCommGrpCat.free)) :=
        Projective.of_iso (Functor.uliftCoeffFreeIso Y).symm inferInstance
      map_bijective_of_projective _ _ _

end CategoryTheory.Abelian.TotalExt
