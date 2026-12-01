/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.GlobalDimension.Cyclic
public import TauCeti.CategoryTheory.Preadditive.ModCat.ULift.ProjectiveDimension

import TauCeti.Algebra.Homology.Ext.Equivalence
import TauCeti.CategoryTheory.Preadditive.ModCat.Grothendieck

/-!
# Universe independence of global dimension

The global dimension of modules over a preadditive category is independent of the module
value universe as long as the source is essentially small in both universes. Over a small
source, lift values to the larger universe. This lift preserves projective dimension, and
every quotient of a representable in the larger universe comes from the smaller universe.
The general comparison uses small models of the source category.

The cyclic-module criterion extends the ring theorem of M. Auslander,
*On the dimension of modules and algebras III. Global dimension*,
Nagoya Math. J. 9 (1955), 67–77, Theorem 1 (a)–(b).
-/

public section

open CategoryTheory Limits Opposite

noncomputable section

universe v u w t

namespace TauCeti.ModCat

section Small

variable {C : Type v} [SmallCategory C] [Preadditive C]

private abbrev valueLift : ModCat.{v} C ⥤ ModCat.{max w v} C :=
  uliftFunctor.{v, v, v, w}

private theorem cyclic_mem_essImage (X : AsSmall.{w} C)
    (I : Subobject ((yoneda (AsSmall.{w} C)).obj X)) :
    (valueLift.{v, w} (C := C)).essImage (restrictAsSmall.inverse.obj (cokernel I.arrow)) := by
  let p := restrictAsSmall.inverse.map
    ((uliftFunctorYonedaRestrictAsSmallIso X).hom ≫ cokernel.π I.arrow)
  let R := valueLift.{v, w}.obj ((yoneda C).obj (AsSmall.down.obj X))
  let q : R ⟶ _ := (restrictAsSmall.unitIso.app R).hom ≫ p
  have : Epi p := restrictAsSmall.inverse.map_epi _
  have : Epi q := epi_comp _ _
  refine (uliftFunctor_mem_essImage_iff _).2 fun Y ↦ ?_
  have hq : Epi q.hom := (additiveFunctor _ _).ι.map_epi q
  have hqY := (NatTrans.epi_iff_epi_app _).1 hq Y
  have : Small.{v} (R.obj.obj Y) := by
    dsimp only [R, valueLift]
    rw [uliftFunctor_obj_obj, Functor.comp_obj]
    exact inferInstanceAs (Small.{v} (ULift.{w} (Y.unop ⟶ AsSmall.down.obj X)))
  exact small_of_surjective (f := q.hom.app Y) ((AddCommGrpCat.epi_iff_surjective _).1 hqY)

/-- The global dimension over a small source is unchanged when the value universe is raised. -/
private theorem globalDimension_ulift :
    Abelian.globalDimension (ModCat.{v} C) =
      Abelian.globalDimension (ModCat.{max v w} C) := by
  refine le_antisymm ((Abelian.globalDimension_le_iff _ _).2 fun M ↦ ?_) ?_
  · rw [← projectiveDimension_uliftFunctor_obj.{v, v, v, w} M]
    exact Abelian.projectiveDimension_le_globalDimension _
  · rw [restrictAsSmall.{v, w}.globalDimension_eq, globalDimension_eq_iSup_cyclic]
    refine iSup₂_le fun X I ↦ ?_
    obtain ⟨M, ⟨e⟩⟩ := cyclic_mem_essImage X I
    calc
      projectiveDimension (cokernel I.arrow) =
          projectiveDimension (restrictAsSmall.{v, w}.inverse.obj (cokernel I.arrow)) :=
        ((restrictAsSmall.{v, w} (C := C)).symm.projectiveDimension_functor_obj _).symm
      _ = projectiveDimension (uliftFunctor.{v, v, v, w}.obj M) :=
        (projectiveDimension_eq_of_iso e).symm
      _ = projectiveDimension M := projectiveDimension_uliftFunctor_obj.{v, v, v, w} M
      _ ≤ _ := Abelian.projectiveDimension_le_globalDimension M

end Small

open scoped SmallModel

private theorem globalDimension_eq_of_valueUniverseLift (C : Type u) [Category.{v} C]
    [Preadditive C] [EssentiallySmall.{w} C] :
    Abelian.globalDimension (ModCat.{w} C) =
      Abelian.globalDimension (ModCat.{max w t} C) := by
  let E₁ := restrictSmallModel.{w, v, u, w} C
  let E₂ := restrictSmallModel.{max w t, v, u, w} C
  exact E₁.globalDimension_eq.trans
    ((globalDimension_ulift.{w, t} (C := CategoryTheory.SmallModel.{w} C)).trans
      E₂.globalDimension_eq.symm)

/-- The global dimension does not depend on the value universe when the preadditive source
is essentially small in both universes. -/
theorem globalDimension_eq_globalDimension (C : Type u) [Category.{v} C] [Preadditive C]
    [EssentiallySmall.{w} C] [EssentiallySmall.{t} C] :
    Abelian.globalDimension (ModCat.{w} C) = Abelian.globalDimension (ModCat.{t} C) :=
  (globalDimension_eq_of_valueUniverseLift.{v, u, w, t} C).trans
    (globalDimension_eq_of_valueUniverseLift.{v, u, t, w} C).symm

end TauCeti.ModCat
