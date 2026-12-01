/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Transfer
public import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
public import TauCeti.CategoryTheory.Abelian.Projective.Dimension
public import TauCeti.CategoryTheory.Preadditive.ModCat.Restriction
public import TauCeti.CategoryTheory.Preadditive.ModCat.ULift.Basic

import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
import Mathlib.CategoryTheory.ObjectProperty.HasFiniteResolution.Projective
import TauCeti.CategoryTheory.Preadditive.ModCat.Grothendieck
import TauCeti.CategoryTheory.Preadditive.Projective.Basic

/-!
# Projective dimension under universe lifting of modules

On a small source, lifting values takes representables to representables after restriction
to the larger small model. Projective modules are retracts of coproducts of representables,
so the lift preserves projectives. Restriction to a small model gives the same preservation
for an essentially small source.

Mathlib's `ObjectProperty.hasFiniteResolutionOfLength.map_exactFunctor` maps finite
projective resolutions, and `Functor.mapExt_bijective_of_preservesProjectiveObjects` detects
vanishing of Ext. Together they give invariance of projective dimension.
-/

public section

open CategoryTheory Limits

noncomputable section

universe v u w t

namespace TauCeti.ModCat

section Small

variable {C : Type v} [SmallCategory C] [Preadditive C]

/-- Restrict modules along `AsSmall.down`, with values in the universe of the
morphism groups of `AsSmall`. -/
abbrev restrictAsSmall : ModCat.{max w v} C ≌ ModCat.{max w v} (AsSmall.{w} C) :=
  let e : AsSmall.{w} C ≌ C := AsSmall.equiv.symm
  have : e.functor.Additive := inferInstanceAs (AsSmall.down (C := C)).Additive
  e.restrictModCat

/-- Restricting the lift of a representable to `AsSmall` gives the representable at
the corresponding object. Its components lift the hom-set equivalence of `AsSmall.down`. -/
def uliftFunctorYonedaRestrictAsSmallIso (X : AsSmall.{w} C) :
    restrictAsSmall.{v, w}.functor.obj
        (uliftFunctor.{v, v, v, w}.obj ((yoneda C).obj (AsSmall.down.obj X))) ≅
      (yoneda (AsSmall.{w} C)).obj X := by
  apply Iso.symm
  refine ObjectProperty.isoMk _ ?_
  rw [CategoryTheory.Equivalence.restrictModCat_functor_obj_obj, uliftFunctor_obj_obj]
  refine NatIso.ofComponents (fun Y ↦ ?_) (fun {Y Z} f ↦ ?_)
  · exact ((AddEquiv.ofBijective
      (AsSmall.down.mapAddHom (X := Y.unop) (Y := X))
      (AsSmall.equiv.fullyFaithfulInverse.map_bijective (X := Y.unop) (Y := X))).trans
        AddEquiv.ulift.symm).toAddCommGrpIso
  · apply AddCommGrpCat.ext
    intro g
    exact congrArg ULift.up (AsSmall.down.map_comp f.unop g)

private theorem projective_ulift_yoneda (X : C) :
    Projective (uliftFunctor.{v, v, v, w}.obj ((yoneda C).obj X)) := by
  let e : C ≌ AsSmall.{w} C := AsSmall.equiv
  let E := restrictAsSmall.{v, w} (C := C)
  let i := (E.functor.mapIso
    (uliftFunctor.mapIso ((yoneda C).mapIso (e.unitIso.app X)))).trans
      (uliftFunctorYonedaRestrictAsSmallIso (e.functor.obj X))
  exact (E.map_projective_iff _).1 (Projective.of_iso i.symm inferInstance)

private theorem projective_ulift_small (M : ModCat.{v} C) [Projective M] :
    Projective (uliftFunctor.{v, v, v, w}.obj M) := by
  obtain ⟨ι, X, ⟨r⟩⟩ := exists_retract_coproduct_yoneda M
  let L := uliftFunctor.{v, v, v, w} (C := C)
  let Y : ι → ModCat.{v} C := (yoneda C).obj ∘ X
  have (i : ι) : Projective (L.obj (Y i)) := projective_ulift_yoneda (X i)
  have : Projective (L.obj (∐ Y)) :=
    Projective.of_isColimit_cofan (isColimitOfHasCoproductOfPreservesColimit L Y)
  let r' : Retract M (∐ Y) := r
  exact (r'.map L).projective

end Small

open scoped SmallModel

variable {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{w} C]

instance : (uliftFunctor.{w, v, u, t} (C := C)).PreservesProjectiveObjects where
  projective_obj {M} hM := by
    let E₁ := restrictSmallModel.{w, v, u, w} C
    let E₂ := restrictSmallModel.{max w t, v, u, w} C
    let L := uliftFunctor.{w, v, u, t} (C := C)
    let L' := uliftFunctor.{w, w, w, t} (C := CategoryTheory.SmallModel.{w} C)
    have : Projective (E₁.functor.obj M) := (E₁.map_projective_iff M).2 hM
    have i : E₂.functor.obj (L.obj M) ≅ L'.obj (E₁.functor.obj M) := by
      refine ObjectProperty.isoMk _ ?_
      dsimp only [E₁, E₂, L, L']
      rw [CategoryTheory.Equivalence.restrictModCat_functor_obj_obj,
        uliftFunctor_obj_obj, uliftFunctor_obj_obj,
        CategoryTheory.Equivalence.restrictModCat_functor_obj_obj]
      exact (Functor.associator _ _ _).symm
    exact (E₂.map_projective_iff _).1 (Projective.of_iso i.symm (projective_ulift_small _))

/-- Lifting values preserves and reflects projectivity for modules over an essentially
small preadditive category. -/
@[simp]
theorem projective_uliftFunctor_obj_iff (M : ModCat.{w} C) :
    Projective (uliftFunctor.{w, v, u, t}.obj M) ↔ Projective M :=
  ⟨(uliftFunctor.{w, v, u, t} (C := C)).projective_of_map_projective,
    Functor.PreservesProjectiveObjects.projective_obj⟩

/-- Lifting values preserves and reflects strict projective-dimension bounds for modules
over an essentially small preadditive category. -/
@[simp]
theorem hasProjectiveDimensionLT_uliftFunctor_obj_iff (M : ModCat.{w} C) (n : ℕ) :
    HasProjectiveDimensionLT (uliftFunctor.{w, v, u, t}.obj M) n ↔
      HasProjectiveDimensionLT M n := by
  let L := uliftFunctor.{w, v, u, t} (C := C)
  cases n with
  | zero =>
    simp only [hasProjectiveDimensionLT_zero_iff_isZero]
    exact ⟨IsZero.of_full_of_faithful_of_isZero L M, L.map_isZero⟩
  | succ n =>
    let := HasExt.standard (ModCat.{w} C)
    let := HasExt.standard (ModCat.{max w t} C)
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [hasProjectiveDimensionLT_iff] at h ⊢
      intro i hi Y e
      exact (L.mapExt_bijective_of_preservesProjectiveObjects M Y i).injective
        ((h i hi (L.mapExtAddHom M Y i e)).trans (map_zero _).symm)
    · have hM := ObjectProperty.hasFiniteResolutionOfLength.iff_hasProjectiveDimensionLE.2 h
      exact (ObjectProperty.hasFiniteResolutionOfLength.map_exactFunctor L
        (fun _ hP ↦ Functor.PreservesProjectiveObjects.projective_obj (F := L) hP)
        M hM).hasProjectiveDimensionLE

/-- Lifting the values of a module preserves its projective dimension when the source is
essentially small in the original value universe. -/
@[simp]
theorem projectiveDimension_uliftFunctor_obj (M : ModCat.{w} C) :
    projectiveDimension (uliftFunctor.{w, v, u, t}.obj M) = projectiveDimension M :=
  le_antisymm
    (projectiveDimension_le_projectiveDimension_iff.2 fun n ↦
      (hasProjectiveDimensionLT_uliftFunctor_obj_iff.{v, u, w, t} M n).2)
    (projectiveDimension_le_projectiveDimension_iff.2 fun n ↦
      (hasProjectiveDimensionLT_uliftFunctor_obj_iff.{v, u, w, t} M n).1)

end TauCeti.ModCat
