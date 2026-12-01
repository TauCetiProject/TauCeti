/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
public import TauCeti.CategoryTheory.Abelian.Projective.Dimension
public import TauCeti.CategoryTheory.Preadditive.ModCat.ULift.Basic

import TauCeti.CategoryTheory.Preadditive.ModCat.Grothendieck
import TauCeti.CategoryTheory.Preadditive.Projective.Basic

/-!
# Projective dimension under universe lifting of modules

Lifting module values preserves and reflects projective dimension when the source
is essentially small in the original module-value universe.

On a small source, lifting values takes representables to representables after restriction
to the larger small model. Projective modules are retracts of coproducts of representables,
so the lift preserves projectives. Restriction to a small model gives the same preservation
for an essentially small source.

Projective-dimension invariance then follows from
`CategoryTheory.Functor.hasProjectiveDimensionLT_obj_iff`. It uses Mathlib's
`ObjectProperty.hasFiniteResolutionOfLength.map_exactFunctor` for preservation and
`Functor.mapExt_bijective_of_preservesProjectiveObjects` for reflection.
-/

public section

open CategoryTheory Limits

noncomputable section

universe v u w t

namespace TauCeti.ModCat

section Small

variable {C : Type v} [SmallCategory C] [Preadditive C]

private theorem projective_ulift_yoneda (X : C) :
    Projective (uliftFunctor.{v, v, v, max v w}.obj ((yoneda C).obj X)) := by
  let e : C ≌ AsSmall.{w} C := AsSmall.equiv
  let E := restrictAsSmall.{max v w, v, v, w} (C := C)
  let i := (E.functor.mapIso
    (uliftFunctor.mapIso ((yoneda C).mapIso (e.unitIso.app X)))).trans
      (e.functor.obj X).restrictUliftYonedaIso
  exact (E.map_projective_iff _).1 (Projective.of_iso i.symm inferInstance)

private theorem projective_ulift_small (M : ModCat.{v} C) [Projective M] :
    Projective (uliftFunctor.{v, v, v, w}.obj M) := by
  obtain ⟨ι, X, ⟨r⟩⟩ := exists_retract_coproduct_yoneda M
  let L := uliftFunctor.{v, v, v, w} (C := C)
  let Y : ι → ModCat.{v} C := (yoneda C).obj ∘ X
  have (i : ι) : Projective (L.obj (Y i)) :=
    Projective.of_iso (uliftFunctorObjMaxIso (Y i)) (projective_ulift_yoneda (X i))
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
      -- Restriction precomposes the underlying functor by definition.
      exact (Functor.isoWhiskerLeft _ (uliftFunctorCompιIso.app M)).trans
        ((Functor.associator _ _ _).symm.trans
          (uliftFunctorCompιIso.app (E₁.functor.obj M)).symm)
    exact (E₂.map_projective_iff _).1 (Projective.of_iso i.symm (projective_ulift_small _))

/-- Lifting values preserves and reflects projectivity when the source is essentially
small in the original module-value universe. -/
@[simp]
theorem projective_uliftFunctor_obj_iff (M : ModCat.{w} C) :
    Projective (uliftFunctor.{w, v, u, t}.obj M) ↔ Projective M :=
  ⟨(uliftFunctor.{w, v, u, t} (C := C)).projective_of_map_projective,
    Functor.PreservesProjectiveObjects.projective_obj⟩

/-- Lifting values preserves and reflects strict projective-dimension bounds when the source
is essentially small in the original module-value universe. -/
@[simp]
theorem hasProjectiveDimensionLT_uliftFunctor_obj_iff (M : ModCat.{w} C) (n : ℕ) :
    HasProjectiveDimensionLT (uliftFunctor.{w, v, u, t}.obj M) n ↔
      HasProjectiveDimensionLT M n :=
  (uliftFunctor.{w, v, u, t} (C := C)).hasProjectiveDimensionLT_obj_iff M n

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
