/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.GlobalDimension.Cyclic
public import TauCeti.CategoryTheory.Preadditive.ModCat.ULift

import Mathlib.CategoryTheory.Preadditive.Transfer
import TauCeti.Algebra.Homology.Ext.Equivalence
import TauCeti.CategoryTheory.Preadditive.ModCat.Grothendieck
import TauCeti.CategoryTheory.Preadditive.ModCat.Restriction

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

private local instance : Preadditive (AsSmall.{w} C) :=
  Preadditive.ofFullyFaithful (AsSmall.equiv (C := C)).fullyFaithfulInverse

private local instance : (AsSmall.equiv (C := C) : C ≌ AsSmall.{w} C).symm.functor.Additive :=
  (AsSmall.equiv (C := C)).fullyFaithfulInverse.additive_ofFullyFaithful

private abbrev asSmallModEquiv :
    ModCat.{max w v} C ≌ ModCat.{max w v} (AsSmall.{w} C) :=
  (AsSmall.equiv (C := C)).symm.restrictModCat

private abbrev valueLift : ModCat.{v} C ⥤ ModCat.{max w v} C :=
  uliftFunctor.{v, v, v, w}

/-- Restrict the lift of a representable to the larger small model. Its value is the
lifted morphism group with the same precomposition action. -/
private def asSmallYonedaIso (X : AsSmall.{w} C) :
    asSmallModEquiv.{v, w}.functor.obj
        (valueLift.{v, w}.obj ((yoneda C).obj (AsSmall.down.obj X))) ≅
      (yoneda (AsSmall.{w} C)).obj X :=
  ObjectProperty.isoMk _ <| NatIso.ofComponents
    (fun _ ↦ AddEquiv.toAddCommGrpIso
      { toFun := fun f ↦ ⟨f.down⟩
        invFun := fun f ↦ ⟨f.down⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun f g ↦ by
          apply ULift.ext
          exact ((AsSmall.equiv (C := C)).symm.functor.map_add
            (f := ⟨f.down⟩) (g := ⟨g.down⟩)).symm })
    (fun _ ↦ AddCommGrpCat.ext fun _ ↦ rfl)

private theorem projective_ulift_yoneda (X : C) :
    Projective (valueLift.{v, w}.obj ((yoneda C).obj X)) :=
  (asSmallModEquiv.{v, w}.map_projective_iff _).1
    (Projective.of_iso (asSmallYonedaIso (AsSmall.up.obj X)).symm inferInstance)

private theorem projective_ulift_iff (M : ModCat.{v} C) :
    Projective (valueLift.{v, w}.obj M) ↔ Projective M := by
  refine ⟨(valueLift.{v, w} (C := C)).projective_of_map_projective, fun _ ↦ ?_⟩
  obtain ⟨ι, X, ⟨r⟩⟩ := exists_retract_coproduct_yoneda M
  let L := valueLift.{v, w} (C := C)
  let Y : ι → ModCat.{v} C := (yoneda C).obj ∘ X
  let lifted : ι → ModCat.{max w v} C := L.obj ∘ Y
  -- Use a coproduct indexed in the larger hom universe for the projectivity instance.
  let index := (Equiv.ulift : ULift.{w} ι ≃ ι)
  have (i : ULift.{w} ι) : Projective ((lifted ∘ index) i) :=
    projective_ulift_yoneda (X i.down)
  let e := PreservesCoproduct.iso L Y
  have : Projective (L.obj (∐ Y)) :=
    Projective.of_iso ((Sigma.reindex index lifted) ≪≫ e.symm)
      (inferInstanceAs (Projective (∐ (lifted ∘ index))))
  let r' : Retract M (∐ Y) := r
  exact (r'.map L).projective

private theorem hasProjectiveDimensionLT_ulift_iff (M : ModCat.{v} C) (n : ℕ) :
    HasProjectiveDimensionLT (valueLift.{v, w}.obj M) n ↔ HasProjectiveDimensionLT M n := by
  let L := valueLift.{v, w} (C := C)
  induction n generalizing M with
  | zero =>
    simp only [hasProjectiveDimensionLT_zero_iff_isZero]
    refine ⟨fun h ↦ (IsZero.iff_id_eq_zero _).2 (L.map_injective ?_), L.map_isZero⟩
    rw [L.map_id, L.map_zero]
    exact (IsZero.iff_id_eq_zero _).1 h
  | succ n ih =>
    cases n with
    | zero =>
      simpa only [Nat.zero_add, ← projective_iff_hasProjectiveDimensionLT_one] using
        projective_ulift_iff.{v, w} M
    | succ n =>
      let p := Projective.π M
      let S := ShortComplex.kernelSequence p
      have : Epi S.g := inferInstanceAs (Epi (Projective.π M))
      have hS : S.ShortExact := ⟨ShortComplex.kernelSequence_exact p⟩
      have hP : Projective S.X₂ := inferInstanceAs (Projective (Projective.over M))
      have hLP : Projective (L.obj S.X₂) := (projective_ulift_iff.{v, w} _).2 hP
      exact ((hS.map L).hasProjectiveDimensionLT_X₃_iff n hLP).trans
        ((ih S.X₁).trans (hS.hasProjectiveDimensionLT_X₃_iff n hP).symm)

/-- Over a small preadditive category, lifting the values of a module preserves its
projective dimension, including the bottom value for zero modules. -/
private theorem projectiveDimension_uliftFunctor_obj_small (M : ModCat.{v} C) :
    projectiveDimension (uliftFunctor.{v, v, v, w}.obj M) = projectiveDimension M := by
  exact le_antisymm
    (projectiveDimension_le_projectiveDimension_iff.2 fun n ↦
      (hasProjectiveDimensionLT_ulift_iff.{v, w} M n).2)
    (projectiveDimension_le_projectiveDimension_iff.2 fun n ↦
      (hasProjectiveDimensionLT_ulift_iff.{v, w} M n).1)

private theorem cyclic_mem_essImage (X : AsSmall.{w} C)
    (I : Subobject ((yoneda (AsSmall.{w} C)).obj X)) :
    (valueLift.{v, w} (C := C)).essImage (asSmallModEquiv.inverse.obj (cokernel I.arrow)) := by
  let p := asSmallModEquiv.inverse.map ((asSmallYonedaIso X).hom ≫ cokernel.π I.arrow)
  let R := valueLift.{v, w}.obj ((yoneda C).obj (AsSmall.down.obj X))
  let q : R ⟶ _ := (asSmallModEquiv.unitIso.app R).hom ≫ p
  have : Epi p := asSmallModEquiv.inverse.map_epi _
  have : Epi q := epi_comp _ _
  refine (uliftFunctor_mem_essImage_iff _).2 fun Y ↦ ?_
  have hq : Epi q.hom := (additiveFunctor _ _).ι.map_epi q
  have hqY := (NatTrans.epi_iff_epi_app _).1 hq Y
  have : Small.{v} ((valueLift.{v, w}.obj ((yoneda C).obj (AsSmall.down.obj X))).obj.obj Y) :=
    inferInstanceAs (Small.{v} (ULift.{w} (Y.unop ⟶ (AsSmall.down.obj X))))
  exact small_of_surjective (f := q.hom.app Y) ((AddCommGrpCat.epi_iff_surjective _).1 hqY)

/-- The global dimension over a small source is unchanged when the value universe is raised. -/
private theorem globalDimension_ulift :
    Abelian.globalDimension (ModCat.{v} C) =
      Abelian.globalDimension (ModCat.{max v w} C) := by
  refine le_antisymm ((Abelian.globalDimension_le_iff _ _).2 fun M ↦ ?_) ?_
  · rw [← projectiveDimension_uliftFunctor_obj_small.{v, w} M]
    exact Abelian.projectiveDimension_le_globalDimension _
  · rw [asSmallModEquiv.{v, w}.globalDimension_eq, globalDimension_eq_iSup_cyclic]
    refine iSup₂_le fun X I ↦ ?_
    obtain ⟨M, ⟨e⟩⟩ := cyclic_mem_essImage X I
    calc
      projectiveDimension (cokernel I.arrow) =
          projectiveDimension (asSmallModEquiv.{v, w}.inverse.obj (cokernel I.arrow)) :=
        ((asSmallModEquiv.{v, w} (C := C)).symm.projectiveDimension_functor_obj _).symm
      _ = projectiveDimension (uliftFunctor.{v, v, v, w}.obj M) :=
        (projectiveDimension_eq_of_iso e).symm
      _ = projectiveDimension M := projectiveDimension_uliftFunctor_obj_small.{v, w} M
      _ ≤ _ := Abelian.projectiveDimension_le_globalDimension M

end Small

/-- Lifting the values of a module preserves its projective dimension when the source is
essentially small in the original value universe. -/
theorem projectiveDimension_uliftFunctor_obj {C : Type u} [Category.{v} C] [Preadditive C]
    [EssentiallySmall.{w} C] (M : ModCat.{w} C) :
    projectiveDimension (uliftFunctor.{w, v, u, t}.obj M) = projectiveDimension M := by
  let e := equivSmallModel.{w} C
  let : Preadditive (SmallModel.{w} C) := Preadditive.ofFullyFaithful e.fullyFaithfulInverse
  have : e.symm.functor.Additive := e.fullyFaithfulInverse.additive_ofFullyFaithful
  let E₁ : ModCat.{w} C ≌ ModCat.{w} (SmallModel.{w} C) := e.symm.restrictModCat
  let E₂ : ModCat.{max w t} C ≌ ModCat.{max w t} (SmallModel.{w} C) := e.symm.restrictModCat
  let L := uliftFunctor.{w, v, u, t} (C := C)
  let L' := uliftFunctor.{w, w, w, t} (C := SmallModel.{w} C)
  let i : E₂.functor.obj (L.obj M) ≅ L'.obj (E₁.functor.obj M) :=
    ObjectProperty.isoMk _ (Functor.associator e.symm.op.functor M.obj _).symm
  calc
    _ = projectiveDimension (E₂.functor.obj (L.obj M)) :=
      (E₂.projectiveDimension_functor_obj _).symm
    _ = projectiveDimension (L'.obj (E₁.functor.obj M)) := projectiveDimension_eq_of_iso i
    _ = projectiveDimension (E₁.functor.obj M) := projectiveDimension_uliftFunctor_obj_small _
    _ = _ := E₁.projectiveDimension_functor_obj M

private theorem globalDimension_eq_max (C : Type u) [Category.{v} C] [Preadditive C]
    [EssentiallySmall.{w} C] :
    Abelian.globalDimension (ModCat.{w} C) =
      Abelian.globalDimension (ModCat.{max w t} C) := by
  let e := equivSmallModel.{w} C
  let : Preadditive (SmallModel.{w} C) := Preadditive.ofFullyFaithful e.fullyFaithfulInverse
  have : e.symm.functor.Additive := e.fullyFaithfulInverse.additive_ofFullyFaithful
  let E₁ : ModCat.{w} C ≌ ModCat.{w} (SmallModel.{w} C) := e.symm.restrictModCat
  let E₂ : ModCat.{max w t} C ≌ ModCat.{max w t} (SmallModel.{w} C) := e.symm.restrictModCat
  exact E₁.globalDimension_eq.trans
    ((globalDimension_ulift.{w, t} (C := SmallModel.{w} C)).trans E₂.globalDimension_eq.symm)

/-- The global dimension does not depend on the value universe when the preadditive source
is essentially small in both universes. -/
theorem globalDimension_eq_globalDimension (C : Type u) [Category.{v} C] [Preadditive C]
    [EssentiallySmall.{w} C] [EssentiallySmall.{t} C] :
    Abelian.globalDimension (ModCat.{w} C) = Abelian.globalDimension (ModCat.{t} C) :=
  (globalDimension_eq_max.{v, u, w, t} C).trans (globalDimension_eq_max.{v, u, t, w} C).symm

end TauCeti.ModCat
