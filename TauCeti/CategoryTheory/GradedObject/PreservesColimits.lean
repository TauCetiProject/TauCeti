/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.GradedObject.Monoidal
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
import TauCeti.CategoryTheory.Limits.Pi

/-!
# Tensoring with a graded object preserves colimits

In degree `n`, the tensor product `A ⊗ Y` of graded objects is the coproduct of the `A i ⊗ Y j` with
`i + j = n`. So tensoring with `A` on the left preserves the colimits of a given shape when
tensoring with each `A i` does (`CategoryTheory.GradedObject.preservesColimitsOfShape_tensorLeft`),
and likewise on the right (`CategoryTheory.GradedObject.preservesColimitsOfShape_tensorRight`). For
countable coproducts this is the hypothesis under which graded objects have tensor algebras
(`TauCeti.tensorAlgebraFunctor`).

Both follow from the fact that a functor which is, objectwise and naturally, a coproduct of functors
that preserve a colimit also preserves it
(`CategoryTheory.Limits.preservesColimit_of_isColimit_cofan`).
-/

public section

noncomputable section

namespace CategoryTheory

open Limits MonoidalCategory

/-- A functor `F` whose values are, naturally, coproducts of the values of functors `G s` preserves
every colimit that all the `G s` preserve. -/
theorem Limits.preservesColimit_of_isColimit_cofan {J C D : Type*} [Category* J] [Category* C]
    [Category* D] {K : J ⥤ D} {F : D ⥤ C} {S : Type*} {G : S → D ⥤ C} (ι : ∀ s, G s ⟶ F)
    (hι : ∀ X, IsColimit (Cofan.mk (F.obj X) fun s ↦ (ι s).app X))
    [∀ s, PreservesColimit K (G s)] : PreservesColimit K F where
  preserves {c} hc := by
    let d (t : Cocone (K ⋙ F)) (s : S) : (G s).obj c.pt ⟶ t.pt :=
      (isColimitOfPreserves (G s) hc).desc
        ⟨t.pt, { app j := (ι s).app (K.obj j) ≫ t.ι.app j
                 naturality _ _ u := by simpa using (ι s).app _ ≫= t.ι.naturality u }⟩
    have hd (t : Cocone (K ⋙ F)) (s : S) (j : J) :
        (G s).map (c.ι.app j) ≫ d t s = (ι s).app (K.obj j) ≫ t.ι.app j :=
      (isColimitOfPreserves (G s) hc).fac _ j
    refine ⟨{ desc t := Cofan.IsColimit.desc (hι c.pt) (d t), fac t j := ?_, uniq t m hm := ?_ }⟩
    · refine Cofan.IsColimit.hom_ext (hι (K.obj j)) _ _ fun s ↦ ?_
      have h := Cofan.IsColimit.fac (hι c.pt) (d t) s
      simp only [Cofan.mk_ι_app, Cofan.inj, Functor.mapCocone_ι_app] at h ⊢
      rw [← NatTrans.naturality_assoc, h, hd]
    · refine Cofan.IsColimit.hom_ext (hι c.pt) _ _ fun s ↦ ?_
      refine (isColimitOfPreserves (G s) hc).hom_ext fun j ↦ ?_
      have h := Cofan.IsColimit.fac (hι c.pt) (d t) s
      have h' := hm j
      simp only [Cofan.mk_ι_app, Cofan.inj, Functor.mapCocone_ι_app] at h h' ⊢
      rw [h, hd, NatTrans.naturality_assoc, h']

namespace GradedObject

variable {I : Type*} [AddMonoid I] {C : Type*} [Category* C] [MonoidalCategory C]
  [∀ X₁ X₂ : GradedObject I C, HasTensor X₁ X₂]
  [∀ X₁ X₂ X₃ : GradedObject I C, HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ X₁ X₂ X₃ : GradedObject I C, HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [DecidableEq I] [HasInitial C]
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]
  [∀ X₁ X₂ X₃ X₄ : GradedObject I C, HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  {J : Type*} [Category* J]

/-- Tensoring on the left with a graded object preserves the colimits of a given shape if tensoring
with each of its components does. -/
instance preservesColimitsOfShape_tensorLeft (A : GradedObject I C)
    [∀ i, PreservesColimitsOfShape J (tensorLeft (A i))] :
    PreservesColimitsOfShape J (tensorLeft A) where
  preservesColimit {K} := ⟨fun {c} hc ↦ ⟨Cocone.isColimitOfPiEval _ fun n ↦ by
    -- In degree `n`, `A ⊗ Y` is the coproduct of the `A i ⊗ Y j` with `i + j = n`.
    let G (s : (fun p : I × I ↦ p.1 + p.2) ⁻¹' {n}) : GradedObject I C ⥤ C :=
      Pi.eval (fun _ : I ↦ C) s.val.2 ⋙ tensorLeft (A s.val.1)
    let ι (s : (fun p : I × I ↦ p.1 + p.2) ⁻¹' {n}) :
        G s ⟶ tensorLeft A ⋙ Pi.eval (fun _ : I ↦ C) n :=
      { app Y := Monoidal.ιTensorObj A Y s.val.1 s.val.2 n s.property
        naturality Y Y' f := ((Monoidal.ι_tensorHom (𝟙 A) f _ _ _ _).trans
          (congrArg (· ≫ _) (id_tensorHom _ _))).symm }
    have := preservesColimit_of_isColimit_cofan (K := K) ι fun Y ↦
      isColimitCofanMapObj (((mapBifunctor (curriedTensor C) I I).obj A).obj Y) _ n
    exact isColimitOfPreserves (tensorLeft A ⋙ Pi.eval (fun _ : I ↦ C) n) hc⟩⟩

/-- Tensoring on the right with a graded object preserves the colimits of a given shape if tensoring
with each of its components does. -/
instance preservesColimitsOfShape_tensorRight (A : GradedObject I C)
    [∀ i, PreservesColimitsOfShape J (tensorRight (A i))] :
    PreservesColimitsOfShape J (tensorRight A) where
  preservesColimit {K} := ⟨fun {c} hc ↦ ⟨Cocone.isColimitOfPiEval _ fun n ↦ by
    -- In degree `n`, `Y ⊗ A` is the coproduct of the `Y i ⊗ A j` with `i + j = n`.
    let G (s : (fun p : I × I ↦ p.1 + p.2) ⁻¹' {n}) : GradedObject I C ⥤ C :=
      Pi.eval (fun _ : I ↦ C) s.val.1 ⋙ tensorRight (A s.val.2)
    let ι (s : (fun p : I × I ↦ p.1 + p.2) ⁻¹' {n}) :
        G s ⟶ tensorRight A ⋙ Pi.eval (fun _ : I ↦ C) n :=
      { app Y := Monoidal.ιTensorObj Y A s.val.1 s.val.2 n s.property
        naturality Y Y' f := ((Monoidal.ι_tensorHom f (𝟙 A) _ _ _ _).trans
          (congrArg (· ≫ _) (tensorHom_id _ _))).symm }
    have := preservesColimit_of_isColimit_cofan (K := K) ι fun Y ↦
      isColimitCofanMapObj (((mapBifunctor (curriedTensor C) I I).obj Y).obj A) _ n
    exact isColimitOfPreserves (tensorRight A ⋙ Pi.eval (fun _ : I ↦ C) n) hc⟩⟩

end GradedObject

end CategoryTheory
