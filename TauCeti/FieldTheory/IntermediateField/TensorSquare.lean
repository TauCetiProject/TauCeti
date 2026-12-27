/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.FieldTheory.IntermediateField.FilteredColimit
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.CategoryTheory.Limits.Connected

/-!
# The tensor squares of finite subextensions

For an algebraic extension `L / K`, the rings `L ⊗[E] L` over finite
intermediate fields `E` form a filtered diagram. The multiplication maps
exhibit `L` as its colimit. On spectra this expresses the diagonal as an
inverse limit of the fibre products over the finite stages.
-/

public section

open CategoryTheory Limits TensorProduct

namespace TauCeti.IntermediateField

universe u

variable (K L : Type u) [Field K] [Field L] [Algebra K L]

/-- The tensor squares of `L` over the finite intermediate fields of `L / K`. -/
noncomputable def tensorSquareDiagram : FiniteSubextension K L ⥤ CommRingCat.{u} where
  obj E := .of (L ⊗[E.val] L)
  map {E F} f :=
    letI : Algebra E.val F.val :=
      (_root_.IntermediateField.inclusion (leOfHom f)).toRingHom.toAlgebra
    letI : IsScalarTower E.val F.val L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    CommRingCat.ofHom (Algebra.TensorProduct.mapOfCompatibleSMul F.val E.val L L L).toRingHom
  map_id E := by
    apply CommRingCat.hom_ext
    exact Algebra.TensorProduct.ringHom_ext (RingHom.ext fun _ ↦ rfl) (RingHom.ext fun _ ↦ rfl)
  map_comp f g := by
    apply CommRingCat.hom_ext
    exact Algebra.TensorProduct.ringHom_ext (RingHom.ext fun _ ↦ rfl) (RingHom.ext fun _ ↦ rfl)

/-- Each stage of the diagram is the tensor square over that intermediate field. -/
@[simp]
theorem tensorSquareDiagram_obj (E : FiniteSubextension K L) :
    (tensorSquareDiagram K L).obj E = CommRingCat.of (L ⊗[E.val] L) := (rfl)

/-- The transition is the canonical surjection from the tensor square over `E` to the
tensor square over `F`, sending `x ⊗ₜ y` to `x ⊗ₜ y`. -/
theorem tensorSquareDiagram_map {E F : FiniteSubextension K L} (f : E ⟶ F) :
    eqToHom (tensorSquareDiagram_obj K L E).symm ≫ (tensorSquareDiagram K L).map f ≫
      eqToHom (tensorSquareDiagram_obj K L F) =
      letI : Algebra E.val F.val :=
        (_root_.IntermediateField.inclusion (leOfHom f)).toRingHom.toAlgebra
      letI : IsScalarTower E.val F.val L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      CommRingCat.ofHom (Algebra.TensorProduct.mapOfCompatibleSMul F.val E.val L L L).toRingHom :=
  (rfl)

/-- The transition map between tensor squares preserves pure tensors. -/
@[simp]
lemma tensorSquareDiagram_map_tmul {E F : FiniteSubextension K L} (f : E ⟶ F) (x y : L) :
    (eqToHom (tensorSquareDiagram_obj K L F)).hom
      (((tensorSquareDiagram K L).map f).hom
        ((eqToHom (tensorSquareDiagram_obj K L E).symm).hom (x ⊗ₜ[E.val] y))) =
      x ⊗ₜ[F.val] y := (rfl)

/-- The multiplication maps from the tensor squares to the ambient field. -/
noncomputable def tensorDiagonalCocone : Cocone (tensorSquareDiagram K L) where
  pt := .of L
  ι :=
    { app E := CommRingCat.ofHom (Algebra.TensorProduct.lmul' E.val (S := L)).toRingHom
      naturality E F f := by
        apply CommRingCat.hom_ext
        exact Algebra.TensorProduct.ringHom_ext
          (RingHom.ext fun _ ↦ rfl) (RingHom.ext fun _ ↦ rfl) }

/-- The cocone point is the ambient field. -/
@[simp]
theorem tensorDiagonalCocone_pt : (tensorDiagonalCocone K L).pt = CommRingCat.of L := (rfl)

/-- Each cocone leg is multiplication on the corresponding tensor square. -/
theorem tensorDiagonalCocone_ι_app (E : FiniteSubextension K L) :
    eqToHom (tensorSquareDiagram_obj K L E).symm ≫ (tensorDiagonalCocone K L).ι.app E ≫
      eqToHom (tensorDiagonalCocone_pt K L) =
        CommRingCat.ofHom (Algebra.TensorProduct.lmul' E.val (S := L)).toRingHom := (rfl)

/-- The cocone leg evaluates a pure tensor by multiplication. -/
@[simp↓]
lemma tensorDiagonalCocone_ι_app_tmul (E : FiniteSubextension K L) (x y : L) :
    (eqToHom (tensorDiagonalCocone_pt K L)).hom
      (((tensorDiagonalCocone K L).ι.app E).hom
        ((eqToHom (tensorSquareDiagram_obj K L E).symm).hom (x ⊗ₜ[E.val] y))) = x * y := (rfl)

variable {K L}

/-- Multiplication exhibits an algebraic field extension as the filtered
colimit of its tensor squares over the finite intermediate fields. -/
noncomputable def isColimitTensorDiagonalCocone [Algebra.IsAlgebraic K L] :
    IsColimit (tensorDiagonalCocone K L) := by
  let c₁ := (finiteSubextensionCocone K L).extend
    (eqToHom (finiteSubextensionCocone_pt K L))
  let c := constCocone (FiniteSubextension K L) (CommRingCat.of L)
  let left : (Functor.const (FiniteSubextension K L)).obj (CommRingCat.of L) ⟶
      tensorSquareDiagram K L :=
    { app E := CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom
        (R := E.val) (A := L) (B := L))
      naturality E F f := by ext x; rfl }
  let right : (Functor.const (FiniteSubextension K L)).obj (CommRingCat.of L) ⟶
      tensorSquareDiagram K L :=
    { app E := CommRingCat.ofHom (Algebra.TensorProduct.includeRightRingHom
        (R := E.val) (A := L) (B := L))
      naturality E F f := by ext x; rfl }
  have sq : IsPushout c₁.ι c₁.ι left right := by
    apply IsPushout.of_forall_isPushout_app
    intro E
    exact (CommRingCat.isPushout_tensorProduct E.val L L).of_iso
      (eqToIso (finiteSubextensionDiagram_obj K L E).symm) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [c₁]) (by simp [c₁])
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  letI := IsFiltered.isConnected (C := FiniteSubextension K L)
  refine sq.isColimitOfIsColimitOfIsPushout c₁ c c
    (tensorDiagonalCocone K L) (IsColimit.extendIso _
      (isColimitFiniteSubextensionCocone (K := K) (L := L)))
    (isColimitConstCocone _ _) (isColimitConstCocone _ _) (IsPushout.id_horiz (𝟙 _))
    (fun E => by simp [c, c₁]) (fun E => by simp [c, c₁]) ?_ ?_
  · intro E
    apply CommRingCat.hom_ext
    exact (congrArg AlgHom.toRingHom (Algebra.TensorProduct.lmul'_comp_includeLeft
      (R := E.val) (S := L))).symm
  · intro E
    apply CommRingCat.hom_ext
    exact (congrArg AlgHom.toRingHom (Algebra.TensorProduct.lmul'_comp_includeRight
      (R := E.val) (S := L))).symm

end TauCeti.IntermediateField
