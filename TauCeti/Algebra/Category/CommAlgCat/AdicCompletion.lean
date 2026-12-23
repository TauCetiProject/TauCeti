/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.Algebra.Category.CommAlgCat.BaseChange
public import TauCeti.RingTheory.AdicCompletion.AlgHom
public import TauCeti.RingTheory.Ideal.Maps

import Mathlib.CategoryTheory.Adjunction.Restrict
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.LocalRing
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Regular.Basic

/-!
# Adic completion functor and completed base-change adjunction for commutative algebras

For a commutative ring `R` and an ideal `I : Ideal R`, we define the `I`-adic completion
endofunctor `CommAlgCat.adicCompletion R I` on `CommAlgCat R` sending `A` to
`AdicCompletion (I.map (algebraMap R A)) A` and its canonical natural transformation
`CommAlgCat.adicCompletionOf R I`. When `I` is finitely generated, this yields a left adjoint
`CommAlgCat.adicCompletionToComplete R I hI` to the inclusion of the full subcategory
`CommAlgCat.AdicCompleteAlg R I` of `I`-adically complete `R`-algebras
(`CommAlgCat.adicCompletionAdj`).

For an `R`-algebra `S` and `J = I.map (algebraMap R S)`, completed base change
`A ↦ (S ⊗[R] A)^∧` (`CommAlgCat.completedExtendScalars`) is defined on all of `CommAlgCat R` and
is left adjoint to restriction of scalars (`CommAlgCat.completedExtendRestrictScalarsAdj`), with
the restricted adjunction on `AdicCompleteAlg` (`CommAlgCat.AdicCompleteAlg.completedExtendScalars`,
`CommAlgCat.AdicCompleteAlg.completedExtendRestrictScalarsAdj`) derived directly. When
`I = Ideal.span {a}` and `S` is flat over `R`, completed base change preserves `IsSMulRegular _ a`
(`CommAlgCat.isSMulRegular_completedExtendScalars_obj`).

For `F : R →+* R` with `I.map F = I`, a natural transformation between the underlying ring
functors of `Θ, Θ' : C ⥤ CommAlgCat R` lying over `F` extends to the `I`-adic completions
(`CommAlgCat.adicCompletionTwist`), sending the class of `x` to the class of its image.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), files
`src/Lib/PadicComparison/Completion.lean` (`New.Variety.algCompletion`,
`New.Variety.algCompletion.of`) and `src/Lib/PadicComparison/Crystalline/ComparisonMap.lean`
(`New.Variety.crysBaseChange`, `New.Variety.toCrysBaseChange`, `New.Variety.crysBaseChangeAdj`).
`CommAlgCat.adicCompletionTwist` generalizes the completion step of
`New.Variety.exists_period_twist` in `src/Lib/PadicComparison/CrystallineFrobenius.lean` of the
same repository.
-/

public section

open CategoryTheory
open scoped TensorProduct

universe u v w u₁ v₁

namespace CommAlgCat

section AdicCompletionFunctor

variable (R : Type u) [CommRing R] (I : Ideal R)

/-- The `I`-adic completion endofunctor on `CommAlgCat R`, sending `A` to
`AdicCompletion (I.map (algebraMap R A)) A`. -/
noncomputable abbrev adicCompletion : CommAlgCat.{w} R ⥤ CommAlgCat.{w} R where
  obj A := of R (AdicCompletion (I.map (algebraMap R A)) A)
  map f := ofHom <| AdicCompletion.mapₐ f.hom
    (Ideal.map_le_iff_le_comap.mp (Ideal.map_map_algebraMap f.hom I).le)
  map_id _ := hom_ext (AdicCompletion.mapₐ_id _)
  map_comp _ _ := hom_ext (AdicCompletion.mapₐ_comp _ _ _ _).symm

/-- Object action of `adicCompletion`. -/
@[simp]
theorem adicCompletion_obj (A : CommAlgCat.{w} R) :
    (adicCompletion.{u, w} R I).obj A = of R (AdicCompletion (I.map (algebraMap R A)) A) :=
  (rfl)

/-- Morphism action of `adicCompletion`. -/
theorem adicCompletion_map_hom {A B : CommAlgCat.{w} R} (f : A ⟶ B) :
    ((adicCompletion.{u, w} R I).map f).hom =
      AdicCompletion.mapₐ f.hom
        (Ideal.map_le_iff_le_comap.mp (Ideal.map_map_algebraMap f.hom I).le) :=
  (rfl)

/-- The canonical natural transformation `A ⟶ AdicCompletion (I.map (algebraMap R A)) A`. -/
noncomputable def adicCompletionOf : 𝟭 (CommAlgCat.{w} R) ⟶ adicCompletion.{u, w} R I where
  app A := ofHom (IsScalarTower.toAlgHom R A (AdicCompletion (I.map (algebraMap R A)) A))
  naturality _ _ f := hom_ext <| AlgHom.ext fun x ↦ (AdicCompletion.mapₐ_of f.hom _ x).symm

/-- `adicCompletionOf` evaluates to `AdicCompletion.of`. -/
@[simp]
theorem adicCompletionOf_app_hom (A : CommAlgCat.{w} R) (x : A) :
    dsimp% only [Functor.id_obj]
      (((adicCompletionOf.{u, w} R I).app A).hom x =
        AdicCompletion.of (I.map (algebraMap R A)) A x) :=
  (rfl)

/-- For a finitely generated ideal `I : Ideal R`, the `I`-adic completion of `A` is complete for the
extended ideal `I.map (algebraMap R A^∧)`. -/
theorem isAdicComplete_adicCompletion (hI : I.FG) (A : CommAlgCat.{w} R) :
    IsAdicComplete (I.map (algebraMap R ((adicCompletion.{u, w} R I).obj A)))
      ((adicCompletion.{u, w} R I).obj A) := by
  simpa only [Ideal.map_algebraMap_map_algebraMap (A := A) (B := (adicCompletion.{u, w} R I).obj A)]
    using AdicCompletion.isAdicComplete_self (I.map (algebraMap R A)) (hI.map _)

/-- Universal property of `I`-adic completion: for finitely generated `I` and `I`-adically complete
`B`, precomposition with `A ⟶ A^∧` gives `(A^∧ ⟶ B) ≃ (A ⟶ B)`. -/
noncomputable def adicCompletionHomEquiv (hI : I.FG) (A B : CommAlgCat.{w} R)
    [IsAdicComplete (I.map (algebraMap R B)) B] :
    ((adicCompletion.{u, w} R I).obj A ⟶ B) ≃ (A ⟶ B) where
  toFun g := (adicCompletionOf.{u, w} R I).app A ≫ g
  invFun f :=
    (adicCompletion.{u, w} R I).map f ≫
      ofHom ((AdicCompletion.ofAlgEquiv (I.map (algebraMap R B))).symm.toAlgHom.restrictScalars R)
  left_inv g := by
    apply hom_ext; apply AlgHom.toRingHom_injective
    have hle : ∀ f : (adicCompletion.{u, w} R I).obj A →ₐ[R] B,
        (I.map (algebraMap R A)).map (algebraMap A ((adicCompletion.{u, w} R I).obj A)) ≤
          (I.map (algebraMap R B)).comap f.toRingHom := fun f ↦ by
      rw [Ideal.map_algebraMap_map_algebraMap]
      exact Ideal.map_le_iff_le_comap.mp (Ideal.map_map_algebraMap f I).le
    refine AdicCompletion.ringHom_ext (J := I.map (algebraMap R B))
      (hI.map (algebraMap R A)) (hle _) (hle _) ?_
    ext x
    simp only [RingHom.comp_apply, RingHom.coe_coe, hom_comp, AlgHom.comp_apply,
      AdicCompletion.algebraMap_apply, hom_ofHom, AlgHom.coe_restrictScalars',
      AlgEquiv.coe_toAlgHom, AdicCompletion.mapₐ_of]
    exact AdicCompletion.ofAlgEquiv_symm_of (I.map (algebraMap R B)) (g.hom _)
  right_inv f := hom_ext <| AlgHom.ext fun x ↦ by
    simp only [hom_comp, AlgHom.comp_apply, hom_ofHom, AlgHom.coe_restrictScalars',
      AlgEquiv.coe_toAlgHom]
    rw [adicCompletionOf_app_hom, AdicCompletion.mapₐ_of]
    exact AdicCompletion.ofAlgEquiv_symm_of (I.map (algebraMap R B)) (f.hom x)

@[simp]
theorem adicCompletionHomEquiv_apply (hI : I.FG) (A B : CommAlgCat.{w} R)
    [IsAdicComplete (I.map (algebraMap R B)) B] (g : (adicCompletion.{u, w} R I).obj A ⟶ B) :
    adicCompletionHomEquiv R I hI A B g = (adicCompletionOf.{u, w} R I).app A ≫ g :=
  (rfl)

/-- Composing the canonical completion map with the inverse of `adicCompletionHomEquiv` recovers
the original morphism. -/
@[simp]
theorem adicCompletionOf_app_comp_adicCompletionHomEquiv_symm (hI : I.FG) (A B : CommAlgCat.{w} R)
    [IsAdicComplete (I.map (algebraMap R B)) B] (f : A ⟶ B) :
    (adicCompletionOf.{u, w} R I).app A ≫ (adicCompletionHomEquiv R I hI A B).symm f = f :=
  (adicCompletionHomEquiv R I hI A B).apply_symm_apply f

/-- Element-level characterization of `(adicCompletionHomEquiv R I hI A B).symm f` on
`AdicCompletion.of`. -/
@[simp]
theorem adicCompletionHomEquiv_symm_apply_of (hI : I.FG) (A B : CommAlgCat.{w} R)
    [IsAdicComplete (I.map (algebraMap R B)) B] (f : A ⟶ B) (x : A) :
    ((adicCompletionHomEquiv R I hI A B).symm f).hom
      (AdicCompletion.of (I.map (algebraMap R A)) A x) = f.hom x := by
  have h := congrArg (fun h : A ⟶ B ↦ h.hom x)
    (adicCompletionOf_app_comp_adicCompletionHomEquiv_symm R I hI A B f)
  rw [hom_comp, AlgHom.comp_apply, adicCompletionOf_app_hom] at h
  exact h

/-- The full subcategory of `CommAlgCat R` consisting of `I`-adically complete `R`-algebras. -/
abbrev AdicCompleteAlg : Type (max u (w + 1)) :=
  ObjectProperty.FullSubcategory
    (fun A : CommAlgCat.{w} R ↦ IsAdicComplete (I.map (algebraMap R A)) A)

instance (B : AdicCompleteAlg.{u, w} R I) :
    IsAdicComplete (I.map (algebraMap R B.obj)) B.obj :=
  B.property

/-- The `I`-adic completion functor landing in `AdicCompleteAlg R I` when `I` is finitely
generated. -/
noncomputable abbrev adicCompletionToComplete (hI : I.FG) :
    CommAlgCat.{w} R ⥤ AdicCompleteAlg.{u, w} R I :=
  ObjectProperty.lift _ (adicCompletion.{u, w} R I) (isAdicComplete_adicCompletion R I hI)

/-- For finitely generated `I`, `I`-adic completion is left adjoint to the inclusion
`AdicCompleteAlg R I ⥤ CommAlgCat R`. -/
noncomputable def adicCompletionAdj (hI : I.FG) :
    adicCompletionToComplete.{u, w} R I hI ⊣ ObjectProperty.ι _ :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun A B ↦
        { toFun := fun f ↦ adicCompletionHomEquiv R I hI A B.obj f.hom
          invFun := fun f ↦ ObjectProperty.homMk ((adicCompletionHomEquiv R I hI A B.obj).symm f)
          left_inv := fun _ ↦ InducedCategory.hom_ext (Equiv.symm_apply_apply _ _)
          right_inv := fun _ ↦ Equiv.apply_symm_apply _ _ }
      homEquiv_naturality_left_symm := fun {A A' B} f g ↦ by
        apply InducedCategory.hom_ext
        apply (adicCompletionHomEquiv R I hI A B.obj).injective
        simp only [Equiv.coe_fn_symm_mk, ObjectProperty.FullSubcategory.comp_hom,
          ObjectProperty.homMk_hom, ObjectProperty.lift_map]
        rw [Equiv.apply_symm_apply, adicCompletionHomEquiv_apply,
          ← (adicCompletionOf.{u, w} R I).naturality_assoc f,
          adicCompletionOf_app_comp_adicCompletionHomEquiv_symm, Functor.id_map]
      homEquiv_naturality_right := fun {A B B'} f g ↦ by
        simp only [Equiv.coe_fn_mk, ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.ι_map]
        rw [adicCompletionHomEquiv_apply, adicCompletionHomEquiv_apply, Category.assoc] }

/-- Evaluation of the hom-set equivalence of `adicCompletionAdj`. -/
@[simp]
theorem adicCompletionAdj_homEquiv_apply (hI : I.FG) (A : CommAlgCat.{w} R)
    (B : AdicCompleteAlg.{u, w} R I)
    (f : (adicCompletionToComplete.{u, w} R I hI).obj A ⟶ B) :
    dsimp% only [ObjectProperty.ι_obj]
      ((adicCompletionAdj.{u, w} R I hI).homEquiv A B f =
        (adicCompletionOf.{u, w} R I).app A ≫ f.hom) :=
  (rfl)

/-- Evaluation of the inverse hom-set equivalence of `adicCompletionAdj`. -/
@[simp]
theorem adicCompletionAdj_homEquiv_symm_apply (hI : I.FG) (A : CommAlgCat.{w} R)
    (B : AdicCompleteAlg.{u, w} R I) (f : A ⟶ B.obj) :
    dsimp% only [ObjectProperty.ι_obj]
      (((adicCompletionAdj.{u, w} R I hI).homEquiv A B).symm f =
        ObjectProperty.homMk ((adicCompletionHomEquiv R I hI A B.obj).symm f)) := by
  simp only [adicCompletionAdj, Adjunction.mkOfHomEquiv_homEquiv, Equiv.coe_fn_symm_mk]

/-- The unit of `adicCompletionAdj` is `adicCompletionOf`. -/
@[simp]
theorem adicCompletionAdj_unit_app (hI : I.FG) (A : CommAlgCat.{w} R) :
    (adicCompletionAdj.{u, w} R I hI).unit.app A = (adicCompletionOf.{u, w} R I).app A := by
  rw [← Adjunction.homEquiv_id, adicCompletionAdj_homEquiv_apply]
  simp

end AdicCompletionFunctor

section CompletedBaseChange

variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S] (I : Ideal R)

/-- Completed base change `A ↦ (S ⊗[R] A)^∧` from all of `CommAlgCat R` to
`AdicCompleteAlg S (I.map (algebraMap R S))`. -/
noncomputable abbrev completedExtendScalars (hI : I.FG) :
    CommAlgCat.{max v w} R ⥤ AdicCompleteAlg.{v, max v w} S (I.map (algebraMap R S)) :=
  extendScalars.{u, v, max v w} R S ⋙
    adicCompletionToComplete.{v, max v w} S (I.map (algebraMap R S)) (hI.map _)

/-- Underlying object of `completedExtendScalars`. -/
@[simp]
theorem completedExtendScalars_obj_obj (hI : I.FG) (A : CommAlgCat.{max v w} R) :
    ((completedExtendScalars.{u, v, w} R S I hI).obj A).obj =
      (adicCompletion.{v, max v w} S (I.map (algebraMap R S))).obj
        ((extendScalars.{u, v, max v w} R S).obj A) :=
  (rfl)

/-- Underlying morphism of `completedExtendScalars`. -/
theorem completedExtendScalars_map_hom (hI : I.FG) {A A' : CommAlgCat.{max v w} R} (f : A ⟶ A') :
    ((completedExtendScalars.{u, v, w} R S I hI).map f).hom =
      (adicCompletion.{v, max v w} S (I.map (algebraMap R S))).map
        ((extendScalars.{u, v, max v w} R S).map f) :=
  (rfl)

/-- Completed base change `CommAlgCat R ⥤ AdicCompleteAlg S (I.map (algebraMap R S))` is left
adjoint to the forgetful-and-restrict-scalars functor. -/
noncomputable def completedExtendRestrictScalarsAdj (hI : I.FG) :
    completedExtendScalars.{u, v, w} R S I hI ⊣
      (ObjectProperty.ι _ ⋙ CommAlgCat.restrictScalars (algebraMap R S)) :=
  (extendRestrictScalarsAdj.{u, v, max v w} R S).comp
    (adicCompletionAdj.{v, max v w} S (I.map (algebraMap R S)) (hI.map _))

/-- Element-level evaluation of the hom-set equivalence of `completedExtendRestrictScalarsAdj`. -/
@[simp]
theorem completedExtendRestrictScalarsAdj_homEquiv_apply_hom (hI : I.FG)
    (A : CommAlgCat.{max v w} R)
    (B : AdicCompleteAlg.{v, max v w} S (I.map (algebraMap R S)))
    (f : (completedExtendScalars.{u, v, w} R S I hI).obj A ⟶ B) (x : A) :
    dsimp% only [Functor.comp_obj, ObjectProperty.ι_obj]
      (((completedExtendRestrictScalarsAdj.{u, v, w} R S I hI).homEquiv A B f).hom x =
        f.hom.hom (AdicCompletion.of _ _ (1 ⊗ₜ[R] x))) := by
  simp only [completedExtendRestrictScalarsAdj, Adjunction.comp_homEquiv, Equiv.trans_apply,
    extendRestrictScalarsAdj_homEquiv]
  rw [extendScalarsHomEquiv_apply, adicCompletionAdj_homEquiv_apply, hom_comp, AlgHom.comp_apply,
    adicCompletionOf_app_hom]

/-- Element-level evaluation of the inverse hom-set equivalence of
`completedExtendRestrictScalarsAdj` on pure tensors in the completion. -/
@[simp]
theorem completedExtendRestrictScalarsAdj_homEquiv_symm_apply_of (hI : I.FG)
    (A : CommAlgCat.{max v w} R)
    (B : AdicCompleteAlg.{v, max v w} S (I.map (algebraMap R S)))
    (g : A ⟶ (CommAlgCat.restrictScalars (algebraMap R S)).obj B.obj)
    (s : S) (x : A) :
    dsimp% only [Functor.comp_obj, ObjectProperty.lift_obj_obj, ObjectProperty.ι_obj]
      ((((completedExtendRestrictScalarsAdj.{u, v, w} R S I hI).homEquiv A B).symm g).hom.hom
        (AdicCompletion.of _ _ (s ⊗ₜ[R] x)) = s • g.hom x) := by
  simp only [completedExtendRestrictScalarsAdj, Adjunction.comp_homEquiv, Equiv.symm_trans_apply,
    extendRestrictScalarsAdj_homEquiv, ObjectProperty.ι_obj]
  rw [adicCompletionAdj_homEquiv_symm_apply, ObjectProperty.homMk_hom,
    adicCompletionHomEquiv_symm_apply_of, extendScalarsHomEquiv_symm_tmul]

/-- Element-level evaluation of the unit of `completedExtendRestrictScalarsAdj`. -/
@[simp]
theorem completedExtendRestrictScalarsAdj_unit_app_hom (hI : I.FG)
    (A : CommAlgCat.{max v w} R) (x : A) :
    dsimp% only [Functor.id_obj, Functor.comp_obj, ObjectProperty.ι_obj,
      ObjectProperty.lift_obj_obj]
      (((completedExtendRestrictScalarsAdj.{u, v, w} R S I hI).unit.app A).hom x =
        AdicCompletion.of _ (S ⊗[R] A) (1 ⊗ₜ[R] x)) := by
  rw [← Adjunction.homEquiv_id]
  exact completedExtendRestrictScalarsAdj_homEquiv_apply_hom R S I hI A _ (𝟙 _) x

/-- Restriction of scalars along `R → S` carries `I.map (algebraMap R S)`-adically complete
`S`-algebras to `I`-adically complete `R`-algebras. -/
noncomputable abbrev AdicCompleteAlg.restrictScalars :
    AdicCompleteAlg.{v, w} S (I.map (algebraMap R S)) ⥤ AdicCompleteAlg.{u, w} R I :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ CommAlgCat.restrictScalars (algebraMap R S))
    fun B ↦ by
      have hring : algebraMap R ((CommAlgCat.restrictScalars (algebraMap R S)).obj B.obj) =
          (algebraMap S B.obj).comp (algebraMap R S) :=
        RingHom.ext fun r ↦ CommAlgCat.algebraMap_restrictScalarsObj (algebraMap R S) B.obj r
      have hmap : I.map (algebraMap R ((CommAlgCat.restrictScalars (algebraMap R S)).obj B.obj)) =
          (I.map (algebraMap R S)).map (algebraMap S B.obj) := by
        rw [hring, ← Ideal.map_map]
      simpa only [Functor.comp_obj, ObjectProperty.ι_obj, hmap] using B.property

/-- Underlying object of `AdicCompleteAlg.restrictScalars`. -/
@[simp]
theorem AdicCompleteAlg.restrictScalars_obj_obj
    (B : AdicCompleteAlg.{v, w} S (I.map (algebraMap R S))) :
    ((AdicCompleteAlg.restrictScalars.{u, v, w} R S I).obj B).obj =
      (CommAlgCat.restrictScalars (algebraMap R S)).obj B.obj :=
  (rfl)

/-- Underlying morphism of `AdicCompleteAlg.restrictScalars`. -/
@[simp]
theorem AdicCompleteAlg.restrictScalars_map_hom
    {B B' : AdicCompleteAlg.{v, w} S (I.map (algebraMap R S))} (f : B ⟶ B') :
    ((AdicCompleteAlg.restrictScalars.{u, v, w} R S I).map f).hom =
      (CommAlgCat.restrictScalars (algebraMap R S)).map f.hom :=
  (rfl)

/-- Completed base change `A ↦ (S ⊗[R] A)^∧` restricted to adically complete algebras. -/
noncomputable abbrev AdicCompleteAlg.completedExtendScalars (hI : I.FG) :
    AdicCompleteAlg.{u, max v w} R I ⥤
      AdicCompleteAlg.{v, max v w} S (I.map (algebraMap R S)) :=
  ObjectProperty.ι _ ⋙ CommAlgCat.completedExtendScalars.{u, v, w} R S I hI

/-- Underlying object of `AdicCompleteAlg.completedExtendScalars`. -/
@[simp]
theorem AdicCompleteAlg.completedExtendScalars_obj_obj (hI : I.FG)
    (A : AdicCompleteAlg.{u, max v w} R I) :
    ((AdicCompleteAlg.completedExtendScalars.{u, v, w} R S I hI).obj A).obj =
      ((CommAlgCat.completedExtendScalars.{u, v, w} R S I hI).obj A.obj).obj :=
  (rfl)

/-- Underlying morphism of `AdicCompleteAlg.completedExtendScalars`. -/
theorem AdicCompleteAlg.completedExtendScalars_map_hom (hI : I.FG)
    {A A' : AdicCompleteAlg.{u, max v w} R I} (f : A ⟶ A') :
    ((AdicCompleteAlg.completedExtendScalars.{u, v, w} R S I hI).map f).hom =
      ((CommAlgCat.completedExtendScalars.{u, v, w} R S I hI).map f.hom).hom :=
  (rfl)

/-- Completed base change is left adjoint to restriction of scalars on adically complete
commutative algebras. -/
noncomputable def AdicCompleteAlg.completedExtendRestrictScalarsAdj (hI : I.FG) :
    AdicCompleteAlg.completedExtendScalars.{u, v, w} R S I hI ⊣
      AdicCompleteAlg.restrictScalars.{u, v, max v w} R S I :=
  (CommAlgCat.completedExtendRestrictScalarsAdj.{u, v, w} R S I hI).restrictFullyFaithful
    (iC := ObjectProperty.ι _) (iD := 𝟭 _) (ObjectProperty.fullyFaithfulι _)
    (Functor.FullyFaithful.id _) (Iso.refl _) (Iso.refl _)

/-- Element-level evaluation of the hom-set equivalence of
`AdicCompleteAlg.completedExtendRestrictScalarsAdj`. -/
@[simp]
theorem AdicCompleteAlg.completedExtendRestrictScalarsAdj_homEquiv_apply_hom (hI : I.FG)
    (A : AdicCompleteAlg.{u, max v w} R I)
    (B : AdicCompleteAlg.{v, max v w} S (I.map (algebraMap R S)))
    (f : (AdicCompleteAlg.completedExtendScalars.{u, v, w} R S I hI).obj A ⟶ B) (x : A.obj) :
    dsimp% only [ObjectProperty.lift_obj_obj, Functor.comp_obj, ObjectProperty.ι_obj]
      ((((AdicCompleteAlg.completedExtendRestrictScalarsAdj.{u, v, w} R S I hI).homEquiv A B f).hom
        ).hom x = f.hom.hom (AdicCompletion.of _ _ (1 ⊗ₜ[R] x))) := by
  rw [AdicCompleteAlg.completedExtendRestrictScalarsAdj,
    Adjunction.restrictFullyFaithful_homEquiv_apply]
  simp [CommAlgCat.completedExtendRestrictScalarsAdj_unit_app_hom.{u, v, w} R S I hI A.obj x]

/-- Evaluation of the inverse hom-set equivalence of
`AdicCompleteAlg.completedExtendRestrictScalarsAdj`. -/
@[simp]
theorem AdicCompleteAlg.completedExtendRestrictScalarsAdj_homEquiv_symm_apply (hI : I.FG)
    (A : AdicCompleteAlg.{u, max v w} R I)
    (B : AdicCompleteAlg.{v, max v w} S (I.map (algebraMap R S)))
    (g : A ⟶ (AdicCompleteAlg.restrictScalars.{u, v, max v w} R S I).obj B) :
    dsimp% only [Functor.comp_obj, ObjectProperty.ι_obj]
      (((AdicCompleteAlg.completedExtendRestrictScalarsAdj.{u, v, w} R S I hI).homEquiv A B).symm
          g =
        ((CommAlgCat.completedExtendRestrictScalarsAdj.{u, v, w} R S I hI).homEquiv A.obj B).symm
          g.hom) := by
  apply ((AdicCompleteAlg.completedExtendRestrictScalarsAdj.{u, v, w} R S I hI).homEquiv A B
    ).injective
  rw [Equiv.apply_symm_apply]
  apply InducedCategory.hom_ext
  apply CommAlgCat.hom_ext
  ext x
  rw [AdicCompleteAlg.completedExtendRestrictScalarsAdj_homEquiv_apply_hom]
  simpa only [one_smul, ObjectProperty.ι_obj] using
    (CommAlgCat.completedExtendRestrictScalarsAdj_homEquiv_symm_apply_of.{u, v, w} R S I hI A.obj B
      g.hom 1 x).symm

/-- Element-level evaluation of the inverse hom-set equivalence of
`AdicCompleteAlg.completedExtendRestrictScalarsAdj` on pure tensors in the completion. -/
theorem AdicCompleteAlg.completedExtendRestrictScalarsAdj_homEquiv_symm_apply_of (hI : I.FG)
    (A : AdicCompleteAlg.{u, max v w} R I)
    (B : AdicCompleteAlg.{v, max v w} S (I.map (algebraMap R S)))
    (g : A ⟶ (AdicCompleteAlg.restrictScalars.{u, v, max v w} R S I).obj B)
    (s : S) (x : A.obj) :
    (((AdicCompleteAlg.completedExtendRestrictScalarsAdj.{u, v, w} R S I hI).homEquiv A B).symm
      g).hom.hom
      (AdicCompletion.of ((I.map (algebraMap R S)).map (algebraMap S (S ⊗[R] A.obj)))
        (S ⊗[R] A.obj) (s ⊗ₜ[R] x)) = HSMul.hSMul (β := B.obj) s (g.hom.hom x) := by
  rw [AdicCompleteAlg.completedExtendRestrictScalarsAdj_homEquiv_symm_apply]
  exact CommAlgCat.completedExtendRestrictScalarsAdj_homEquiv_symm_apply_of R S I hI A.obj B
    g.hom s x

/-- Element-level evaluation of the unit of
`AdicCompleteAlg.completedExtendRestrictScalarsAdj`. -/
@[simp]
theorem AdicCompleteAlg.completedExtendRestrictScalarsAdj_unit_app_hom (hI : I.FG)
    (A : AdicCompleteAlg.{u, max v w} R I) (x : A.obj) :
    dsimp% only [Functor.id_obj, Functor.comp_obj, ObjectProperty.ι_obj,
      ObjectProperty.lift_obj_obj]
      ((((AdicCompleteAlg.completedExtendRestrictScalarsAdj.{u, v, w} R S I hI).unit.app A).hom).hom
        x = AdicCompletion.of ((I.map (algebraMap R S)).map (algebraMap S (S ⊗[R] A.obj)))
          (S ⊗[R] A.obj) (1 ⊗ₜ[R] x)) := by
  rw [← Adjunction.homEquiv_id]
  exact AdicCompleteAlg.completedExtendRestrictScalarsAdj_homEquiv_apply_hom R S I hI A _ (𝟙 _) x

/-- Over a flat `R`-algebra `S`, completed base change `A ↦ (S ⊗[R] A)^∧` for a principal ideal
`(a)` preserves `a`-torsion-freeness for any `A : CommAlgCat R`. -/
theorem isSMulRegular_completedExtendScalars_obj [Module.Flat R S] (a : R)
    (A : CommAlgCat.{max v w} R) (hA : IsSMulRegular A a) :
    IsSMulRegular
      ((completedExtendScalars.{u, v, w} R S (Ideal.span {a}) (Submodule.fg_span_singleton a)).obj
        A).obj
      (algebraMap R S a) := by
  let a' : S ⊗[R] A := algebraMap S (S ⊗[R] A) (algebraMap R S a)
  have hspan : ((Ideal.span {a}).map (algebraMap R S)).map
      (algebraMap S (S ⊗[R] A)) = Ideal.span {a'} := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton]
  have hten : IsSMulRegular (S ⊗[R] A) a' :=
    (isSMulRegular_algebraMap_iff (A := S ⊗[R] A)).mpr
      ((isSMulRegular_algebraMap_iff (A := S)).mpr (hA.lTensor S))
  have hcpl : IsSMulRegular (AdicCompletion (Ideal.span {a'}) (S ⊗[R] A)) a' :=
    hten.adicCompletion
  have hgoal : IsSMulRegular
      (AdicCompletion (((Ideal.span {a}).map (algebraMap R S)).map
        (algebraMap S (S ⊗[R] A))) (S ⊗[R] A)) (algebraMap R S a) := by
    rw [hspan]
    exact (isSMulRegular_algebraMap_iff (A := S ⊗[R] A)).mp hcpl
  rw [completedExtendScalars_obj_obj R S (Ideal.span {a}) (Submodule.fg_span_singleton a) A,
    adicCompletion_obj, extendScalars_obj]
  exact hgoal

end CompletedBaseChange

section AdicCompletionTwist

variable {R : Type u} [CommRing R] (I : Ideal R) (hI : I.FG) (F : R →+* R) (hIF : I.map F = I)

include hIF in
/-- A ring map `g : X → T` of `R`-algebras lying over `F` carries `I X` into `I T`. -/
theorem map_le_comap_of_comp_algebraMap {X T : Type*} [CommRing X] [CommRing T] [Algebra R X]
    [Algebra R T] (g : X →+* T) (hg : g.comp (algebraMap R X) = (algebraMap R T).comp F) :
    I.map (algebraMap R X) ≤ (I.map (algebraMap R T)).comap g := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, hg, ← Ideal.map_map, hIF]

variable {C : Type u₁} [Category.{v₁} C] {Θ Θ' : C ⥤ CommAlgCat.{w} R}
  (s : Θ ⋙ forget₂ (CommAlgCat.{w} R) CommRingCat.{w} ⟶
    Θ' ⋙ forget₂ (CommAlgCat.{w} R) CommRingCat.{w})
  (hs : ∀ c, ((s.app c).hom : Θ.obj c →+* Θ'.obj c).comp (algebraMap R (Θ.obj c)) =
    (algebraMap R (Θ'.obj c)).comp F)

variable (A A' : CommAlgCat.{w} R) (f : A →+* A')
  (hf : f.comp (algebraMap R A) = (algebraMap R A').comp F)

include hI hIF hf in
/-- A ring map `f : A → A'` of `R`-algebras lying over `F`, extended to the `I`-adic completions. -/
noncomputable def adicCompletionTwistMap :
    (adicCompletion R I).obj A →+* (adicCompletion R I).obj A' :=
  haveI := isAdicComplete_adicCompletion R I hI A'
  AdicCompletion.liftOfComplete (J := I.map (algebraMap R ((adicCompletion R I).obj A')))
    ((algebraMap A' ((adicCompletion R I).obj A')).comp f)
    (by
      have h : ((algebraMap A' ((adicCompletion R I).obj A')).comp f).comp (algebraMap R A) =
          (algebraMap R ((adicCompletion R I).obj A')).comp F := RingHom.ext fun r ↦
        (congrArg (algebraMap A' ((adicCompletion R I).obj A')) (RingHom.congr_fun hf r)).trans
          (IsScalarTower.algebraMap_apply R A' ((adicCompletion R I).obj A') (F r)).symm
      rw [Ideal.map_map, h, ← Ideal.map_map, hIF])

/-- `adicCompletionTwistMap` sends the class of `x` to the class of `f x`. -/
theorem adicCompletionTwistMap_of (x : A) :
    adicCompletionTwistMap I hI F hIF A A' f hf
        (AdicCompletion.of (I.map (algebraMap R A)) A x) =
      AdicCompletion.of (I.map (algebraMap R A')) A' (f x) :=
  haveI := isAdicComplete_adicCompletion R I hI A'
  AdicCompletion.liftOfComplete_of _ _ x

/-- `adicCompletionTwistMap` on the image of `A`. -/
theorem adicCompletionTwistMap_algebraMap (x : A) :
    adicCompletionTwistMap I hI F hIF A A' f hf (algebraMap A ((adicCompletion R I).obj A) x) =
      algebraMap A' ((adicCompletion R I).obj A') (f x) :=
  haveI := isAdicComplete_adicCompletion R I hI A'
  AdicCompletion.liftOfComplete_algebraMap _ _ x

/-- `adicCompletionTwistMap` lies over `F`. -/
theorem adicCompletionTwistMap_comp_algebraMap :
    (adicCompletionTwistMap I hI F hIF A A' f hf).comp
        (algebraMap R ((adicCompletion R I).obj A)) =
      (algebraMap R ((adicCompletion R I).obj A')).comp F := by
  refine RingHom.ext fun r ↦ ?_
  simp only [RingHom.comp_apply]
  rw [IsScalarTower.algebraMap_apply R A ((adicCompletion R I).obj A) r,
    adicCompletionTwistMap_algebraMap,
    IsScalarTower.algebraMap_apply R A' ((adicCompletion R I).obj A') (F r)]
  exact congrArg _ (RingHom.congr_fun hf r)

/-- **Twists of adic completions.** A natural transformation `s` between the underlying ring
functors of `Θ` and `Θ'` lying over `F : R →+* R` with `I.map F = I` extends to the `I`-adic
completions, sending the class of `x` to the class of `s x` (`adicCompletionTwist_app_of`). -/
noncomputable def adicCompletionTwist :
    (Θ ⋙ adicCompletion R I) ⋙ forget₂ (CommAlgCat.{w} R) CommRingCat.{w} ⟶
      (Θ' ⋙ adicCompletion R I) ⋙ forget₂ (CommAlgCat.{w} R) CommRingCat.{w} where
  app c := CommRingCat.ofHom
    (adicCompletionTwistMap I hI F hIF (Θ.obj c) (Θ'.obj c) (s.app c).hom (hs c))
  naturality c d f := by
    have := isAdicComplete_adicCompletion R I hI (Θ'.obj d)
    apply CommRingCat.hom_ext
    refine AdicCompletion.ringHom_ext (J := I.map (algebraMap R ((adicCompletion R I).obj
      (Θ'.obj d)))) (hI.map _) ?_ ?_ ?_
    · rw [Ideal.map_algebraMap_map_algebraMap]
      refine map_le_comap_of_comp_algebraMap I F hIF _ (RingHom.ext fun r ↦ ?_)
      exact (congrArg _ (((adicCompletion R I).map (Θ.map f)).hom.commutes r)).trans
        (RingHom.congr_fun (adicCompletionTwistMap_comp_algebraMap I hI F hIF _ _ _ (hs d)) r)
    · rw [Ideal.map_algebraMap_map_algebraMap]
      refine map_le_comap_of_comp_algebraMap I F hIF _ (RingHom.ext fun r ↦ ?_)
      exact (congrArg _ (RingHom.congr_fun
        (adicCompletionTwistMap_comp_algebraMap I hI F hIF _ _ _ (hs c)) r)).trans
        (((adicCompletion R I).map (Θ'.map f)).hom.commutes (F r))
    · refine RingHom.ext fun x ↦ ?_
      change adicCompletionTwistMap I hI F hIF _ _ _ (hs d)
          (((adicCompletion R I).map (Θ.map f)).hom (AdicCompletion.of _ _ x)) =
        ((adicCompletion R I).map (Θ'.map f)).hom
          (adicCompletionTwistMap I hI F hIF _ _ _ (hs c) (AdicCompletion.of _ _ x))
      rw [adicCompletion_map_hom, adicCompletion_map_hom, AdicCompletion.mapₐ_of,
        adicCompletionTwistMap_of, adicCompletionTwistMap_of, AdicCompletion.mapₐ_of]
      exact congrArg _ (ConcreteCategory.congr_hom (s.naturality f) x)

/-- `adicCompletionTwist` sends the class of `x` to the class of `s x`. -/
theorem adicCompletionTwist_app_of (c : C) (x : Θ.obj c) :
    ((adicCompletionTwist I hI F hIF s hs).app c).hom
        (AdicCompletion.of (I.map (algebraMap R (Θ.obj c))) _ x) =
      AdicCompletion.of (I.map (algebraMap R (Θ'.obj c))) (Θ'.obj c) ((s.app c).hom x) :=
  adicCompletionTwistMap_of I hI F hIF _ _ _ (hs c) x

end AdicCompletionTwist

end CommAlgCat
