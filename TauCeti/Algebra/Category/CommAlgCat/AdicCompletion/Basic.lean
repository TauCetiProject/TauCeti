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

For a ring map `F : R →+* R'` and ideals `I` of `R` and `I'` of `R'` with `I.map F ≤ I'`, a ring
map lying over `F` from an `R`-algebra to an `R'`-algebra extends to the completions for `I` and
`I'` (`CommAlgCat.adicCompletionTwistMap`, the map `AdicCompletion.mapₐ` over `ℤ`), and so does a
natural transformation between the underlying ring functors of `Θ : C ⥤ CommAlgCat R` and
`Θ' : C ⥤ CommAlgCat R'` lying over `F` (`CommAlgCat.adicCompletionTwist`), sending the class of
`x` to the class of its image. For finitely generated `I` the extension is unique
(`CommAlgCat.adicCompletionTwistMap_unique`).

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

universe u v w u' u'' u₁ v₁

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

variable {R : Type u} {R' : Type u'} {R'' : Type u''} [CommRing R] [CommRing R'] [CommRing R'']
  {I : Ideal R} {I' : Ideal R'} {I'' : Ideal R''} {F : R →+* R'} {G : R' →+* R''}
  (hIF : I.map F ≤ I')

section Map

variable (A : CommAlgCat.{w} R) (A' : CommAlgCat.{w} R') (f : A →+* A')
  (hf : f.comp (algebraMap R A) = (algebraMap R' A').comp F)

/-- For `I.map F ≤ I'`, a ring map `f : A → A'` from an `R`-algebra to an `R'`-algebra lying over
`F : R →+* R'`, extended to the completions of `A` for `I` and of `A'` for `I'`: the map of
completions `AdicCompletion.mapₐ` of `f`, viewed as a `ℤ`-algebra map. -/
noncomputable def adicCompletionTwistMap :
    (adicCompletion R I).obj A →+* (adicCompletion R' I').obj A' :=
  (AdicCompletion.mapₐ f.toIntAlgHom (I.map_le_comap_of_apply_algebraMap hIF _ fun r ↦ by
    rw [RingHom.toIntAlgHom_apply, ← RingHom.comp_apply, hf, RingHom.comp_apply])).toRingHom

/-- `adicCompletionTwistMap` is the map of completions `AdicCompletion.mapₐ` of `f` over `ℤ`. -/
theorem adicCompletionTwistMap_apply (z : (adicCompletion R I).obj A) :
    adicCompletionTwistMap hIF A A' f hf z =
      AdicCompletion.mapₐ f.toIntAlgHom (I.map_le_comap_of_apply_algebraMap hIF _ fun r ↦ by
        rw [RingHom.toIntAlgHom_apply, ← RingHom.comp_apply, hf, RingHom.comp_apply]) z :=
  (rfl)

/-- `adicCompletionTwistMap` sends the class of `x` to the class of `f x`. -/
@[simp]
theorem adicCompletionTwistMap_of (x : A) :
    adicCompletionTwistMap hIF A A' f hf (AdicCompletion.of (I.map (algebraMap R A)) A x) =
      AdicCompletion.of (I'.map (algebraMap R' A')) A' (f x) := by
  rw [adicCompletionTwistMap_apply, AdicCompletion.mapₐ_of, RingHom.toIntAlgHom_apply]

include hf in
/-- If `f : A → A'` lies over `F`, then so does every ring map `A^∧ → A'^∧` sending the class of
each `x` to the class of `f x`. -/
theorem comp_algebraMap_of_apply_adicCompletionOf
    (g : (adicCompletion R I).obj A →+* (adicCompletion R' I').obj A')
    (hg : ∀ x : A, g (AdicCompletion.of (I.map (algebraMap R A)) A x) =
      AdicCompletion.of (I'.map (algebraMap R' A')) A' (f x)) :
    g.comp (algebraMap R ((adicCompletion R I).obj A)) =
      (algebraMap R' ((adicCompletion R' I').obj A')).comp F := by
  refine RingHom.ext fun r ↦ ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, AdicCompletion.algebraMap_apply, hg,
    ← RingHom.comp_apply f, hf, RingHom.comp_apply, AdicCompletion.algebraMap_apply]

/-- `adicCompletionTwistMap` lies over `F`. -/
theorem adicCompletionTwistMap_comp_algebraMap :
    (adicCompletionTwistMap hIF A A' f hf).comp (algebraMap R ((adicCompletion R I).obj A)) =
      (algebraMap R' ((adicCompletion R' I').obj A')).comp F :=
  comp_algebraMap_of_apply_adicCompletionOf A A' f hf _ (adicCompletionTwistMap_of hIF A A' f hf)

/-- `adicCompletionTwistMap` sends the image of `r : R` to the image of `F r`. -/
@[simp]
theorem adicCompletionTwistMap_algebraMap (r : R) :
    adicCompletionTwistMap hIF A A' f hf (algebraMap R ((adicCompletion R I).obj A) r) =
      algebraMap R' ((adicCompletion R' I').obj A') (F r) :=
  RingHom.congr_fun (adicCompletionTwistMap_comp_algebraMap hIF A A' f hf) r

/-- For finitely generated `I`, `adicCompletionTwistMap` is the only ring map `A^∧ → A'^∧` sending
the class of each `x` to the class of `f x`. -/
theorem adicCompletionTwistMap_unique (hI : I.FG)
    (g : (adicCompletion R I).obj A →+* (adicCompletion R' I').obj A')
    (hg : ∀ x : A, g (AdicCompletion.of (I.map (algebraMap R A)) A x) =
      AdicCompletion.of (I'.map (algebraMap R' A')) A' (f x)) :
    g = adicCompletionTwistMap hIF A A' f hf := by
  have : IsHausdorff (I'.map (algebraMap R' ((adicCompletion R' I').obj A')))
      ((adicCompletion R' I').obj A') := by
    have h : IsHausdorff ((I'.map (algebraMap R' A')).map
        (algebraMap A' ((adicCompletion R' I').obj A'))) ((adicCompletion R' I').obj A') :=
      IsHausdorff.map_algebraMap_iff.mpr
        (inferInstanceAs (IsHausdorff _ (AdicCompletion (I'.map (algebraMap R' A')) A')))
    rwa [Ideal.map_algebraMap_map_algebraMap] at h
  refine AdicCompletion.ringHom_ext
    (J := I'.map (algebraMap R' ((adicCompletion R' I').obj A'))) (hI.map _) ?_ ?_ ?_
  · rw [Ideal.map_algebraMap_map_algebraMap]
    exact I.map_le_comap_of_apply_algebraMap hIF g fun r ↦ by
      rw [← RingHom.comp_apply, comp_algebraMap_of_apply_adicCompletionOf A A' f hf g hg,
        RingHom.comp_apply]
  · rw [Ideal.map_algebraMap_map_algebraMap]
    exact I.map_le_comap_of_apply_algebraMap hIF _ (adicCompletionTwistMap_algebraMap hIF A A' f hf)
  · refine RingHom.ext fun x ↦ ?_
    rw [RingHom.comp_apply, RingHom.comp_apply, AdicCompletion.algebraMap_apply,
      Algebra.algebraMap_self_apply, hg, adicCompletionTwistMap_of]

/-- The identity of `A`, over the identity of `R`, extends to the identity of `A^∧`. -/
@[simp]
theorem adicCompletionTwistMap_id :
    adicCompletionTwistMap (Ideal.map_id I).le A A (RingHom.id A)
      ((RingHom.id_comp _).trans (RingHom.comp_id _).symm) = RingHom.id _ :=
  RingHom.ext fun z ↦ by
    rw [adicCompletionTwistMap_apply, RingHom.id_apply,
      AdicCompletion.mapₐ_congr (I := I.map (algebraMap R A)) (I' := I.map (algebraMap R A))
        (f₁ := (RingHom.id A).toIntAlgHom) (f₂ := AlgHom.id R A)
        (hf₂ := fun x hx ↦ by rwa [Ideal.mem_comap, RingHom.coe_coe, AlgHom.id_apply]) fun _ ↦ rfl,
      AdicCompletion.mapₐ_id, AlgHom.id_apply]

/-- For `f` over `F` and `f'` over `G`, the extension of `f' ∘ f` is the composite of the
extensions of `f` and `f'`. -/
theorem adicCompletionTwistMap_comp (hGI : I'.map G ≤ I'') (A'' : CommAlgCat.{w} R'')
    (f' : A' →+* A'') (hf' : f'.comp (algebraMap R' A') = (algebraMap R'' A'').comp G) :
    adicCompletionTwistMap (I := I) (F := G.comp F)
        (by rw [← Ideal.map_map]; exact (Ideal.map_mono hIF).trans hGI) A A'' (f'.comp f)
        (by rw [RingHom.comp_assoc, hf, ← RingHom.comp_assoc, hf', RingHom.comp_assoc]) =
      (adicCompletionTwistMap hGI A' A'' f' hf').comp (adicCompletionTwistMap hIF A A' f hf) :=
  RingHom.ext fun z ↦ by
    rw [RingHom.comp_apply, adicCompletionTwistMap_apply, adicCompletionTwistMap_apply,
      adicCompletionTwistMap_apply, AdicCompletion.mapₐ_mapₐ]
    exact AdicCompletion.mapₐ_congr (fun _ ↦ rfl) z

end Map

variable {C : Type u₁} [Category.{v₁} C] {Θ : C ⥤ CommAlgCat.{w} R} {Θ' : C ⥤ CommAlgCat.{w} R'}
  {Θ'' : C ⥤ CommAlgCat.{w} R''}
  (s : Θ ⋙ forget₂ (CommAlgCat.{w} R) CommRingCat.{w} ⟶
    Θ' ⋙ forget₂ (CommAlgCat.{w} R') CommRingCat.{w})
  (hs : ∀ c, ((s.app c).hom : Θ.obj c →+* Θ'.obj c).comp (algebraMap R (Θ.obj c)) =
    (algebraMap R' (Θ'.obj c)).comp F)

/-- **Twists of adic completions.** For `I.map F ≤ I'`, a natural transformation `s` between the
underlying ring functors of `Θ` over `R` and `Θ'` over `R'`, lying over `F : R →+* R'`, extends to
the completions for `I` and `I'`, sending the class of `x` to the class of `s x`
(`adicCompletionTwist_app_of`). -/
noncomputable def adicCompletionTwist :
    (Θ ⋙ adicCompletion R I) ⋙ forget₂ (CommAlgCat.{w} R) CommRingCat.{w} ⟶
      (Θ' ⋙ adicCompletion R' I') ⋙ forget₂ (CommAlgCat.{w} R') CommRingCat.{w} where
  app c := CommRingCat.ofHom
    (adicCompletionTwistMap hIF (Θ.obj c) (Θ'.obj c) (s.app c).hom (hs c))
  naturality c d f := by
    have hnat (x : Θ.obj c) :
        (s.app d).hom ((Θ.map f).hom x) = (Θ'.map f).hom ((s.app c).hom x) := by
      simpa using ConcreteCategory.congr_hom (s.naturality f) x
    ext z
    refine AdicCompletion.ext_evalₐ fun n ↦ ?_
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ _ n z)
    simp only [Functor.comp_obj, Functor.comp_map, CommAlgCat.forget₂_commRingCat_map,
      CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
    rw [adicCompletionTwistMap_apply, adicCompletionTwistMap_apply]
    simp [← hy, hnat]

/-- The components of `adicCompletionTwist` are the maps `adicCompletionTwistMap`. -/
theorem adicCompletionTwist_app_hom (c : C) :
    ((adicCompletionTwist hIF s hs).app c).hom =
      adicCompletionTwistMap hIF (Θ.obj c) (Θ'.obj c) (s.app c).hom (hs c) :=
  (rfl)

/-- The components of `adicCompletionTwist` lie over `F`. -/
theorem adicCompletionTwist_app_comp_algebraMap (c : C) :
    ((adicCompletionTwist hIF s hs).app c).hom.comp
        (algebraMap R ((adicCompletion R I).obj (Θ.obj c))) =
      (algebraMap R' ((adicCompletion R' I').obj (Θ'.obj c))).comp F := by
  rw [adicCompletionTwist_app_hom, adicCompletionTwistMap_comp_algebraMap]

/-- `adicCompletionTwist` sends the class of `x` to the class of `s x`. -/
@[simp]
theorem adicCompletionTwist_app_of (c : C) (x : Θ.obj c) :
    dsimp% only [Functor.comp_obj, adicCompletion_obj, forget₂_commRingCat_obj]
      (((adicCompletionTwist hIF s hs).app c).hom
          (AdicCompletion.of (I.map (algebraMap R (Θ.obj c))) _ x) =
        AdicCompletion.of (I'.map (algebraMap R' (Θ'.obj c))) (Θ'.obj c) ((s.app c).hom x)) := by
  rw [adicCompletionTwist_app_hom, adicCompletionTwistMap_of]

/-- `adicCompletionTwist` sends the image of `r : R` to the image of `F r`. -/
@[simp]
theorem adicCompletionTwist_app_algebraMap (c : C) (r : R) :
    dsimp% only [Functor.comp_obj, adicCompletion_obj, forget₂_commRingCat_obj]
      (((adicCompletionTwist hIF s hs).app c).hom
          (algebraMap R ((adicCompletion R I).obj (Θ.obj c)) r) =
        algebraMap R' ((adicCompletion R' I').obj (Θ'.obj c)) (F r)) := by
  rw [adicCompletionTwist_app_hom, adicCompletionTwistMap_algebraMap]

/-- The identity transformation, over the identity of `R`, extends to the identity. -/
@[simp]
theorem adicCompletionTwist_id :
    adicCompletionTwist (Ideal.map_id I).le (𝟙 (Θ ⋙ forget₂ (CommAlgCat.{w} R) CommRingCat.{w}))
      (fun c ↦ by rw [NatTrans.id_app, CommRingCat.hom_id, RingHom.id_comp, RingHom.comp_id]) =
        𝟙 _ :=
  NatTrans.ext <| funext fun c ↦ CommRingCat.hom_ext <| by
    simp only [adicCompletionTwist_app_hom, NatTrans.id_app, CommRingCat.hom_id]
    -- The component `((𝟙 _).app c).hom` also occurs in the proof argument of
    -- `adicCompletionTwistMap`, where `simp` does not rewrite it; it is `RingHom.id` by `rfl`.
    exact adicCompletionTwistMap_id (Θ.obj c)

/-- For `s` over `F` and `t` over `G`, the extension of `s ≫ t` is the composite of the
extensions of `s` and `t`. -/
theorem adicCompletionTwist_comp (hGI : I'.map G ≤ I'')
    (t : Θ' ⋙ forget₂ (CommAlgCat.{w} R') CommRingCat.{w} ⟶
      Θ'' ⋙ forget₂ (CommAlgCat.{w} R'') CommRingCat.{w})
    (ht : ∀ c, ((t.app c).hom : Θ'.obj c →+* Θ''.obj c).comp (algebraMap R' (Θ'.obj c)) =
      (algebraMap R'' (Θ''.obj c)).comp G) :
    adicCompletionTwist (I := I) (F := G.comp F)
        (by rw [← Ideal.map_map]; exact (Ideal.map_mono hIF).trans hGI) (s ≫ t)
        (fun c ↦ by rw [NatTrans.comp_app, CommRingCat.hom_comp, RingHom.comp_assoc, hs,
          ← RingHom.comp_assoc, ht, RingHom.comp_assoc]) =
      adicCompletionTwist hIF s hs ≫ adicCompletionTwist hGI t ht :=
  NatTrans.ext <| funext fun c ↦ CommRingCat.hom_ext <| by
    simp only [NatTrans.comp_app, CommRingCat.hom_comp, adicCompletionTwist_app_hom]
    -- As in `adicCompletionTwist_id`, `simp` leaves the component `((s ≫ t).app c).hom` in the
    -- proof argument of `adicCompletionTwistMap`; it is `(t.app c).hom.comp (s.app c).hom`
    -- by `rfl`.
    exact adicCompletionTwistMap_comp hIF (Θ.obj c) (Θ'.obj c) _ (hs c) hGI (Θ''.obj c) _ (ht c)

end AdicCompletionTwist

end CommAlgCat
