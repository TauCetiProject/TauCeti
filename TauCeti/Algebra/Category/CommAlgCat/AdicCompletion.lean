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
`A ↦ (S ⊗[R] A)^∧` (`CommAlgCat.completedExtendScalars`) is left adjoint to restriction of scalars
`CommAlgCat.AdicCompleteAlg.restrictScalars` (`CommAlgCat.completedExtendRestrictScalarsAdj`), and
when `I = Ideal.span {a}` and `S` is flat over `R`, it preserves `IsSMulRegular _ a`
(`CommAlgCat.completedExtendScalars_isSMulRegular`).

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), files
`src/Lib/PadicComparison/Completion.lean` (`New.Variety.algCompletion`,
`New.Variety.algCompletion.of`) and `src/Lib/PadicComparison/Crystalline/ComparisonMap.lean`
(`New.Variety.crysBaseChange`, `New.Variety.toCrysBaseChange`, `New.Variety.crysBaseChangeAdj`).
-/

public section

open CategoryTheory
open scoped TensorProduct

universe u v w

namespace CommAlgCat

section AdicCompletionFunctor

variable (R : Type u) [CommRing R] (I : Ideal R)

/-- The `I`-adic completion endofunctor on `CommAlgCat R`, sending `A` to
`AdicCompletion (I.map (algebraMap R A)) A`. -/
noncomputable abbrev adicCompletion : CommAlgCat.{w} R ⥤ CommAlgCat.{w} R where
  obj A := of R (AdicCompletion (I.map (algebraMap R A)) A)
  map {A B} f := ofHom <| AdicCompletion.mapₐ f.hom <| by
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    rw [Ideal.mem_comap, Ideal.mem_comap, AlgHom.commutes]
    exact Ideal.mem_map_of_mem _ hr
  map_id _ := hom_ext (AdicCompletion.mapₐ_id _)
  map_comp _ _ := hom_ext (AdicCompletion.mapₐ_comp _ _ _ _).symm

/-- The canonical natural transformation `A ⟶ AdicCompletion (I.map (algebraMap R A)) A`. -/
noncomputable def adicCompletionOf : 𝟭 (CommAlgCat.{w} R) ⟶ adicCompletion.{u, w} R I where
  app A := ofHom (IsScalarTower.toAlgHom R A (AdicCompletion (I.map (algebraMap R A)) A))
  naturality _ _ f := hom_ext <| AlgHom.ext fun x ↦ (AdicCompletion.mapₐ_of f.hom _ x).symm

/-- `adicCompletionOf` evaluates to `AdicCompletion.of`. -/
lemma adicCompletionOf_app_hom (A : CommAlgCat.{w} R) (x : A) :
    ((adicCompletionOf.{u, w} R I).app A).hom x =
      AdicCompletion.of (I.map (algebraMap R A)) A x :=
  (rfl)

/-- For a finitely generated ideal `I : Ideal R`, the `I`-adic completion of `A` is complete for the
extended ideal `I.map (algebraMap R A^∧)`. -/
lemma isAdicComplete_adicCompletion (hI : I.FG) (A : CommAlgCat.{w} R) :
    IsAdicComplete (I.map (algebraMap R ((adicCompletion.{u, w} R I).obj A)))
      ((adicCompletion.{u, w} R I).obj A) := by
  let I_A : Ideal A := I.map (algebraMap R A)
  have hbase : IsAdicComplete I_A (AdicCompletion I_A A) := AdicCompletion.isAdicComplete (hI.map _)
  have hmap : I.map (algebraMap R (AdicCompletion I_A A)) =
      I_A.map (algebraMap A (AdicCompletion I_A A)) := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  have hsmul (n : ℕ) (x : AdicCompletion I_A A) :
      x ∈ ((I_A.map (algebraMap A (AdicCompletion I_A A))) ^ n • ⊤ :
          Submodule (AdicCompletion I_A A) (AdicCompletion I_A A)) ↔
        x ∈ (I_A ^ n • ⊤ : Submodule A (AdicCompletion I_A A)) := by
    rw [← Ideal.map_pow, ← Submodule.restrictScalars_mem A, Ideal.smul_restrictScalars,
      Submodule.restrictScalars_top]
  rw [hmap]
  exact
    { toIsHausdorff := ⟨fun x hx ↦ hbase.toIsHausdorff.haus' x fun n ↦
        SModEq.zero.mpr ((hsmul n x).mp (SModEq.zero.mp (hx n)))⟩
      toIsPrecomplete := ⟨fun f hf ↦ by
        obtain ⟨L, hL⟩ := hbase.toIsPrecomplete.prec' f fun {m n} hmn ↦
          SModEq.sub_mem.mpr ((hsmul m _).mp (SModEq.sub_mem.mp (hf hmn)))
        exact ⟨L, fun n ↦ SModEq.sub_mem.mpr ((hsmul n _).mpr (SModEq.sub_mem.mp (hL n)))⟩⟩ }

/-- Universal property of `I`-adic completion: for finitely generated `I` and `I`-adically complete
`B`, precomposition with `A ⟶ A^∧` gives `(A^∧ ⟶ B) ≃ (A ⟶ B)`. -/
noncomputable def adicCompletionHomEquiv (hI : I.FG) (A B : CommAlgCat.{w} R)
    [IsAdicComplete (I.map (algebraMap R B)) B] :
    ((adicCompletion.{u, w} R I).obj A ⟶ B) ≃ (A ⟶ B) where
  toFun g := (adicCompletionOf.{u, w} R I).app A ≫ g
  invFun f :=
    let e : B ≃ₐ[R] AdicCompletion (I.map (algebraMap R B)) B :=
      AlgEquiv.ofBijective (IsScalarTower.toAlgHom R B _)
        ⟨AdicCompletion.of_injective _ B, AdicCompletion.of_surjective _ B⟩
    (adicCompletion.{u, w} R I).map f ≫ ofHom e.symm.toAlgHom
  left_inv g := by
    apply hom_ext; apply AlgHom.toRingHom_injective
    refine AdicCompletion.ringHom_ext (J := I.map (algebraMap R B))
      (hI.map (algebraMap R A)) ?_ ?_ ?_
    · rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq, Ideal.map_le_iff_le_comap]
      exact fun r hr ↦ by
        simpa only [Ideal.mem_comap, RingHom.coe_coe, AlgHom.commutes] using
          Ideal.mem_map_of_mem _ hr
    · rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq, Ideal.map_le_iff_le_comap]
      exact fun r hr ↦ by
        simpa only [Ideal.mem_comap, RingHom.coe_coe, AlgHom.commutes] using
          Ideal.mem_map_of_mem _ hr
    · ext x
      simp only [RingHom.comp_apply, RingHom.coe_coe, hom_comp, AlgHom.comp_apply,
        AdicCompletion.algebraMap_apply, hom_ofHom, AlgEquiv.coe_toAlgHom]
      rw [AdicCompletion.mapₐ_of, AlgHom.comp_apply, adicCompletionOf_app_hom]
      exact AlgEquiv.symm_apply_apply _ _
  right_inv f := hom_ext <| AlgHom.ext fun x ↦ by
    simp only [hom_comp, AlgHom.comp_apply, hom_ofHom, AlgEquiv.coe_toAlgHom]
    rw [adicCompletionOf_app_hom, AdicCompletion.mapₐ_of]
    exact AlgEquiv.symm_apply_apply _ _

@[simp]
lemma adicCompletionHomEquiv_apply (hI : I.FG) (A B : CommAlgCat.{w} R)
    [IsAdicComplete (I.map (algebraMap R B)) B] (g : (adicCompletion.{u, w} R I).obj A ⟶ B) :
    adicCompletionHomEquiv R I hI A B g = (adicCompletionOf.{u, w} R I).app A ≫ g :=
  (rfl)

/-- The full subcategory of `CommAlgCat R` consisting of `I`-adically complete `R`-algebras. -/
abbrev AdicCompleteAlg : Type (max u (w + 1)) :=
  ObjectProperty.FullSubcategory
    (fun A : CommAlgCat.{w} R ↦ IsAdicComplete (I.map (algebraMap R A)) A)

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
        have : IsAdicComplete (I.map (algebraMap R B.obj)) B.obj := B.property
        { toFun := fun f ↦ adicCompletionHomEquiv R I hI A B.obj f.hom
          invFun := fun f ↦ ObjectProperty.homMk ((adicCompletionHomEquiv R I hI A B.obj).symm f)
          left_inv := fun _ ↦ InducedCategory.hom_ext (Equiv.symm_apply_apply _ _)
          right_inv := fun _ ↦ Equiv.apply_symm_apply _ _ }
      homEquiv_naturality_left_symm := fun {A A' B} f g ↦ by
        have : IsAdicComplete (I.map (algebraMap R B.obj)) B.obj := B.property
        have hmap : ((adicCompletionToComplete.{u, w} R I hI).map f).hom =
            (adicCompletion.{u, w} R I).map f := rfl
        apply InducedCategory.hom_ext
        apply (adicCompletionHomEquiv R I hI A B.obj).injective
        dsimp only [Equiv.coe_fn_symm_mk]
        rw [ObjectProperty.homMk_hom, Equiv.apply_symm_apply, adicCompletionHomEquiv_apply,
          ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom, hmap,
          ← (adicCompletionOf.{u, w} R I).naturality_assoc f,
          ← adicCompletionHomEquiv_apply R I hI A' B.obj, Equiv.apply_symm_apply]
        rfl
      homEquiv_naturality_right := fun _ _ ↦ rfl }

end AdicCompletionFunctor

section CompletedBaseChange

variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S] (I : Ideal R)

/-- Restriction of scalars along `R → S` carries `I.map (algebraMap R S)`-adically complete
`S`-algebras to `I`-adically complete `R`-algebras. -/
noncomputable abbrev AdicCompleteAlg.restrictScalars :
    AdicCompleteAlg.{v, w} S (I.map (algebraMap R S)) ⥤ AdicCompleteAlg.{u, w} R I :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ CommAlgCat.restrictScalars (algebraMap R S))
    fun B ↦ by
      have hmap : I.map (algebraMap R ((CommAlgCat.restrictScalars (algebraMap R S)).obj B.obj)) =
          (I.map (algebraMap R S)).map (algebraMap S B.obj) := by rw [Ideal.map_map]; rfl
      simpa only [Functor.comp_obj, ObjectProperty.ι_obj, hmap] using B.property

/-- Completed base change `A ↦ (S ⊗[R] A)^∧` on adically complete algebras. -/
noncomputable abbrev completedExtendScalars (hI : I.FG) :
    AdicCompleteAlg.{u, max v w} R I ⥤
      AdicCompleteAlg.{v, max v w} S (I.map (algebraMap R S)) :=
  ObjectProperty.ι _ ⋙ extendScalars.{u, v, max v w} R S ⋙
    adicCompletionToComplete.{v, max v w} S (I.map (algebraMap R S)) (hI.map _)

/-- Completed base change is left adjoint to restriction of scalars on adically complete
commutative algebras. -/
noncomputable def completedExtendRestrictScalarsAdj (hI : I.FG) :
    completedExtendScalars.{u, v, w} R S I hI ⊣
      AdicCompleteAlg.restrictScalars.{u, v, max v w} R S I :=
  let adj := (extendRestrictScalarsAdj.{u, v, max v w} R S).comp
    (adicCompletionAdj.{v, max v w} S (I.map (algebraMap R S)) (hI.map _))
  Adjunction.mkOfHomEquiv
    { homEquiv := fun A B ↦
        { toFun := fun f ↦ ObjectProperty.homMk (adj.homEquiv A.obj B f)
          invFun := fun f ↦ (adj.homEquiv A.obj B).symm f.hom
          left_inv := fun _ ↦ Equiv.symm_apply_apply _ _
          right_inv := fun _ ↦ InducedCategory.hom_ext (Equiv.apply_symm_apply _ _) }
      homEquiv_naturality_left_symm := fun f g ↦ adj.homEquiv_naturality_left_symm f.hom g.hom
      homEquiv_naturality_right := fun f g ↦
        InducedCategory.hom_ext (adj.homEquiv_naturality_right f g) }

/-- Over a flat `R`-algebra `S`, completed base change for a principal ideal `(a)` preserves
`a`-torsion-freeness. -/
lemma completedExtendScalars_isSMulRegular [Module.Flat R S] (a : R)
    (hI : (Ideal.span {a}).FG := ⟨{a}, by rw [Finset.coe_singleton]⟩)
    (A : AdicCompleteAlg.{u, max v w} R (Ideal.span {a})) (hA : IsSMulRegular A.obj a) :
    IsSMulRegular
      ((completedExtendScalars.{u, v, w} R S (Ideal.span {a}) hI).obj A).obj
      (algebraMap R S a) := by
  let a' : S ⊗[R] A.obj := algebraMap S (S ⊗[R] A.obj) (algebraMap R S a)
  have hspan : ((Ideal.span {a}).map (algebraMap R S)).map
      (algebraMap S (S ⊗[R] A.obj)) = Ideal.span {a'} := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton]
  have hten : IsSMulRegular (S ⊗[R] A.obj) a' := fun x y hxy ↦ hA.lTensor S <| by
    simpa only [a', Algebra.smul_def, IsScalarTower.algebraMap_apply R S (S ⊗[R] A.obj),
      Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul] using hxy
  have hcpl : IsSMulRegular (AdicCompletion (Ideal.span {a'}) (S ⊗[R] A.obj)) a' :=
    hten.adicCompletion
  have hgoal : IsSMulRegular
      (AdicCompletion (((Ideal.span {a}).map (algebraMap R S)).map
        (algebraMap S (S ⊗[R] A.obj))) (S ⊗[R] A.obj)) (algebraMap R S a) := by
    rw [hspan]
    exact fun x y hxy ↦ hcpl <| by
      simpa only [a', Algebra.smul_def, IsScalarTower.algebraMap_apply S (S ⊗[R] A.obj)
        (AdicCompletion (Ideal.span {a'}) (S ⊗[R] A.obj))] using hxy
  exact hgoal

end CompletedBaseChange

end CommAlgCat
