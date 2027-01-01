/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.ThickClosure.Basic
public import TauCeti.CategoryTheory.Center.Decomposition
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Projection
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Idempotents
import TauCeti.Algebra.Coalgebra.Comodule.Finite.MatrixCoefficient

/-!
# The weight functors of a central diagonalizable subgroup

Let `C` be a coalgebra over a commutative ring `R`, and let `π : C → R[X]` be a morphism of
coalgebras whose two corestrictions of the comultiplication of `C` agree. For instance `C` is the
coordinate ring of an affine group `G`, and `π` is the coordinate map of a homomorphism from the
diagonalizable group `D(X)` to the center of `G`. Then the projection of a `C`-comodule `V` onto its
vectors of weight `x : X` is an endomorphism of the comodule `V`. So these projections are
idempotents in the center of the category of finitely generated comodules.

The images of this idempotent form the functor `V ↦ V_x`. Since `V_x` is a direct summand of the
comodule `V`, naturally in `V`, the functor preserves exact sequences, and also linearly split ones,
and the matrix coefficients of `V_x` are matrix coefficients of `V`. The comodule `V` is the direct
sum of finitely many of the `V_x`. No flatness of `C` is needed. If `C` is flat, the weight spaces
of all comodules, finitely generated or not, are subcomodules:
`TauCeti.DiagonalizableGroup.weightSubcomodule`.

## Main definitions

* `TauCeti.DiagonalizableGroup.centralWeightProj`: the projections onto the vectors of weight `x`,
  as an element of the center of the category of finitely generated comodules.
* `TauCeti.DiagonalizableGroup.weightFunctor`: the functor `V ↦ V_x`.
* `TauCeti.DiagonalizableGroup.weightFunctorι`, `TauCeti.DiagonalizableGroup.weightFunctorπ`: the
  inclusions `V_x → V` and the projections `V → V_x`.

## Main results

* `TauCeti.DiagonalizableGroup.range_weightFunctorι_app`: the image of `V_x → V` is the weight
  space. The inclusion is an isomorphism if `V` has only the weight `x`
  (`TauCeti.DiagonalizableGroup.isIso_weightFunctorι_app`).
* `TauCeti.DiagonalizableGroup.exact_weightFunctor_map`,
  `TauCeti.FGComoduleCat.IsLinearlySplitExact.weightFunctor`: exactness.
* `TauCeti.DiagonalizableGroup.matrixCoefficientSubmodule_weightFunctor_obj_le`: the matrix
  coefficients of `V_x` are matrix coefficients of `V`.
* `TauCeti.DiagonalizableGroup.exists_iso_biproduct_weightFunctor`: `V` is the direct sum of
  finitely many `V_x`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), Part I, §2.11.
-/

public section

open CategoryTheory Limits
open scoped TensorProduct

namespace TauCeti.DiagonalizableGroup

open FGComoduleCat

universe u v w x

variable {R : Type u} [CommRing R] {C : Type v} [AddCommGroup C] [Module R C] [Coalgebra R C]
  {X : Type x}

variable (π : C →ₗc[R] MonoidAlgebra R X)
  (hπ : ∀ c : C, TensorProduct.map LinearMap.id π.toLinearMap (Coalgebra.comul c) =
    TensorProduct.comm R (MonoidAlgebra R X) C
      (TensorProduct.map π.toLinearMap LinearMap.id (Coalgebra.comul c))) (x : X)

include hπ in
/-- The two contractions of the comultiplication with the coefficient of `π` at `x` agree. -/
private theorem lid_rTensor_comp_comul_monoidCoeff :
    (TensorProduct.lid R C).toLinearMap ∘ₗ
        (Comodule.monoidCoeff R X x ∘ₗ π.toLinearMap).rTensor C ∘ₗ Coalgebra.comul =
      LinearMap.tensorComponent (M := C) (Comodule.monoidCoeff R X x ∘ₗ π.toLinearMap) ∘ₗ
        Coalgebra.comul := by
  have h (t : C ⊗[R] C) : LinearMap.tensorComponent (Comodule.monoidCoeff R X x)
      (TensorProduct.comm R (MonoidAlgebra R X) C (TensorProduct.map π.toLinearMap .id t)) =
        TensorProduct.lid R C ((Comodule.monoidCoeff R X x ∘ₗ π.toLinearMap).rTensor C t) := by
    induction t using TensorProduct.inductionOn with
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul c d => simp
  refine LinearMap.ext fun c ↦ ((h _).symm.trans (congrArg _ (hπ c).symm)).trans ?_
  exact LinearMap.tensorComponent_map _ _ _ _

/-- **The projections onto the vectors of weight `x`**, as an element of the center of the category
of finitely generated comodules. They commute with the coaction because `π` restricts the
comultiplication symmetrically. -/
noncomputable def centralWeightProj : CatCenter (FGComoduleCat.{u, v, w} R C) :=
  .of
    { app V := ofHom
        { toLinearMap :=
            Comodule.convolutionAction (π.convPrecomp (.toConv (Comodule.monoidCoeff R X x)))
          map_coact := by
            have h : Comodule.convolutionAction (M := V)
                (π.convPrecomp (.toConv (Comodule.monoidCoeff R X x))) =
                  Comodule.coactComponent (Comodule.monoidCoeff R X x ∘ₗ π.toLinearMap) :=
              LinearMap.ext fun v ↦ by
                simp [Comodule.convolutionAction_apply, Comodule.coactComponent_apply]
            rw [h]
            exact (LinearMap.coactComponentEndOfCentral _
              (lid_rTensor_comp_comul_monoidCoeff π hπ x)).map_coact }
      naturality _ _ f := ConcreteCategory.hom_ext _ _ fun v ↦
        (f.hom.map_convolutionAction
          (π.convPrecomp (.toConv (Comodule.monoidCoeff R X x))) v).symm }

variable {π hπ x} {V W Z : FGComoduleCat.{u, v, w} R C}

/-- The projection onto the vectors of weight `x` is the action of the coefficient at `x`. -/
@[simp]
theorem centralWeightProj_app_apply (v : V) : (centralWeightProj π hπ x).app V v =
    Comodule.convolutionAction (π.convPrecomp (.toConv (Comodule.monoidCoeff R X x))) v :=
  (rfl)

variable (π hπ) in
/-- The projections onto the vectors of the different weights are orthogonal idempotents. -/
theorem orthogonalIdempotents_centralWeightProj :
    OrthogonalIdempotents (centralWeightProj.{u, v, w} π hπ) where
  idem x := CatCenter.ext _ _ fun V ↦ ConcreteCategory.hom_ext _ _ fun v ↦ by
    rw [CatCenter.mul_app, ConcreteCategory.comp_apply, centralWeightProj_app_apply,
      centralWeightProj_app_apply]
    exact convolutionAction_convPrecomp_monoidCoeff_of_mem
      (convolutionAction_convPrecomp_monoidCoeff_mem_weightSpace π x v)
  ortho x y hxy := CatCenter.ext _ _ fun V ↦ ConcreteCategory.hom_ext _ _ fun v ↦ by
    rw [CatCenter.mul_app, ConcreteCategory.comp_apply, centralWeightProj_app_apply,
      centralWeightProj_app_apply]
    exact convolutionAction_convPrecomp_monoidCoeff_of_mem_of_ne hxy.symm
      (convolutionAction_convPrecomp_monoidCoeff_mem_weightSpace π x v)

variable (π hπ x) in
/-- **The weight functor** of `x`, which sends a finitely generated comodule `V` to its direct
summand `V_x` of vectors of weight `x`. -/
noncomputable def weightFunctor : FGComoduleCat.{u, v, w} R C ⥤ FGComoduleCat.{u, v, w} R C :=
  CatCenter.imageFunctor ((orthogonalIdempotents_centralWeightProj π hπ).idem x) ⋙
    ObjectProperty.ι _

variable (π hπ x) in
/-- The inclusions `V_x → V`, as a natural transformation. -/
noncomputable def weightFunctorι : weightFunctor.{u, v, w} π hπ x ⟶ 𝟭 _ where
  app V := CatCenter.imageι ((orthogonalIdempotents_centralWeightProj π hπ).idem x) V
  naturality _ _ f := CatCenter.imageFunctor_map_hom_imageι _ f

variable (π hπ x) in
/-- The projections `V → V_x`, as a natural transformation. -/
noncomputable def weightFunctorπ : 𝟭 _ ⟶ weightFunctor.{u, v, w} π hπ x where
  app V := CatCenter.imageπ ((orthogonalIdempotents_centralWeightProj π hπ).idem x) V
  naturality _ _ f := (CatCenter.imageπ_imageFunctor_map_hom _ f).symm

/-- The composite `V_x → V → V_x` is the identity. -/
@[reassoc (attr := simp)]
theorem weightFunctorι_app_weightFunctorπ_app (V : FGComoduleCat.{u, v, w} R C) :
    (weightFunctorι π hπ x).app V ≫ (weightFunctorπ π hπ x).app V = 𝟙 _ :=
  CatCenter.imageι_imageπ _ V

/-- The composite `V → V_x → V` is the projection onto the vectors of weight `x`. -/
@[reassoc (attr := simp)]
theorem weightFunctorπ_app_weightFunctorι_app (V : FGComoduleCat.{u, v, w} R C) :
    (weightFunctorπ π hπ x).app V ≫ (weightFunctorι π hπ x).app V =
      (centralWeightProj π hπ x).app V :=
  CatCenter.imageπ_imageι _ V

/-- The composite `V → V_x → V` is the action of the coefficient at `x`. -/
theorem weightFunctorι_app_weightFunctorπ_app_apply (v : V) :
    (weightFunctorι π hπ x).app V ((weightFunctorπ π hπ x).app V v) =
      Comodule.convolutionAction (π.convPrecomp (.toConv (Comodule.monoidCoeff R X x))) v :=
  (ConcreteCategory.congr_hom (weightFunctorπ_app_weightFunctorι_app V) v).trans
    (centralWeightProj_app_apply v)

/-- The inclusion `V_x → V` is injective. -/
theorem weightFunctorι_app_injective : Function.Injective ((weightFunctorι π hπ x).app V) :=
  Function.LeftInverse.injective (g := (weightFunctorπ π hπ x).app V) fun v ↦
    ConcreteCategory.congr_hom (weightFunctorι_app_weightFunctorπ_app V) v

/-- The image of `V_x → V` is the weight space of `x`. -/
@[simp]
theorem range_weightFunctorι_app :
    (Set.range ((weightFunctorι π hπ x).app V) : Set V) = weightSpace V π x := by
  refine Set.Subset.antisymm ?_ fun v hv ↦
    ⟨_, (weightFunctorι_app_weightFunctorπ_app_apply v).trans
      (convolutionAction_convPrecomp_monoidCoeff_of_mem hv)⟩
  rintro _ ⟨v, rfl⟩
  have hv : (weightFunctorπ π hπ x).app V ((weightFunctorι π hπ x).app V v) = v :=
    ConcreteCategory.congr_hom (weightFunctorι_app_weightFunctorπ_app V) v
  rw [← hv, weightFunctorι_app_weightFunctorπ_app_apply]
  exact convolutionAction_convPrecomp_monoidCoeff_mem_weightSpace π x _

/-- The values of the functor of weight `x` are homogeneous of weight `x`. -/
@[simp]
theorem weightSpace_weightFunctor_obj_eq_top (V : FGComoduleCat.{u, v, w} R C) :
    weightSpace ((weightFunctor π hπ x).obj V) π x = ⊤ := by
  rw [← range_convolutionAction_convPrecomp_monoidCoeff, LinearMap.range_eq_top]
  exact fun v ↦ ⟨v, (centralWeightProj_app_apply v).symm.trans <| ConcreteCategory.congr_hom
    (CatCenter.app_image ((orthogonalIdempotents_centralWeightProj π hπ).idem x) V) v⟩

/-- The inclusion `V_x → V` is an isomorphism if `V` has only the weight `x`. -/
theorem isIso_weightFunctorι_app (hV : weightSpace V π x = ⊤) :
    IsIso ((weightFunctorι π hπ x).app V) :=
  (CatCenter.isIso_imageι_iff _).mpr <| CatCenter.isIdentityOn_iff.mpr <|
    ConcreteCategory.hom_ext _ _ fun v ↦ (centralWeightProj_app_apply v).trans
      (convolutionAction_convPrecomp_monoidCoeff_of_mem (hV ▸ Submodule.mem_top))

/-- The comodules `V_x` are projective if `V` is. -/
theorem isProjective_weightFunctor_obj (hV : isProjective R C V) :
    isProjective R C ((weightFunctor π hπ x).obj V) :=
  (isProjective R C).prop_of_retract ⟨_, _, weightFunctorι_app_weightFunctorπ_app V⟩ hV

/-- The functor `V ↦ V_x` is additive. -/
instance : (weightFunctor.{u, v, w} π hπ x).Additive :=
  inferInstanceAs (CatCenter.imageFunctor _ ⋙ ObjectProperty.ι _).Additive

/-- The matrix coefficients of `V_x` are matrix coefficients of `V`. -/
theorem matrixCoefficientSubmodule_weightFunctor_obj_le (V : FGComoduleCat.{u, v, w} R C) :
    Comodule.matrixCoefficientSubmodule (R := R) (C := C) (M := (weightFunctor π hπ x).obj V) ≤
      Comodule.matrixCoefficientSubmodule (R := R) (C := C) (M := V) :=
  have : IsSplitEpi ((weightFunctorπ π hπ x).app V) :=
    .mk' ⟨_, weightFunctorι_app_weightFunctorπ_app V⟩
  matrixCoefficientSubmodule_le_of_epi ((weightFunctorπ π hπ x).app V)

/-- The functor `V ↦ V_x` preserves exact sequences. -/
theorem exact_weightFunctor_map {f : V ⟶ W} {g : W ⟶ Z} (h : Function.Exact f g) :
    Function.Exact ((weightFunctor π hπ x).map f) ((weightFunctor π hπ x).map g) := by
  have hι {V W : FGComoduleCat.{u, v, w} R C} (f : V ⟶ W) (v : (weightFunctor π hπ x).obj V) :
      (weightFunctorι π hπ x).app W ((weightFunctor π hπ x).map f v) =
        f ((weightFunctorι π hπ x).app V v) :=
    ConcreteCategory.congr_hom ((weightFunctorι π hπ x).naturality f) v
  refine fun w ↦ ⟨fun hw ↦ ?_, ?_⟩
  · obtain ⟨v, hv⟩ := (h _).mp ((hι g w).symm.trans ((congrArg _ hw).trans (map_zero _)))
    refine ⟨(weightFunctorπ π hπ x).app V v, ?_⟩
    refine (ConcreteCategory.congr_hom ((weightFunctorπ π hπ x).naturality f) v).symm.trans ?_
    exact (congrArg ((weightFunctorπ π hπ x).app W) hv).trans
      (ConcreteCategory.congr_hom (weightFunctorι_app_weightFunctorπ_app W) w)
  · rintro ⟨v, rfl⟩
    refine weightFunctorι_app_injective ?_
    rw [hι, hι]
    exact (h.apply_apply_eq_zero _).trans (map_zero _).symm

/-- The functor `V ↦ V_x` preserves linearly split exact sequences. -/
theorem _root_.TauCeti.FGComoduleCat.IsLinearlySplitExact.weightFunctor {f : V ⟶ W} {g : W ⟶ Z}
    (h : IsLinearlySplitExact f g) :
    IsLinearlySplitExact ((weightFunctor π hπ x).map f) ((weightFunctor π hπ x).map g) := by
  obtain ⟨r, hr⟩ := h.exists_retraction
  obtain ⟨s, hs⟩ := h.exists_section
  -- The inclusions and projections, and their naturality, as linear maps.
  let F := DiagonalizableGroup.weightFunctor.{u, v, w} π hπ x
  let ι (V : FGComoduleCat.{u, v, w} R C) : F.obj V →ₗ[R] V :=
    ((weightFunctorι π hπ x).app V).hom.toLinearMap
  let p (V : FGComoduleCat.{u, v, w} R C) : V →ₗ[R] F.obj V :=
    ((weightFunctorπ π hπ x).app V).hom.toLinearMap
  have hp (V) : p V ∘ₗ ι V = .id := by
    rw [← toLinearMap_comp, weightFunctorι_app_weightFunctorπ_app, toLinearMap_id]
  have hι : ι W ∘ₗ (F.map f).hom.toLinearMap = f.hom.toLinearMap ∘ₗ ι V := by
    rw [← toLinearMap_comp, ← toLinearMap_comp, (weightFunctorι π hπ x).naturality, Functor.id_map]
  have hg : (F.map g).hom.toLinearMap ∘ₗ p W = p Z ∘ₗ g.hom.toLinearMap := by
    rw [← toLinearMap_comp, ← toLinearMap_comp, ← (weightFunctorπ π hπ x).naturality,
      Functor.id_map]
  refine ⟨exact_weightFunctor_map h.exact, ⟨p V ∘ₗ r ∘ₗ ι W, ?_⟩, ⟨p W ∘ₗ s ∘ₗ ι Z, ?_⟩⟩
  · rw [LinearMap.comp_assoc, LinearMap.comp_assoc, hι, ← LinearMap.comp_assoc (ι V) _ r, hr,
      LinearMap.id_comp, hp]
  · rw [← LinearMap.comp_assoc, hg, LinearMap.comp_assoc, ← LinearMap.comp_assoc (ι Z) s, hs,
      LinearMap.id_comp, hp]

variable (π hπ) in
/-- **A finitely generated comodule is the direct sum of finitely many of the comodules `V_x`**. -/
theorem exists_iso_biproduct_weightFunctor (V : FGComoduleCat.{u, v, w} R C) :
    ∃ T : Finset X, Nonempty (V ≅ ⨁ fun x : T ↦ (weightFunctor π hπ (x : X)).obj V) := by
  classical
  obtain ⟨T, -, hT⟩ := π.exists_finset_le_range_convolutionAction_weightSum (V := V) Unit
    (Module.Finite.fg_top (R := R) (M := V))
  have hv (v : V) : ∑ x : T, Comodule.convolutionAction
      (π.convPrecomp (.toConv (Comodule.monoidCoeff R X (x : X)))) v = v := by
    obtain ⟨w, hw⟩ := hT (Submodule.mem_top (x := v))
    rw [T.sum_coe_sort fun x ↦ Comodule.convolutionAction
        (π.convPrecomp (.toConv (Comodule.monoidCoeff R X x))) v,
      ← LinearMap.sum_apply, ← map_sum, ← π.weightSum_eq_sum, ← hw, ← mul_apply_eq_comp,
      ← map_mul, π.isIdempotentElem_weightSum T]
  let b : Bicone fun x : T ↦ (weightFunctor π hπ (x : X)).obj V :=
    CatCenter.imageBicone ((orthogonalIdempotents_centralWeightProj π hπ).embedding
      (Function.Embedding.subtype (· ∈ T))) V
  have hb : ∑ x : T, b.π x ≫ b.ι x = 𝟙 b.pt := by
    refine ConcreteCategory.hom_ext _ _ fun v ↦ (sum_apply _ _ v).trans (.trans ?_ (hv v))
    exact Finset.sum_congr rfl fun x _ ↦ weightFunctorι_app_weightFunctorπ_app_apply v
  exact ⟨T, ⟨biproduct.uniqueUpToIso _ (isBilimitOfTotal b hb)⟩⟩

end TauCeti.DiagonalizableGroup
