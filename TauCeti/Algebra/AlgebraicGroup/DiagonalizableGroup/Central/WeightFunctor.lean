/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.ThickClosure.Basic
public import TauCeti.CategoryTheory.Center.Decomposition
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Central.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Projection
import TauCeti.Algebra.Coalgebra.Comodule.Finite.MatrixCoefficient
import TauCeti.Algebra.Coalgebra.Comodule.Idempotents

/-!
# The weight functors of a central diagonalizable subgroup

Let `C` be a coalgebra over a commutative ring `R`, and let `π : C → R[X]` be a morphism of
coalgebras whose two corestrictions of the comultiplication of `C` agree. For instance `C` is the
coordinate ring of an affine group `G`, and `π` is the coordinate map of a homomorphism from the
diagonalizable group `D(X)` to the center of `G`. Then the projection of a `C`-comodule `V` onto its
vectors of weight `x : X` is an endomorphism of the comodule `V`. For fixed `x` these projections
form an idempotent in the center of the category of finitely generated comodules.

The images of this idempotent form the functor `V ↦ V_x`. Since `V_x` is a direct summand of the
comodule `V`, naturally in `V`, the functor preserves exact sequences, and also linearly split ones,
and the matrix coefficients of `V_x` are matrix coefficients of `V`. The comodule `V` is the direct
sum of finitely many of the `V_x`. No flatness of `C` is needed. For a comodule which need not be
finitely generated, the projection is `TauCeti.DiagonalizableGroup.weightProjHom`.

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
* `TauCeti.DiagonalizableGroup.exists_sum_weightFunctorπ_app_weightFunctorι_app_eq_id`,
  `TauCeti.DiagonalizableGroup.exists_iso_biproduct_weightFunctor`: `V` is the direct sum of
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

variable {R : Type u} [CommRing R] {C : Type v} [AddCommMonoid C] [Module R C] [Coalgebra R C]
  {X : Type x}

variable (π : C →ₗc[R] MonoidAlgebra R X)
  (hπ : ∀ c : C, TensorProduct.map LinearMap.id π.toLinearMap (Coalgebra.comul c) =
    TensorProduct.comm R (MonoidAlgebra R X) C
      (TensorProduct.map π.toLinearMap LinearMap.id (Coalgebra.comul c))) (x : X)

/-- **The projections onto the vectors of weight `x`**, as an element of the center of the category
of finitely generated comodules. -/
noncomputable def centralWeightProj : CatCenter (FGComoduleCat.{u, v, w} R C) :=
  .of
    { app V := ofHom (weightProjHom V π hπ x)
      -- On elements, a composite of morphisms is by definition the composite of the maps.
      naturality _ _ f := ConcreteCategory.hom_ext _ _ fun v ↦
        (weightProjHom_apply x (f v)).trans <| (f.hom.map_convolutionAction _ v).symm.trans
          (congrArg f (weightProjHom_apply x v)).symm }

variable {π hπ x} {V W Z : FGComoduleCat.{u, v, w} R C}

/-- The projection onto the vectors of weight `x` is the action of the coefficient at `x`. -/
@[simp]
theorem centralWeightProj_app_apply (v : V) : (centralWeightProj π hπ x).app V v =
    Comodule.convolutionAction (π.convPrecomp (.toConv (Comodule.monoidCoeff R X x))) v :=
  -- By definition, the component of `centralWeightProj` at `V` is `weightProjHom`.
  weightProjHom_apply x v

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

-- The next three lemmas unfold the definitions of `weightFunctorι` and `weightFunctorπ`, whose
-- components are `CatCenter.imageι` and `CatCenter.imageπ`. Later proofs use these lemmas.
/-- The composite `V_x → V → V_x` is the identity. -/
@[reassoc (attr := simp)]
theorem weightFunctorι_app_weightFunctorπ_app (V : FGComoduleCat.{u, v, w} R C) :
    (weightFunctorι π hπ x).app V ≫ (weightFunctorπ π hπ x).app V = 𝟙 _ :=
  CatCenter.imageι_imageπ _ V

/-- The composite `V_x → V → V_y` is zero for `x ≠ y`. -/
@[reassoc]
theorem weightFunctorι_app_weightFunctorπ_app_of_ne {x y : X} (hxy : x ≠ y)
    (V : FGComoduleCat.{u, v, w} R C) :
    (weightFunctorι π hπ x).app V ≫ (weightFunctorπ π hπ y).app V = 0 :=
  CatCenter.imageι_imageπ_of_ne (orthogonalIdempotents_centralWeightProj π hπ) hxy V

/-- The composite `V → V_x → V` is the projection onto the vectors of weight `x`. -/
@[reassoc (attr := simp)]
theorem weightFunctorπ_app_weightFunctorι_app (V : FGComoduleCat.{u, v, w} R C) :
    (weightFunctorπ π hπ x).app V ≫ (weightFunctorι π hπ x).app V =
      (centralWeightProj π hπ x).app V :=
  CatCenter.imageπ_imageι _ V

-- The next two lemmas and `range_weightFunctorι_app` are not `@[simp]`: their left-hand sides are
-- not in normal form, because `simp` rewrites `(𝟭 _).obj V` inside the types.
/-- The composite `V_x → V → V_x` is the identity, on elements. -/
theorem weightFunctorι_app_weightFunctorπ_app_apply (v : (weightFunctor π hπ x).obj V) :
    (weightFunctorπ π hπ x).app V ((weightFunctorι π hπ x).app V v) = v :=
  ConcreteCategory.congr_hom (weightFunctorι_app_weightFunctorπ_app V) v

/-- The composite `V → V_x → V` is the action of the coefficient at `x`. -/
theorem weightFunctorπ_app_weightFunctorι_app_apply (v : V) :
    (weightFunctorι π hπ x).app V ((weightFunctorπ π hπ x).app V v) =
      Comodule.convolutionAction (π.convPrecomp (.toConv (Comodule.monoidCoeff R X x))) v :=
  (ConcreteCategory.congr_hom (weightFunctorπ_app_weightFunctorι_app V) v).trans
    (centralWeightProj_app_apply v)

/-- The inclusion `V_x → V` is injective. -/
theorem weightFunctorι_app_injective : Function.Injective ((weightFunctorι π hπ x).app V) :=
  Function.LeftInverse.injective weightFunctorι_app_weightFunctorπ_app_apply

/-- The image of `V_x → V` is the weight space of `x`. -/
theorem range_weightFunctorι_app :
    Set.range ((weightFunctorι π hπ x).app V) = (weightSpace V π x : Set V) := by
  refine Set.Subset.antisymm ?_ fun v hv ↦
    ⟨_, (weightFunctorπ_app_weightFunctorι_app_apply v).trans
      (convolutionAction_convPrecomp_monoidCoeff_of_mem hv)⟩
  rintro _ ⟨v, rfl⟩
  rw [← weightFunctorι_app_weightFunctorπ_app_apply v, weightFunctorπ_app_weightFunctorι_app_apply]
  exact convolutionAction_convPrecomp_monoidCoeff_mem_weightSpace π x _

/-- The values of the functor of weight `x` are homogeneous of weight `x`. -/
@[simp]
theorem weightSpace_weightFunctor_obj_eq_top (V : FGComoduleCat.{u, v, w} R C) :
    weightSpace ((weightFunctor π hπ x).obj V) π x = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun v ↦ ?_
  rw [← weightFunctorι_app_weightFunctorπ_app_apply v]
  exact map_mem_weightSpace π ((weightFunctorπ π hπ x).app V).hom
    (range_weightFunctorι_app.le ⟨v, rfl⟩)

/-- The inclusion `V_x → V` is an isomorphism if `V` has only the weight `x`. -/
theorem isIso_weightFunctorι_app (hV : weightSpace V π x = ⊤) :
    IsIso ((weightFunctorι π hπ x).app V) :=
  ⟨_, weightFunctorι_app_weightFunctorπ_app V, ConcreteCategory.hom_ext _ _ fun v ↦
    (weightFunctorπ_app_weightFunctorι_app_apply v).trans
      (convolutionAction_convPrecomp_monoidCoeff_of_mem (hV ▸ Submodule.mem_top))⟩

/-- The comodules `V_x` are projective if `V` is. -/
theorem isProjective_weightFunctor_obj (hV : isProjective R C V) :
    isProjective R C ((weightFunctor π hπ x).obj V) :=
  (isProjective R C).prop_of_retract ⟨_, _, weightFunctorι_app_weightFunctorπ_app V⟩ hV

/-- The functor `V ↦ V_x` is additive. -/
instance : (weightFunctor.{u, v, w} π hπ x).Additive :=
  inferInstanceAs (CatCenter.imageFunctor _ ⋙ ObjectProperty.ι _).Additive

/-- The functor `V ↦ V_x` is linear. -/
instance : (weightFunctor.{u, v, w} π hπ x).Linear R :=
  inferInstanceAs ((CatCenter.imageFunctor _ ⋙ ObjectProperty.ι _).Linear R)

/-- The matrix coefficients of `V_x` are matrix coefficients of `V`. -/
theorem matrixCoefficientSubmodule_weightFunctor_obj_le (V : FGComoduleCat.{u, v, w} R C) :
    Comodule.matrixCoefficientSubmodule (R := R) (C := C) (M := (weightFunctor π hπ x).obj V) ≤
      Comodule.matrixCoefficientSubmodule (R := R) (C := C) (M := V) :=
  have : IsSplitEpi ((weightFunctorπ π hπ x).app V) :=
    .mk' ⟨_, weightFunctorι_app_weightFunctorπ_app V⟩
  matrixCoefficientSubmodule_le_of_epi ((weightFunctorπ π hπ x).app V)

/-- The functor `V ↦ V_x` is a retract of the identity functor. -/
private noncomputable def weightFunctorRetract :
    Retract (weightFunctor.{u, v, w} π hπ x) (𝟭 _) where
  i := weightFunctorι π hπ x
  r := weightFunctorπ π hπ x
  retract := NatTrans.ext (funext weightFunctorι_app_weightFunctorπ_app)

/-- The functor `V ↦ V_x` preserves exact sequences. -/
theorem exact_weightFunctor_map {f : V ⟶ W} {g : W ⟶ Z} (h : Function.Exact f g) :
    Function.Exact ((weightFunctor π hπ x).map f) ((weightFunctor π hπ x).map g) :=
  exact_map_of_retract weightFunctorRetract h

/-- The functor `V ↦ V_x` preserves linearly split exact sequences. -/
theorem _root_.TauCeti.FGComoduleCat.IsLinearlySplitExact.weightFunctor {f : V ⟶ W} {g : W ⟶ Z}
    (h : IsLinearlySplitExact f g) :
    IsLinearlySplitExact ((weightFunctor π hπ x).map f) ((weightFunctor π hπ x).map g) :=
  .map_of_retract weightFunctorRetract h

variable (π hπ) in
/-- The identity of a finitely generated comodule `V` is the sum of the composites `V → V_x → V` for
finitely many `x`. -/
theorem exists_sum_weightFunctorπ_app_weightFunctorι_app_eq_id (V : FGComoduleCat.{u, v, w} R C) :
    ∃ T : Finset X,
      ∑ x ∈ T, (weightFunctorπ π hπ x).app V ≫ (weightFunctorι π hπ x).app V = 𝟙 V := by
  obtain ⟨T, -, hT⟩ := π.exists_finset_le_range_convolutionAction_weightSum (V := V) Unit
    (Module.Finite.fg_top (R := R) (M := V))
  refine ⟨T, ConcreteCategory.hom_ext _ _ fun v ↦ ?_⟩
  -- The idempotent operator given by the sum of the projections fixes the vectors in its range.
  have h := (LinearMap.IsIdempotentElem.mem_range_iff
    ((π.isIdempotentElem_weightSum T).map Comodule.convolutionAction)).mp
      (hT (Submodule.mem_top (x := v)))
  rw [π.weightSum_eq_sum, map_sum, LinearMap.sum_apply] at h
  exact (sum_apply _ _ v).trans <|
    (Finset.sum_congr rfl fun x _ ↦ weightFunctorπ_app_weightFunctorι_app_apply v).trans h

variable (π hπ) in
/-- **A finitely generated comodule is the direct sum of finitely many of the comodules `V_x`**. The
inclusions and projections of the direct sum are the morphisms `V_x → V` and `V → V_x`. -/
theorem exists_iso_biproduct_weightFunctor (V : FGComoduleCat.{u, v, w} R C) :
    ∃ (T : Finset X) (e : V ≅ ⨁ fun x : T ↦ (weightFunctor π hπ (x : X)).obj V), ∀ x : T,
      e.hom ≫ biproduct.π _ x = (weightFunctorπ π hπ (x : X)).app V ∧
        biproduct.ι _ x ≫ e.inv = (weightFunctorι π hπ (x : X)).app V := by
  classical
  obtain ⟨T, hT⟩ := exists_sum_weightFunctorπ_app_weightFunctorι_app_eq_id π hπ V
  -- By definition, `(weightFunctor π hπ x).obj V` is the image of the idempotent of `x`, and the
  -- projections and inclusions of `b` are the components of `weightFunctorπ` and `weightFunctorι`.
  let b : Bicone fun x : T ↦ (weightFunctor π hπ (x : X)).obj V :=
    CatCenter.imageBicone ((orthogonalIdempotents_centralWeightProj π hπ).embedding
      (Function.Embedding.subtype (· ∈ T))) V
  have hb : ∑ x : T, b.π x ≫ b.ι x = 𝟙 b.pt := (T.sum_coe_sort _).trans hT
  exact ⟨T, biproduct.uniqueUpToIso _ (isBilimitOfTotal b hb), fun x ↦
    ⟨biproduct.lift_π _ x, biproduct.ι_desc _ x⟩⟩

end TauCeti.DiagonalizableGroup
