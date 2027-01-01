/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Central.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.ThickClosure.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Subcomodule
import TauCeti.Algebra.Coalgebra.Comodule.Finite.InternalDirectSum

/-!
# The weight functors of a central diagonalizable subgroup

Let `C` be a flat coalgebra over a commutative ring `R`, and let `π : C → R[X]` be a morphism of
coalgebras whose two corestrictions of the comultiplication of `C` agree. For instance `C` is the
coordinate ring of a flat affine group `G`, and `π` is the coordinate map of a homomorphism from the
diagonalizable group `D(X)` to the center of `G`. Then the vectors of weight `x : X` in a
`C`-comodule `V` form a subcomodule, `TauCeti.DiagonalizableGroup.weightSubcomodule`.

This file makes `V ↦ V_x` a functor on finitely generated comodules. As a module, `V_x` is a direct
summand of `V`, naturally in `V`. So the functor preserves exact sequences, and also linearly split
ones, and the matrix coefficients of `V_x` are matrix coefficients of `V`. The comodule `V` is the
direct sum of finitely many of its weight subcomodules.

## Main definitions

* `TauCeti.DiagonalizableGroup.weightFunctor`: the functor `V ↦ V_x`.
* `TauCeti.DiagonalizableGroup.weightFunctorι`: the inclusions `V_x → V`.
* `TauCeti.DiagonalizableGroup.weightFunctorProj`: the linear projections `V → V_x`.

## Main results

* `TauCeti.DiagonalizableGroup.exact_weightFunctor_map`,
  `TauCeti.DiagonalizableGroup.surjective_weightFunctor_map`,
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
  [Module.Flat R C] {X : Type x}

variable (π : C →ₗc[R] MonoidAlgebra R X)
  (hπ : ∀ c : C, TensorProduct.map LinearMap.id π.toLinearMap (Coalgebra.comul c) =
    TensorProduct.comm R (MonoidAlgebra R X) C
      (TensorProduct.map π.toLinearMap LinearMap.id (Coalgebra.comul c))) (x : X)

section
variable (V : Type*) [AddCommGroup V] [Module R V] [Comodule R C V]

/-- The weight subcomodules of a finitely generated comodule are finitely generated. -/
instance finite_weightSubcomodule [Module.Finite R V] :
    Module.Finite R (weightSubcomodule V π hπ x) :=
  (Module.Finite.equiv_iff (weightSubcomodule V π hπ x).toSubmoduleEquiv).mpr <| by
    rw [weightSubcomodule_toSubmodule]
    infer_instance

/-- The linear projection of a comodule onto a weight subcomodule, along the other ones. -/
noncomputable def weightSubcomoduleProj : V →ₗ[R] weightSubcomodule V π hπ x :=
  (Comodule.convolutionAction (π.convPrecomp (.toConv (Comodule.monoidCoeff R X x)))).codRestrict
    (weightSubcomodule V π hπ x).toSubmodule fun v ↦ mem_weightSubcomodule.mpr
      (convolutionAction_convPrecomp_monoidCoeff_mem_weightSpace π x v)

/-- The projection onto the weight subcomodule for `x` is the action of the coefficient at `x`. -/
theorem coe_weightSubcomoduleProj (v : V) : (weightSubcomoduleProj π hπ x V v : V) =
    Comodule.convolutionAction (π.convPrecomp (.toConv (Comodule.monoidCoeff R X x))) v :=
  (rfl)

/-- The projection onto a weight subcomodule is the identity there. -/
@[simp]
theorem weightSubcomoduleProj_coe (v : weightSubcomodule V π hπ x) :
    weightSubcomoduleProj π hπ x V v = v :=
  Subtype.ext <|
    convolutionAction_convPrecomp_monoidCoeff_of_mem (mem_weightSubcomodule.mp v.property)
end

section
variable {V W : Type*} [AddCommGroup V] [Module R V] [Comodule R C V]
  [AddCommGroup W] [Module R W] [Comodule R C W]

/-- The restriction of a comodule morphism to the weight subcomodules. -/
noncomputable def mapWeightSubcomodule (f : Comodule.Hom R C V W) :
    Comodule.Hom R C (weightSubcomodule V π hπ x) (weightSubcomodule W π hπ x) :=
  (f.comp (weightSubcomodule V π hπ x).subtype).codRestrict (weightSubcomodule W π hπ x) fun v ↦ by
    rw [Comodule.Hom.comp_apply, Subcomodule.subtype_apply]
    exact mem_weightSubcomodule.mpr (map_mem_weightSpace π f (mem_weightSubcomodule.mp v.property))

/-- `mapWeightSubcomodule f` is given by the values of `f`. -/
@[simp]
theorem coe_mapWeightSubcomodule (f : Comodule.Hom R C V W) (v : weightSubcomodule V π hπ x) :
    (mapWeightSubcomodule π hπ x f v : W) = f v := by
  rw [mapWeightSubcomodule, Comodule.Hom.codRestrict_apply, Comodule.Hom.comp_apply,
    Subcomodule.subtype_apply]

end

/-- **The weight functor** of `x`, which sends a finitely generated comodule to its subcomodule of
vectors of weight `x`. -/
@[expose]
noncomputable def weightFunctor : FGComoduleCat.{u, v, w} R C ⥤ FGComoduleCat.{u, v, w} R C where
  obj V := of (weightSubcomodule V π hπ x)
  map f := ofHom (mapWeightSubcomodule π hπ x f.hom)
  map_id _ := ConcreteCategory.hom_ext _ _ fun v ↦
    Subtype.ext (coe_mapWeightSubcomodule π hπ x _ v)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun v ↦ Subtype.ext <|
    (coe_mapWeightSubcomodule π hπ x _ v).trans <|
      (congrArg g (coe_mapWeightSubcomodule π hπ x f.hom v)).symm.trans
        (coe_mapWeightSubcomodule π hπ x g.hom _).symm

/-- The inclusions of the weight subcomodules, as a natural transformation. -/
noncomputable def weightFunctorι : weightFunctor.{u, v, w} π hπ x ⟶ 𝟭 _ where
  app V := ofHom (weightSubcomodule V π hπ x).subtype
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun v ↦
    (Subcomodule.subtype_apply _ (mapWeightSubcomodule π hπ x f.hom v)).trans <|
      (coe_mapWeightSubcomodule π hπ x f.hom v).trans
        (congrArg f (Subcomodule.subtype_apply _ v)).symm

/-- The linear projection of a finitely generated comodule onto its weight subcomodule. By
`weightFunctorProj_map_apply` it is natural. -/
noncomputable def weightFunctorProj (V : FGComoduleCat.{u, v, w} R C) :
    V →ₗ[R] (weightFunctor π hπ x).obj V :=
  weightSubcomoduleProj π hπ x V

variable {π hπ x} {V W Z : FGComoduleCat.{u, v, w} R C}

/-- `weightFunctorι` is the inclusion of the weight subcomodule. -/
theorem weightFunctorι_app_apply (v : weightSubcomodule V π hπ x) :
    (weightFunctorι π hπ x).app V v = (v : V) :=
  Subcomodule.subtype_apply _ v

/-- The inclusions of the weight subcomodules are injective. -/
theorem weightFunctorι_app_injective : Function.Injective ((weightFunctorι π hπ x).app V) :=
  Subcomodule.subtype_injective _

/-- The image of `V_x → V` is the weight space of `x`. -/
theorem mem_range_weightFunctorι_app {v : V} :
    v ∈ Set.range ((weightFunctorι π hπ x).app V) ↔ v ∈ weightSpace V π x :=
  ⟨fun ⟨w, hw⟩ ↦ hw ▸ (weightFunctorι_app_apply w).symm ▸ mem_weightSubcomodule.mp w.property,
    fun hv ↦ ⟨⟨v, mem_weightSubcomodule.mpr hv⟩, weightFunctorι_app_apply _⟩⟩

/-- Naturality of the inclusions of the weight subcomodules, on elements. -/
theorem weightFunctorι_app_map_apply (f : V ⟶ W) (v : (weightFunctor π hπ x).obj V) :
    (weightFunctorι π hπ x).app W ((weightFunctor π hπ x).map f v) =
      f ((weightFunctorι π hπ x).app V v) :=
  ConcreteCategory.congr_hom ((weightFunctorι π hπ x).naturality f) v

/-- The values of the functor of weight `x` are homogeneous of weight `x`. -/
theorem weightSpace_weightFunctor_obj (V : FGComoduleCat.{u, v, w} R C) :
    weightSpace ((weightFunctor π hπ x).obj V) π x = ⊤ :=
  (weightSpace_subcomodule (weightSubcomodule V π hπ x) π x).trans <|
    Submodule.eq_top_iff'.mpr fun v ↦ mem_weightSubcomodule.mp v.property

/-- The composite `V → V_x → V` is the action of the coefficient at `x`. -/
theorem weightFunctorι_app_proj (v : V) :
    (weightFunctorι π hπ x).app V (weightFunctorProj π hπ x V v) =
      Comodule.convolutionAction (π.convPrecomp (.toConv (Comodule.monoidCoeff R X x))) v :=
  (weightFunctorι_app_apply _).trans (coe_weightSubcomoduleProj π hπ x V v)

/-- The composite `V_x → V → V_x` is the identity. -/
theorem weightFunctorProj_ι_app_apply (v : (weightFunctor π hπ x).obj V) :
    weightFunctorProj π hπ x V ((weightFunctorι π hπ x).app V v) = v :=
  (congrArg _ (weightFunctorι_app_apply v)).trans (weightSubcomoduleProj_coe π hπ x V v)

/-- Naturality of the projections onto the weight subcomodules, on elements. -/
theorem weightFunctorProj_map_apply (f : V ⟶ W) (v : V) :
    weightFunctorProj π hπ x W (f v) =
      (weightFunctor π hπ x).map f (weightFunctorProj π hπ x V v) := by
  refine weightFunctorι_app_injective ((weightFunctorι_app_proj (f v)).trans ?_)
  refine (f.hom.map_convolutionAction _ v).symm.trans ?_
  exact (congrArg f (weightFunctorι_app_proj v)).symm.trans (weightFunctorι_app_map_apply f _).symm

/-- The weight subcomodules of a projective comodule are projective. -/
theorem isProjective_weightFunctor_obj (hV : isProjective R C V) :
    isProjective R C ((weightFunctor π hπ x).obj V) :=
  have := (isProjective_iff _).mp hV
  (isProjective_iff _).mpr <| .of_split (M := V) ((weightFunctorι π hπ x).app V).hom.toLinearMap
    (weightFunctorProj π hπ x V) (LinearMap.ext weightFunctorProj_ι_app_apply)

/-- The functor `V ↦ V_x` is additive. -/
instance : (weightFunctor.{u, v, w} π hπ x).Additive where
  map_add {V W f g} := ConcreteCategory.hom_ext _ _ fun v ↦ weightFunctorι_app_injective <| by
    rw [weightFunctorι_app_map_apply]
    refine (add_apply f g _).trans ?_
    rw [← weightFunctorι_app_map_apply, ← weightFunctorι_app_map_apply, ← map_add]
    exact congrArg _ (add_apply _ _ v).symm

/-- The matrix coefficients of a weight subcomodule are matrix coefficients of the whole comodule,
because the weight subcomodule is a direct summand as a module. -/
theorem matrixCoefficientSubmodule_weightFunctor_obj_le (V : FGComoduleCat.{u, v, w} R C) :
    Comodule.matrixCoefficientSubmodule (R := R) (C := C) (M := (weightFunctor π hπ x).obj V) ≤
      Comodule.matrixCoefficientSubmodule (R := R) (C := C) (M := V) :=
  Comodule.matrixCoefficientSubmodule_le fun φ v ↦ by
    have hφ : φ = (φ ∘ₗ weightFunctorProj π hπ x V) ∘ₗ
        ((weightFunctorι π hπ x).app V).hom.toLinearMap :=
      LinearMap.ext fun v ↦ congrArg φ (weightFunctorProj_ι_app_apply v).symm
    rw [hφ, ← Comodule.matrixCoefficient_map]
    exact Comodule.matrixCoefficient_mem_submodule _ _

/-- The functor `V ↦ V_x` preserves exact sequences. -/
theorem exact_weightFunctor_map {f : V ⟶ W} {g : W ⟶ Z} (h : Function.Exact f g) :
    Function.Exact ((weightFunctor π hπ x).map f) ((weightFunctor π hπ x).map g) := by
  refine fun w ↦ ⟨fun hw ↦ ?_, ?_⟩
  · obtain ⟨v, hv⟩ := (h _).mp ((weightFunctorι_app_map_apply g w).symm.trans
      ((congrArg _ hw).trans (map_zero _)))
    exact ⟨weightFunctorProj π hπ x V v, by
      rw [← weightFunctorProj_map_apply, hv]; exact weightFunctorProj_ι_app_apply w⟩
  · rintro ⟨v, rfl⟩
    refine weightFunctorι_app_injective ?_
    rw [weightFunctorι_app_map_apply, weightFunctorι_app_map_apply]
    exact (h.apply_apply_eq_zero _).trans (map_zero _).symm

/-- The functor `V ↦ V_x` preserves surjections. -/
theorem surjective_weightFunctor_map {f : V ⟶ W} (h : Function.Surjective f) :
    Function.Surjective ((weightFunctor π hπ x).map f) := fun w ↦ by
  obtain ⟨v, hv⟩ := h ((weightFunctorι π hπ x).app W w)
  exact ⟨weightFunctorProj π hπ x V v, by
    rw [← weightFunctorProj_map_apply, hv]; exact weightFunctorProj_ι_app_apply w⟩

/-- The functor `V ↦ V_x` preserves linearly split exact sequences. -/
theorem _root_.TauCeti.FGComoduleCat.IsLinearlySplitExact.weightFunctor {f : V ⟶ W} {g : W ⟶ Z}
    (h : IsLinearlySplitExact f g) :
    IsLinearlySplitExact ((weightFunctor π hπ x).map f) ((weightFunctor π hπ x).map g) := by
  obtain ⟨r, hr⟩ := h.exists_retraction
  obtain ⟨s, hs⟩ := h.exists_section
  refine ⟨exact_weightFunctor_map h.exact,
    ⟨weightFunctorProj π hπ x V ∘ₗ r ∘ₗ ((weightFunctorι π hπ x).app W).hom.toLinearMap,
      LinearMap.ext fun v ↦ ?_⟩,
    ⟨weightFunctorProj π hπ x W ∘ₗ s ∘ₗ ((weightFunctorι π hπ x).app Z).hom.toLinearMap,
      LinearMap.ext fun z ↦ ?_⟩⟩
  · refine (congrArg (fun y ↦ weightFunctorProj π hπ x V (r y))
      (weightFunctorι_app_map_apply f v)).trans ?_
    exact (congrArg _ (LinearMap.congr_fun hr _)).trans (weightFunctorProj_ι_app_apply v)
  · refine (weightFunctorProj_map_apply g _).symm.trans ?_
    exact (congrArg _ (LinearMap.congr_fun hs _)).trans (weightFunctorProj_ι_app_apply z)

variable (π hπ) in
/-- **A finitely generated comodule is the direct sum of finitely many of its weight
subcomodules**, for pairwise distinct weights. -/
theorem exists_iso_biproduct_weightFunctor (V : FGComoduleCat.{u, v, w} R C) :
    ∃ (n : ℕ) (x : Fin n → X), Function.Injective x ∧
      Nonempty (V ≅ ⨁ fun k ↦ (weightFunctor π hπ (x k)).obj V) := by
  classical
  have := (finite_setOf_weightSpace_ne_bot V π).to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin {x : X | weightSpace V π x ≠ ⊥}
  have h := DirectSum.isInternal_ne_bot_iff.mpr (isInternal_weightSpace V π)
  have hN : DirectSum.IsInternal
      fun k ↦ (weightSubcomodule V π hπ (e.symm k : X)).toSubmodule := by
    simp only [weightSubcomodule_toSubmodule]
    exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (h.submodule_iSupIndep.comp e.symm.injective)
      ((e.symm.iSup_comp (g := fun x : {x // weightSpace V π x ≠ ⊥} ↦ weightSpace V π x)).trans
        h.submodule_iSup_eq_top)
  exact ⟨n, fun k ↦ e.symm k, Subtype.val_injective.comp e.symm.injective,
    ⟨hN.isoBiproductFGComoduleCat⟩⟩

end TauCeti.DiagonalizableGroup
