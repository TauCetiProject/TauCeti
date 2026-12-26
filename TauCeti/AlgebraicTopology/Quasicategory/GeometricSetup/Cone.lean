/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup.PrescribedLift
public import TauCeti.AlgebraicTopology.Quasicategory.Slice
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Leg

/-!
# Realizing transformations to constant diagrams in slices

The tautological transformation on a slice evaluates to its defining arrows.
Conversely, a transformation into a constant diagram gives a simplicial map to a
slice over its source diagram, with the prescribed components on the nose.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet

variable {C A : SSet.{u}} {U : A ⟶ C} {x : C _⦋0⦌}

namespace sliceModel

/-- The path to the identity object from each object of the slice. -/
noncomputable def contraction (x : C _⦋0⦌) :
    Homotopy (𝟙 (sliceModel C x : SSet)) (const (sliceModelVertex x)) :=
  .mk' (sliceModelContraction x) (ι₀_sliceModelContraction x) (ι₁_sliceModelContraction x)

/-- The tautological transformation from the forgetful functor to the constant
functor at the base. -/
noncomputable def tautological (x : C _⦋0⦌) : Homotopy (sliceModelπ C x) (const x) :=
  .mk' (sliceModelContraction x ≫ sliceModelπ C x)
    (by rw [ι₀_sliceModelContraction_assoc])
    (by rw [ι₁_sliceModelContraction_assoc, const_sliceModelVertex_sliceModelπ])

/-- The component of the tautological transformation at a vertex of the slice is
exactly the edge it represents. -/
lemma tautological_component (a : (sliceModel C x : SSet) _⦋0⦌) :
    ((tautological x).component a).edge = a.val := by
  rw [Homotopy.component_edge, tautological, Homotopy.mk'_h, ← Category.assoc,
    yonedaEquiv_comp, sliceModelπ_app, yonedaEquiv_comp, sliceModelContraction_app_val,
    yonedaEquiv_lift_const_id, verticalEdge_fst, verticalEdge_snd]
  have he : stdSimplex.objEquiv (stdSimplex.edge.{u} 1 0 1 (by decide)) = 𝟙 _ :=
    SimplexCategory.Hom.ext_one_left _ _ rfl rfl
  rw [he]
  change C.map (SimplexCategory.joinVertexInl ⦋1⦌).op
    (C.map (SimplexCategory.joinVertexCollapse (𝟙 ⦋1⦌)).op
    (C.map (SimplexCategory.joinVertex.map (SimplexCategory.σ (n := 0) 0)).op a.val)) = _
  have e : SimplexCategory.joinVertexInl ⦋1⦌ ≫ SimplexCategory.joinVertexCollapse (𝟙 ⦋1⦌) ≫
      SimplexCategory.joinVertex.map (SimplexCategory.σ (n := 0) 0) = 𝟙 _ :=
    by
      ext i : 3
      change (SimplexCategory.joinVertex.map (SimplexCategory.σ (n := 0) 0)).toOrderHom
        ((SimplexCategory.joinVertexCollapse (𝟙 ⦋1⦌)).toOrderHom
          ((SimplexCategory.joinVertexInl ⦋1⦌).toOrderHom i)) = i
      rw [SimplexCategory.joinVertexInl_apply, SimplexCategory.joinVertexCollapse_castSucc,
        SimplexCategory.joinVertex_map_σ]
      fin_cases i <;> rfl
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
    Category.assoc, e]
  exact ConcreteCategory.congr_hom (C.map_id (op ⦋1⦌)) a.val

/-- A transformation to a constant functor lifts to the slice, preserving its
component arrows and the underlying functor exactly. -/
theorem exists_lift [Quasicategory C] (H : Homotopy U (const x)) :
    ∃ F : A ⟶ (sliceModel C x : SSet), F ≫ sliceModelπ C x = U ∧
      ∀ a : A _⦋0⦌, (F.app _ a).val = (H.component a).edge := by
  let d (a : A _⦋0⦌) : (sliceModel C x : SSet) _⦋0⦌ := ⟨(H.component a).edge, by
    apply (mem_sliceModel_obj_iff x _).mpr
    have he : SimplexCategory.joinVertexInr ⦋0⦌ = SimplexCategory.δ 0 :=
      by rw [SimplexCategory.joinVertexInr_mk]; exact SimplexCategory.Hom.ext_zero_left _ _ rfl
    rw [he]
    change C.δ 0 (H.component a).edge = _
    rw [(H.component a).tgt_eq]
    simp⟩
  let e (a : A _⦋0⦌) := ((contraction x).component (d a)).edge
  have ht (a : A _⦋0⦌) : (sliceModel C x : SSet).δ 0 (e a) =
      (const (sliceModelVertex x) : A ⟶ _).app _ a := by
    unfold e
    rw [((contraction x).component (d a)).tgt_eq]
    rfl
  have hp (a : A _⦋0⦌) : (sliceModelπ C x).app _ (e a) = (H.component a).edge := by
    apply Eq.trans _ (tautological_component (d a))
    unfold e contraction tautological
    rw [Homotopy.component_edge, Homotopy.component_edge, Homotopy.mk'_h, Homotopy.mk'_h,
      ← Category.assoc, ← yonedaEquiv_comp]
  obtain ⟨L, -, hL, h⟩ := RightFibration.exists_lift_with_components (sliceModelπ C x) H
    (const (sliceModelVertex x)) const_sliceModelVertex_sliceModelπ e ht hp
  refine ⟨ι₀ ≫ L, by rw [Category.assoc, hL, H.h₀], fun a ↦ ?_⟩
  have ha := congrArg (fun k ↦ (sliceModel C x : SSet).δ 1 (yonedaEquiv k)) (h a)
  dsimp only at ha
  unfold e at ha
  rw [Equiv.apply_symm_apply,
    ((contraction x).component (d a)).src_eq, ← stdSimplex.yonedaEquiv_δ_comp,
    ← Category.assoc, comp_lift, Category.comp_id, comp_const, stdSimplex.δ_one_eq_const,
    lift_const_zero_eq_comp_ι₀, Category.assoc, yonedaEquiv_comp, yonedaEquiv_const] at ha
  exact congrArg Subtype.val ha

end sliceModel

namespace slice

/-- The unique leg of a cone over a point, as an untyped edge. -/
@[expose] noncomputable def arrow (a : (slice (yonedaEquiv.symm x)) _⦋0⦌) : C _⦋1⦌ :=
  (leg a (stdSimplex.obj₀Equiv.symm 0)).edge

lemma arrow_eq (a : (slice (yonedaEquiv.symm x)) _⦋0⦌) :
    arrow a = ((sliceModelIso x).hom.app _ a).val := by
  have hi : yonedaEquiv.symm (stdSimplex.obj₀Equiv.{u} (n := 0) |>.symm 0) = 𝟙 _ :=
    by
      apply yonedaEquiv.injective
      exact stdSimplex.ext _ _ fun _ ↦ Fin.ext (by omega)
  rw [arrow, leg_edge, hi, join.map_id, Category.id_comp]
  have unique {K : SSet.{u}} (i j : K ≅ Δ[1]) : i.inv = j.inv := by
    rw [← cancel_mono j.hom, Iso.inv_hom_id]
    let g := i.inv ≫ j.hom
    have : IsIso (stdSimplex.preimage g) :=
      (stdSimplex.preimageIso (i.symm ≪≫ j)).isIso_hom
    exact (stdSimplex.map_preimage g).symm.trans
      (by rw [SimplexCategory.eq_id_of_isIso (stdSimplex.preimage g),
        CategoryTheory.Functor.map_id])
  have he := unique (join.stdSimplexIso 0 0) (join.joinVertexIso ⦋0⦌)
  rw [he]
  exact (sliceModelIso_hom_app_val x a).symm

/-- The transformation to the base, in the ordinary join presentation of the slice. -/
noncomputable def tautological (x : C _⦋0⦌) :
    Homotopy (π (yonedaEquiv.symm x)) (const x) :=
  .mk' ((sliceModelIso x).hom ▷ Δ[1] ≫ (sliceModel.tautological x).h)
    (by rw [ι₀_comp_assoc, (sliceModel.tautological x).h₀, sliceModelIso_hom_sliceModelπ])
    (by rw [ι₁_comp_assoc, (sliceModel.tautological x).h₁, comp_const])

lemma tautological_component (a : (slice (yonedaEquiv.symm x)) _⦋0⦌) :
    ((tautological x).component a).edge = arrow a := by
  rw [Homotopy.component_edge, tautological, Homotopy.mk'_h, lift_whiskerRight_assoc,
    const_comp, ← Homotopy.component_edge, sliceModel.tautological_component, arrow_eq]

/-- Realize a cone with strictly prescribed point and legs. -/
theorem exists_lift [Quasicategory C] (H : Homotopy U (const x)) :
    ∃ F : A ⟶ slice (yonedaEquiv.symm x), F ≫ π _ = U ∧
      ∀ a : A _⦋0⦌, arrow (F.app _ a) = (H.component a).edge := by
  obtain ⟨F, hF, h⟩ := sliceModel.exists_lift H
  refine ⟨F ≫ (sliceModelIso x).inv, ?_, fun a ↦ ?_⟩
  · rw [← sliceModelIso_hom_sliceModelπ, Category.assoc, Iso.inv_hom_id_assoc, hF]
  · rw [arrow_eq, ← types_comp_apply, ← NatTrans.comp_app, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, h]

end slice

end SSet
