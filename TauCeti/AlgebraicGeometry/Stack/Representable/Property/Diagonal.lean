/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Algebraic
public import TauCeti.AlgebraicGeometry.Stack.Representable.Property.Descent

/-!
# Properties of the diagonal of a stack, read on a smooth atlas

Let `X` be a stack in groupoids over schemes whose diagonal is representable by algebraic spaces,
for instance an algebraic stack, and let `a : U ⟶ X` be a smooth atlas. Let `Q` be a property of
morphisms of schemes which is étale local on the source and on the target, stable under
postcomposition with open immersions, and satisfies fpqc descent. Then the diagonal
`X ⟶ X × X` has `Q` exactly when its base change `U ×_X U ⟶ U × U` along `(a, a)` does.

## Main results

* `TauCeti.AlgebraicGeometry.SmoothAtlas.representableProperty_diagonal_iff`: the criterion.
* `TauCeti.AlgebraicGeometry.SmoothAtlas.exists_comp_iso_comp_prodMap`: morphisms from schemes to
  `X × X` lift to `U × U` on a smooth cover.
-/

public noncomputable section

open CategoryTheory Bicategory Limits MorphismProperty
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry TauCeti.Stack

universe u

variable {X : StackInGroupoids.{u}}

/-- Let `a : U ⟶ X` be a smooth atlas. Every morphism `z : T ⟶ X × X` from a scheme lifts to `U × U`
on a smooth cover of `T`. -/
theorem SmoothAtlas.exists_comp_iso_comp_prodMap {U T : Scheme.{u}}
    {a : (StackInGroupoids.ofScheme U).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (ha : SmoothAtlas a) (z : (StackInGroupoids.ofScheme T).toSchPseudofunctor ⟶
      Stack.pi.{u, u + 1, u} fun _ : ULift.{u} (Fin 2) ↦ X.toSchPseudofunctor) :
    ∃ (W : Scheme.{u}) (q : W ⟶ T) (r : W ⟶ U ⨯ U), Smooth q ∧ Surjective q ∧
      Nonempty ((StackInGroupoids.ofSheafMap (Scheme.fppfTopology.yoneda.map q) :
          (StackInGroupoids.ofScheme W).toSchPseudofunctor ⟶
            (StackInGroupoids.ofScheme T).toSchPseudofunctor) ≫ z ≅
        (StackInGroupoids.ofSheafMap (Scheme.fppfTopology.yoneda.map r) :
          (StackInGroupoids.ofScheme W).toSchPseudofunctor ⟶
            (StackInGroupoids.ofScheme (U ⨯ U)).toSchPseudofunctor) ≫
          StackInGroupoids.prodMap a a) := by
  have ha := smoothAtlas_iff_representableProperty.1 ha
  let π := Stack.pi.π.{u, u + 1, u} (fun _ : ULift.{u} (Fin 2) ↦ X.toSchPseudofunctor)
  -- Lift the first component on `W₁`, and then the second on `W`.
  obtain ⟨W₁, q₁, r₁, hq₁, ⟨e₁⟩⟩ := ha.exists_ofSheafMap_comp_iso
    (fun _ _ _ hw ↦ hw.smoothSpace_inf_surjectiveOnPoints) (z ≫ π ⟨0⟩)
  obtain ⟨W, q₂, r₂, hq₂, ⟨e₂⟩⟩ := ha.exists_ofSheafMap_comp_iso
    (fun _ _ _ hw ↦ hw.smoothSpace_inf_surjectiveOnPoints)
    ((StackInGroupoids.ofSheafMap (Scheme.fppfTopology.yoneda.map q₁) :
      (StackInGroupoids.ofScheme W₁).toSchPseudofunctor ⟶ _) ≫ z ≫ π ⟨1⟩)
  have : Smooth q₁ := Spaces.SmoothSpace.yoneda_map_iff.1 hq₁.1
  have : Smooth q₂ := Spaces.SmoothSpace.yoneda_map_iff.1 hq₂.1
  have : Surjective q₁ := Spaces.SurjectiveOnPoints.yoneda_map_iff.1 hq₁.2
  have : Surjective q₂ := Spaces.SurjectiveOnPoints.yoneda_map_iff.1 hq₂.2
  have hq := (Scheme.fppfTopology.yoneda.map_comp q₂ q₁).symm
  have hr := (Scheme.fppfTopology.yoneda.map_comp q₂ r₁).symm
  exact ⟨W, q₂ ≫ q₁, Limits.prod.lift (q₂ ≫ r₁) r₂, inferInstance, inferInstance,
    ⟨StackInGroupoids.isoCompProdMap
      (α_ _ _ _ ≪≫ (StackInGroupoids.ofSheafMapCompIso hq (z ≫ π ⟨0⟩)).symm ≪≫
        whiskerLeftIso _ e₁ ≪≫ StackInGroupoids.ofSheafMapCompIso hr a)
      (α_ _ _ _ ≪≫ (StackInGroupoids.ofSheafMapCompIso hq (z ≫ π ⟨1⟩)).symm ≪≫ e₂)⟩⟩

/-- **Properties of the diagonal on a smooth atlas.** Let `X` be a stack in groupoids whose diagonal
is representable by algebraic spaces and `a : U ⟶ X` a smooth atlas. Let `Q` be a property of
morphisms of schemes which is étale local on the source and on the target, stable under
postcomposition with open immersions, and satisfies fpqc descent. The diagonal of `X` has
`Q` exactly when its base change `U ×_X U ⟶ U × U` does. -/
theorem SmoothAtlas.representableProperty_diagonal_iff {Q : MorphismProperty Scheme.{u}}
    [Q.IsLocalAtSource Scheme.etalePrecoverage] [Q.IsLocalAtTarget Scheme.etalePrecoverage]
    [Q.RespectsRight @IsOpenImmersion]
    [Q.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)] {U : Scheme.{u}}
    {a : (StackInGroupoids.ofScheme U).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (ha : SmoothAtlas a) (hX : IsRepresentableBySpaces (StackInGroupoids.diagonal X)) :
    RepresentableProperty (Spaces.EtaleLocal Q) (StackInGroupoids.diagonal X) ↔
      RepresentableProperty (Spaces.EtaleLocal Q) (twoFiberProduct.fst.{u + 1, u}
        (StackInGroupoids.prodMap a a) (StackInGroupoids.diagonal X)) := by
  refine ⟨fun h ↦ h.baseChange _, fun h ↦ .of_fst_of_forall_exists_iso_comp hX (fun T z ↦ ?_) h⟩
  obtain ⟨W, q, r, _, _, ⟨e⟩⟩ := ha.exists_comp_iso_comp_prodMap z
  exact ⟨W, q, _, inferInstance, ⟨e⟩⟩

end TauCeti.AlgebraicGeometry
