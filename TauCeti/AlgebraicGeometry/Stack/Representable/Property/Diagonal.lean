/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Algebraic
public import TauCeti.AlgebraicGeometry.Stack.Representable.Property.Descent
import TauCeti.AlgebraicGeometry.Stack.Representable.Cancel

/-!
# Properties of the diagonal of a stack, read on a smooth atlas

Let `X` be a stack in groupoids over schemes whose diagonal is representable by algebraic spaces,
for instance an algebraic stack, and let `a : U ⟶ X` be a smooth atlas. Let `P` be a property of
morphisms of algebraic spaces which descends along fpqc covers of schemes, for instance being
unramified, quasi-compact or proper. Then the diagonal `X ⟶ X × X` has `P` exactly when its base
change `U ×_X U ⟶ U × U` along `a × a : U × U ⟶ X × X` (`StackInGroupoids.prodMap a a`) does.
If moreover `f` has `P` whenever a composite `f ≫ g` does, it is enough that the atlas `a` has `P`.

## Main results

* `TauCeti.AlgebraicGeometry.SmoothAtlas.representableProperty_diagonal_iff`: the criterion.
* `TauCeti.AlgebraicGeometry.SmoothAtlas.representableProperty_diagonal`: the diagonal has `P` if
  the atlas does.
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
      (α_ _ _ _ ≪≫ (StackInGroupoids.ofSheafMapCompWhiskerRightIso hq (z ≫ π ⟨0⟩)).symm ≪≫
        whiskerLeftIso _ e₁ ≪≫ StackInGroupoids.ofSheafMapCompWhiskerRightIso hr a)
      (α_ _ _ _ ≪≫ (StackInGroupoids.ofSheafMapCompWhiskerRightIso hq (z ≫ π ⟨1⟩)).symm ≪≫ e₂)⟩⟩

/-- **Properties of the diagonal on a smooth atlas.** Let `X` be a stack in groupoids whose diagonal
is representable by algebraic spaces and `a : U ⟶ X` a smooth atlas. Let `P` be a property of
morphisms of algebraic spaces which descends along fpqc covers of schemes. The diagonal of `X` has
`P` exactly when its base change `U ×_X U ⟶ U × U` along `a × a : U × U ⟶ X × X` does. -/
theorem SmoothAtlas.representableProperty_diagonal_iff {P : MorphismProperty SchemePresheaf.{u}}
    [Spaces.DescendsAlongFpqcCovers P] {U : Scheme.{u}}
    {a : (StackInGroupoids.ofScheme U).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (ha : SmoothAtlas a) (hX : IsRepresentableBySpaces (StackInGroupoids.diagonal X)) :
    RepresentableProperty P (StackInGroupoids.diagonal X) ↔
      RepresentableProperty P (twoFiberProduct.fst.{u + 1, u}
        (StackInGroupoids.prodMap a a) (StackInGroupoids.diagonal X)) := by
  refine ⟨fun h ↦ h.baseChange _, fun h ↦ .of_fst_of_forall_exists_iso_comp hX (fun T z ↦ ?_) h⟩
  obtain ⟨W, q, r, _, _, ⟨e⟩⟩ := ha.exists_comp_iso_comp_prodMap z
  exact ⟨W, q, _, inferInstance, ⟨e⟩⟩

/-- **Properties of the diagonal from a smooth atlas.** Let `X` be a stack in groupoids whose
diagonal is representable by algebraic spaces and `a : U ⟶ X` a smooth atlas. Let `P` be a property
of morphisms of algebraic spaces which descends along fpqc covers of schemes, and such that `f` has
`P` whenever a composite `f ≫ g` does; for instance being unramified or locally of finite type. If
`a` has `P`, so does the diagonal of `X`. -/
theorem SmoothAtlas.representableProperty_diagonal {P : MorphismProperty SchemePresheaf.{u}}
    [P.RespectsIso] [Spaces.IsTestedOnSchemes P] [Spaces.DescendsAlongFpqcCovers P]
    [(P.inverseImage Spaces.AlgSpace.toPresheaf.{u}).HasOfPostcompProperty ⊤] {U : Scheme.{u}}
    {a : (StackInGroupoids.ofScheme U).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (ha : SmoothAtlas a) (hX : IsRepresentableBySpaces (StackInGroupoids.diagonal X))
    (h : RepresentableProperty P a) :
    RepresentableProperty P (StackInGroupoids.diagonal X) :=
  -- `U ×_X U ⟶ U × U ⟶ U` is a base change of `a`, so it has `P`, and hence so does its first
  -- factor.
  (ha.representableProperty_diagonal_iff hX).2
    (.of_postcomp (.ofSheafMap (.yoneda_obj _) (.yoneda_obj _) _)
      ((StackInGroupoids.representableProperty_fst_prodMap_comp_fst_iff a a).2 (h.baseChange a)))

end TauCeti.AlgebraicGeometry
