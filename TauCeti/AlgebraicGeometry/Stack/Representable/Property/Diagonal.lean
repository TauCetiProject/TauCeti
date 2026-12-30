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
morphisms of schemes which is étale local on the source and on the target, stable under base change
and under postcomposition with open immersions, and satisfies fpqc descent. Then the diagonal
`X ⟶ X × X` has `Q` exactly when its base change `U ×_X U ⟶ U × U` along `(a, a)` does.

## Main results

* `TauCeti.AlgebraicGeometry.SmoothAtlas.representableProperty_diagonal_iff`: the criterion.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.representableProperty_fst_prodPair_comp_fst_iff`: the
  base change of the diagonal along `(x, y) : T × T' ⟶ X × X` is the 2-fibre product `T ×_X T'`.
-/

public noncomputable section

open CategoryTheory Bicategory Limits MorphismProperty
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry TauCeti.Stack

universe u

variable {X : StackInGroupoids.{u}}

namespace StackInGroupoids

section prodPair

variable {T T' W : Scheme.{u}} (x : (ofScheme T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
  (y : (ofScheme T').toSchPseudofunctor ⟶ X.toSchPseudofunctor)

/-- For morphisms `x : h_T ⟶ X` and `y : h_{T'} ⟶ X` from schemes to a stack in groupoids, the
morphism `(x ∘ pr₁, y ∘ pr₂) : h_{T × T'} ⟶ X × X`. The base change of the diagonal of `X` along it
is the 2-fibre product `T ×_X T'` (`representableProperty_fst_prodPair_comp_fst_iff`). -/
def prodPair : (ofScheme (T ⨯ T')).toSchPseudofunctor ⟶
    Stack.pi.{u, u + 1, u} fun _ : ULift.{u} (Fin 2) ↦ X.toSchPseudofunctor :=
  Stack.pi.lift.{u, u + 1, u} fun i : ULift.{u} (Fin 2) ↦
    ![(ofSheafMap (Scheme.fppfTopology.yoneda.map (prod.fst : T ⨯ T' ⟶ T)) :
          (ofScheme (T ⨯ T')).toSchPseudofunctor ⟶ (ofScheme T).toSchPseudofunctor) ≫ x,
      (ofSheafMap (Scheme.fppfTopology.yoneda.map (prod.snd : T ⨯ T' ⟶ T')) :
          (ofScheme (T ⨯ T')).toSchPseudofunctor ⟶ (ofScheme T').toSchPseudofunctor) ≫ y] i.down

/-- Unfolds `prodPair x y` to the morphism to `X × X` with components `x ∘ pr₁` and `y ∘ pr₂`. -/
theorem prodPair_def : prodPair x y = Stack.pi.lift.{u, u + 1, u} fun i : ULift.{u} (Fin 2) ↦
    ![(ofSheafMap (Scheme.fppfTopology.yoneda.map (prod.fst : T ⨯ T' ⟶ T)) :
          (ofScheme (T ⨯ T')).toSchPseudofunctor ⟶ (ofScheme T).toSchPseudofunctor) ≫ x,
      (ofSheafMap (Scheme.fppfTopology.yoneda.map (prod.snd : T ⨯ T' ⟶ T')) :
          (ofScheme (T ⨯ T')).toSchPseudofunctor ⟶ (ofScheme T').toSchPseudofunctor) ≫ y] i.down :=
  (rfl)

/-- The first component of `prodPair x y` is `x ∘ pr₁`. -/
def prodPairCompπZero :
    prodPair x y ≫
        Stack.pi.π.{u, u + 1, u} (fun _ : ULift.{u} (Fin 2) ↦ X.toSchPseudofunctor) ⟨0⟩ ≅
      (ofSheafMap (Scheme.fppfTopology.yoneda.map (prod.fst : T ⨯ T' ⟶ T)) :
        (ofScheme (T ⨯ T')).toSchPseudofunctor ⟶ (ofScheme T).toSchPseudofunctor) ≫ x :=
  Stack.pi.liftCompπ.{u, u + 1, u} (fun i : ULift.{u} (Fin 2) ↦ ![_ ≫ x, _ ≫ y] i.down) ⟨0⟩

/-- The second component of `prodPair x y` is `y ∘ pr₂`. -/
def prodPairCompπOne :
    prodPair x y ≫
        Stack.pi.π.{u, u + 1, u} (fun _ : ULift.{u} (Fin 2) ↦ X.toSchPseudofunctor) ⟨1⟩ ≅
      (ofSheafMap (Scheme.fppfTopology.yoneda.map (prod.snd : T ⨯ T' ⟶ T')) :
        (ofScheme (T ⨯ T')).toSchPseudofunctor ⟶ (ofScheme T').toSchPseudofunctor) ≫ y :=
  Stack.pi.liftCompπ.{u, u + 1, u} (fun i : ULift.{u} (Fin 2) ↦ ![_ ≫ x, _ ≫ y] i.down) ⟨1⟩

/-- The composite of `h_{W} ⟶ h_{T}` and `h_{T} ⟶ h_{S}` with a morphism `z : h_S ⟶ X`. -/
private def compOfSheafMapIso {S : Scheme.{u}} (f : W ⟶ T) (g : T ⟶ S) {h : W ⟶ S} (w : f ≫ g = h)
    {Y : SchPseudofunctor.{u}} (z : (ofScheme S).toSchPseudofunctor ⟶ Y) :
    (ofSheafMap (Scheme.fppfTopology.yoneda.map f) :
        (ofScheme W).toSchPseudofunctor ⟶ (ofScheme T).toSchPseudofunctor) ≫
      (ofSheafMap (Scheme.fppfTopology.yoneda.map g) :
        (ofScheme T).toSchPseudofunctor ⟶ (ofScheme S).toSchPseudofunctor) ≫ z ≅
    (ofSheafMap (Scheme.fppfTopology.yoneda.map h) :
      (ofScheme W).toSchPseudofunctor ⟶ (ofScheme S).toSchPseudofunctor) ≫ z :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso ((ofSheafMapComp _ _).symm ≪≫
    eqToIso (by rw [← CategoryTheory.Functor.map_comp, w])) z

variable {x y}

/-- A morphism `z : h_W ⟶ X × X` whose components are `x ∘ u` and `y ∘ v`, for morphisms of schemes
`u : W ⟶ T` and `v : W ⟶ T'`, is `prodPair x y ∘ (u, v)`. -/
def isoCompProdPair
    {z : (ofScheme W).toSchPseudofunctor ⟶
      Stack.pi.{u, u + 1, u} fun _ : ULift.{u} (Fin 2) ↦ X.toSchPseudofunctor}
    {a : W ⟶ T} {b : W ⟶ T'}
    (e₀ : z ≫ Stack.pi.π.{u, u + 1, u} (fun _ : ULift.{u} (Fin 2) ↦ X.toSchPseudofunctor) ⟨0⟩ ≅
      (ofSheafMap (Scheme.fppfTopology.yoneda.map a) :
        (ofScheme W).toSchPseudofunctor ⟶ (ofScheme T).toSchPseudofunctor) ≫ x)
    (e₁ : z ≫ Stack.pi.π.{u, u + 1, u} (fun _ : ULift.{u} (Fin 2) ↦ X.toSchPseudofunctor) ⟨1⟩ ≅
      (ofSheafMap (Scheme.fppfTopology.yoneda.map b) :
        (ofScheme W).toSchPseudofunctor ⟶ (ofScheme T').toSchPseudofunctor) ≫ y) :
    z ≅ (ofSheafMap (Scheme.fppfTopology.yoneda.map (prod.lift a b)) :
      (ofScheme W).toSchPseudofunctor ⟶ (ofScheme (T ⨯ T')).toSchPseudofunctor) ≫ prodPair x y :=
  Stack.pi.isoMk.{u, u + 1, u} fun i ↦ match i with
    | ⟨0⟩ => e₀ ≪≫ (compOfSheafMapIso _ _ (prod.lift_fst a b) x).symm ≪≫
        whiskerLeftIso _ (prodPairCompπZero x y).symm ≪≫ (α_ _ _ _).symm
    | ⟨1⟩ => e₁ ≪≫ (compOfSheafMapIso _ _ (prod.lift_snd a b) y).symm ≪≫
        whiskerLeftIso _ (prodPairCompπOne x y).symm ≪≫ (α_ _ _ _).symm

variable (x y)

/-- **The fibre product as a base change of the diagonal.** For `x : h_T ⟶ X` and `y : h_{T'} ⟶ X`,
the composite `T ×_X T' ⟶ T × T' ⟶ T` of the base change of the diagonal of `X` with the first
projection has the representable property `P` exactly when the projection `T ×_X T' ⟶ T` of the
2-fibre product does. -/
theorem representableProperty_fst_prodPair_comp_fst_iff {P : MorphismProperty SchemePresheaf.{u}} :
    RepresentableProperty P (twoFiberProduct.fst.{u + 1, u} (prodPair x y) (diagonal X) ≫
      (ofSheafMap (Scheme.fppfTopology.yoneda.map (prod.fst : T ⨯ T' ⟶ T)) :
        (ofScheme (T ⨯ T')).toSchPseudofunctor ⟶ (ofScheme T).toSchPseudofunctor)) ↔
      RepresentableProperty P (twoFiberProduct.fst.{u + 1, u} x y) := by
  let p : (ofScheme (T ⨯ T')).toSchPseudofunctor ⟶ (ofScheme T).toSchPseudofunctor :=
    ofSheafMap (Scheme.fppfTopology.yoneda.map prod.fst)
  let q : (ofScheme (T ⨯ T')).toSchPseudofunctor ⟶ (ofScheme T').toSchPseudofunctor :=
    ofSheafMap (Scheme.fppfTopology.yoneda.map prod.snd)
  -- `prodPair x y` is by definition the first leg of the source of `ofPiDiagonal`.
  let κ : twoFiberProduct.{u + 1, u} (prodPair x y) (diagonal X) ⟶ twoFiberProduct.{u + 1, u} x y :=
    twoFiberProduct.ofPiDiagonal.{u + 1, u} x y p q
  -- As in `IsRepresentableBySpaces.of_diagonal`, the instance argument is passed explicitly.
  have (S : LocallyDiscrete Scheme.{u}ᵒᵖ) : (κ.app S).toFunctor.IsEquivalence :=
    twoFiberProduct.isEquivalence_ofPiDiagonal_app.{u + 1, u}
      (hpq := isEquivalence_prod'_ofSheafMap_yoneda_map_app T T' S)
  -- `ofPiDiagonal` is defined as the lift of its two projections.
  exact representableProperty_iff_of_sourceEquiv κ (twoFiberProduct.liftCompFst.{u + 1, u} x y _ _
    (twoFiberProduct.ofPiDiagonalIso.{u + 1, u} x y p q)).symm

end prodPair

end StackInGroupoids

/-- Let `a : U ⟶ X` be a smooth atlas. Every morphism `z : T ⟶ X × X` from a scheme lifts to `U × U`
on a smooth cover of `T`. -/
theorem SmoothAtlas.exists_comp_iso_comp_prodPair {U T : Scheme.{u}}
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
          StackInGroupoids.prodPair a a) := by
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
  exact ⟨W, q₂ ≫ q₁, Limits.prod.lift (q₂ ≫ r₁) r₂, inferInstance, inferInstance,
    ⟨StackInGroupoids.isoCompProdPair
      (α_ _ _ _ ≪≫ (StackInGroupoids.compOfSheafMapIso q₂ q₁ rfl (z ≫ π ⟨0⟩)).symm ≪≫
        whiskerLeftIso _ e₁ ≪≫ StackInGroupoids.compOfSheafMapIso q₂ r₁ rfl a)
      (α_ _ _ _ ≪≫ (StackInGroupoids.compOfSheafMapIso q₂ q₁ rfl (z ≫ π ⟨1⟩)).symm ≪≫ e₂)⟩⟩

/-- **Properties of the diagonal on a smooth atlas.** Let `X` be a stack in groupoids whose diagonal
is representable by algebraic spaces and `a : U ⟶ X` a smooth atlas. Let `Q` be a property of
morphisms of schemes which is étale local on the source and on the target, stable under base change
and under postcomposition with open immersions, and satisfies fpqc descent. The diagonal of `X` has
`Q` exactly when its base change `U ×_X U ⟶ U × U` does. -/
theorem SmoothAtlas.representableProperty_diagonal_iff {Q : MorphismProperty Scheme.{u}}
    [Q.IsLocalAtSource Scheme.etalePrecoverage] [Q.IsLocalAtTarget Scheme.etalePrecoverage]
    [Q.RespectsRight @IsOpenImmersion] [Q.IsStableUnderBaseChange]
    [Q.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)] {U : Scheme.{u}}
    {a : (StackInGroupoids.ofScheme U).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (ha : SmoothAtlas a) (hX : IsRepresentableBySpaces (StackInGroupoids.diagonal X)) :
    RepresentableProperty (Spaces.EtaleLocal Q) (StackInGroupoids.diagonal X) ↔
      RepresentableProperty (Spaces.EtaleLocal Q) (twoFiberProduct.fst.{u + 1, u}
        (StackInGroupoids.prodPair a a) (StackInGroupoids.diagonal X)) := by
  refine ⟨fun h ↦ h.baseChange _, fun h ↦ .of_forall_exists_isFpqcCover hX fun T z ↦ ?_⟩
  obtain ⟨W, q, r, _, _, ⟨e⟩⟩ := ha.exists_comp_iso_comp_prodPair z
  exact ⟨W, q, inferInstance, (representableProperty_fst_iff_of_iso e _).2
    ((representableProperty_iff_of_sourceEquiv
      (twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} _ _ _)
      (twoFiberProduct.liftCompFst.{u + 1, u} _ _ _ _ _).symm).1 (h.baseChange _))⟩

end TauCeti.AlgebraicGeometry
