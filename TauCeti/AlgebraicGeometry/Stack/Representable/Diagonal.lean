/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Pi
public import TauCeti.AlgebraicGeometry.Stack.Representable.Equivalence
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.Diagonal.Pi

import TauCeti.AlgebraicGeometry.Stack.Representable.Comp
import TauCeti.AlgebraicGeometry.Stack.Representable.EssImage

/-!
# The diagonal of a stack in groupoids is representable iff its points are

For a stack in groupoids `X` over schemes, the diagonal `Δ : X ⟶ X × X` is representable by
algebraic spaces exactly when every morphism `x : h_T ⟶ X` from the stack of a scheme `T` is
(`StackInGroupoids.isRepresentableBySpaces_diagonal_iff`). This is the condition on the diagonal
in the definition of an algebraic stack (Stacks, Definition 94.12.1 (026O)), and it says that the
2-fibre products `T ×_X T'` of schemes over `X` are algebraic spaces.

Both directions compare 2-fibre products with base changes of the diagonal along the product
morphism `x × y : h_{T × T'} ⟶ X × X` (`StackInGroupoids.prodMap`) of `x : h_T ⟶ X` and
`y : h_{T'} ⟶ X`:

* For `x : h_T ⟶ X` and `y : h_{T'} ⟶ X`, the 2-fibre product `T' ×_X T` is the base change of
  `Δ` along `y × x : h_{T' × T} ⟶ X × X`, since the stack of the product scheme `T' × T` is the
  product of the stacks of `T'` and `T` (`isEquivalence_prod'_ofSheafMap_yoneda_map_app`).
* For `z = (a, b) : h_T ⟶ X × X`, the base change of `Δ` along `z` is the 2-fibre product of the
  diagonal `T ⟶ T × T` with `T ×_{a, X, b} T ⟶ T × T`, by the pasting law and the same
  comparison applied to `a × b`. When `b` is representable by algebraic spaces,
  `T ×_{a, X, b} T` is representable by an algebraic space, so this is a fibre product of algebraic
  spaces (`IsRepresentableBySpace.twoFiberProduct_ofSheafMap`).

Let `x` and `y : T ⟶ X` be sections of a morphism `q : X ⟶ T` to a scheme. The projections of
`T ×_{x, X, y} T` to `T` agree, so `T ×_{x, X, y} T ⟶ T × T` factors through the diagonal of `T`,
and the projection `T ×_{x, X, y} T ⟶ T` has every representable property of the diagonal of `X`.
For instance, if `X` is the classifying stack of a group `G` over `T` and `x = y` is the trivial
torsor, the projection is `G ⟶ T`.

## Main declarations

* `TauCeti.AlgebraicGeometry.StackInGroupoids.prodMap`: the product morphism of two morphisms from
  schemes to `X`, with `TauCeti.AlgebraicGeometry.StackInGroupoids.isoCompProdMap` for morphisms
  which factor through it.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.ofProdMapDiagonal`: the equivalence from the base
  change of the diagonal along `prodMap x y` to the 2-fibre product of `x` and `y`, with projections
  `TauCeti.AlgebraicGeometry.StackInGroupoids.ofProdMapDiagonalCompFst` and
  `TauCeti.AlgebraicGeometry.StackInGroupoids.ofProdMapDiagonalCompSnd`.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.representableProperty_fst_prodMap_comp_fst_iff`:
  representable properties of the projections to `T` of these two.
* `TauCeti.AlgebraicGeometry.twoFiberProduct_fst_eq_snd_of_section`,
  `TauCeti.AlgebraicGeometry.RepresentableProperty.fst_of_diagonal_of_section`: the statements on
  sections.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.isRepresentableBySpaces_diagonal_iff`: the diagonal
  is representable by algebraic spaces exactly when every morphism from a scheme is.
* `TauCeti.AlgebraicGeometry.IsRepresentableBySpaces.of_diagonal` and
  `TauCeti.AlgebraicGeometry.StackInGroupoids.isRepresentableBySpaces_diagonal_of_forall`: its two
  directions.
* `TauCeti.AlgebraicGeometry.IsRepresentableBySpaces.of_diagonal_of_isRepresentableBySpace`: if the
  diagonal is representable by algebraic spaces, so is every morphism from an algebraic space.

## References

* [Stacks Project, Definition 94.9.1](https://stacks.math.columbia.edu/tag/02ZW)
* [Stacks Project, Definition 94.12.1](https://stacks.math.columbia.edu/tag/026O)
-/

public noncomputable section

open CategoryTheory Bicategory Limits Opposite TauCeti.Stack
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.StackInGroupoids

open _root_.AlgebraicGeometry

universe u

section prodMap

variable {X : StackInGroupoids.{u}} {T T' W : Scheme.{u}}
  (x : (ofScheme T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
  (y : (ofScheme T').toSchPseudofunctor ⟶ X.toSchPseudofunctor)

/-- For morphisms `x : h_T ⟶ X` and `y : h_{T'} ⟶ X` from schemes to a stack in groupoids, the
product morphism `x × y : h_{T × T'} ⟶ X × X`, with components `x ∘ pr₁` and `y ∘ pr₂`. -/
@[expose]
def prodMap : (ofScheme (T ⨯ T')).toSchPseudofunctor ⟶
    Stack.pi.{u, u + 1, u} fun _ : ULift.{u} (Fin 2) ↦ X.toSchPseudofunctor :=
  Stack.pi.lift.{u, u + 1, u} fun i : ULift.{u} (Fin 2) ↦
    ![(ofSheafMap (Scheme.fppfTopology.yoneda.map (prod.fst : T ⨯ T' ⟶ T)) :
          (ofScheme (T ⨯ T')).toSchPseudofunctor ⟶ (ofScheme T).toSchPseudofunctor) ≫ x,
      (ofSheafMap (Scheme.fppfTopology.yoneda.map (prod.snd : T ⨯ T' ⟶ T')) :
          (ofScheme (T ⨯ T')).toSchPseudofunctor ⟶ (ofScheme T').toSchPseudofunctor) ≫ y] i.down

/-- Unfolds `prodMap x y` to the morphism to `X × X` with components `x ∘ pr₁` and `y ∘ pr₂`. -/
theorem prodMap_def : prodMap x y = Stack.pi.lift.{u, u + 1, u} fun i : ULift.{u} (Fin 2) ↦
    ![(ofSheafMap (Scheme.fppfTopology.yoneda.map (prod.fst : T ⨯ T' ⟶ T)) :
          (ofScheme (T ⨯ T')).toSchPseudofunctor ⟶ (ofScheme T).toSchPseudofunctor) ≫ x,
      (ofSheafMap (Scheme.fppfTopology.yoneda.map (prod.snd : T ⨯ T' ⟶ T')) :
          (ofScheme (T ⨯ T')).toSchPseudofunctor ⟶ (ofScheme T').toSchPseudofunctor) ≫ y] i.down :=
  rfl

/-- The first component of `prodMap x y` is `x ∘ pr₁`. -/
def prodMapCompπZero :
    prodMap x y ≫
        Stack.pi.π.{u, u + 1, u} (fun _ : ULift.{u} (Fin 2) ↦ X.toSchPseudofunctor) ⟨0⟩ ≅
      (ofSheafMap (Scheme.fppfTopology.yoneda.map (prod.fst : T ⨯ T' ⟶ T)) :
        (ofScheme (T ⨯ T')).toSchPseudofunctor ⟶ (ofScheme T).toSchPseudofunctor) ≫ x :=
  Stack.pi.liftCompπ.{u, u + 1, u} (fun i : ULift.{u} (Fin 2) ↦ ![_ ≫ x, _ ≫ y] i.down) ⟨0⟩

/-- The second component of `prodMap x y` is `y ∘ pr₂`. -/
def prodMapCompπOne :
    prodMap x y ≫
        Stack.pi.π.{u, u + 1, u} (fun _ : ULift.{u} (Fin 2) ↦ X.toSchPseudofunctor) ⟨1⟩ ≅
      (ofSheafMap (Scheme.fppfTopology.yoneda.map (prod.snd : T ⨯ T' ⟶ T')) :
        (ofScheme (T ⨯ T')).toSchPseudofunctor ⟶ (ofScheme T').toSchPseudofunctor) ≫ y :=
  Stack.pi.liftCompπ.{u, u + 1, u} (fun i : ULift.{u} (Fin 2) ↦ ![_ ≫ x, _ ≫ y] i.down) ⟨1⟩

@[simp]
lemma prodMapCompπZero_hom_as_app (S : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    (prodMapCompπZero x y).hom.as.app S = 𝟙 _ :=
  (rfl)

@[simp]
lemma prodMapCompπZero_inv_as_app (S : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    (prodMapCompπZero x y).inv.as.app S = 𝟙 _ :=
  (rfl)

@[simp]
lemma prodMapCompπOne_hom_as_app (S : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    (prodMapCompπOne x y).hom.as.app S = 𝟙 _ :=
  (rfl)

@[simp]
lemma prodMapCompπOne_inv_as_app (S : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    (prodMapCompπOne x y).inv.as.app S = 𝟙 _ :=
  (rfl)

section isoCompProdMap

variable {x y}
  {z : (ofScheme W).toSchPseudofunctor ⟶
    Stack.pi.{u, u + 1, u} fun _ : ULift.{u} (Fin 2) ↦ X.toSchPseudofunctor}
  {a : W ⟶ T} {b : W ⟶ T'}
  (e₀ : z ≫ Stack.pi.π.{u, u + 1, u} (fun _ : ULift.{u} (Fin 2) ↦ X.toSchPseudofunctor) ⟨0⟩ ≅
    (ofSheafMap (Scheme.fppfTopology.yoneda.map a) :
      (ofScheme W).toSchPseudofunctor ⟶ (ofScheme T).toSchPseudofunctor) ≫ x)
  (e₁ : z ≫ Stack.pi.π.{u, u + 1, u} (fun _ : ULift.{u} (Fin 2) ↦ X.toSchPseudofunctor) ⟨1⟩ ≅
    (ofSheafMap (Scheme.fppfTopology.yoneda.map b) :
      (ofScheme W).toSchPseudofunctor ⟶ (ofScheme T').toSchPseudofunctor) ≫ y)

/-- Isomorphisms of the components of `z : h_W ⟶ X × X` with `x ∘ a` and `y ∘ b`, for `a : W ⟶ T`
and `b : W ⟶ T'`, give an isomorphism of `z` with `prodMap x y ∘ (a, b)`. -/
def isoCompProdMap :
    z ≅ (ofSheafMap (Scheme.fppfTopology.yoneda.map (prod.lift a b)) :
      (ofScheme W).toSchPseudofunctor ⟶ (ofScheme (T ⨯ T')).toSchPseudofunctor) ≫ prodMap x y :=
  Stack.pi.isoMk.{u, u + 1, u} fun i ↦ match i with
    | ⟨0⟩ => e₀ ≪≫
        (ofSheafMapCompWhiskerRightIso ((Functor.map_comp _ _ _).symm.trans
          (congrArg _ (prod.lift_fst a b))) x).symm ≪≫
        whiskerLeftIso _ (prodMapCompπZero x y).symm ≪≫ (α_ _ _ _).symm
    | ⟨1⟩ => e₁ ≪≫
        (ofSheafMapCompWhiskerRightIso ((Functor.map_comp _ _ _).symm.trans
          (congrArg _ (prod.lift_snd a b))) y).symm ≪≫
        whiskerLeftIso _ (prodMapCompπOne x y).symm ≪≫ (α_ _ _ _).symm

/-- The first component of `isoCompProdMap e₀ e₁` is `e₀`, up to the identification of the first
component of `prodMap x y ∘ (a, b)` with `x ∘ a`. -/
@[simp]
lemma isoCompProdMap_hom_whiskerRight_π_zero :
    (isoCompProdMap e₀ e₁).hom ▷
        Stack.pi.π.{u, u + 1, u} (fun _ : ULift.{u} (Fin 2) ↦ X.toSchPseudofunctor) ⟨0⟩ =
      e₀.hom ≫
        (ofSheafMapCompWhiskerRightIso ((Functor.map_comp _ _ _).symm.trans
          (congrArg _ (prod.lift_fst a b))) x).inv ≫
        _ ◁ (prodMapCompπZero x y).inv ≫ (α_ _ _ _).inv :=
  Stack.pi.homMk_whiskerRight_π.{u, u + 1, u} _ _

/-- The second component of `isoCompProdMap e₀ e₁` is `e₁`, up to the identification of the second
component of `prodMap x y ∘ (a, b)` with `y ∘ b`. -/
@[simp]
lemma isoCompProdMap_hom_whiskerRight_π_one :
    (isoCompProdMap e₀ e₁).hom ▷
        Stack.pi.π.{u, u + 1, u} (fun _ : ULift.{u} (Fin 2) ↦ X.toSchPseudofunctor) ⟨1⟩ =
      e₁.hom ≫
        (ofSheafMapCompWhiskerRightIso ((Functor.map_comp _ _ _).symm.trans
          (congrArg _ (prod.lift_snd a b))) y).inv ≫
        _ ◁ (prodMapCompπOne x y).inv ≫ (α_ _ _ _).inv :=
  Stack.pi.homMk_whiskerRight_π.{u, u + 1, u} _ _

end isoCompProdMap

/-- The comparison from the base change of the diagonal of `X` along `prodMap x y` to the 2-fibre
product `T ×_X T'` of `x` and `y`. It is an equivalence on every fibre. -/
def ofProdMapDiagonal :
    twoFiberProduct.{u + 1, u} (prodMap x y) (diagonal X) ⟶ twoFiberProduct.{u + 1, u} x y :=
  twoFiberProduct.ofPiDiagonal.{u + 1, u} x y
    (ofSheafMap (Scheme.fppfTopology.yoneda.map (prod.fst : T ⨯ T' ⟶ T)))
    (ofSheafMap (Scheme.fppfTopology.yoneda.map (prod.snd : T ⨯ T' ⟶ T')))

/-- Unfolds `ofProdMapDiagonal` to the comparison `twoFiberProduct.ofPiDiagonal` for the projections
of `T × T'`. -/
theorem ofProdMapDiagonal_def : ofProdMapDiagonal x y = twoFiberProduct.ofPiDiagonal.{u + 1, u} x y
    (ofSheafMap (Scheme.fppfTopology.yoneda.map (prod.fst : T ⨯ T' ⟶ T)))
    (ofSheafMap (Scheme.fppfTopology.yoneda.map (prod.snd : T ⨯ T' ⟶ T'))) :=
  (rfl)

/-- The first projection after the comparison `ofProdMapDiagonal` is the projection to `T × T'`
followed by `pr₁`. As the fibres of `h_T` are discrete, there is only one such isomorphism. -/
def ofProdMapDiagonalCompFst :
    ofProdMapDiagonal x y ≫ twoFiberProduct.fst.{u + 1, u} x y ≅
      twoFiberProduct.fst.{u + 1, u} (prodMap x y) (diagonal X) ≫
        (ofSheafMap (Scheme.fppfTopology.yoneda.map (prod.fst : T ⨯ T' ⟶ T)) :
          (ofScheme (T ⨯ T')).toSchPseudofunctor ⟶ (ofScheme T).toSchPseudofunctor) :=
  twoFiberProduct.ofPiDiagonalCompFst.{u + 1, u} x y _ _

/-- The second projection after the comparison `ofProdMapDiagonal` is the projection to `T × T'`
followed by `pr₂`. As the fibres of `h_{T'}` are discrete, there is only one such isomorphism. -/
def ofProdMapDiagonalCompSnd :
    ofProdMapDiagonal x y ≫ twoFiberProduct.snd.{u + 1, u} x y ≅
      twoFiberProduct.fst.{u + 1, u} (prodMap x y) (diagonal X) ≫
        (ofSheafMap (Scheme.fppfTopology.yoneda.map (prod.snd : T ⨯ T' ⟶ T')) :
          (ofScheme (T ⨯ T')).toSchPseudofunctor ⟶ (ofScheme T').toSchPseudofunctor) :=
  twoFiberProduct.ofPiDiagonalCompSnd.{u + 1, u} x y _ _

/-- The base change of the diagonal of `X` along `prodMap x y` is the 2-fibre product
`T ×_X T'`. -/
instance isEquivalence_ofProdMapDiagonal_app (S : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    ((ofProdMapDiagonal x y).app S).toFunctor.IsEquivalence :=
  -- The instance argument is passed explicitly: the universe levels of the general instance
  -- `twoFiberProduct.isEquivalence_ofPiDiagonal_app` cannot be found by unification.
  twoFiberProduct.isEquivalence_ofPiDiagonal_app.{u + 1, u}
    (hpq := isEquivalence_prod'_ofSheafMap_yoneda_map_app T T' S)

/-- **Transfer between the projections to `T`.** For `x : h_T ⟶ X` and `y : h_{T'} ⟶ X`, the
composite of the base change of the diagonal of `X` along `prodMap x y : h_{T × T'} ⟶ X × X` with
the projection to `T` has the representable property `P` exactly when the projection
`T ×_X T' ⟶ T` of the 2-fibre product does. -/
theorem representableProperty_fst_prodMap_comp_fst_iff {P : MorphismProperty SchemePresheaf.{u}} :
    RepresentableProperty P (twoFiberProduct.fst.{u + 1, u} (prodMap x y) (diagonal X) ≫
      (ofSheafMap (Scheme.fppfTopology.yoneda.map (prod.fst : T ⨯ T' ⟶ T)) :
        (ofScheme (T ⨯ T')).toSchPseudofunctor ⟶ (ofScheme T).toSchPseudofunctor)) ↔
      RepresentableProperty P (twoFiberProduct.fst.{u + 1, u} x y) :=
  representableProperty_iff_of_sourceEquiv (ofProdMapDiagonal x y)
    (ofProdMapDiagonalCompFst x y).symm

end prodMap

/-- For sections `x` and `y : S ⟶ Z` of a morphism `q : Z ⟶ S` to a pseudofunctor with discrete
fibres, the two projections of `S ×_{x, Z, y} S` agree. -/
theorem _root_.TauCeti.AlgebraicGeometry.twoFiberProduct_fst_eq_snd_of_section
    {Z S : SchPseudofunctor.{u}} [∀ U, IsDiscrete (S.obj U)] {x y : S ⟶ Z} {q : Z ⟶ S}
    (e : x ≫ q ≅ 𝟙 S) (e' : y ≫ q ≅ 𝟙 S) :
    twoFiberProduct.fst.{u + 1, u} x y = twoFiberProduct.snd.{u + 1, u} x y :=
  -- They are isomorphic to their composites with `x ≫ q` and `y ≫ q`.
  Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete ((ρ_ _).symm ≪≫ whiskerLeftIso _ e.symm ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (twoFiberProduct.iso.{u + 1, u} x y) q ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ e' ≪≫ ρ_ _)

/-- **The projection of `T ×_X T` for sections.** Let `x` and `y : T ⟶ X` be sections of a morphism
`q : X ⟶ T` from a stack to a scheme. If the diagonal of `X` has the representable property `P`,
then so does the projection `T ×_{x, X, y} T ⟶ T`. -/
theorem _root_.TauCeti.AlgebraicGeometry.RepresentableProperty.fst_of_diagonal_of_section
    {P : MorphismProperty SchemePresheaf.{u}} {X : StackInGroupoids.{u}}
    (h : RepresentableProperty P (diagonal X)) {T : Scheme.{u}}
    {x y : (ofScheme T).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {q : X.toSchPseudofunctor ⟶ (ofScheme T).toSchPseudofunctor}
    (e : x ≫ q ≅ 𝟙 _) (e' : y ≫ q ≅ 𝟙 _) :
    RepresentableProperty P (twoFiberProduct.fst.{u + 1, u} x y) := by
  let π := twoFiberProduct.fst.{u + 1, u} (prodMap x y) (diagonal X)
  let p₁ : (ofScheme (T ⨯ T)).toSchPseudofunctor ⟶ (ofScheme T).toSchPseudofunctor :=
    ofSheafMap (Scheme.fppfTopology.yoneda.map prod.fst)
  let δ : (ofScheme T).toSchPseudofunctor ⟶ (ofScheme (T ⨯ T)).toSchPseudofunctor :=
    ofSheafMap (Scheme.fppfTopology.yoneda.map (prod.lift (𝟙 T) (𝟙 T)))
  have hδ (c : T ⨯ T ⟶ T) (hc : prod.lift (𝟙 T) (𝟙 T) ≫ c = 𝟙 T) :
      δ ≫ (ofSheafMap (Scheme.fppfTopology.yoneda.map c) :
        (ofScheme (T ⨯ T)).toSchPseudofunctor ⟶ (ofScheme T).toSchPseudofunctor) = 𝟙 _ :=
    Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete ((ofSheafMapComp _ _).symm ≪≫
      eqToIso (congrArg _ ((Functor.map_comp _ _ _).symm.trans
        ((congrArg _ hc).trans (CategoryTheory.Functor.map_id _ T)))) ≪≫ ofSheafMapId _)
  -- The projections of `T ×_X T` agree, so `π : T ×_X T ⟶ T × T` is the first one followed by the
  -- diagonal `δ` of `T`.
  have hπ : (π ≫ p₁) ≫ δ = π :=
    hom_ofScheme_prod_ext
      (Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete (α_ _ _ _ ≪≫
        whiskerLeftIso _ (eqToIso (hδ _ (prod.lift_fst _ _))) ≪≫ ρ_ _))
      (Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete (α_ _ _ _ ≪≫
        whiskerLeftIso _ (eqToIso (hδ _ (prod.lift_snd _ _))) ≪≫ ρ_ _ ≪≫
        (ofProdMapDiagonalCompFst x y).symm ≪≫
        whiskerLeftIso _ (eqToIso (twoFiberProduct_fst_eq_snd_of_section e e')) ≪≫
        ofProdMapDiagonalCompSnd x y))
  have : Mono (prod.lift (𝟙 T) (𝟙 T)) := mono_of_mono_fac (prod.lift_fst _ _)
  -- As `δ` is fully faithful, it can be cancelled.
  exact (representableProperty_fst_prodMap_comp_fst_iff x y).1
    (RepresentableProperty.of_comp
      (X := StackInGroupoids.twoFiberProduct (prodMap x y) (diagonal X))
      (Y := ofScheme T) (Z := ofScheme (T ⨯ T)) (g := δ) (hπ.symm ▸ h.baseChange _)
      ((Hom.isFiberwiseFullyFaithful_ofSheafMap_iff _).2 inferInstance))

/-- If the diagonal of a stack in groupoids `X` is representable by algebraic spaces, so is every
morphism `x : h_T ⟶ X` from the stack of a scheme. -/
theorem _root_.TauCeti.AlgebraicGeometry.IsRepresentableBySpaces.of_diagonal
    {X : StackInGroupoids.{u}} (h : IsRepresentableBySpaces (diagonal X)) {T : Scheme.{u}}
    (x : (ofScheme T).toSchPseudofunctor ⟶ X.toSchPseudofunctor) :
    IsRepresentableBySpaces x := (isRepresentableBySpaces_iff _).2 fun T' y ↦ by
  -- For `y : h_{T'} ⟶ X`, the 2-fibre product `T' ×_X T` is the base change of the diagonal along
  -- `prodMap y x : h_{T' × T} ⟶ X × X`.
  exact (isRepresentableBySpace_iff_of_isEquivalence (ofProdMapDiagonal y x)).1
    ((isRepresentableBySpaces_iff _).1 h _)

/-- If the diagonal of a stack in groupoids `X` is representable by algebraic spaces, so is every
morphism to `X` from a pseudofunctor representable by an algebraic space. -/
theorem
    _root_.TauCeti.AlgebraicGeometry.IsRepresentableBySpaces.of_diagonal_of_isRepresentableBySpace
    {X : StackInGroupoids.{u}} (h : IsRepresentableBySpaces (diagonal X)) {P : SchPseudofunctor.{u}}
    (hP : IsRepresentableBySpace P) (x : P ⟶ X.toSchPseudofunctor) :
    IsRepresentableBySpaces x := (isRepresentableBySpaces_iff _).2 fun _ y ↦
  (isRepresentableBySpace_iff_of_isEquivalence (twoFiberProduct.swap.{u + 1, u} y x)).2
    ((h.of_diagonal y).isRepresentableBySpace_twoFiberProduct hP x)

/-- If every morphism from the stack of a scheme to a stack in groupoids `X` is representable by
algebraic spaces, so is the diagonal of `X`. -/
theorem isRepresentableBySpaces_diagonal_of_forall {X : StackInGroupoids.{u}}
    (h : ∀ ⦃T : Scheme.{u}⦄ (x : (ofScheme T).toSchPseudofunctor ⟶ X.toSchPseudofunctor),
      IsRepresentableBySpaces x) :
    IsRepresentableBySpaces (diagonal X) := (isRepresentableBySpaces_iff _).2 fun T z ↦ by
  -- The two components `a` and `b` of `z`.
  let π := Stack.pi.π.{u, u + 1, u} (fun _ : ULift.{u} (Fin 2) ↦ X.toSchPseudofunctor)
  let a := z ≫ π ⟨0⟩
  let b := z ≫ π ⟨1⟩
  let d : (ofScheme T).toSchPseudofunctor ⟶ (ofScheme (T ⨯ T)).toSchPseudofunctor :=
    ofSheafMap (Scheme.fppfTopology.yoneda.map (prod.lift (𝟙 T) (𝟙 T)))
  -- The base change of the diagonal along `prodMap a b` is `T ×_{a, X, b} T`, representable by an
  -- algebraic space since `b` is representable by algebraic spaces.
  have hw : IsRepresentableBySpace (Stack.twoFiberProduct.{u + 1, u} (prodMap a b) (diagonal X)) :=
    (isRepresentableBySpace_iff_of_isEquivalence (ofProdMapDiagonal a b)).2
      ((isRepresentableBySpaces_iff _).1 (h b) a)
  -- Its base change along the diagonal `d : h_T ⟶ h_{T × T}` is a fibre product of algebraic
  -- spaces.
  have hd : IsRepresentableBySpace (Stack.twoFiberProduct.{u + 1, u} d
      (twoFiberProduct.fst.{u + 1, u} (prodMap a b) (diagonal X))) :=
    (isRepresentableBySpace_iff_of_isEquivalence (twoFiberProduct.swap.{u + 1, u} _ _)).1
      (hw.twoFiberProduct_ofSheafMap (Spaces.IsAlgebraicSpace.yoneda_obj _)
        (Spaces.IsAlgebraicSpace.yoneda_obj _) _ _)
  -- So `z ≅ d ≫ prodMap a b`, and the base change of the diagonal along `z` is that along
  -- `d ≫ prodMap a b`, which is the base change above by the pasting law.
  let i : 𝟙 (ofScheme T).toSchPseudofunctor ≅ ofSheafMap (Scheme.fppfTopology.yoneda.map (𝟙 T)) :=
    (ofSheafMapId _).symm ≪≫ eqToIso (by rw [CategoryTheory.Functor.map_id])
  let e : z ≅ d ≫ prodMap a b := isoCompProdMap
    ((λ_ a).symm ≪≫ whiskerRightIso i a) ((λ_ b).symm ≪≫ whiskerRightIso i b)
  exact (isRepresentableBySpace_twoFiberProduct_iff_of_iso e _).2
    ((isRepresentableBySpace_iff_of_isEquivalence
      (twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} (prodMap a b) (diagonal X) d)).1 hd)

/-- **The diagonal is representable exactly when the points are.** The diagonal
`Δ : X ⟶ X × X` of a stack in groupoids is representable by algebraic spaces exactly when every
morphism `h_T ⟶ X` from the stack of a scheme is. -/
theorem isRepresentableBySpaces_diagonal_iff (X : StackInGroupoids.{u}) :
    IsRepresentableBySpaces (diagonal X) ↔
      ∀ ⦃T : Scheme.{u}⦄ (x : (ofScheme T).toSchPseudofunctor ⟶ X.toSchPseudofunctor),
        IsRepresentableBySpaces x :=
  ⟨fun h _ x ↦ h.of_diagonal x, isRepresentableBySpaces_diagonal_of_forall⟩

end TauCeti.AlgebraicGeometry.StackInGroupoids
