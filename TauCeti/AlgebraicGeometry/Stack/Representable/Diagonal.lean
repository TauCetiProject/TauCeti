/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Pi
public import TauCeti.AlgebraicGeometry.Stack.Representable
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.Diagonal.Pi

/-!
# The diagonal of a stack in groupoids is representable iff its points are

For a stack in groupoids `X` over schemes, the diagonal `Δ : X ⟶ X × X` is representable by
algebraic spaces exactly when every morphism `x : h_T ⟶ X` from the stack of a scheme `T` is
(`StackInGroupoids.isRepresentableBySpaces_diagonal_iff`). This is the condition on the diagonal
in the definition of an algebraic stack (Stacks, Definition 94.12.1 (026O)), and it says that the
2-fibre products `T ×_X T'` of schemes over `X` are algebraic spaces.

Both directions compare 2-fibre products with base changes of the diagonal
(`TauCeti.Stack.twoFiberProduct.ofPiDiagonal`):

* For `x : h_T ⟶ X` and `y : h_{T'} ⟶ X`, the 2-fibre product `T' ×_X T` is the base change of
  `Δ` along `(y, x) : h_{T' × T} ⟶ X × X`, since the stack of the product scheme `T' × T` is the
  product of the stacks of `T'` and `T` (`isEquivalence_prod'_ofSheafMap_yoneda_map_app`).
* For `z = (a, b) : h_T ⟶ X × X`, the base change of `Δ` along `z` is the 2-fibre product of the
  diagonal `T ⟶ T × T` with `T ×_{a, X, b} T ⟶ T × T`, by the pasting law and the same
  comparison applied to `(a ∘ pr₁, b ∘ pr₂)`. When `b` is representable by algebraic spaces,
  `T ×_{a, X, b} T` is representable by an algebraic space, so this is a fibre product of algebraic
  spaces (`IsRepresentableBySpace.twoFiberProduct_ofSheafMap`).

## Main declarations

* `TauCeti.AlgebraicGeometry.StackInGroupoids.isEquivalence_prod'_ofSheafMap_yoneda_map_app`: the
  projections of a product of schemes induce an equivalence from each fibre of the stack of the
  product to the product of the fibres.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.isRepresentableBySpaces_diagonal_iff`: the diagonal
  is representable by algebraic spaces exactly when every morphism from a scheme is.
* `TauCeti.AlgebraicGeometry.IsRepresentableBySpaces.of_diagonal` and
  `TauCeti.AlgebraicGeometry.StackInGroupoids.isRepresentableBySpaces_diagonal_of_forall`: its two
  directions.

## References

* [Stacks Project, Definition 94.9.1](https://stacks.math.columbia.edu/tag/02ZW)
* [Stacks Project, Definition 94.12.1](https://stacks.math.columbia.edu/tag/026O)
-/

public section

open CategoryTheory Bicategory Limits Opposite TauCeti.Stack
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.StackInGroupoids

open _root_.AlgebraicGeometry

universe u

/-- **The stack of a product of schemes is the product of the stacks.** On the fibre over every
scheme `U`, the morphisms of stacks induced by the projections of `T × T'` form an equivalence
from the morphisms `U ⟶ T × T'` to the pairs of morphisms `U ⟶ T` and `U ⟶ T'`. -/
instance isEquivalence_prod'_ofSheafMap_yoneda_map_app (T T' : Scheme.{u})
    (S : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    (((ofSheafMap (Scheme.fppfTopology.yoneda.map (prod.fst : T ⨯ T' ⟶ T))).app S).toFunctor.prod'
      ((ofSheafMap (Scheme.fppfTopology.yoneda.map
        (prod.snd : T ⨯ T' ⟶ T'))).app S).toFunctor).IsEquivalence := by
  obtain ⟨⟨U⟩⟩ := S
  -- An object of a fibre of the stack of a scheme is the morphism it corresponds to, and the
  -- projections compose it with the projections of the product.
  have hfst (M : (ofSheaf (Scheme.fppfTopology.yoneda.obj (T ⨯ T'))).toSchPseudofunctor.obj
      (.mk (op U))) :
      ofSheaf.objEquiv _ U (((ofSheafMap (Scheme.fppfTopology.yoneda.map
        (prod.fst : T ⨯ T' ⟶ T))).app _).toFunctor.obj M) =
          ofSheaf.objEquiv (Scheme.fppfTopology.yoneda.obj (T ⨯ T')) U M ≫ prod.fst :=
    ofSheaf.objEquiv_ofSheafMap_app_toFunctor_obj _ _ M
  have hsnd (M : (ofSheaf (Scheme.fppfTopology.yoneda.obj (T ⨯ T'))).toSchPseudofunctor.obj
      (.mk (op U))) :
      ofSheaf.objEquiv _ U (((ofSheafMap (Scheme.fppfTopology.yoneda.map
        (prod.snd : T ⨯ T' ⟶ T'))).app _).toFunctor.obj M) =
          ofSheaf.objEquiv (Scheme.fppfTopology.yoneda.obj (T ⨯ T')) U M ≫ prod.snd :=
    ofSheaf.objEquiv_ofSheafMap_app_toFunctor_obj _ _ M
  exact
    { faithful := ⟨fun {_ _} _ _ _ ↦ Subsingleton.elim _ _⟩
      full := ⟨fun {M N} φ ↦ by
        have h : M = N := (ofSheaf.objEquiv _ U).injective <| prod.hom_ext
          (by rw [← hfst, ← hfst]; exact congrArg _ (IsDiscrete.eq_of_hom φ.1))
          (by rw [← hsnd, ← hsnd]; exact congrArg _ (IsDiscrete.eq_of_hom φ.2))
        exact ⟨eqToHom h, Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩⟩
      essSurj := ⟨fun ⟨x, y⟩ ↦ by
        let M := (ofSheaf.objEquiv (Scheme.fppfTopology.yoneda.obj (T ⨯ T')) U).symm
          (prod.lift (ofSheaf.objEquiv _ U x) (ofSheaf.objEquiv _ U y))
        refine ⟨M, ⟨Iso.prod (eqToIso ((ofSheaf.objEquiv _ U).injective ?_))
          (eqToIso ((ofSheaf.objEquiv _ U).injective ?_))⟩⟩
        · exact (hfst M).trans (by simp [M])
        · exact (hsnd M).trans (by simp [M])⟩ }

/-- If the diagonal of a stack in groupoids `X` is representable by algebraic spaces, so is every
morphism `x : h_T ⟶ X` from the stack of a scheme: for `y : h_{T'} ⟶ X`, the 2-fibre product
`T' ×_X T` is the base change of the diagonal along `(y, x) : h_{T' × T} ⟶ X × X`. -/
theorem _root_.TauCeti.AlgebraicGeometry.IsRepresentableBySpaces.of_diagonal
    {X : StackInGroupoids.{u}} (h : IsRepresentableBySpaces (diagonal X)) {T : Scheme.{u}}
    (x : (ofScheme T).toSchPseudofunctor ⟶ X.toSchPseudofunctor) :
    IsRepresentableBySpaces x := (isRepresentableBySpaces_iff _).2 fun T' y ↦ by
  let p := ofSheafMap (Scheme.fppfTopology.yoneda.map (prod.fst : T' ⨯ T ⟶ T'))
  let q := ofSheafMap (Scheme.fppfTopology.yoneda.map (prod.snd : T' ⨯ T ⟶ T))
  -- The instance argument is passed explicitly: the universe levels of the general instance
  -- `twoFiberProduct.isEquivalence_ofPiDiagonal_app` cannot be found by unification.
  have (S : LocallyDiscrete Scheme.{u}ᵒᵖ) :
      ((twoFiberProduct.ofPiDiagonal.{u + 1, u} y x p q).app S).toFunctor.IsEquivalence :=
    twoFiberProduct.isEquivalence_ofPiDiagonal_app.{u + 1, u}
      (hpq := isEquivalence_prod'_ofSheafMap_yoneda_map_app T' T S)
  exact (isRepresentableBySpace_iff_of_isEquivalence
    (twoFiberProduct.ofPiDiagonal.{u + 1, u} y x p q)).1
    ((isRepresentableBySpaces_iff _).1 h _)

/-- If every morphism from the stack of a scheme to a stack in groupoids `X` is representable by
algebraic spaces, so is the diagonal of `X`. For `z = (a, b) : h_T ⟶ X × X`, the base change of
the diagonal along `z` is the 2-fibre product of the diagonal `h_T ⟶ h_{T × T}` with the base
change `T ×_{a, X, b} T ⟶ h_{T × T}` of the diagonal along `(a ∘ pr₁, b ∘ pr₂)`, and the latter is
representable by an algebraic space because `b` is representable by algebraic spaces; so it is a
fibre product of algebraic spaces. -/
theorem isRepresentableBySpaces_diagonal_of_forall {X : StackInGroupoids.{u}}
    (h : ∀ ⦃T : Scheme.{u}⦄ (x : (ofScheme T).toSchPseudofunctor ⟶ X.toSchPseudofunctor),
      IsRepresentableBySpaces x) :
    IsRepresentableBySpaces (diagonal X) := (isRepresentableBySpaces_iff _).2 fun T z ↦ by
  -- The two components `a` and `b` of `z`, and `w = (a ∘ pr₁, b ∘ pr₂) : h_{T × T} ⟶ X × X`.
  let π := Stack.pi.π.{u, u + 1, u} (fun _ : ULift.{u} (Fin 2) ↦ X.toSchPseudofunctor)
  let a := z ≫ π ⟨0⟩
  let b := z ≫ π ⟨1⟩
  let p : (ofScheme (T ⨯ T)).toSchPseudofunctor ⟶ (ofScheme T).toSchPseudofunctor :=
    ofSheafMap (Scheme.fppfTopology.yoneda.map prod.fst)
  let q : (ofScheme (T ⨯ T)).toSchPseudofunctor ⟶ (ofScheme T).toSchPseudofunctor :=
    ofSheafMap (Scheme.fppfTopology.yoneda.map prod.snd)
  let d : (ofScheme T).toSchPseudofunctor ⟶ (ofScheme (T ⨯ T)).toSchPseudofunctor :=
    ofSheafMap (Scheme.fppfTopology.yoneda.map (prod.lift (𝟙 T) (𝟙 T)))
  let w := Stack.pi.lift.{u, u + 1, u} fun i : ULift.{u} (Fin 2) ↦ ![p ≫ a, q ≫ b] i.down
  -- The base change of the diagonal along `w` is `T ×_{a, X, b} T`, representable by an
  -- algebraic space since `b` is representable by algebraic spaces. As in
  -- `IsRepresentableBySpaces.of_diagonal`, the instance argument is passed explicitly.
  have (S : LocallyDiscrete Scheme.{u}ᵒᵖ) :
      ((twoFiberProduct.ofPiDiagonal.{u + 1, u} a b p q).app S).toFunctor.IsEquivalence :=
    twoFiberProduct.isEquivalence_ofPiDiagonal_app.{u + 1, u}
      (hpq := isEquivalence_prod'_ofSheafMap_yoneda_map_app T T S)
  have hw : IsRepresentableBySpace (twoFiberProduct.{u + 1, u} w (diagonal X)) :=
    (isRepresentableBySpace_iff_of_isEquivalence
      (twoFiberProduct.ofPiDiagonal.{u + 1, u} a b p q)).2
      ((isRepresentableBySpaces_iff _).1 (h b) a)
  -- Its base change along the diagonal `d : h_T ⟶ h_{T × T}` is a fibre product of algebraic
  -- spaces.
  have hd : IsRepresentableBySpace (twoFiberProduct.{u + 1, u} d
      (twoFiberProduct.fst.{u + 1, u} w (diagonal X))) :=
    (isRepresentableBySpace_iff_of_isEquivalence (twoFiberProduct.swap.{u + 1, u} _ _)).1
      (hw.twoFiberProduct_ofSheafMap (Spaces.IsAlgebraicSpace.yoneda_obj _)
        (Spaces.IsAlgebraicSpace.yoneda_obj _) _ _)
  -- `d ≫ p` and `d ≫ q` are the identity of `h_T`.
  let dComp (f : T ⨯ T ⟶ T) (hf : prod.lift (𝟙 T) (𝟙 T) ≫ f = 𝟙 T) :
      d ≫ (ofSheafMap (Scheme.fppfTopology.yoneda.map f) :
        (ofScheme (T ⨯ T)).toSchPseudofunctor ⟶ (ofScheme T).toSchPseudofunctor) ≅
          𝟙 (ofScheme T).toSchPseudofunctor :=
    (ofSheafMapComp _ _).symm ≪≫
      eqToIso (by rw [← CategoryTheory.Functor.map_comp, hf, CategoryTheory.Functor.map_id]) ≪≫
        ofSheafMapId _
  -- So `z ≅ d ≫ w`, and the base change of the diagonal along `z` is that along `d ≫ w`, which
  -- is the base change above by the pasting law.
  let ρ := Stack.pi.liftCompπ.{u, u + 1, u} fun i : ULift.{u} (Fin 2) ↦ ![p ≫ a, q ≫ b] i.down
  let e : z ≅ d ≫ w := Stack.pi.isoMk.{u, u + 1, u} fun i ↦ match i with
    | ⟨0⟩ => (λ_ a).symm ≪≫ whiskerRightIso (dComp _ (prod.lift_fst _ _)).symm a ≪≫ α_ d p a ≪≫
        whiskerLeftIso d (ρ ⟨0⟩).symm ≪≫ (α_ d w (π ⟨0⟩)).symm
    | ⟨1⟩ => (λ_ b).symm ≪≫ whiskerRightIso (dComp _ (prod.lift_snd _ _)).symm b ≪≫ α_ d q b ≪≫
        whiskerLeftIso d (ρ ⟨1⟩).symm ≪≫ (α_ d w (π ⟨1⟩)).symm
  exact (isRepresentableBySpace_twoFiberProduct_iff_of_iso e _).2
    ((isRepresentableBySpace_iff_of_isEquivalence
      (twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} w (diagonal X) d)).1 hd)

/-- **The diagonal is representable exactly when the points are.** The diagonal
`Δ : X ⟶ X × X` of a stack in groupoids is representable by algebraic spaces exactly when every
morphism `h_T ⟶ X` from the stack of a scheme is (the API `diag_representable_iff` of the
roadmap). -/
theorem isRepresentableBySpaces_diagonal_iff (X : StackInGroupoids.{u}) :
    IsRepresentableBySpaces (diagonal X) ↔
      ∀ ⦃T : Scheme.{u}⦄ (x : (ofScheme T).toSchPseudofunctor ⟶ X.toSchPseudofunctor),
        IsRepresentableBySpaces x :=
  ⟨fun h _ x ↦ h.of_diagonal x, isRepresentableBySpaces_diagonal_of_forall⟩

end TauCeti.AlgebraicGeometry.StackInGroupoids
