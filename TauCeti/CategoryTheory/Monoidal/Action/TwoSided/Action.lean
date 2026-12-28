/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Action.End
public import TauCeti.CategoryTheory.Monoidal.Action.TwoSided.Deligne
import TauCeti.CategoryTheory.Monoidal.Action.Pentagon

/-!
# The two-sided action of `C ⊠ Cᴹᵒᵖ` on `C`

Let `C` be a `k`-linear monoidal category with finite biproducts. The Deligne product
`C ⊠ Cᴹᵒᵖ` acts on `C` from the left by tensoring on both sides, `(X ⊠ Y) ⊙ Z ≅ X ⊗ (Z ⊗ Y)`.
This file makes the functor `TauCeti.DeligneProduct.twoSidedTensorFunctor` to endofunctors of `C`
monoidal, by its comparisons with the tensor product and the tensor unit; the action is the one
defined by this monoidal functor. What is left to prove is the pentagon identity. Both sides of it
are natural and additive in the three objects of `C ⊠ Cᴹᵒᵖ`, so it suffices to check it on pairs
`X ⊠ Y`, where it is the pentagon identity of the action
`TauCeti.DeligneProduct.twoSidedLinearTensorAction` of the linear tensor product.

The action is `k`-linear in both variables. It makes `C` a module category over `C ⊠ Cᴹᵒᵖ`, in which
the internal endomorphisms of the unit are the canonical algebra of `C`.

## Main declarations

* `TauCeti.DeligneProduct.twoSidedTensorFunctorMopMonoidal`: the monoidal structure of
  `twoSidedTensorFunctor`, with values in the monoidal opposite of the endofunctors of `C`;
* `TauCeti.DeligneProduct.twoSidedTensorAction`: the action of `C ⊠ Cᴹᵒᵖ` on `C`;
* `TauCeti.DeligneProduct.actionObjPairIso`: the isomorphism `(X ⊠ Y) ⊙ Z ≅ X ⊗ (Z ⊗ Y)`, natural in
  the three objects, with `TauCeti.DeligneProduct.actionAssocIso_hom_actionObjPairIso_hom` and
  `TauCeti.DeligneProduct.actionUnitIso_hom_eq` computing the associator and the unitor of the
  action on pairs;
* `TauCeti.DeligneProduct.twoSidedTensorAction_actionObj` and its companions express the data of the
  action through `twoSidedTensorFunctor` and its comparisons.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15],
  Definition 7.1.1 and Example 7.4.2.
-/

public section

open CategoryTheory MonoidalCategory MonoidalOpposite Limits
open scoped MonoidalLeftAction

namespace TauCeti.DeligneProduct

universe w u

variable (k : Type w) [CommSemiring k] (C : Type u) [Category.{u} C]
  [Preadditive C] [CategoryTheory.Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [HasFiniteBiproducts C]

section Naturality

variable {k C}

-- The source and the target of `twoSidedTensorAssocNatIso` are composites of functors. On objects
-- and morphisms they reduce to the expressions in `twoSidedTensorFunctor` used below, so the
-- naturality statements for `assocHom` are components of the naturality of
-- `twoSidedTensorAssocNatIso`.

/-- The components of the comparison `twoSidedTensorAssocNatIso`. -/
private noncomputable abbrev assocHom (M N : DeligneProduct k C Cᴹᵒᵖ) (Z : C) :
    ((twoSidedTensorFunctor k C).obj (M ⊗ N)).obj Z ⟶
      ((twoSidedTensorFunctor k C).obj M).obj (((twoSidedTensorFunctor k C).obj N).obj Z) :=
  (((twoSidedTensorAssocNatIso k C).hom.app M).app N).app Z

private theorem assocHom_naturality_left {M M' : DeligneProduct k C Cᴹᵒᵖ}
    (f : M ⟶ M') (N : DeligneProduct k C Cᴹᵒᵖ) (Z : C) :
    ((twoSidedTensorFunctor k C).map (f ▷ N)).app Z ≫ assocHom M' N Z =
      assocHom M N Z ≫ ((twoSidedTensorFunctor k C).map f).app _ :=
  congr((($((twoSidedTensorAssocNatIso k C).hom.naturality f)).app N).app Z)

private theorem assocHom_naturality_middle (M : DeligneProduct k C Cᴹᵒᵖ)
    {N N' : DeligneProduct k C Cᴹᵒᵖ} (g : N ⟶ N') (Z : C) :
    ((twoSidedTensorFunctor k C).map (M ◁ g)).app Z ≫ assocHom M N' Z =
      assocHom M N Z ≫
        ((twoSidedTensorFunctor k C).obj M).map (((twoSidedTensorFunctor k C).map g).app Z) :=
  congr(($(((twoSidedTensorAssocNatIso k C).hom.app M).naturality g)).app Z)

private theorem assocHom_naturality_right (M N : DeligneProduct k C Cᴹᵒᵖ)
    {Z Z' : C} (h : Z ⟶ Z') :
    ((twoSidedTensorFunctor k C).obj (M ⊗ N)).map h ≫ assocHom M N Z' =
      assocHom M N Z ≫
        ((twoSidedTensorFunctor k C).obj M).map (((twoSidedTensorFunctor k C).obj N).map h) :=
  (((twoSidedTensorAssocNatIso k C).hom.app M).app N).naturality h

section

attribute [local instance] twoSidedLinearTensorAction

/-- The pentagon identity on pairs is that of the action of the linear tensor product. -/
private theorem pentagon_embedding (P Q R : LinearTensor k C Cᴹᵒᵖ) (Z : C) :
    (twoSidedTensorFunctor k C).ActionPentagon assocHom
      ((Mat_.embedding _).obj P) ((Mat_.embedding _).obj Q) ((Mat_.embedding _).obj R) Z :=
  Functor.actionPentagon_of_restriction assocHom_naturality_left assocHom_naturality_middle
    (Mat_.embedding _)
    -- The action `twoSidedLinearTensorAction` is defined by `twoSidedLinearTensorFunctor`, the
    -- target of `tensorEmbeddingIso`: its `P ⊙ₗ Z`, `f ⊵ₗ Z` and `P ⊴ₗ h` reduce to
    -- `(F.obj P).obj Z`, `(F.map f).app Z` and `(F.obj P).map h` for this functor `F`. So the next
    -- three arguments are the components of `tensorEmbeddingIso` and their naturality in the pair
    -- and in the object.
    (fun P Z ↦ ((tensorEmbeddingIso k C).app P).app Z)
    (fun f Z ↦ congr(($((tensorEmbeddingIso k C).hom.naturality f)).app Z))
    (fun P _ _ h ↦ ((tensorEmbeddingIso k C).hom.app P).naturality h)
    (fun P Q Z ↦ by
      refine (congrArg _ (twoSidedTensorAssocNatIso_hom_app_embedding k C P Q Z)).trans ?_
      rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, Functor.Monoidal.δ_μ,
        CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
      -- The components of `tensorEmbeddingIso` at a pair, applied to an object, are the given ones.
      rfl)
    P Q R Z

end

/-- The pentagon identity extends from pairs to all objects of `C ⊠ Cᴹᵒᵖ`, one variable at a
time. -/
private theorem pentagon_assocHom (M N K : DeligneProduct k C Cᴹᵒᵖ) (Z : C) :
    (twoSidedTensorFunctor k C).ActionPentagon assocHom M N K Z := by
  -- In each step, the source of the pentagon identity is by definition the value at the varying
  -- object of the composite functor given to `Functor.map_hom_ext_on_embedding`.
  have h₁ (P Q : LinearTensor k C Cᴹᵒᵖ) (K : DeligneProduct k C Cᴹᵒᵖ) :
      (twoSidedTensorFunctor k C).ActionPentagon assocHom
        ((Mat_.embedding _).obj P) ((Mat_.embedding _).obj Q) K Z :=
    (Functor.actionPentagon_iff ..).2 <| Functor.map_hom_ext_on_embedding
      (tensorLeft ((Mat_.embedding _).obj P ⊗ (Mat_.embedding _).obj Q) ⋙
        twoSidedTensorFunctor k C ⋙ (evaluation C C).obj Z) fun R u ↦ by
          simpa only [Functor.comp_map, evaluation_obj_map, curriedTensor_obj_map] using
            (pentagon_embedding P Q R Z).comp_right assocHom_naturality_middle
              assocHom_naturality_right u
  have h₂ (P : LinearTensor k C Cᴹᵒᵖ) (N K : DeligneProduct k C Cᴹᵒᵖ) :
      (twoSidedTensorFunctor k C).ActionPentagon assocHom ((Mat_.embedding _).obj P) N K Z :=
    (Functor.actionPentagon_iff ..).2 <| Functor.map_hom_ext_on_embedding
      (tensorLeft ((Mat_.embedding _).obj P) ⋙ tensorRight K ⋙
        twoSidedTensorFunctor k C ⋙ (evaluation C C).obj Z) fun Q u ↦ by
          simpa only [Functor.comp_map, evaluation_obj_map, curriedTensor_obj_map,
            Functor.flip_obj_map, curriedTensor_map_app] using
            (h₁ P Q K).comp_middle assocHom_naturality_left assocHom_naturality_middle u
  exact (Functor.actionPentagon_iff ..).2 <| Functor.map_hom_ext_on_embedding
    (tensorRight N ⋙ tensorRight K ⋙ twoSidedTensorFunctor k C ⋙ (evaluation C C).obj Z)
      fun P u ↦ by
        simpa only [Functor.comp_map, evaluation_obj_map, Functor.flip_obj_map,
          curriedTensor_map_app] using
          (h₂ P N K).comp_left assocHom_naturality_left u

end Naturality

section Monoidal

attribute [local instance] endofunctorMonoidalCategory

attribute [local ext] MonoidalOpposite.hom_ext

/-- The functor `twoSidedTensorFunctor` is monoidal for the composition of endofunctors, in the
order in which `M ⊗ N` corresponds to `N` followed by `M`. The comparisons are
`twoSidedTensorAssocNatIso` and `twoSidedTensorUnitIso`. -/
noncomputable instance twoSidedTensorFunctorMopMonoidal :
    (twoSidedTensorFunctor k C ⋙ mopFunctor (C ⥤ C)).Monoidal :=
  -- The tensor product of endofunctors is their composition, so on components the axioms are by
  -- definition the statements about `assocHom` and `twoSidedTensorUnitIso` used below, up to the
  -- identity components of the associator and the unitors of `C ⥤ C`.
  Functor.CoreMonoidal.toMonoidal <| Functor.CoreMonoidal.mk'
    (εIso := (twoSidedTensorUnitIso k C).symm.mop)
    (μIso := fun M N ↦ (((twoSidedTensorAssocNatIso k C).app M).app N).symm.mop)
    (μIso_inv_natural_left := fun f N ↦ by
      ext Z
      exact (assocHom_naturality_left f N Z).symm)
    (μIso_inv_natural_right := fun M g ↦ by
      ext Z
      exact (assocHom_naturality_middle M g Z).symm)
    (oplax_associativity := fun M N K ↦ by
      ext Z
      exact (congrArg _ (Category.comp_id _)).trans
        ((Functor.actionPentagon_iff ..).1 (pentagon_assocHom M N K Z)).symm)
    (oplax_left_unitality := fun M ↦ by
      ext Z
      exact ((congrArg _ (twoSidedTensorFunctor_map_leftUnitor k C M Z).symm).trans
        (((twoSidedTensorFunctor k C).mapIso (λ_ M)).app Z).inv_hom_id).symm)
    (oplax_right_unitality := fun M ↦ by
      ext Z
      exact ((congrArg _ (twoSidedTensorFunctor_map_rightUnitor k C M Z).symm).trans
        (((twoSidedTensorFunctor k C).mapIso (ρ_ M)).app Z).inv_hom_id).symm)

/-- **The two-sided action**: the Deligne product `C ⊠ Cᴹᵒᵖ` acts on `C` from the left by
`(X ⊠ Y) ⊙ Z ≅ X ⊗ (Z ⊗ Y)`. It is the action defined by the monoidal functor
`twoSidedTensorFunctor` to endofunctors. -/
noncomputable instance twoSidedTensorAction : MonoidalLeftAction (DeligneProduct k C Cᴹᵒᵖ) C where
  __ := MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop
    (twoSidedTensorFunctor k C ⋙ mopFunctor (C ⥤ C))
  -- The data agree by definition with those of the action above. They are repeated so that the
  -- `simp` lemmas for `actionOfMonoidalFunctorToEndofunctorMop` do not rewrite `M ⊙ₗ Z` and
  -- `f ⊵ₗ Z` for the two-sided action.
  actionObj M Z := ((twoSidedTensorFunctor k C).obj M).obj Z
  actionHomLeft f Z := ((twoSidedTensorFunctor k C).map f).app Z
  actionHomRight M _ _ h := ((twoSidedTensorFunctor k C).obj M).map h
  actionAssocIso M N Z := (((twoSidedTensorAssocNatIso k C).app M).app N).app Z
  actionUnitIso Z := (twoSidedTensorUnitIso k C).app Z

end Monoidal

section API

variable {k C}

/-- The object `X ⊠ Y` of the Deligne product. -/
local notation X:70 " ⊠[" k "] " Y:70 =>
  Functor.obj (Mat_.embedding (LinearTensor k _ _)) (LinearTensor.mk X Y)

/-- An object of `C ⊠ Cᴹᵒᵖ` acts through `twoSidedTensorFunctor`. -/
theorem twoSidedTensorAction_actionObj (M : DeligneProduct k C Cᴹᵒᵖ) (Z : C) :
    M ⊙ₗ Z = ((twoSidedTensorFunctor k C).obj M).obj Z := rfl

/-- A morphism of `C ⊠ Cᴹᵒᵖ` acts through `twoSidedTensorFunctor`. -/
theorem twoSidedTensorAction_actionHomLeft {M N : DeligneProduct k C Cᴹᵒᵖ} (f : M ⟶ N) (Z : C) :
    f ⊵ₗ Z = ((twoSidedTensorFunctor k C).map f).app Z := (rfl)

/-- A morphism of `C` is acted on through `twoSidedTensorFunctor`. -/
theorem twoSidedTensorAction_actionHomRight (M : DeligneProduct k C Cᴹᵒᵖ) {Z Z' : C}
    (h : Z ⟶ Z') : M ⊴ₗ h = ((twoSidedTensorFunctor k C).obj M).map h := (rfl)

/-- The associator of the two-sided action is the comparison `twoSidedTensorAssocNatIso`. -/
theorem twoSidedTensorAction_actionAssocIso (M N : DeligneProduct k C Cᴹᵒᵖ) (Z : C) :
    αₗ M N Z = (((twoSidedTensorAssocNatIso k C).app M).app N).app Z := (rfl)

/-- The unitor of the two-sided action is the comparison `twoSidedTensorUnitIso`. -/
theorem twoSidedTensorAction_actionUnitIso (Z : C) :
    λₗ[DeligneProduct k C Cᴹᵒᵖ] Z = (twoSidedTensorUnitIso k C).app Z := (rfl)

instance (M : DeligneProduct k C Cᴹᵒᵖ) : (MonoidalLeftAction.actionLeft C M).Additive :=
  inferInstanceAs ((twoSidedTensorFunctor k C).obj M).Additive

instance (M : DeligneProduct k C Cᴹᵒᵖ) : (MonoidalLeftAction.actionLeft C M).Linear k :=
  inferInstanceAs (((twoSidedTensorFunctor k C).obj M).Linear k)

instance (Z : C) : (MonoidalLeftAction.actionRight (DeligneProduct k C Cᴹᵒᵖ) Z).Additive :=
  inferInstanceAs (twoSidedTensorFunctor k C ⋙ (evaluation C C).obj Z).Additive

instance (Z : C) : (MonoidalLeftAction.actionRight (DeligneProduct k C Cᴹᵒᵖ) Z).Linear k :=
  inferInstanceAs ((twoSidedTensorFunctor k C ⋙ (evaluation C C).obj Z).Linear k)

variable (k) in
/-- A pair `X ⊠ Y` acts by tensoring with `X` on the left and with `Y` on the right. -/
noncomputable def actionObjPairIso (X : C) (Y : Cᴹᵒᵖ) (Z : C) :
    (X ⊠[k] Y) ⊙ₗ Z ≅ X ⊗ Z ⊗ unmop Y :=
  (twoSidedTensorPairIso k C X Y).app Z

/-- The comparison `actionObjPairIso` consists of the components of `twoSidedTensorPairIso`. -/
theorem actionObjPairIso_eq (X : C) (Y : Cᴹᵒᵖ) (Z : C) :
    actionObjPairIso k X Y Z = (twoSidedTensorPairIso k C X Y).app Z := (rfl)

/-- On a pair, `actionObjPairIso` is the restriction comparison `tensorEmbeddingIso`. The objects of
`twoSidedTensorPairIso` are written with `((bifunctor k C Cᴹᵒᵖ).obj X).obj Y`, which reduces to
`(Mat_.embedding _).obj ⟨X, Y⟩` (`bifunctor_obj_obj`). -/
private theorem actionObjPairIso_hom_eq_tensorEmbeddingIso (X : C) (Y : Cᴹᵒᵖ) (Z : C) :
    (actionObjPairIso k X Y Z).hom = ((tensorEmbeddingIso k C).hom.app ⟨X, Y⟩).app Z := by
  rw [actionObjPairIso_eq, Iso.app_hom]
  exact congr(($((twoSidedTensorPairIso_hom k C X Y).trans
    (tensorEmbeddingIso_hom_app k C ⟨X, Y⟩).symm)).app Z)

/-- The comparison `actionObjPairIso` is natural in the two components of the pair. -/
@[reassoc]
theorem actionObjPairIso_hom_naturality {X X' : C} {Y Y' : Cᴹᵒᵖ} (f : X ⟶ X') (g : Y ⟶ Y')
    (Z : C) :
    (Mat_.embedding (LinearTensor k C Cᴹᵒᵖ)).map (LinearTensor.tmul f g) ⊵ₗ Z ≫
        (actionObjPairIso k X' Y' Z).hom =
      (actionObjPairIso k X Y Z).hom ≫ (f ⊗ₘ (Z ◁ g.unmop)) := by
  rw [twoSidedTensorAction_actionHomLeft, actionObjPairIso_hom_eq_tensorEmbeddingIso,
    actionObjPairIso_hom_eq_tensorEmbeddingIso, ← twoSidedLinearTensorFunctor_map_tmul_app k]
  -- `(Mat_.embedding _ ⋙ twoSidedTensorFunctor k C).map` reduces to the composite of the two maps.
  exact NatTrans.naturality_app (tensorEmbeddingIso k C).hom Z (LinearTensor.tmul f g)

/-- The inverse of `actionObjPairIso` is natural in the two components of the pair. -/
@[reassoc]
theorem actionObjPairIso_inv_naturality {X X' : C} {Y Y' : Cᴹᵒᵖ} (f : X ⟶ X') (g : Y ⟶ Y')
    (Z : C) :
    (actionObjPairIso k X Y Z).inv ≫
        (Mat_.embedding (LinearTensor k C Cᴹᵒᵖ)).map (LinearTensor.tmul f g) ⊵ₗ Z =
      (f ⊗ₘ (Z ◁ g.unmop)) ≫ (actionObjPairIso k X' Y' Z).inv :=
  (CommSq.vert_inv ⟨actionObjPairIso_hom_naturality f g Z⟩).w.symm

/-- The comparison `actionObjPairIso` is natural in the object acted on. -/
@[reassoc]
theorem actionObjPairIso_hom_naturality_right (X : C) (Y : Cᴹᵒᵖ) {Z Z' : C} (h : Z ⟶ Z') :
    (X ⊠[k] Y) ⊴ₗ h ≫ (actionObjPairIso k X Y Z').hom =
      (actionObjPairIso k X Y Z).hom ≫ X ◁ h ▷ unmop Y := by
  rw [twoSidedTensorAction_actionHomRight, actionObjPairIso_eq, actionObjPairIso_eq, Iso.app_hom,
    Iso.app_hom]
  -- `(tensorRight (unmop Y) ⋙ tensorLeft X).map h` reduces to `X ◁ h ▷ unmop Y`.
  exact (twoSidedTensorPairIso k C X Y).hom.naturality h

section

attribute [local instance] twoSidedLinearTensorAction

/-- On pairs, the associator of the two-sided action is a composite of associators of `C`. -/
@[reassoc]
theorem actionAssocIso_hom_actionObjPairIso_hom (X X' : C) (Y Y' : Cᴹᵒᵖ) (Z : C) :
    (αₗ (X ⊠[k] Y) (X' ⊠[k] Y') Z).hom ≫ (X ⊠[k] Y) ⊴ₗ (actionObjPairIso k X' Y' Z).hom ≫
        (actionObjPairIso k X Y (X' ⊗ Z ⊗ unmop Y')).hom =
      Functor.LaxMonoidal.μ (Mat_.embedding (LinearTensor k C Cᴹᵒᵖ)) ⟨X, Y⟩ ⟨X', Y'⟩ ⊵ₗ Z ≫
        (actionObjPairIso k (X ⊗ X') (Y ⊗ Y') Z).hom ≫
          (α_ X X' (Z ⊗ unmop Y' ⊗ unmop Y)).hom ≫
            X ◁ (X' ◁ (α_ Z (unmop Y') (unmop Y)).inv ≫ (α_ X' (Z ⊗ unmop Y') (unmop Y)).inv) := by
  have h := twoSidedTensorAssocNatIso_hom_app_embedding k C ⟨X, Y⟩ ⟨X', Y'⟩ Z
  rw [twoSidedLinearTensorAction_actionAssocIso_hom, twoSidedTensorPairAssocIso_hom_app] at h
  -- The formula `h` ends with the inverses of the comparisons of the two pairs, which cancel.
  have cancel {V₁ V₂ V₃ V₄ V₅ V₆ : C} {x : V₁ ⟶ V₆} {p : V₁ ⟶ V₂} {q : V₂ ⟶ V₃} {r : V₃ ⟶ V₄}
      (e : V₅ ≅ V₄) (e' : V₆ ≅ V₅) (hx : x = p ≫ q ≫ r ≫ e.inv ≫ e'.inv) :
      x ≫ e'.hom ≫ e.hom = p ≫ q ≫ r := by
    simp [hx]
  rw [twoSidedTensorAction_actionAssocIso, twoSidedTensorAction_actionHomRight,
    twoSidedTensorAction_actionHomLeft, actionObjPairIso_hom_eq_tensorEmbeddingIso,
    actionObjPairIso_hom_eq_tensorEmbeddingIso, actionObjPairIso_hom_eq_tensorEmbeddingIso]
  -- In `h` the objects are written with the tensor product and the action of `LinearTensor`, which
  -- reduce to those of the statement on pairs (`LinearTensor.tensorObj_def`,
  -- `twoSidedLinearTensorAction_actionObj`).
  exact cancel (((tensorEmbeddingIso k C).app ⟨X, Y⟩).app (X' ⊗ Z ⊗ unmop Y'))
    (((twoSidedTensorFunctor k C).obj (X ⊠[k] Y)).mapIso
      (((tensorEmbeddingIso k C).app ⟨X', Y'⟩).app Z)) h

end

/-- The unitor of the two-sided action, on the tensor unit `𝟙_ C ⊠ 𝟙_ C` of `C ⊠ Cᴹᵒᵖ`, is a
composite of unitors of `C`. -/
@[reassoc]
theorem actionUnitIso_hom_eq (Z : C) :
    (λₗ[DeligneProduct k C Cᴹᵒᵖ] Z).hom =
      (actionObjPairIso k (𝟙_ C) (mop (𝟙_ C)) Z).hom ≫ (λ_ (Z ⊗ 𝟙_ C)).hom ≫ (ρ_ Z).hom := by
  rw [twoSidedTensorAction_actionUnitIso, actionObjPairIso_eq, Iso.app_hom, Iso.app_hom]
  -- The two sides write the unit pair as `bifunctor` and as `Mat_.embedding`
  -- (`bifunctor_obj_obj`).
  exact twoSidedTensorUnitIso_hom_app k C Z

end API

end TauCeti.DeligneProduct
