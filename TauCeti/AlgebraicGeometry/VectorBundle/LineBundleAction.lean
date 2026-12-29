/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.VectorBundle.Degree
public import TauCeti.CategoryTheory.Monoidal.Action.FullSubcategory
import TauCeti.CategoryTheory.Monoidal.Functor.TensorObjHom

/-!
# Line bundles act on vector bundles by tensoring

Tensoring with line bundles is an action of the monoidal category `InvertibleSheaf X` on the
category of finite locally free sheaves on a scheme `X`, in the sense of
`CategoryTheory.MonoidalCategory.MonoidalLeftAction`: `L ⊙ₗ E` is `L ⊗ E`. It preserves the rank, so
that line bundles also act on the vector bundles `FixedRank X r` of rank `r`.

## Main declarations

* The instances `MonoidalLeftAction (InvertibleSheaf X) (FiniteLocallyFreeSheaf X)` and
  `(isConstantRank X r).IsStableUnderLeftAction (InvertibleSheaf X)`. The second provides the action
  on `FixedRank X r`.
* `FiniteLocallyFreeSheaf.pullbackLineBundleTensorIso`: the action commutes with pullback,
  compatibly with tensor products and the unit
  (`FiniteLocallyFreeSheaf.pullbackLineBundleTensorIso_tensor`,
  `FiniteLocallyFreeSheaf.pullbackLineBundleTensorIso_unit`).
* `FiniteLocallyFreeSheaf.FixedRank.actionObjIsoTwist`: `L ⊙ₗ E` is the twist `E.twist L`.
* `FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_actionObj`: on a proper scheme of dimension
  at most one, acting by `L` changes the degree of a bundle of rank `r` by `r · deg L`.
* `InvertibleSheaf.pullbackToFiniteLocallyFreeCompIsoOfEq`: the isomorphism `g^* L_Q ≅ L_P` for a
  morphism `g : P ⟶ Q` over `X`, an isomorphism of monoidal functors in `L`.
* `InvertibleSheaf.tensorPullbackIsoOfEq`: the tensor product of an isomorphism `g^* A ≅ B` with
  `L`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalLeftAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {X Y : Scheme.{u}}

namespace FiniteLocallyFreeSheaf

/-- Line bundles act on finite locally free sheaves by tensoring: `L ⊙ₗ E = L ⊗ E`. -/
instance : MonoidalLeftAction (InvertibleSheaf X) (FiniteLocallyFreeSheaf X) :=
  (InvertibleSheaf.toFiniteLocallyFree X).restrictMonoidalLeftAction _

/-- A line bundle `L` acts on a finite locally free sheaf `E` by `L ⊗ E`. -/
theorem actionObj_eq (L : InvertibleSheaf X) (E : FiniteLocallyFreeSheaf X) :
    L ⊙ₗ E = (InvertibleSheaf.toFiniteLocallyFree X).obj L ⊗ E :=
  (rfl)

/-- A morphism of line bundles acts on a finite locally free sheaf by tensoring on the left. -/
theorem actionHomLeft_eq {L M : InvertibleSheaf X} (f : L ⟶ M) (E : FiniteLocallyFreeSheaf X) :
    f ⊵ₗ E = (InvertibleSheaf.toFiniteLocallyFree X).map f ▷ E :=
  (rfl)

/-- A line bundle acts on a morphism of finite locally free sheaves by tensoring. -/
theorem actionHomRight_eq (L : InvertibleSheaf X) {E F : FiniteLocallyFreeSheaf X} (φ : E ⟶ F) :
    L ⊴ₗ φ = (InvertibleSheaf.toFiniteLocallyFree X).obj L ◁ φ :=
  (rfl)

/-- The associativity isomorphism of the action is the associator of the tensor product. -/
theorem actionAssocIso_eq (L M : InvertibleSheaf X) (E : FiniteLocallyFreeSheaf X) :
    αₗ L M E = α_ ((InvertibleSheaf.toFiniteLocallyFree X).obj L)
      ((InvertibleSheaf.toFiniteLocallyFree X).obj M) E := by
  refine Iso.ext ((Functor.restrictMonoidalLeftAction_actionAssocIso_hom
    (InvertibleSheaf.toFiniteLocallyFree X) L M E).trans ?_)
  rw [InvertibleSheaf.toFiniteLocallyFree_δ, id_actionHomLeft]
  -- The associator of the tensor product acting on itself is `α_`, by definition.
  exact Category.id_comp _

/-- The unit isomorphism of the action is the left unitor of the tensor product. -/
theorem actionUnitIso_eq (E : FiniteLocallyFreeSheaf X) : λₗ[InvertibleSheaf X] E = λ_ E := by
  refine Iso.ext ((Functor.restrictMonoidalLeftAction_actionUnitIso_hom
    (InvertibleSheaf.toFiniteLocallyFree X) E).trans ?_)
  rw [InvertibleSheaf.toFiniteLocallyFree_η, id_actionHomLeft]
  -- The unitor of the tensor product acting on itself is `λ_`, by definition.
  exact Category.id_comp _

/-- The pullback of `L ⊗ E` is the tensor product of the pullbacks, for a line bundle `L` and a
finite locally free sheaf `E`. On the right the pullback of `L` is taken as a line bundle. -/
def pullbackLineBundleTensorIso (f : X ⟶ Y) (L : InvertibleSheaf Y) (E : FiniteLocallyFreeSheaf Y) :
    (pullback f).obj ((InvertibleSheaf.toFiniteLocallyFree Y).obj L ⊗ E) ≅
      (InvertibleSheaf.toFiniteLocallyFree X).obj ((InvertibleSheaf.pullback f).obj L) ⊗
        (pullback f).obj E :=
  Functor.tensorObjIso (pullback f) (𝟭 _)
    ((InvertibleSheaf.toFiniteLocallyFreeCompPullbackIso f).app L) (Iso.refl ((pullback f).obj E))

/-- The comparison `pullbackLineBundleTensorIso` is the tensor comparison of `f^*`, followed by the
identification of the two pullbacks of `L`. -/
theorem pullbackLineBundleTensorIso_hom (f : X ⟶ Y) (L : InvertibleSheaf Y)
    (E : FiniteLocallyFreeSheaf Y) : (pullbackLineBundleTensorIso f L E).hom =
      δ (pullback f) ((InvertibleSheaf.toFiniteLocallyFree Y).obj L) E ≫
        (InvertibleSheaf.pullbackToFiniteLocallyFreeIso f L).hom ▷ (pullback f).obj E := by
  rw [pullbackLineBundleTensorIso, Functor.tensorObjIso_hom, Functor.tensorObjHom_id_right,
    Iso.app_hom, Iso.refl_hom, tensorHom_id,
    InvertibleSheaf.toFiniteLocallyFreeCompPullbackIso_hom_app]

/-- The inverse of `pullbackLineBundleTensorIso` in terms of the tensor comparison of `f^*`. -/
theorem pullbackLineBundleTensorIso_inv (f : X ⟶ Y) (L : InvertibleSheaf Y)
    (E : FiniteLocallyFreeSheaf Y) : (pullbackLineBundleTensorIso f L E).inv =
      (InvertibleSheaf.pullbackToFiniteLocallyFreeIso f L).inv ▷ (pullback f).obj E ≫
        μ (pullback f) ((InvertibleSheaf.toFiniteLocallyFree Y).obj L) E := by
  rw [pullbackLineBundleTensorIso, Functor.tensorObjIso_inv, Functor.tensorObjHom_id_left,
    Iso.app_inv, Iso.refl_inv, tensorHom_id,
    InvertibleSheaf.toFiniteLocallyFreeCompPullbackIso_inv_app]

/-- The comparison `pullbackLineBundleTensorIso` is natural in the vector bundle. -/
@[reassoc]
theorem pullbackLineBundleTensorIso_hom_naturality_right (f : X ⟶ Y) (L : InvertibleSheaf Y)
    {E F : FiniteLocallyFreeSheaf Y} (φ : E ⟶ F) :
    (pullback f).map ((InvertibleSheaf.toFiniteLocallyFree Y).obj L ◁ φ) ≫
        (pullbackLineBundleTensorIso f L F).hom =
      (pullbackLineBundleTensorIso f L E).hom ≫
        (InvertibleSheaf.toFiniteLocallyFree X).obj ((InvertibleSheaf.pullback f).obj L) ◁
          (pullback f).map φ := by
  rw [pullbackLineBundleTensorIso_hom, pullbackLineBundleTensorIso_hom, Category.assoc,
    ← δ_natural_right_assoc, whisker_exchange]

/-- The comparison `pullbackLineBundleTensorIso` is natural in the line bundle. -/
@[reassoc]
theorem pullbackLineBundleTensorIso_hom_naturality_left (f : X ⟶ Y) {L M : InvertibleSheaf Y}
    (u : L ⟶ M) (E : FiniteLocallyFreeSheaf Y) :
    (pullback f).map ((InvertibleSheaf.toFiniteLocallyFree Y).map u ▷ E) ≫
        (pullbackLineBundleTensorIso f M E).hom =
      (pullbackLineBundleTensorIso f L E).hom ≫
        (InvertibleSheaf.toFiniteLocallyFree X).map ((InvertibleSheaf.pullback f).map u) ▷
          (pullback f).obj E := by
  rw [pullbackLineBundleTensorIso_hom, pullbackLineBundleTensorIso_hom, Category.assoc,
    ← δ_natural_left_assoc, ← comp_whiskerRight, ← comp_whiskerRight,
    InvertibleSheaf.pullbackToFiniteLocallyFreeIso_naturality]

/-- The comparison `pullbackLineBundleTensorIso` for `L ⊗ M` is the one for `M` followed by the one
for `L`, up to the associators and the tensor comparison of the pullback of line bundles. -/
theorem pullbackLineBundleTensorIso_tensor (f : X ⟶ Y) (L M : InvertibleSheaf Y)
    (E : FiniteLocallyFreeSheaf Y) :
    (pullbackLineBundleTensorIso f (L ⊗ M) E).hom ≫
        (InvertibleSheaf.toFiniteLocallyFree X).map (δ (InvertibleSheaf.pullback f) L M) ▷
          (pullback f).obj E ≫
        (α_ ((InvertibleSheaf.toFiniteLocallyFree X).obj ((InvertibleSheaf.pullback f).obj L))
          ((InvertibleSheaf.toFiniteLocallyFree X).obj ((InvertibleSheaf.pullback f).obj M))
          ((pullback f).obj E)).hom =
      (pullback f).map (α_ ((InvertibleSheaf.toFiniteLocallyFree Y).obj L)
          ((InvertibleSheaf.toFiniteLocallyFree Y).obj M) E).hom ≫
        (pullbackLineBundleTensorIso f L _).hom ≫
          (InvertibleSheaf.toFiniteLocallyFree X).obj ((InvertibleSheaf.pullback f).obj L) ◁
            (pullbackLineBundleTensorIso f M E).hom := by
  have h := Functor.tensorObjHom_id_app_tensor
    (InvertibleSheaf.toFiniteLocallyFreeCompPullbackIso f).hom (𝟙 ((pullback f).obj E)) L M
  rw [InvertibleSheaf.toFiniteLocallyFree_δ, id_whiskerRight, Category.id_comp, comp_δ,
    InvertibleSheaf.toFiniteLocallyFree_δ, Category.comp_id] at h
  simp only [Functor.tensorObjHom_id_right, tensorHom_id, tensorHom_def _ (_ ≫ _),
    InvertibleSheaf.toFiniteLocallyFreeCompPullbackIso_hom_app] at h
  rw [pullbackLineBundleTensorIso_hom, pullbackLineBundleTensorIso_hom,
    pullbackLineBundleTensorIso_hom, Category.assoc (δ _ _ _) _ (_ ◁ _)]
  -- In `h` the values of the composite `InvertibleSheaf.pullback f ⋙ toFiniteLocallyFree X` are not
  -- unfolded; they agree with those in the goal by definition (`Functor.comp_obj`).
  exact h

/-- The comparison `pullbackLineBundleTensorIso` for the trivial line bundle is the identity, up to
the left unitors and the unit comparison of the pullback of line bundles. -/
theorem pullbackLineBundleTensorIso_unit (f : X ⟶ Y) (E : FiniteLocallyFreeSheaf Y) :
    (pullbackLineBundleTensorIso f (𝟙_ (InvertibleSheaf Y)) E).hom ≫
        (InvertibleSheaf.toFiniteLocallyFree X).map (η (InvertibleSheaf.pullback f)) ▷
          (pullback f).obj E ≫ (λ_ ((pullback f).obj E)).hom =
      (pullback f).map (λ_ E).hom := by
  have h := Functor.tensorObjHom_id_app_unit
    (InvertibleSheaf.toFiniteLocallyFreeCompPullbackIso f).hom (𝟙 ((pullback f).obj E))
  rw [InvertibleSheaf.toFiniteLocallyFree_η, id_whiskerRight, Category.id_comp, comp_η,
    InvertibleSheaf.toFiniteLocallyFree_η, Category.comp_id, Category.comp_id,
    Functor.tensorObjHom_id_right, tensorHom_id,
    InvertibleSheaf.toFiniteLocallyFreeCompPullbackIso_hom_app] at h
  rw [pullbackLineBundleTensorIso_hom]
  -- In `h` the values of the composite `InvertibleSheaf.pullback f ⋙ toFiniteLocallyFree X` are not
  -- unfolded; they agree with those in the goal by definition (`Functor.comp_obj`).
  exact h

/-- Tensoring with a line bundle does not change the rank. -/
instance (r : ℕ) : (isConstantRank X r).IsStableUnderLeftAction (InvertibleSheaf X) where
  prop_actionObj L E hE := (isConstantRank_iff _ r).2 fun x ↦ by
    rw [actionObj_eq, rank_tensor_apply, InvertibleSheaf.rank_toFiniteLocallyFree_apply,
      (isConstantRank_iff _ r).1 hE x, one_mul]

namespace FixedRank

variable {r : ℕ}

/-! The following lemmas are for rewriting. They are not `simp` lemmas, because the general `simp`
lemmas for restricted actions and for full subcategories already apply to their left-hand sides, and
continue to the underlying modules. -/

/-- The finite locally free sheaf underlying `L ⊙ₗ E` is `L ⊗ E`. -/
theorem actionObj_obj (L : InvertibleSheaf X) (E : FixedRank X r) :
    (L ⊙ₗ E).obj = (InvertibleSheaf.toFiniteLocallyFree X).obj L ⊗ E.obj :=
  (rfl)

/-- A morphism of line bundles acts by tensoring on the left. -/
theorem actionHomLeft_hom {L M : InvertibleSheaf X} (f : L ⟶ M) (E : FixedRank X r) :
    (f ⊵ₗ E).hom = (InvertibleSheaf.toFiniteLocallyFree X).map f ▷ E.obj :=
  (rfl)

/-- A line bundle acts on a morphism of vector bundles by tensoring. -/
theorem actionHomRight_hom (L : InvertibleSheaf X) {E F : FixedRank X r} (φ : E ⟶ F) :
    (L ⊴ₗ φ).hom = (InvertibleSheaf.toFiniteLocallyFree X).obj L ◁ φ.hom :=
  (rfl)

/-- The associativity isomorphism of the action is the associator of the tensor product. -/
theorem actionAssocIso_hom_hom (L M : InvertibleSheaf X) (E : FixedRank X r) :
    (αₗ L M E).hom.hom = (α_ ((InvertibleSheaf.toFiniteLocallyFree X).obj L)
      ((InvertibleSheaf.toFiniteLocallyFree X).obj M) E.obj).hom := by
  rw [ObjectProperty.fullSubcategoryMonoidalLeftActionStruct_actionAssocIso,
    ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, actionAssocIso_eq]

/-- The inverse of the associativity isomorphism of the action is the inverse associator. -/
theorem actionAssocIso_inv_hom (L M : InvertibleSheaf X) (E : FixedRank X r) :
    (αₗ L M E).inv.hom = (α_ ((InvertibleSheaf.toFiniteLocallyFree X).obj L)
      ((InvertibleSheaf.toFiniteLocallyFree X).obj M) E.obj).inv := by
  rw [ObjectProperty.fullSubcategoryMonoidalLeftActionStruct_actionAssocIso,
    ObjectProperty.isoMk_inv, ObjectProperty.homMk_hom, actionAssocIso_eq]

/-- The unit isomorphism of the action is the left unitor of the tensor product. -/
theorem actionUnitIso_hom_hom (E : FixedRank X r) :
    (λₗ[InvertibleSheaf X] E).hom.hom = (λ_ E.obj).hom := by
  rw [ObjectProperty.fullSubcategoryMonoidalLeftActionStruct_actionUnitIso,
    ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, actionUnitIso_eq]

/-- The inverse of the unit isomorphism of the action is the inverse left unitor. -/
theorem actionUnitIso_inv_hom (E : FixedRank X r) :
    (λₗ[InvertibleSheaf X] E).inv.hom = (λ_ E.obj).inv := by
  rw [ObjectProperty.fullSubcategoryMonoidalLeftActionStruct_actionUnitIso,
    ObjectProperty.isoMk_inv, ObjectProperty.homMk_hom, actionUnitIso_eq]

/-- Acting by `L` is the twist by `L`: the braiding `L ⊗ E ≅ E ⊗ L`. -/
def actionObjIsoTwist (L : InvertibleSheaf X) (E : FixedRank X r) : L ⊙ₗ E ≅ E.twist L :=
  ObjectProperty.isoMk _ (ObjectProperty.isoMk _
    (β_ L.obj E.obj.obj ≪≫ eqToIso (twist_obj_obj E L).symm))

/-- The isomorphism `actionObjIsoTwist` is the braiding of the tensor product of modules. -/
@[simp]
theorem actionObjIsoTwist_hom_hom_hom (L : InvertibleSheaf X) (E : FixedRank X r) :
    (actionObjIsoTwist L E).hom.hom.hom =
      (β_ L.obj E.obj.obj).hom ≫ eqToHom (twist_obj_obj E L).symm :=
  (rfl)

/-- The inverse of `actionObjIsoTwist` is the inverse braiding of the tensor product of modules. -/
@[simp]
theorem actionObjIsoTwist_inv_hom_hom (L : InvertibleSheaf X) (E : FixedRank X r) :
    (actionObjIsoTwist L E).inv.hom.hom =
      eqToHom (twist_obj_obj E L) ≫ (β_ L.obj E.obj.obj).inv :=
  (rfl)

/-- On a scheme `X` proper over a field `k` and of dimension at most one, tensoring a vector bundle
of rank `r` with a line bundle `L` changes its degree by `r · deg L`, where `deg L` is
`L.eulerDegree k`. -/
theorem vectorBundleDegree_actionObj (k : Type u) [Field k] [X.Over (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))] (hX : topologicalKrullDim X ≤ 1) (L : InvertibleSheaf X)
    (E : FixedRank X r) :
    vectorBundleDegree k (L ⊙ₗ E) = vectorBundleDegree k E + r * L.eulerDegree k := by
  rw [← vectorBundleDegree_twist k hX]
  exact vectorBundleDegree_congr k
    ((ObjectProperty.ι _).mapIso ((ObjectProperty.ι _).mapIso (actionObjIsoTwist L E)))

end FixedRank

end FiniteLocallyFreeSheaf

namespace InvertibleSheaf

/-- The pullback `p^* L` of a line bundle `L` on `X` along `p : P ⟶ X`, as a finite locally free
sheaf. When `p` is understood, it is written `L_P`. -/
abbrev pullbackToFiniteLocallyFree {P : Scheme.{u}} (p : P ⟶ X) :
    InvertibleSheaf X ⥤ FiniteLocallyFreeSheaf P :=
  pullback p ⋙ toFiniteLocallyFree P

variable {P Q : Scheme.{u}} {p : P ⟶ X} {q : Q ⟶ X} {g : P ⟶ Q} (w : g ≫ q = p)

/-- For a morphism `g : P ⟶ Q` over `X`, the canonical isomorphism `g^* L_Q ≅ L_P` for line
bundles `L` on `X`. -/
def pullbackToFiniteLocallyFreeCompIsoOfEq :
    pullbackToFiniteLocallyFree q ⋙ FiniteLocallyFreeSheaf.pullback g ≅
      pullbackToFiniteLocallyFree p :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (pullback q) (toFiniteLocallyFreeCompPullbackIso g) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (pullbackCompIsoOfEq w) (toFiniteLocallyFree _)

/-- At a line bundle `L`, the isomorphism `pullbackToFiniteLocallyFreeCompIsoOfEq` is the comparison
`(g ≫ q)^* L ≅ p^* L` of line bundles, on the underlying finite locally free sheaves. -/
@[simp]
theorem pullbackToFiniteLocallyFreeCompIsoOfEq_hom_app (L : InvertibleSheaf X) :
    (pullbackToFiniteLocallyFreeCompIsoOfEq w).hom.app L =
      (pullbackToFiniteLocallyFreeIso g ((pullback q).obj L)).hom ≫
        (toFiniteLocallyFree _).map ((pullbackCompIsoOfEq w).hom.app L) := by
  simp [pullbackToFiniteLocallyFreeCompIsoOfEq]

/-- The inverse of `pullbackToFiniteLocallyFreeCompIsoOfEq` at a line bundle. -/
@[simp]
theorem pullbackToFiniteLocallyFreeCompIsoOfEq_inv_app (L : InvertibleSheaf X) :
    (pullbackToFiniteLocallyFreeCompIsoOfEq w).inv.app L =
      (toFiniteLocallyFree _).map ((pullbackCompIsoOfEq w).inv.app L) ≫
        (pullbackToFiniteLocallyFreeIso g ((pullback q).obj L)).inv := by
  simp [pullbackToFiniteLocallyFreeCompIsoOfEq]

instance isMonoidal_pullbackToFiniteLocallyFreeCompIsoOfEq_hom :
    NatTrans.IsMonoidal (pullbackToFiniteLocallyFreeCompIsoOfEq w).hom := by
  simp only [pullbackToFiniteLocallyFreeCompIsoOfEq, Iso.trans_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Iso.symm_hom]
  infer_instance

variable {A A' : FiniteLocallyFreeSheaf Q} {B B' : FiniteLocallyFreeSheaf P}

/-- Tensor an isomorphism `φ : g^* A ≅ B`, for a morphism `g : P ⟶ Q` over `X`, with a line
bundle `L` on `X`: since `g^* L_Q ≅ L_P`, this is an isomorphism `g^* (L_Q ⊗ A) ≅ L_P ⊗ B`. -/
def tensorPullbackIsoOfEq (L : InvertibleSheaf X)
    (φ : (FiniteLocallyFreeSheaf.pullback g).obj A ≅ B) :
    (FiniteLocallyFreeSheaf.pullback g).obj ((pullbackToFiniteLocallyFree q).obj L ⊗ A) ≅
      (pullbackToFiniteLocallyFree p).obj L ⊗ B :=
  Functor.tensorObjIso (FiniteLocallyFreeSheaf.pullback g) (𝟭 _)
    ((pullbackToFiniteLocallyFreeCompIsoOfEq w).app L) φ

variable (φ : (FiniteLocallyFreeSheaf.pullback g).obj A ≅ B)
  (ψ : (FiniteLocallyFreeSheaf.pullback g).obj A' ≅ B')

/-- The isomorphism `tensorPullbackIsoOfEq w L φ` is the tensor comparison of `g^*`, followed by the
tensor product of `g^* L_Q ≅ L_P` with `φ`. -/
@[simp]
theorem tensorPullbackIsoOfEq_hom (L : InvertibleSheaf X) :
    (tensorPullbackIsoOfEq w L φ).hom = δ (FiniteLocallyFreeSheaf.pullback g) _ A ≫
      ((pullbackToFiniteLocallyFreeCompIsoOfEq w).hom.app L ⊗ₘ φ.hom) := by
  rw [tensorPullbackIsoOfEq, Functor.tensorObjIso_hom, Functor.tensorObjHom_id_right, Iso.app_hom]

/-- The inverse of `tensorPullbackIsoOfEq w L φ` in terms of the tensor comparison of `g^*`. -/
@[simp]
theorem tensorPullbackIsoOfEq_inv (L : InvertibleSheaf X) :
    (tensorPullbackIsoOfEq w L φ).inv =
      ((pullbackToFiniteLocallyFreeCompIsoOfEq w).inv.app L ⊗ₘ φ.inv) ≫
        μ (FiniteLocallyFreeSheaf.pullback g) _ A := by
  rw [tensorPullbackIsoOfEq, Functor.tensorObjIso_inv, Functor.tensorObjHom_id_left, Iso.app_inv]

/-- The isomorphism `tensorPullbackIsoOfEq` is natural in the line bundle. -/
@[reassoc]
theorem tensorPullbackIsoOfEq_hom_naturality_left {L M : InvertibleSheaf X} (u : L ⟶ M) :
    (tensorPullbackIsoOfEq w L φ).hom ≫ (pullbackToFiniteLocallyFree p).map u ▷ B =
      (FiniteLocallyFreeSheaf.pullback g).map ((pullbackToFiniteLocallyFree q).map u ▷ A) ≫
        (tensorPullbackIsoOfEq w M φ).hom := by
  simp only [tensorPullbackIsoOfEq, Functor.tensorObjIso_hom, Iso.app_hom]
  exact Functor.tensorObjHom_id_app_comp_whiskerRight
    (pullbackToFiniteLocallyFreeCompIsoOfEq w).hom φ.hom u

/-- The isomorphism `tensorPullbackIsoOfEq` is natural in `φ`. -/
@[reassoc]
theorem tensorPullbackIsoOfEq_hom_naturality_right (L : InvertibleSheaf X) (a : A ⟶ A')
    (b : B ⟶ B') (h : φ.hom ≫ b = (FiniteLocallyFreeSheaf.pullback g).map a ≫ ψ.hom) :
    (tensorPullbackIsoOfEq w L φ).hom ≫ (pullbackToFiniteLocallyFree p).obj L ◁ b =
      (FiniteLocallyFreeSheaf.pullback g).map ((pullbackToFiniteLocallyFree q).obj L ◁ a) ≫
        (tensorPullbackIsoOfEq w L ψ).hom := by
  simp only [tensorPullbackIsoOfEq, Functor.tensorObjIso_hom, Iso.app_hom]
  -- The lemma has `(𝟭 _).map b` in place of `b`; the two agree by definition (`Functor.id_map`).
  exact Functor.tensorObjHom_comp_map_whiskerLeft (G := 𝟭 _) _ h

/-- Tensoring `φ` with `L ⊗ M` is tensoring it with `M` and then with `L`. -/
theorem tensorPullbackIsoOfEq_tensor (L M : InvertibleSheaf X) :
    (tensorPullbackIsoOfEq w (L ⊗ M) φ).hom ≫
        δ (pullbackToFiniteLocallyFree p) L M ▷ B ≫ (α_ _ _ B).hom =
      (FiniteLocallyFreeSheaf.pullback g).map
          (δ (pullbackToFiniteLocallyFree q) L M ▷ A ≫ (α_ _ _ A).hom) ≫
        (tensorPullbackIsoOfEq w L (tensorPullbackIsoOfEq w M φ)).hom := by
  simp only [tensorPullbackIsoOfEq, Functor.tensorObjIso_hom, Iso.app_hom]
  exact Functor.tensorObjHom_id_app_tensor (pullbackToFiniteLocallyFreeCompIsoOfEq w).hom φ.hom L M

/-- Tensoring `φ` with the trivial line bundle does nothing. -/
theorem tensorPullbackIsoOfEq_unit :
    (tensorPullbackIsoOfEq w (𝟙_ (InvertibleSheaf X)) φ).hom ≫
        η (pullbackToFiniteLocallyFree p) ▷ B ≫ (λ_ B).hom =
      (FiniteLocallyFreeSheaf.pullback g).map (η (pullbackToFiniteLocallyFree q) ▷ A ≫ (λ_ A).hom) ≫
        φ.hom := by
  simp only [tensorPullbackIsoOfEq, Functor.tensorObjIso_hom, Iso.app_hom]
  exact Functor.tensorObjHom_id_app_unit (pullbackToFiniteLocallyFreeCompIsoOfEq w).hom φ.hom

/-- For a finite locally free sheaf `V` on `X`, tensoring the canonical isomorphism `g^* V_Q ≅ V_P`
with `L` gives the canonical isomorphism `g^* (L ⊗ V)_Q ≅ (L ⊗ V)_P`, up to the tensor comparisons
`(L ⊗ V)_Q ≅ L_Q ⊗ V_Q` and `(L ⊗ V)_P ≅ L_P ⊗ V_P`. -/
theorem pullbackCompIsoOfEq_hom_app_comp_pullbackLineBundleTensorIso_hom (L : InvertibleSheaf X)
    (V : FiniteLocallyFreeSheaf X) :
    (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq w).hom.app ((toFiniteLocallyFree X).obj L ⊗ V) ≫
        (FiniteLocallyFreeSheaf.pullbackLineBundleTensorIso p L V).hom =
      (FiniteLocallyFreeSheaf.pullback g).map
          (FiniteLocallyFreeSheaf.pullbackLineBundleTensorIso q L V).hom ≫
        (tensorPullbackIsoOfEq w L ((FiniteLocallyFreeSheaf.pullbackCompIsoOfEq w).app V)).hom := by
  have h := NatTrans.IsMonoidal.δ_comp_tensorHom_app
    (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq w).hom ((toFiniteLocallyFree X).obj L) V
  rw [comp_δ, Category.assoc] at h
  rw [FiniteLocallyFreeSheaf.pullbackLineBundleTensorIso_hom,
    FiniteLocallyFreeSheaf.pullbackLineBundleTensorIso_hom, ← reassoc_of% h,
    tensorPullbackIsoOfEq_hom, pullbackToFiniteLocallyFreeCompIsoOfEq_hom_app, Functor.map_comp,
    Category.assoc]
  refine congrArg (_ ≫ ·) (Eq.trans (congrArg (_ ≫ ·) ?_) (δ_natural_left_assoc
    (FiniteLocallyFreeSheaf.pullback g) (pullbackToFiniteLocallyFreeIso _ L).hom _ _))
  rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
    pullbackCompIsoOfEq_hom_app_comp_pullbackToFiniteLocallyFreeIso_hom, Category.comp_id,
    Category.id_comp, Iso.app_hom]

end InvertibleSheaf

end

end TauCeti.AlgebraicGeometry
