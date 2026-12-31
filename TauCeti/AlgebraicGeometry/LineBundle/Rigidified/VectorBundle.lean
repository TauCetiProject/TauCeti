/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Rigidified.TensorProduct
public import TauCeti.AlgebraicGeometry.VectorBundle.LineBundleAction

/-!
# Tensoring vector bundles with a rigidified line bundle

Let
```
P --g--> Q
|q'      |q
v        v
X' --v-> X
```
be a commutative square of schemes, and let `L` be a line bundle on `X` with a trivialization
`v^* L ≅ 𝒪_{X'}`. Write `L_Q` for the pullback of `L` to `Q`. Then `g^* L_Q ≅ q'^* v^* L` is
trivial, so that tensoring with `L_Q` does not change the pullback along `g`: there is a canonical
isomorphism `g^* (L_Q ⊗ A) ≅ g^* A` for every finite locally free sheaf `A` on `Q`.

In the application to shtukas, `v` is the inclusion of a level `N` in a curve `X`, and `g` is the
morphism `S × N ⟶ S × X`. A vector bundle on `S × X` and its tensor product with `L` then have the
same restriction to `S × N`.

## Main declarations

* `RigidifiedLineBundle.pullbackRigidificationIso`: the trivialization of `g^* L_Q`.
* `RigidifiedLineBundle.pullbackRigidifiedTensorIso`: the isomorphism `g^* (L_Q ⊗ A) ≅ g^* A`. It is
  natural in `A` and in `L`, compatible with the trivial line bundle and with tensor products
  (`pullbackRigidifiedTensorIso_trivial_hom`, `pullbackRigidifiedTensorIso_tensorProduct_hom`), and
  with restriction of the rigidification along `v' : X'' ⟶ X'`
  (`pullback_map_pullbackRigidifiedTensorIso_hom`).
-/

public section

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry
open InvertibleSheaf (pullbackToFiniteLocallyFree pullbackToFiniteLocallyFreeCompIsoOfCommSq
  pullbackToFiniteLocallyFreeCompIsoOfCommSq_hom_naturality_assoc
  pullbackToFiniteLocallyFreeCompIsoOfCommSq_hom_app_unit
  pullbackToFiniteLocallyFreeCompIsoOfCommSq_hom_app_tensor_assoc
  pullbackToFiniteLocallyFreeCompIsoOfCommSq_horiz_comp_hom_app_assoc
  pullbackTensorIsoOfCommSq tensorProductIsoTensor)

noncomputable section

namespace RigidifiedLineBundle

variable {X X' P Q R : Scheme.{u}} {g : P ⟶ Q} {q' : P ⟶ X'} {q : Q ⟶ X} {v : X' ⟶ X}
  (sq : CommSq g q' q v)

/-- If `L` is trivialized along `v`, the pullback of `L_Q` along `g` is trivial: it is the pullback
to `P` of `v^* L ≅ 𝒪`. -/
def pullbackRigidificationIso (L : RigidifiedLineBundle v) :
    (FiniteLocallyFreeSheaf.pullback g).obj ((pullbackToFiniteLocallyFree q).obj L.lineBundle) ≅
      𝟙_ (FiniteLocallyFreeSheaf P) :=
  (pullbackToFiniteLocallyFreeCompIsoOfCommSq sq).app L.lineBundle ≪≫
    (pullbackToFiniteLocallyFree q').mapIso L.rigidificationIso ≪≫
      (Functor.Monoidal.εIso (pullbackToFiniteLocallyFree q')).symm

/-- The trivialization `pullbackRigidificationIso` is the isomorphism `g^* q^* L ≅ q'^* v^* L`
followed by the pullback of the rigidification. -/
theorem pullbackRigidificationIso_hom (L : RigidifiedLineBundle v) :
    (L.pullbackRigidificationIso sq).hom =
      (pullbackToFiniteLocallyFreeCompIsoOfCommSq sq).hom.app L.lineBundle ≫
        (pullbackToFiniteLocallyFree q').map L.rigidificationIso.hom ≫
          η (pullbackToFiniteLocallyFree q') :=
  (rfl)

/-- The inverse form of `pullbackRigidificationIso_hom`. -/
theorem pullbackRigidificationIso_inv (L : RigidifiedLineBundle v) :
    (L.pullbackRigidificationIso sq).inv =
      ε (pullbackToFiniteLocallyFree q') ≫
        (pullbackToFiniteLocallyFree q').map L.rigidificationIso.inv ≫
          (pullbackToFiniteLocallyFreeCompIsoOfCommSq sq).inv.app L.lineBundle := by
  simp [pullbackRigidificationIso]

/-- The trivialization `pullbackRigidificationIso` is natural in the rigidified line bundle. -/
theorem pullback_map_comp_pullbackRigidificationIso_hom {L M : RigidifiedLineBundle v}
    (e : RigidifiedIso L M) :
    (FiniteLocallyFreeSheaf.pullback g).map
        ((pullbackToFiniteLocallyFree q).map (ObjectProperty.homMk e.iso.hom)) ≫
        (M.pullbackRigidificationIso sq).hom = (L.pullbackRigidificationIso sq).hom := by
  rw [pullbackRigidificationIso_hom, pullbackRigidificationIso_hom,
    ← e.pullback_map_comp_rigidificationIso_hom, Functor.map_comp, Category.assoc]
  simp only [Functor.comp_map, pullbackToFiniteLocallyFreeCompIsoOfCommSq_hom_naturality_assoc]

/-- For the canonically rigidified structure sheaf, `pullbackRigidificationIso` is the unit
comparison of the pullbacks along `q` and `g`. -/
@[simp]
theorem pullbackRigidificationIso_trivial_hom :
    ((trivial v).pullbackRigidificationIso sq).hom =
      (FiniteLocallyFreeSheaf.pullback g).map (η (pullbackToFiniteLocallyFree q)) ≫
        η (FiniteLocallyFreeSheaf.pullback g) := by
  rw [pullbackRigidificationIso_hom, rigidificationIso_trivial_hom]
  -- The line bundle of `trivial v` is the unit of line bundles, by definition.
  exact pullbackToFiniteLocallyFreeCompIsoOfCommSq_hom_app_unit sq

/-- The trivialization `pullbackRigidificationIso` of a tensor product is the tensor product of the
trivializations. -/
theorem pullbackRigidificationIso_tensorProduct_hom (L M : RigidifiedLineBundle v) :
    ((L.tensorProduct M).pullbackRigidificationIso sq).hom =
      (FiniteLocallyFreeSheaf.pullback g).map
          ((pullbackToFiniteLocallyFree q).map
            (tensorProductIsoTensor L.lineBundle M.lineBundle).hom ≫
              δ (pullbackToFiniteLocallyFree q) _ _) ≫
        Functor.tensorObjHom (FiniteLocallyFreeSheaf.pullback g) (𝟭 _)
          (L.pullbackRigidificationIso sq).hom (M.pullbackRigidificationIso sq).hom ≫
            (λ_ _).hom := by
  have hu : (pullbackToFiniteLocallyFree q').map
        ((L.rigidificationIso.hom ⊗ₘ M.rigidificationIso.hom) ≫ (λ_ _).hom) ≫ η _ =
      δ (pullbackToFiniteLocallyFree q') _ _ ≫
        (((pullbackToFiniteLocallyFree q').map L.rigidificationIso.hom ≫ η _) ⊗ₘ
          ((pullbackToFiniteLocallyFree q').map M.rigidificationIso.hom ≫ η _)) ≫
            (λ_ _).hom := by
    rw [← tensorHom_comp_tensorHom, Category.assoc, δ_natural_assoc,
      δ_comp_η_tensorHom_comp_leftUnitor_hom, Functor.map_comp, Category.assoc]
  rw [pullbackRigidificationIso_hom, rigidificationIso_tensorProduct_hom, Functor.map_comp,
    Functor.map_comp, Category.assoc, Category.assoc, hu, Functor.tensorObjHom_id_right,
    pullbackRigidificationIso_hom, pullbackRigidificationIso_hom]
  simp only [Functor.map_comp, Functor.comp_obj, Functor.comp_map, Category.assoc]
  rw [← pullbackToFiniteLocallyFreeCompIsoOfCommSq_hom_naturality_assoc,
    pullbackToFiniteLocallyFreeCompIsoOfCommSq_hom_app_tensor_assoc,
    tensorHom_comp_tensorHom_assoc]

/-- For two commutative squares next to each other, the pullback of the trivialization
`pullbackRigidificationIso` of `L` along `g'` is the trivialization for the outer rectangle and the
restricted rigidification of `L`. -/
theorem pullback_map_pullbackRigidificationIso_hom {g' : R ⟶ P} {X'' : Scheme.{u}} {r : R ⟶ X''}
    {v' : X'' ⟶ X'} {gg : R ⟶ Q} {vv : X'' ⟶ X} (sq' : CommSq g' r q' v')
    (hg : g' ≫ g = gg) (hv : v' ≫ v = vv) (sq'' : CommSq gg r q vv) (L : RigidifiedLineBundle v) :
    (FiniteLocallyFreeSheaf.pullback g').map (L.pullbackRigidificationIso sq).hom ≫
        η (FiniteLocallyFreeSheaf.pullback g') =
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq hg).hom.app _ ≫
        ((L.restrict v' hv).pullbackRigidificationIso sq'').hom := by
  rw [pullbackRigidificationIso_hom, pullbackRigidificationIso_hom, rigidificationIso_restrict_hom]
  simp only [Functor.map_comp, Category.assoc, restrict_lineBundle]
  rw [← pullbackToFiniteLocallyFreeCompIsoOfCommSq_hom_app_unit sq']
  simp only [Functor.comp_obj, Functor.comp_map,
    pullbackToFiniteLocallyFreeCompIsoOfCommSq_hom_naturality_assoc]
  rw [← pullbackToFiniteLocallyFreeCompIsoOfCommSq_horiz_comp_hom_app_assoc sq sq' hg hv sq'']
  simp only [← Functor.map_comp_assoc, ← Functor.map_comp, Iso.hom_inv_id_app_assoc]

/-- If `L` is trivialized along `v`, tensoring with `L_Q` does not change the pullback along `g`:
the canonical isomorphism `g^* (L_Q ⊗ A) ≅ g^* A`. -/
def pullbackRigidifiedTensorIso (L : RigidifiedLineBundle v) (A : FiniteLocallyFreeSheaf Q) :
    (FiniteLocallyFreeSheaf.pullback g).obj
        ((pullbackToFiniteLocallyFree q).obj L.lineBundle ⊗ A) ≅
      (FiniteLocallyFreeSheaf.pullback g).obj A :=
  Functor.tensorObjIso (FiniteLocallyFreeSheaf.pullback g) (𝟭 _) (L.pullbackRigidificationIso sq)
    (Iso.refl _) ≪≫ λ_ _

/-- The isomorphism `pullbackRigidifiedTensorIso` followed by a morphism `b` is the tensor product
of the trivialization of `g^* L_Q` with `b`. -/
@[reassoc]
theorem pullbackRigidifiedTensorIso_hom_comp (L : RigidifiedLineBundle v)
    (A : FiniteLocallyFreeSheaf Q) {B : FiniteLocallyFreeSheaf P}
    (b : (FiniteLocallyFreeSheaf.pullback g).obj A ⟶ B) :
    (L.pullbackRigidifiedTensorIso sq A).hom ≫ b =
      Functor.tensorObjHom (FiniteLocallyFreeSheaf.pullback g) (𝟭 _)
        (L.pullbackRigidificationIso sq).hom b ≫ (λ_ B).hom := by
  rw [pullbackRigidifiedTensorIso, Iso.trans_hom, Functor.tensorObjIso_hom, Iso.refl_hom,
    Category.assoc, ← leftUnitor_naturality, Functor.tensorObjHom_id_comp_whiskerLeft_assoc,
    Category.id_comp]

/-- The isomorphism `pullbackRigidifiedTensorIso` in terms of `Functor.tensorObjHom`. -/
theorem pullbackRigidifiedTensorIso_hom (L : RigidifiedLineBundle v)
    (A : FiniteLocallyFreeSheaf Q) :
    (L.pullbackRigidifiedTensorIso sq A).hom =
      Functor.tensorObjHom (FiniteLocallyFreeSheaf.pullback g) (𝟭 _)
        (L.pullbackRigidificationIso sq).hom (𝟙 _) ≫ (λ_ _).hom := by
  rw [← pullbackRigidifiedTensorIso_hom_comp, Category.comp_id]

/-- The inverse form of `pullbackRigidifiedTensorIso_hom`. -/
theorem pullbackRigidifiedTensorIso_inv (L : RigidifiedLineBundle v)
    (A : FiniteLocallyFreeSheaf Q) :
    (L.pullbackRigidifiedTensorIso sq A).inv = (λ_ _).inv ≫
      Functor.tensorObjHom (𝟭 _) (FiniteLocallyFreeSheaf.pullback g)
        (L.pullbackRigidificationIso sq).inv (𝟙 _) := by
  rw [pullbackRigidifiedTensorIso, Iso.trans_inv, Functor.tensorObjIso_inv, Iso.refl_inv]
  -- The identity on the left is that of `(𝟭 _).obj (g^* A)`, which is `g^* A` by definition.
  rfl

/-- The isomorphism `pullbackRigidifiedTensorIso` is the isomorphism
`g^* (L_Q ⊗ A) ≅ (v^* L)_P ⊗ g^* A` followed by the rigidification of `L`. -/
theorem pullbackTensorIsoOfCommSq_hom_comp_eq_pullbackRigidifiedTensorIso_hom
    (L : RigidifiedLineBundle v) (A : FiniteLocallyFreeSheaf Q) :
    (pullbackTensorIsoOfCommSq sq L.lineBundle A).hom ≫
        (pullbackToFiniteLocallyFree q').map L.rigidificationIso.hom ▷ _ ≫
          η (pullbackToFiniteLocallyFree q') ▷ _ ≫ (λ_ _).hom =
      (L.pullbackRigidifiedTensorIso sq A).hom := by
  rw [pullbackRigidifiedTensorIso_hom, InvertibleSheaf.pullbackTensorIsoOfCommSq_hom,
    Functor.tensorObjHom_id_comp_whiskerRight_assoc,
    Functor.tensorObjHom_id_comp_whiskerRight_assoc, pullbackRigidificationIso_hom, Category.assoc]

/-- The isomorphism `pullbackRigidifiedTensorIso` is natural in the vector bundle. -/
@[reassoc]
theorem pullbackRigidifiedTensorIso_hom_naturality (L : RigidifiedLineBundle v)
    {A B : FiniteLocallyFreeSheaf Q} (b : A ⟶ B) :
    (FiniteLocallyFreeSheaf.pullback g).map
        ((pullbackToFiniteLocallyFree q).obj L.lineBundle ◁ b) ≫
        (L.pullbackRigidifiedTensorIso sq B).hom =
      (L.pullbackRigidifiedTensorIso sq A).hom ≫ (FiniteLocallyFreeSheaf.pullback g).map b := by
  rw [pullbackRigidifiedTensorIso_hom_comp, pullbackRigidifiedTensorIso_hom, ← id_tensorHom,
    Functor.map_tensorHom_comp_tensorObjHom_assoc, CategoryTheory.Functor.map_id, Category.id_comp,
    Category.comp_id]

/-- The isomorphism `pullbackRigidifiedTensorIso` is natural in the rigidified line bundle. -/
@[reassoc]
theorem pullback_map_whiskerRight_comp_pullbackRigidifiedTensorIso_hom
    {L M : RigidifiedLineBundle v} (e : RigidifiedIso L M) (A : FiniteLocallyFreeSheaf Q) :
    (FiniteLocallyFreeSheaf.pullback g).map
        ((pullbackToFiniteLocallyFree q).map
          (ObjectProperty.homMk e.iso.hom) ▷ A) ≫ (M.pullbackRigidifiedTensorIso sq A).hom =
      (L.pullbackRigidifiedTensorIso sq A).hom := by
  rw [pullbackRigidifiedTensorIso_hom, pullbackRigidifiedTensorIso_hom,
    Functor.map_whiskerRight_comp_tensorObjHom_assoc,
    pullback_map_comp_pullbackRigidificationIso_hom]

/-- For the canonically rigidified structure sheaf, `pullbackRigidifiedTensorIso` is the pullback of
the isomorphism `𝒪_Q ⊗ A ≅ A`. -/
@[simp]
theorem pullbackRigidifiedTensorIso_trivial_hom (A : FiniteLocallyFreeSheaf Q) :
    ((trivial v).pullbackRigidifiedTensorIso sq A).hom =
      (FiniteLocallyFreeSheaf.pullback g).map
        (η (pullbackToFiniteLocallyFree q) ▷ A ≫ (λ_ A).hom) := by
  have h : Functor.tensorObjHom (FiniteLocallyFreeSheaf.pullback g) (𝟭 _)
      ((FiniteLocallyFreeSheaf.pullback g).map (η (pullbackToFiniteLocallyFree q)) ≫ η _)
        (𝟙 ((FiniteLocallyFreeSheaf.pullback g).obj A)) ≫ (λ_ _).hom =
      (FiniteLocallyFreeSheaf.pullback g).map
        (η (pullbackToFiniteLocallyFree q) ▷ A ≫ (λ_ A).hom) := by
    rw [Functor.tensorObjHom_id_right, tensorHom_id, comp_whiskerRight, Category.assoc,
      Category.assoc, δ_natural_left_assoc, left_unitality_hom, Functor.map_comp]
  rw [pullbackRigidifiedTensorIso_hom, pullbackRigidificationIso_trivial_hom]
  -- The unit of line bundles in `h` is the line bundle of `trivial v`, by definition.
  exact h

/-- For a tensor product of rigidified line bundles, `pullbackRigidifiedTensorIso` removes the two
factors one after the other. -/
theorem pullbackRigidifiedTensorIso_tensorProduct_hom (L M : RigidifiedLineBundle v)
    (A : FiniteLocallyFreeSheaf Q) :
    ((L.tensorProduct M).pullbackRigidifiedTensorIso sq A).hom =
      (FiniteLocallyFreeSheaf.pullback g).map
          ((pullbackToFiniteLocallyFree q).map
            (tensorProductIsoTensor L.lineBundle M.lineBundle).hom ▷ A ≫
              δ (pullbackToFiniteLocallyFree q) _ _ ▷ A ≫ (α_ _ _ A).hom) ≫
        (L.pullbackRigidifiedTensorIso sq _).hom ≫ (M.pullbackRigidifiedTensorIso sq A).hom := by
  rw [pullbackRigidifiedTensorIso_hom_comp, pullbackRigidifiedTensorIso_hom,
    pullbackRigidifiedTensorIso_hom,
    pullbackRigidificationIso_tensorProduct_hom, ← Functor.map_whiskerRight_comp_tensorObjHom_assoc,
    Functor.tensorObjHom_id_comp_leftUnitor_hom_comp_leftUnitor_hom, comp_whiskerRight]
  simp only [Functor.map_comp, Category.assoc]

/-- For two commutative squares next to each other, the pullback of `pullbackRigidifiedTensorIso`
along `g'` is the isomorphism for the outer rectangle and the restricted rigidification. -/
theorem pullback_map_pullbackRigidifiedTensorIso_hom {g' : R ⟶ P} {X'' : Scheme.{u}} {r : R ⟶ X''}
    {v' : X'' ⟶ X'} {gg : R ⟶ Q} {vv : X'' ⟶ X} (sq' : CommSq g' r q' v')
    (hg : g' ≫ g = gg) (hv : v' ≫ v = vv) (sq'' : CommSq gg r q vv) (L : RigidifiedLineBundle v)
    (A : FiniteLocallyFreeSheaf Q) :
    (FiniteLocallyFreeSheaf.pullback g').map (L.pullbackRigidifiedTensorIso sq A).hom ≫
        (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq hg).hom.app A =
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq hg).hom.app _ ≫
        ((L.restrict v' hv).pullbackRigidifiedTensorIso sq'' A).hom := by
  have h := pullback_map_pullbackRigidificationIso_hom sq sq' hg hv sq'' L
  rw [pullbackRigidifiedTensorIso_hom, pullbackRigidifiedTensorIso_hom,
    Functor.map_tensorObjHom_id_comp_leftUnitor_hom_comp, Functor.app_comp_tensorObjHom_assoc, ← h,
    CategoryTheory.Functor.map_id, Category.comp_id]
  -- What remains is `𝟙 ≫ f = f`, inside `Functor.tensorObjHom`. Rewriting with `Category.id_comp`
  -- fails: `f` starts at `(pullback g ⋙ pullback g').obj A`, but the identity is that of
  -- `(pullback g').obj ((pullback g).obj A)`, and these agree only by unfolding `Functor.comp_obj`.
  exact congrArg (Functor.tensorObjHom _ _ _ · ≫ _) (Category.id_comp _)

/-- The form of `pullback_map_pullbackRigidifiedTensorIso_hom` with the inverse canonical
isomorphisms. -/
@[reassoc]
theorem pullbackCompIsoOfEq_inv_app_comp_map_pullbackRigidifiedTensorIso_hom
    {g' : R ⟶ P} {X'' : Scheme.{u}} {r : R ⟶ X''} {v' : X'' ⟶ X'} {gg : R ⟶ Q} {vv : X'' ⟶ X}
    (sq' : CommSq g' r q' v') (hg : g' ≫ g = gg) (hv : v' ≫ v = vv) (sq'' : CommSq gg r q vv)
    (L : RigidifiedLineBundle v) (A : FiniteLocallyFreeSheaf Q) :
    (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq hg).inv.app _ ≫
        (FiniteLocallyFreeSheaf.pullback g').map (L.pullbackRigidifiedTensorIso sq A).hom =
      ((L.restrict v' hv).pullbackRigidifiedTensorIso sq'' A).hom ≫
        (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq hg).inv.app A :=
  (CommSq.vert_inv (g := (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq hg).app _)
    (h := (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq hg).app A)
    ⟨L.pullback_map_pullbackRigidifiedTensorIso_hom sq sq' hg hv sq'' A⟩).w.symm

end RigidifiedLineBundle

end

end TauCeti.AlgebraicGeometry
