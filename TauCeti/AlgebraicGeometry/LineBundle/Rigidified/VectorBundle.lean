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

* `RigidifiedLineBundle.pullbackUnitIso`: the trivialization of `g^* L_Q`.
* `RigidifiedLineBundle.pullbackTensorIso`: the isomorphism `g^* (L_Q ⊗ A) ≅ g^* A`. It is natural
  in `A` and in `L`, compatible with the trivial line bundle and with tensor products
  (`pullbackTensorIso_trivial_hom`, `pullbackTensorIso_tensorProduct_hom`), and with restriction of
  the rigidification along `v' : X'' ⟶ X'` (`pullback_map_pullbackTensorIso_hom`).
-/

public section

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry
open InvertibleSheaf (pullbackToFiniteLocallyFree pullbackToFiniteLocallyFreeCompIsoOfCommSq
  pullbackTensorIsoOfCommSq tensorProductIsoTensor)

noncomputable section

namespace RigidifiedLineBundle

variable {X X' P Q R : Scheme.{u}} {g : P ⟶ Q} {q' : P ⟶ X'} {q : Q ⟶ X} {v : X' ⟶ X}
  (sq : CommSq g q' q v)

/-- If `L` is trivialized along `v`, the pullback of `L_Q` along `g` is trivial: it is the pullback
to `P` of `v^* L ≅ 𝒪`. -/
def pullbackUnitIso (L : RigidifiedLineBundle v) :
    (FiniteLocallyFreeSheaf.pullback g).obj ((pullbackToFiniteLocallyFree q).obj L.lineBundle) ≅
      𝟙_ (FiniteLocallyFreeSheaf P) :=
  (pullbackToFiniteLocallyFreeCompIsoOfCommSq sq).app L.lineBundle ≪≫
    (pullbackToFiniteLocallyFree q').mapIso L.pullbackLineBundleIso ≪≫
      (Functor.Monoidal.εIso (pullbackToFiniteLocallyFree q')).symm

/-- The trivialization `pullbackUnitIso` is the isomorphism `g^* q^* L ≅ q'^* v^* L` followed by the
pullback of the rigidification. -/
theorem pullbackUnitIso_hom (L : RigidifiedLineBundle v) :
    (L.pullbackUnitIso sq).hom =
      (pullbackToFiniteLocallyFreeCompIsoOfCommSq sq).hom.app L.lineBundle ≫
        (pullbackToFiniteLocallyFree q').map L.pullbackLineBundleIso.hom ≫
          η (pullbackToFiniteLocallyFree q') :=
  (rfl)

/-- The inverse form of `pullbackUnitIso_hom`. -/
theorem pullbackUnitIso_inv (L : RigidifiedLineBundle v) :
    (L.pullbackUnitIso sq).inv =
      ε (pullbackToFiniteLocallyFree q') ≫
        (pullbackToFiniteLocallyFree q').map L.pullbackLineBundleIso.inv ≫
          (pullbackToFiniteLocallyFreeCompIsoOfCommSq sq).inv.app L.lineBundle := by
  simp [pullbackUnitIso]

/-- The trivialization `pullbackUnitIso` is natural in the rigidified line bundle. -/
theorem pullback_map_comp_pullbackUnitIso_hom {L M : RigidifiedLineBundle v}
    (e : RigidifiedIso L M) :
    (FiniteLocallyFreeSheaf.pullback g).map
        ((pullbackToFiniteLocallyFree q).map (ObjectProperty.homMk e.iso.hom)) ≫
        (M.pullbackUnitIso sq).hom = (L.pullbackUnitIso sq).hom := by
  have h := (pullbackToFiniteLocallyFreeCompIsoOfCommSq sq).hom.naturality
    (ObjectProperty.homMk e.iso.hom : L.lineBundle ⟶ M.lineBundle)
  rw [pullbackUnitIso_hom, pullbackUnitIso_hom, ← e.pullback_map_comp_pullbackLineBundleIso_hom,
    Functor.map_comp, Category.assoc]
  -- `h` is naturality for composite functors, whose values are unfolded in the goal.
  exact (reassoc_of% h) _

/-- For the canonically rigidified structure sheaf, `pullbackUnitIso` is the unit comparison of the
pullbacks along `q` and `g`. -/
theorem pullbackUnitIso_trivial_hom :
    ((trivial v).pullbackUnitIso sq).hom =
      (FiniteLocallyFreeSheaf.pullback g).map (η (pullbackToFiniteLocallyFree q)) ≫
        η (FiniteLocallyFreeSheaf.pullback g) := by
  have h := NatTrans.IsMonoidal.app_comp_η (pullbackToFiniteLocallyFreeCompIsoOfCommSq sq).hom
  rw [comp_η (pullbackToFiniteLocallyFree q), comp_η (InvertibleSheaf.pullback v)] at h
  rw [pullbackUnitIso_hom, pullbackLineBundleIso_trivial_hom]
  -- In `h` the values of the composite functors are not unfolded (`Functor.comp_obj`).
  exact h

/-- The trivialization `pullbackUnitIso` of a tensor product is the tensor product of the
trivializations. -/
theorem pullbackUnitIso_tensorProduct_hom (L M : RigidifiedLineBundle v) :
    ((L.tensorProduct M).pullbackUnitIso sq).hom =
      (FiniteLocallyFreeSheaf.pullback g).map
          ((pullbackToFiniteLocallyFree q).map
            (tensorProductIsoTensor L.lineBundle M.lineBundle).hom ≫
              δ (pullbackToFiniteLocallyFree q) _ _) ≫
        Functor.tensorObjHom (FiniteLocallyFreeSheaf.pullback g) (𝟭 _) (L.pullbackUnitIso sq).hom
          (M.pullbackUnitIso sq).hom ≫ (λ_ _).hom := by
  have h := NatTrans.IsMonoidal.δ_comp_tensorHom_app
    (pullbackToFiniteLocallyFreeCompIsoOfCommSq sq).hom L.lineBundle M.lineBundle
  rw [comp_δ (pullbackToFiniteLocallyFree q), comp_δ (InvertibleSheaf.pullback v)] at h
  have hn := (pullbackToFiniteLocallyFreeCompIsoOfCommSq sq).hom.naturality
    (tensorProductIsoTensor L.lineBundle M.lineBundle).hom
  have hu : (pullbackToFiniteLocallyFree q').map
        ((L.pullbackLineBundleIso.hom ⊗ₘ M.pullbackLineBundleIso.hom) ≫ (λ_ _).hom) ≫ η _ =
      δ (pullbackToFiniteLocallyFree q') _ _ ≫
        (((pullbackToFiniteLocallyFree q').map L.pullbackLineBundleIso.hom ≫ η _) ⊗ₘ
          ((pullbackToFiniteLocallyFree q').map M.pullbackLineBundleIso.hom ≫ η _)) ≫
            (λ_ _).hom := by
    rw [← tensorHom_comp_tensorHom, Category.assoc, δ_natural_assoc,
      δ_comp_η_tensorHom_comp_leftUnitor_hom, Functor.map_comp, Category.assoc]
  rw [pullbackUnitIso_hom, pullbackLineBundleIso_tensorProduct_hom, Functor.map_comp,
    Functor.map_comp, Category.assoc, Category.assoc, hu]
  have h₁ := congrArg (· ≫ (((pullbackToFiniteLocallyFree q').map L.pullbackLineBundleIso.hom ≫
    η _) ⊗ₘ ((pullbackToFiniteLocallyFree q').map M.pullbackLineBundleIso.hom ≫ η _)) ≫
      (λ_ _).hom) h
  have h₂ := congrArg (· ≫
    (pullbackToFiniteLocallyFree q').map (δ (InvertibleSheaf.pullback v) _ _) ≫
      δ (pullbackToFiniteLocallyFree q') _ _ ≫
        (((pullbackToFiniteLocallyFree q').map L.pullbackLineBundleIso.hom ≫ η _) ⊗ₘ
          ((pullbackToFiniteLocallyFree q').map M.pullbackLineBundleIso.hom ≫ η _)) ≫
            (λ_ _).hom) hn
  rw [Functor.tensorObjHom_id_right, pullbackUnitIso_hom, pullbackUnitIso_hom, Functor.map_comp]
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc] at h₁ h₂ ⊢
  -- `h₁` and `h₂` have values of composite functors, which are unfolded in the goal.
  exact h₂.symm.trans (congrArg (_ ≫ ·) h₁.symm)

/-- For two commutative squares next to each other, the pullback of the trivialization
`pullbackUnitIso` of `L` along `g'` is the trivialization for the outer rectangle and the restricted
rigidification of `L`. -/
theorem pullback_map_pullbackUnitIso_hom {g' : R ⟶ P} {X'' : Scheme.{u}} {r : R ⟶ X''}
    {v' : X'' ⟶ X'} {gg : R ⟶ Q} {vv : X'' ⟶ X} (sq' : CommSq g' r q' v')
    (hg : g' ≫ g = gg) (hv : v' ≫ v = vv) (sq'' : CommSq gg r q vv) (L : RigidifiedLineBundle v) :
    (FiniteLocallyFreeSheaf.pullback g').map (L.pullbackUnitIso sq).hom ≫
        η (FiniteLocallyFreeSheaf.pullback g') =
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq hg).hom.app _ ≫
        ((L.restrict v' hv).pullbackUnitIso sq'').hom := by
  have h := InvertibleSheaf.pullbackToFiniteLocallyFreeCompIsoOfCommSq_hom_app_paste sq sq' hg hv
    sq'' L.lineBundle
  have ht := NatTrans.IsMonoidal.app_comp_η (pullbackToFiniteLocallyFreeCompIsoOfCommSq sq').hom
  rw [comp_η (pullbackToFiniteLocallyFree q'), comp_η (InvertibleSheaf.pullback v')] at ht
  have hn := (pullbackToFiniteLocallyFreeCompIsoOfCommSq sq').hom.naturality
    L.pullbackLineBundleIso.hom
  rw [pullbackUnitIso_hom, pullbackUnitIso_hom, pullbackLineBundleIso_restrict_hom,
    Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, ← ht]
  have h' : (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq hg).hom.app _ ≫
      (pullbackToFiniteLocallyFreeCompIsoOfCommSq sq'').hom.app L.lineBundle ≫
        (pullbackToFiniteLocallyFree r).map
          ((InvertibleSheaf.pullbackCompIsoOfEq hv).inv.app L.lineBundle) =
      (FiniteLocallyFreeSheaf.pullback g').map
          ((pullbackToFiniteLocallyFreeCompIsoOfCommSq sq).hom.app L.lineBundle) ≫
        (pullbackToFiniteLocallyFreeCompIsoOfCommSq sq').hom.app _ := by
    rw [← cancel_mono ((pullbackToFiniteLocallyFree r).map
      ((InvertibleSheaf.pullbackCompIsoOfEq hv).hom.app L.lineBundle)), Category.assoc,
      Category.assoc, Category.assoc, h, ← Functor.map_comp, Iso.inv_hom_id_app,
      CategoryTheory.Functor.map_id]
    -- The identity is that of a value of a composite functor (`Functor.comp_obj`).
    exact congrArg (_ ≫ ·) (Category.comp_id _)
  have h₁ := congrArg (· ≫ (pullbackToFiniteLocallyFree r).map
    ((InvertibleSheaf.pullback v').map L.pullbackLineBundleIso.hom ≫
      η (InvertibleSheaf.pullback v')) ≫ η (pullbackToFiniteLocallyFree r)) h'
  have h₂ := congrArg (· ≫ (pullbackToFiniteLocallyFree r).map (η (InvertibleSheaf.pullback v')) ≫
    η (pullbackToFiniteLocallyFree r)) hn
  have h₃ : (pullbackToFiniteLocallyFree r).map ((InvertibleSheaf.pullback v').map
      L.pullbackLineBundleIso.hom ≫ η (InvertibleSheaf.pullback v')) ≫
        η (pullbackToFiniteLocallyFree r) =
      (pullbackToFiniteLocallyFree r).map ((InvertibleSheaf.pullback v').map
        L.pullbackLineBundleIso.hom) ≫ (pullbackToFiniteLocallyFree r).map
          (η (InvertibleSheaf.pullback v')) ≫ η (pullbackToFiniteLocallyFree r) := by
    rw [Functor.map_comp, Category.assoc]
  simp only [Category.assoc] at h₁ h₂
  rw [← Functor.map_comp_assoc] at h₁
  -- `h₁` and `h₂` have values of composite functors, which are unfolded in the goal.
  exact (congrArg (_ ≫ ·) h₂).trans ((congrArg (_ ≫ _ ≫ ·) h₃.symm).trans h₁.symm)

/-- If `L` is trivialized along `v`, tensoring with `L_Q` does not change the pullback along `g`:
the canonical isomorphism `g^* (L_Q ⊗ A) ≅ g^* A`. -/
def pullbackTensorIso (L : RigidifiedLineBundle v) (A : FiniteLocallyFreeSheaf Q) :
    (FiniteLocallyFreeSheaf.pullback g).obj
        ((pullbackToFiniteLocallyFree q).obj L.lineBundle ⊗ A) ≅
      (FiniteLocallyFreeSheaf.pullback g).obj A :=
  Functor.tensorObjIso (FiniteLocallyFreeSheaf.pullback g) (𝟭 _) (L.pullbackUnitIso sq)
    (Iso.refl _) ≪≫ λ_ _

/-- The isomorphism `pullbackTensorIso` followed by a morphism `b` is the tensor product of the
trivialization of `g^* L_Q` with `b`. -/
@[reassoc]
theorem pullbackTensorIso_hom_comp (L : RigidifiedLineBundle v) (A : FiniteLocallyFreeSheaf Q)
    {B : FiniteLocallyFreeSheaf P} (b : (FiniteLocallyFreeSheaf.pullback g).obj A ⟶ B) :
    (L.pullbackTensorIso sq A).hom ≫ b =
      Functor.tensorObjHom (FiniteLocallyFreeSheaf.pullback g) (𝟭 _) (L.pullbackUnitIso sq).hom b ≫
        (λ_ B).hom := by
  rw [pullbackTensorIso, Iso.trans_hom, Functor.tensorObjIso_hom, Iso.refl_hom, Category.assoc,
    ← leftUnitor_naturality, Functor.tensorObjHom_id_right, Functor.tensorObjHom_id_right,
    tensorHom_id, tensorHom_def]
  simp only [Category.assoc]

/-- The isomorphism `pullbackTensorIso` in terms of `Functor.tensorObjHom`. -/
theorem pullbackTensorIso_hom (L : RigidifiedLineBundle v) (A : FiniteLocallyFreeSheaf Q) :
    (L.pullbackTensorIso sq A).hom =
      Functor.tensorObjHom (FiniteLocallyFreeSheaf.pullback g) (𝟭 _) (L.pullbackUnitIso sq).hom
        (𝟙 _) ≫ (λ_ _).hom := by
  rw [← pullbackTensorIso_hom_comp, Category.comp_id]

/-- The inverse form of `pullbackTensorIso_hom`. -/
theorem pullbackTensorIso_inv (L : RigidifiedLineBundle v) (A : FiniteLocallyFreeSheaf Q) :
    (L.pullbackTensorIso sq A).inv = (λ_ _).inv ≫
      Functor.tensorObjHom (𝟭 _) (FiniteLocallyFreeSheaf.pullback g) (L.pullbackUnitIso sq).inv
        (𝟙 _) := by
  rw [pullbackTensorIso, Iso.trans_inv, Functor.tensorObjIso_inv, Iso.refl_inv]
  -- The identity on the left is that of `(𝟭 _).obj (g^* A)`, which is `g^* A` by definition.
  rfl

/-- The isomorphism `pullbackTensorIso` is the isomorphism `g^* (L_Q ⊗ A) ≅ (v^* L)_P ⊗ g^* A`
followed by the rigidification of `L`. -/
theorem pullbackTensorIsoOfCommSq_hom_comp (L : RigidifiedLineBundle v)
    (A : FiniteLocallyFreeSheaf Q) :
    (pullbackTensorIsoOfCommSq sq L.lineBundle A).hom ≫
        (pullbackToFiniteLocallyFree q').map L.pullbackLineBundleIso.hom ▷ _ ≫
          η (pullbackToFiniteLocallyFree q') ▷ _ ≫ (λ_ _).hom =
      (L.pullbackTensorIso sq A).hom := by
  rw [pullbackTensorIso_hom, InvertibleSheaf.pullbackTensorIsoOfCommSq_hom,
    Functor.tensorObjHom_id_right, Functor.tensorObjHom_id_right, tensorHom_id, tensorHom_id,
    pullbackUnitIso_hom]
  simp only [Category.assoc, comp_whiskerRight]

/-- The isomorphism `pullbackTensorIso` is natural in the vector bundle. -/
@[reassoc]
theorem pullbackTensorIso_hom_naturality (L : RigidifiedLineBundle v)
    {A B : FiniteLocallyFreeSheaf Q} (b : A ⟶ B) :
    (FiniteLocallyFreeSheaf.pullback g).map
        ((pullbackToFiniteLocallyFree q).obj L.lineBundle ◁ b) ≫
        (L.pullbackTensorIso sq B).hom =
      (L.pullbackTensorIso sq A).hom ≫ (FiniteLocallyFreeSheaf.pullback g).map b := by
  rw [pullbackTensorIso_hom_comp, pullbackTensorIso_hom, ← id_tensorHom,
    Functor.map_tensorHom_comp_tensorObjHom_assoc, CategoryTheory.Functor.map_id, Category.id_comp,
    Category.comp_id]

/-- The isomorphism `pullbackTensorIso` is natural in the rigidified line bundle. -/
@[reassoc]
theorem pullback_map_whiskerRight_comp_pullbackTensorIso_hom {L M : RigidifiedLineBundle v}
    (e : RigidifiedIso L M) (A : FiniteLocallyFreeSheaf Q) :
    (FiniteLocallyFreeSheaf.pullback g).map
        ((pullbackToFiniteLocallyFree q).map
          (ObjectProperty.homMk e.iso.hom) ▷ A) ≫ (M.pullbackTensorIso sq A).hom =
      (L.pullbackTensorIso sq A).hom := by
  rw [pullbackTensorIso_hom, pullbackTensorIso_hom,
    Functor.map_whiskerRight_comp_tensorObjHom_assoc, pullback_map_comp_pullbackUnitIso_hom]

/-- For the canonically rigidified structure sheaf, `pullbackTensorIso` is the pullback of the
isomorphism `𝒪_Q ⊗ A ≅ A`. -/
theorem pullbackTensorIso_trivial_hom (A : FiniteLocallyFreeSheaf Q) :
    ((trivial v).pullbackTensorIso sq A).hom =
      (FiniteLocallyFreeSheaf.pullback g).map
        (η (pullbackToFiniteLocallyFree q) ▷ A ≫ (λ_ A).hom) := by
  have h : Functor.tensorObjHom (FiniteLocallyFreeSheaf.pullback g) (𝟭 _)
      ((FiniteLocallyFreeSheaf.pullback g).map (η (pullbackToFiniteLocallyFree q)) ≫ η _)
        (𝟙 ((FiniteLocallyFreeSheaf.pullback g).obj A)) ≫ (λ_ _).hom =
      (FiniteLocallyFreeSheaf.pullback g).map
        (η (pullbackToFiniteLocallyFree q) ▷ A ≫ (λ_ A).hom) := by
    rw [Functor.tensorObjHom_id_right, tensorHom_id, comp_whiskerRight, Category.assoc,
      Category.assoc, δ_natural_left_assoc, left_unitality_hom, Functor.map_comp]
  rw [pullbackTensorIso_hom, pullbackUnitIso_trivial_hom]
  -- The unit of line bundles in `h` is the line bundle of `trivial v`, by definition.
  exact h

/-- For a tensor product of rigidified line bundles, `pullbackTensorIso` removes the two factors one
after the other. -/
theorem pullbackTensorIso_tensorProduct_hom (L M : RigidifiedLineBundle v)
    (A : FiniteLocallyFreeSheaf Q) :
    ((L.tensorProduct M).pullbackTensorIso sq A).hom =
      (FiniteLocallyFreeSheaf.pullback g).map
          ((pullbackToFiniteLocallyFree q).map
            (tensorProductIsoTensor L.lineBundle M.lineBundle).hom ▷ A ≫
              δ (pullbackToFiniteLocallyFree q) _ _ ▷ A ≫ (α_ _ _ A).hom) ≫
        (L.pullbackTensorIso sq _).hom ≫ (M.pullbackTensorIso sq A).hom := by
  rw [pullbackTensorIso_hom_comp, pullbackTensorIso_hom, pullbackTensorIso_hom,
    pullbackUnitIso_tensorProduct_hom, ← Functor.map_whiskerRight_comp_tensorObjHom_assoc,
    Functor.tensorObjHom_id_comp_leftUnitor_hom_comp_leftUnitor_hom, comp_whiskerRight]
  simp only [Functor.map_comp, Category.assoc]

/-- For two commutative squares next to each other, the pullback of `pullbackTensorIso` along `g'`
is the isomorphism for the outer rectangle and the restricted rigidification. -/
theorem pullback_map_pullbackTensorIso_hom {g' : R ⟶ P} {X'' : Scheme.{u}} {r : R ⟶ X''}
    {v' : X'' ⟶ X'} {gg : R ⟶ Q} {vv : X'' ⟶ X} (sq' : CommSq g' r q' v')
    (hg : g' ≫ g = gg) (hv : v' ≫ v = vv) (sq'' : CommSq gg r q vv) (L : RigidifiedLineBundle v)
    (A : FiniteLocallyFreeSheaf Q) :
    (FiniteLocallyFreeSheaf.pullback g').map (L.pullbackTensorIso sq A).hom ≫
        (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq hg).hom.app A =
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq hg).hom.app _ ≫
        ((L.restrict v' hv).pullbackTensorIso sq'' A).hom := by
  have h := pullback_map_pullbackUnitIso_hom sq sq' hg hv sq'' L
  rw [pullbackTensorIso_hom, pullbackTensorIso_hom,
    Functor.map_tensorObjHom_id_comp_leftUnitor_hom_comp, Functor.app_comp_tensorObjHom_assoc, ← h,
    CategoryTheory.Functor.map_id, Category.comp_id]
  -- What remains is `𝟙 ≫ f = f`, inside `Functor.tensorObjHom`.
  exact congrArg (Functor.tensorObjHom _ _ _ · ≫ _) (Category.id_comp _)

/-- The form of `pullback_map_pullbackTensorIso_hom` with the inverse canonical isomorphisms. -/
@[reassoc]
theorem pullbackCompIsoOfEq_inv_app_comp_map_pullbackTensorIso_hom {g' : R ⟶ P} {X'' : Scheme.{u}}
    {r : R ⟶ X''} {v' : X'' ⟶ X'} {gg : R ⟶ Q} {vv : X'' ⟶ X} (sq' : CommSq g' r q' v')
    (hg : g' ≫ g = gg) (hv : v' ≫ v = vv) (sq'' : CommSq gg r q vv) (L : RigidifiedLineBundle v)
    (A : FiniteLocallyFreeSheaf Q) :
    (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq hg).inv.app _ ≫
        (FiniteLocallyFreeSheaf.pullback g').map (L.pullbackTensorIso sq A).hom =
      ((L.restrict v' hv).pullbackTensorIso sq'' A).hom ≫
        (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq hg).inv.app A :=
  (CommSq.vert_inv (g := (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq hg).app _)
    (h := (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq hg).app A)
    ⟨L.pullback_map_pullbackTensorIso_hom sq sq' hg hv sq'' A⟩).w.symm

end RigidifiedLineBundle

end

end TauCeti.AlgebraicGeometry
