/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Action.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Iwahori.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import TauCeti.CategoryTheory.Shift.Translation
import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula
import TauCeti.CategoryTheory.Monoidal.Action.Basic
import TauCeti.CategoryTheory.Thin

/-!
# Fractional twists of Iwahori bundles

Let `E` be an Iwahori bundle of rank `n` along closed subschemes `Dᵢ` of `X`, `i : σ`, that is, a
periodic system of vector bundles `E(d)` with `E(d)` in the role of `E(∑ᵢ (dᵢ/n) Dᵢ)`. Two
operations are defined here.

* The *fractional twist* by `v : σ →₀ ℤ` reindexes the system: `E⟦v⟧(d) = E(d + v)`. The fractional
  twists form an action of the group `σ →₀ ℤ`, given as a `CategoryTheory.HasShift` instance, so
  `E⟦v + w⟧ ≅ E⟦v⟧⟦w⟧` coherently, and every twist is an autoequivalence.
* A line bundle `L` acts by tensoring the whole system: `(L ⊙ₗ E)(d) = L ⊗ E(d)`. This is a
  `CategoryTheory.MonoidalLeftAction` of the monoidal category of line bundles, and it commutes with
  the fractional twists.

The two are related by periodicity: `n` steps in the direction `i` are a twist by the divisor `Dᵢ`.
For a line bundle `L` isomorphic to the ideal sheaf `𝒪_X(-Dᵢ)`, tensoring with `L` is the twist by
`-n·i`, and tensoring with `L.dual`, which is `𝒪_X(Dᵢ)`, is the twist by `n·i`. For an effective
Cartier divisor one can take `L = hD.toInvertibleSheaf`. In particular the unit twist is tensoring
with `𝒪_X(Dᵢ)` for `n = 1`, and the square of the unit twist is tensoring with `𝒪_X(Dᵢ)` for `n = 2`
(the Atkin–Lehner involution up to tensoring with line bundles).

## Main declarations

* `IwahoriBundle.twist` and the instance `HasShift (IwahoriBundle D n) (σ →₀ ℤ)`: the fractional
  twists;
* the instance `MonoidalLeftAction (InvertibleSheaf X) (IwahoriBundle D n)`: tensoring with line
  bundles;
* `IwahoriBundle.actionLeftIsoShiftNeg`: tensoring with `𝒪_X(-Dᵢ)` is the twist by `-n·i`;
* `IwahoriBundle.shiftIsoActionLeftDual`: the twist by `n·i` is tensoring with `𝒪_X(Dᵢ)`, compatibly
  with the inclusions of `E(d)` (`IwahoriBundle.map_shiftIsoActionLeftDual_hom_app`);
* `IwahoriBundle.shiftCompShiftIsoActionLeftDual`: the twists by `v` and `w` with `v + w = n·i`
  compose to tensoring with `𝒪_X(Dᵢ)`; in rank two this applies to the square of the unit twist.

## References

* Z. Yun and W. Zhang, *Shtukas and the Taylor expansion of L-functions (II)*, Section 3.1,
  equations (3.1)–(3.4).
-/

public section

open CategoryTheory Limits MonoidalCategory

namespace TauCeti

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry

universe w u

noncomputable section

variable {X : Scheme.{u}} {σ : Type w} {D : σ → X.IdealSheafData} {n : ℕ}

namespace IsIwahoriChain

variable {F : (σ →₀ ℤ) ⥤ X.Modules}

/-- Translating an Iwahori chain gives an Iwahori chain. -/
theorem translation_comp (hF : IsIwahoriChain D n F) (v : σ →₀ ℤ) :
    IsIwahoriChain D n (Shift.translation v ⋙ F) where
  isFiniteLocallyFree d := hF.isFiniteLocallyFree (d + v)
  rank_eq d := hF.rank_eq (d + v)
  exists_cokernel_iso i f h :=
    hF.exists_cokernel_iso i ((Shift.translation v).map f) (by simp [h, add_right_comm])
  exists_iso_tensor i f h :=
    hF.exists_iso_tensor i ((Shift.translation v).map f) (by simp [h, add_right_comm])

/-- Tensoring an Iwahori chain with a line bundle gives an Iwahori chain. -/
theorem comp_tensorLeft (hF : IsIwahoriChain D n F) (L : InvertibleSheaf X) :
    IsIwahoriChain D n (F ⋙ tensorLeft L.obj) where
  isFiniteLocallyFree d := (((InvertibleSheaf.toFiniteLocallyFree X).obj L) ⊗
    (⟨F.obj d, hF.isFiniteLocallyFree d⟩ : FiniteLocallyFreeSheaf X)).property
  rank_eq d x := by
    have h := FiniteLocallyFreeSheaf.rank_tensor_apply
      ((InvertibleSheaf.toFiniteLocallyFree X).obj L) ⟨F.obj d, hF.isFiniteLocallyFree d⟩ x
    rw [hF.rank_eq, InvertibleSheaf.rank_toFiniteLocallyFree_apply, one_mul] at h
    -- The tensor product of finite locally free sheaves is that of the underlying modules.
    exact h
  exists_cokernel_iso {d d'} i f h := by
    obtain ⟨M, hM, ⟨e⟩⟩ := hF.exists_cokernel_iso i f h
    refine ⟨(Scheme.Modules.pullback (D i).subschemeι).obj L.obj ⊗ M, inferInstance, ⟨?_⟩⟩
    exact (PreservesCokernel.iso (tensorLeft L.obj) (F.map f)).symm ≪≫
      whiskerLeftIso L.obj e ≪≫
      asIso ((D i).subschemeι.tensorPushforwardHom
        ((InvertibleSheaf.toFiniteLocallyFree X).obj L).obj M)
  exists_iso_tensor {d d'} i f h := by
    obtain ⟨e, he⟩ := hF.exists_iso_tensor i f h
    refine ⟨whiskerLeftIso L.obj e ≪≫ (α_ _ _ _).symm, ?_⟩
    simp [Scheme.IdealSheafData.tensorSheafι_tensor, ← he]

end IsIwahoriChain

namespace IwahoriBundle

variable (D n) in
/-- The fractional twist by `v`: the Iwahori bundle `d ↦ E(d + v)`. It is the shift functor of the
instance `HasShift (IwahoriBundle D n) (σ →₀ ℤ)`, which should be used instead
(`shiftFunctor_eq`). -/
-- The body is exposed because `shiftFunctor_obj_obj_map`, `shiftFunctor_map_hom_app` and the
-- lemmas on `shiftFunctorZero` and `shiftFunctorAdd` compare morphisms between members of `E⟦v⟧`
-- with morphisms between members of `E`; without it these statements are not type-correct.
@[expose]
def twist (v : σ →₀ ℤ) : IwahoriBundle D n ⥤ IwahoriBundle D n :=
  ObjectProperty.lift _
    (ObjectProperty.ι _ ⋙ (Functor.whiskeringLeft _ _ _).obj (Shift.translation v))
    fun E ↦ E.property.translation_comp v

/-- The fractional twists form an action of `σ →₀ ℤ` on the category of Iwahori bundles, restricted
from the translation action on functors `(σ →₀ ℤ) ⥤ X.Modules`. -/
instance : HasShift (IwahoriBundle D n) (σ →₀ ℤ) :=
  letI := Shift.translationShift (σ →₀ ℤ) X.Modules
  (ObjectProperty.fullyFaithfulι _).hasShift (twist D n) fun _ ↦ Iso.refl _

/-- The shift by `v` is the fractional twist by `v`. -/
theorem shiftFunctor_eq (v : σ →₀ ℤ) : shiftFunctor (IwahoriBundle D n) v = twist D n v :=
  (rfl)

/-- The members of a fractional twist: `E⟦v⟧(d) = E(d + v)`. -/
@[simp]
theorem shiftFunctor_obj_obj_obj (E : IwahoriBundle D n) (v d : σ →₀ ℤ) :
    (E⟦v⟧).obj.obj d = E.obj.obj (d + v) :=
  Shift.translationShift_shiftFunctor_obj_obj E.obj v d

/-- The maps of the chain `E⟦v⟧` are maps of the chain `E`. -/
theorem shiftFunctor_obj_obj_map (E : IwahoriBundle D n) (v : σ →₀ ℤ) {d d' : σ →₀ ℤ} (f : d ⟶ d')
    (g : d + v ⟶ d' + v) : (E⟦v⟧).obj.map f = E.obj.map g :=
  Shift.translationShift_shiftFunctor_obj_map E.obj v f g

/-- The component at `d` of the fractional twist by `v` of a morphism is its component at
`d + v`. -/
@[simp]
theorem shiftFunctor_map_hom_app {E F : IwahoriBundle D n} (φ : E ⟶ F) (v d : σ →₀ ℤ) :
    (φ⟦v⟧').hom.app d = φ.hom.app (d + v) :=
  Shift.translationShift_shiftFunctor_map_app φ.hom v d

/-- The comparison `E⟦0⟧ ≅ E` is given by the maps of the chain. -/
theorem shiftFunctorZero_hom_app_hom_app (E : IwahoriBundle D n) {d : σ →₀ ℤ} (f : d + 0 ⟶ d) :
    ((shiftFunctorZero (IwahoriBundle D n) (σ →₀ ℤ)).hom.app E).hom.app d = E.obj.map f := by
  let := Shift.translationShift (σ →₀ ℤ) X.Modules
  have h : ((shiftFunctorZero (IwahoriBundle D n) (σ →₀ ℤ)).hom.app E).hom =
      (shiftFunctorZero _ (σ →₀ ℤ)).hom.app E.obj := by
    refine (Functor.FullyFaithful.hasShift.map_zero_hom_app
      (ObjectProperty.fullyFaithfulι (IsIwahoriChain D n)) (twist D n) (fun _ ↦ Iso.refl _)
        E).trans ?_
    -- `twist` lifts the translation shift, so the comparison between the two is an identity.
    change 𝟙 (E.obj⟦(0 : σ →₀ ℤ)⟧) ≫ _ = _
    exact Category.id_comp _
  exact congr(NatTrans.app $h d).trans
    (Shift.translationShift_shiftFunctorZero_hom_app_app E.obj f)

/-- The comparison `E⟦v + w⟧ ≅ E⟦v⟧⟦w⟧` is given by the maps of the chain. -/
theorem shiftFunctorAdd_hom_app_hom_app (E : IwahoriBundle D n) {v w d : σ →₀ ℤ}
    (f : d + (v + w) ⟶ d + w + v) :
    ((shiftFunctorAdd (IwahoriBundle D n) v w).hom.app E).hom.app d = E.obj.map f := by
  let := Shift.translationShift (σ →₀ ℤ) X.Modules
  have h : ((shiftFunctorAdd (IwahoriBundle D n) v w).hom.app E).hom =
      (shiftFunctorAdd _ v w).hom.app E.obj := by
    refine (Functor.FullyFaithful.hasShift.map_add_hom_app
      (ObjectProperty.fullyFaithfulι (IsIwahoriChain D n)) (twist D n) (fun _ ↦ Iso.refl _) v w
        E).trans ?_
    -- `twist` lifts the translation shift, so the comparisons between the two are identities.
    change 𝟙 (E.obj⟦v + w⟧) ≫ _ ≫ (𝟙 (E.obj⟦v⟧))⟦w⟧' ≫ 𝟙 (E.obj⟦v⟧⟦w⟧) = _
    simp
  exact congr(NatTrans.app $h d).trans
    (Shift.translationShift_shiftFunctorAdd_hom_app_app E.obj f)

/-- The comparison `E ≅ E⟦0⟧` is given by the maps of the chain. -/
theorem shiftFunctorZero_inv_app_hom_app (E : IwahoriBundle D n) {d : σ →₀ ℤ} (f : d ⟶ d + 0) :
    ((shiftFunctorZero (IwahoriBundle D n) (σ →₀ ℤ)).inv.app E).hom.app d = E.obj.map f := by
  let e := (ObjectProperty.ι _ ⋙ (evaluation _ _).obj d).mapIso
    ((shiftFunctorZero (IwahoriBundle D n) (σ →₀ ℤ)).app E)
  -- The source of `e` is `E⟦0⟧(d)`, which is `E(d + 0)` by definition (`shiftFunctor_obj_obj_obj`).
  exact E.obj.inv_eq_map_of_hom_eq_map (X := d + 0) (Y := d) e
    (shiftFunctorZero_hom_app_hom_app E (eqToHom (add_zero d))) f

/-- The comparison `E⟦v⟧⟦w⟧ ≅ E⟦v + w⟧` is given by the maps of the chain. -/
theorem shiftFunctorAdd_inv_app_hom_app (E : IwahoriBundle D n) {v w d : σ →₀ ℤ}
    (f : d + w + v ⟶ d + (v + w)) :
    ((shiftFunctorAdd (IwahoriBundle D n) v w).inv.app E).hom.app d = E.obj.map f := by
  let e := (ObjectProperty.ι _ ⋙ (evaluation _ _).obj d).mapIso
    ((shiftFunctorAdd (IwahoriBundle D n) v w).app E)
  -- As above, `e` is an isomorphism `E(d + (v + w)) ≅ E(d + w + v)` by definition.
  exact E.obj.inv_eq_map_of_hom_eq_map (X := d + (v + w)) (Y := d + w + v) e
    (shiftFunctorAdd_hom_app_hom_app E (eqToHom (by rw [add_comm v w, add_assoc]))) f

/-- For `v + w = u`, the comparison `E⟦u⟧ ≅ E⟦v⟧⟦w⟧` is given by the maps of the chain. -/
theorem shiftFunctorAdd'_hom_app_hom_app (E : IwahoriBundle D n) {v w u d : σ →₀ ℤ}
    (h : v + w = u) (f : d + u ⟶ d + w + v) :
    ((shiftFunctorAdd' (IwahoriBundle D n) v w u h).hom.app E).hom.app d = E.obj.map f := by
  subst h
  rw [shiftFunctorAdd'_eq_shiftFunctorAdd]
  exact shiftFunctorAdd_hom_app_hom_app E f

/-- For `v + w = u`, the comparison `E⟦v⟧⟦w⟧ ≅ E⟦u⟧` is given by the maps of the chain. -/
theorem shiftFunctorAdd'_inv_app_hom_app (E : IwahoriBundle D n) {v w u d : σ →₀ ℤ}
    (h : v + w = u) (f : d + w + v ⟶ d + u) :
    ((shiftFunctorAdd' (IwahoriBundle D n) v w u h).inv.app E).hom.app d = E.obj.map f := by
  subst h
  rw [shiftFunctorAdd'_eq_shiftFunctorAdd]
  exact shiftFunctorAdd_inv_app_hom_app E f

/-- For `v + w = 0`, the comparison `E⟦v⟧⟦w⟧ ≅ E` is given by the maps of the chain. -/
theorem shiftFunctorCompIsoId_hom_app_hom_app (E : IwahoriBundle D n) {v w d : σ →₀ ℤ}
    (h : v + w = 0) (f : d + w + v ⟶ d) :
    ((shiftFunctorCompIsoId (IwahoriBundle D n) v w h).hom.app E).hom.app d = E.obj.map f := by
  let g : d + 0 ⟶ d := eqToHom (add_zero d)
  rw [← E.obj.map_comp_map_eq (f ≫ inv g) g f, ← shiftFunctorAdd'_inv_app_hom_app E h,
    ← shiftFunctorZero_hom_app_hom_app E g]
  -- `shiftFunctorCompIsoId` is defined as this composite.
  rfl

/-- For `v + w = 0`, the comparison `E ≅ E⟦v⟧⟦w⟧` is given by the maps of the chain. -/
theorem shiftFunctorCompIsoId_inv_app_hom_app (E : IwahoriBundle D n) {v w d : σ →₀ ℤ}
    (h : v + w = 0) (f : d ⟶ d + w + v) :
    ((shiftFunctorCompIsoId (IwahoriBundle D n) v w h).inv.app E).hom.app d = E.obj.map f := by
  let g : d ⟶ d + 0 := eqToHom (add_zero d).symm
  rw [← E.obj.map_comp_map_eq g (inv g ≫ f) f, ← shiftFunctorAdd'_hom_app_hom_app E h,
    ← shiftFunctorZero_inv_app_hom_app E g]
  -- `shiftFunctorCompIsoId` is defined as the inverse of this composite.
  rfl

/-- Line bundles act on Iwahori bundles by tensoring every member of the chain:
`(L ⊙ₗ E)(d) = L ⊗ E(d)`. -/
instance : MonoidalLeftAction (InvertibleSheaf X) (IwahoriBundle D n) where
  actionObj L E := ⟨E.obj ⋙ tensorLeft L.obj, E.property.comp_tensorLeft L⟩
  actionHomLeft f E := ObjectProperty.homMk
    { app d := f.hom ▷ E.obj.obj d
      naturality _ _ _ := whisker_exchange _ _ }
  actionHomRight L _ _ φ := ObjectProperty.homMk (Functor.whiskerRight φ.hom (tensorLeft L.obj))
  actionAssocIso L M E := ObjectProperty.isoMk _
    (NatIso.ofComponents (fun d ↦ α_ L.obj M.obj (E.obj.obj d)) fun f ↦ by simp)
  actionUnitIso E := ObjectProperty.isoMk _
    (NatIso.ofComponents (fun d ↦ λ_ (E.obj.obj d)) fun f ↦ by simp)
  actionHom_def _ _ := rfl
  actionHomRight_id _ _ := by ext d : 3; simp
  id_actionHomLeft _ _ := by ext d : 3; simp
  actionHom_comp _ _ _ _ := by ext d : 3; simp [whisker_exchange_assoc]
  actionAssocIso_hom_naturality _ _ _ := by ext d : 3; simp [tensorHom_def]
  actionUnitIso_hom_naturality _ := by ext d : 3; simp
  whiskerLeft_actionHomLeft _ _ _ _ _ := by ext d : 3; simp
  whiskerRight_actionHomLeft _ _ _ := by ext d : 3; simp
  associator_actionHom _ _ _ _ := by ext d : 3; simp
  leftUnitor_actionHom _ _ := by ext d : 3; simp
  rightUnitor_actionHom _ _ := by ext d : 3; simp

open MonoidalLeftAction

/-- The members of the chain `L ⊙ₗ E` are `L ⊗ E(d)`. -/
@[simp]
theorem actionObj_obj_obj (L : InvertibleSheaf X) (E : IwahoriBundle D n) (d : σ →₀ ℤ) :
    (L ⊙ₗ E).obj.obj d = L.obj ⊗ E.obj.obj d :=
  (rfl)

/-- The maps of the chain `L ⊙ₗ E` are those of `E` tensored with `L`. -/
@[simp]
theorem actionObj_obj_map (L : InvertibleSheaf X) (E : IwahoriBundle D n) {d d' : σ →₀ ℤ}
    (f : d ⟶ d') : (L ⊙ₗ E).obj.map f = L.obj ◁ E.obj.map f :=
  (rfl)

/-- A morphism of line bundles acts by tensoring with every `E(d)`. -/
@[simp]
theorem actionHomLeft_hom_app {L M : InvertibleSheaf X} (f : L ⟶ M) (E : IwahoriBundle D n)
    (d : σ →₀ ℤ) : (f ⊵ₗ E).hom.app d = f.hom ▷ E.obj.obj d :=
  (rfl)

/-- A line bundle acts on a morphism of Iwahori bundles by tensoring its components. -/
@[simp]
theorem actionHomRight_hom_app (L : InvertibleSheaf X) {E F : IwahoriBundle D n} (φ : E ⟶ F)
    (d : σ →₀ ℤ) : (L ⊴ₗ φ).hom.app d = L.obj ◁ φ.hom.app d :=
  (rfl)

/-- The associativity isomorphism of the action is the associator at every member of the chain. -/
@[simp]
theorem actionAssocIso_hom_hom_app (L M : InvertibleSheaf X) (E : IwahoriBundle D n)
    (d : σ →₀ ℤ) : (αₗ L M E).hom.hom.app d = (α_ L.obj M.obj (E.obj.obj d)).hom :=
  (rfl)

/-- The inverse of the associativity isomorphism of the action is the inverse of the associator at
every member of the chain. -/
@[simp]
theorem actionAssocIso_inv_hom_app (L M : InvertibleSheaf X) (E : IwahoriBundle D n)
    (d : σ →₀ ℤ) : (αₗ L M E).inv.hom.app d = (α_ L.obj M.obj (E.obj.obj d)).inv :=
  (rfl)

/-- The unit isomorphism of the action is the left unitor at every member of the chain. -/
@[simp]
theorem actionUnitIso_hom_hom_app (E : IwahoriBundle D n) (d : σ →₀ ℤ) :
    (λₗ[InvertibleSheaf X] E).hom.hom.app d = (λ_ (E.obj.obj d)).hom :=
  (rfl)

/-- The inverse of the unit isomorphism of the action is the inverse of the left unitor at every
member of the chain. -/
@[simp]
theorem actionUnitIso_inv_hom_app (E : IwahoriBundle D n) (d : σ →₀ ℤ) :
    (λₗ[InvertibleSheaf X] E).inv.hom.app d = (λ_ (E.obj.obj d)).inv :=
  (rfl)

/-- Tensoring with `L` and then twisting by `v` has the same members, `L ⊗ E(d + v)`, as twisting
first; the comparison is the identity on each of them. -/
private def actionShiftIso (L : InvertibleSheaf X) (v : σ →₀ ℤ) (E : IwahoriBundle D n) :
    L ⊙ₗ E⟦v⟧ ≅ (L ⊙ₗ E)⟦v⟧ :=
  ObjectProperty.isoMk _
    -- Both chains send a map to that of `E` tensored with `L`, by definition.
    (NatIso.ofComponents (fun d ↦ Iso.refl (L.obj ⊗ E.obj.obj (d + v))) fun _ ↦
      (Category.comp_id _).trans (Category.id_comp _).symm)

private theorem actionShiftIso_hom_hom_app (L : InvertibleSheaf X) (v : σ →₀ ℤ)
    (E : IwahoriBundle D n) (d : σ →₀ ℤ) :
    (actionShiftIso L v E).hom.hom.app d = 𝟙 (L.obj ⊗ E.obj.obj (d + v)) :=
  (rfl)

private theorem actionShiftIso_hom_naturality (L : InvertibleSheaf X) (v : σ →₀ ℤ)
    {E F : IwahoriBundle D n} (φ : E ⟶ F) :
    L ⊴ₗ φ⟦v⟧' ≫ (actionShiftIso L v F).hom = (actionShiftIso L v E).hom ≫ (L ⊴ₗ φ)⟦v⟧' := by
  ext d : 3
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, actionHomRight_hom_app,
    actionShiftIso_hom_hom_app, shiftFunctor_map_hom_app]
  -- `simp` does not remove these identities, because their objects `L ⊗ E(d + v)` and
  -- `L ⊗ F(d + v)` are only definitionally the members at `d` of `(L ⊙ₗ E)⟦v⟧` and `(L ⊙ₗ F)⟦v⟧`.
  exact (Category.comp_id _).trans (Category.id_comp _).symm

private theorem actionShiftIso_zero_hom (L : InvertibleSheaf X) (E : IwahoriBundle D n) :
    (actionShiftIso L 0 E).hom ≫ (shiftFunctorZero _ (σ →₀ ℤ)).hom.app (L ⊙ₗ E) =
      L ⊴ₗ (shiftFunctorZero _ (σ →₀ ℤ)).hom.app E := by
  ext d : 3
  let f : d + 0 ⟶ d := eqToHom (add_zero d)
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, actionHomRight_hom_app,
    actionShiftIso_hom_hom_app, shiftFunctorZero_hom_app_hom_app _ f, actionObj_obj_map]
  -- As above, the object of this identity agrees with that of the composite only by definition.
  exact Category.id_comp _

private theorem actionShiftIso_add_hom (L : InvertibleSheaf X) (v w : σ →₀ ℤ)
    (E : IwahoriBundle D n) :
    (actionShiftIso L (v + w) E).hom ≫ (shiftFunctorAdd _ v w).hom.app (L ⊙ₗ E) =
      (L ⊴ₗ (shiftFunctorAdd _ v w).hom.app E ≫ (actionShiftIso L w (E⟦v⟧)).hom) ≫
        (actionShiftIso L v E).hom⟦w⟧' := by
  ext d : 3
  let f : d + (v + w) ⟶ d + w + v := eqToHom (by rw [add_comm v w, add_assoc])
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, actionHomRight_hom_app,
    actionShiftIso_hom_hom_app, shiftFunctorAdd_hom_app_hom_app _ f, shiftFunctor_map_hom_app,
    actionObj_obj_map]
  -- As above, the objects of these identities agree with those of the composites only by
  -- definition.
  exact (Category.id_comp _).trans ((Category.comp_id _).trans (Category.comp_id _)).symm

/-- Tensoring with a line bundle commutes with the fractional twists. -/
-- The fields are statements about the functor `actionLeft _ L`, which is `L ⊙ₗ -` on objects and
-- `L ⊴ₗ -` on morphisms by definition, and about `NatIso.ofComponents (actionShiftIso L _)`, whose
-- component at `E` is `actionShiftIso L _ E` by definition. Each `exact` below unfolds these two;
-- rewriting with `curriedAction_obj_map` instead leaves composites that are not type-correct at
-- the transparency of `rw`, because their objects are still values of `actionLeft _ L`.
@[no_expose]
instance (L : InvertibleSheaf X) :
    (actionLeft (IwahoriBundle D n) L).CommShift (σ →₀ ℤ) where
  commShiftIso v := NatIso.ofComponents (actionShiftIso L v) fun φ ↦ by
    exact actionShiftIso_hom_naturality L v φ
  commShiftIso_zero := by
    ext E : 3
    rw [Functor.CommShift.isoZero_hom_app]
    refine (Iso.eq_comp_inv ((shiftFunctorZero _ (σ →₀ ℤ)).app (L ⊙ₗ E))).mpr ?_
    exact actionShiftIso_zero_hom L E
  commShiftIso_add v w := by
    ext E : 3
    rw [Functor.CommShift.isoAdd_hom_app, ← Category.assoc, ← Category.assoc]
    refine (Iso.eq_comp_inv ((shiftFunctorAdd _ v w).app (L ⊙ₗ E))).mpr ?_
    exact actionShiftIso_add_hom L v w E

/-- The commutation of tensoring by a line bundle with fractional twists is the identity on every
member of the chain. -/
@[simp]
theorem commShiftIso_actionLeft_hom_app_hom_app (L : InvertibleSheaf X) (v : σ →₀ ℤ)
    (E : IwahoriBundle D n) (d : σ →₀ ℤ) :
    (((actionLeft (IwahoriBundle D n) L).commShiftIso v).hom.app E).hom.app d =
      𝟙 (L.obj ⊗ E.obj.obj (d + v)) :=
  (rfl)

/-- The inverse of the commutation of tensoring by a line bundle with fractional twists is the
identity on every member of the chain. -/
@[simp]
theorem commShiftIso_actionLeft_inv_app_hom_app (L : InvertibleSheaf X) (v : σ →₀ ℤ)
    (E : IwahoriBundle D n) (d : σ →₀ ℤ) :
    (((actionLeft (IwahoriBundle D n) L).commShiftIso v).inv.app E).hom.app d =
      𝟙 (L.obj ⊗ E.obj.obj (d + v)) :=
  (rfl)

private theorem add_neg_single_le (i : σ) (d : σ →₀ ℤ) : d + -Finsupp.single i (n : ℤ) ≤ d :=
  add_le_of_nonpos_right (neg_nonpos.mpr (Finsupp.single_nonneg.mpr (Int.natCast_nonneg n)))

section Period

variable {i : σ} {L : InvertibleSheaf X} (e : L.obj ≅ (D i).sheaf)

/-- The component at `d` of `actionLeftIsoShiftNeg`: the braiding followed by the inverse of the
period. -/
private def actionLeftIsoShiftNegObj (E : IwahoriBundle D n) (d : σ →₀ ℤ) :
    L.obj ⊗ E.obj.obj d ≅ E.obj.obj (d + -Finsupp.single i (n : ℤ)) :=
  β_ L.obj (E.obj.obj d) ≪≫ whiskerLeftIso _ e ≪≫
    (E.periodIso i (homOfLE (add_neg_single_le i d)) (neg_add_cancel_right d _).symm).symm

private theorem actionLeftIsoShiftNegObj_hom_map (E : IwahoriBundle D n) (d : σ →₀ ℤ)
    (f : d + -Finsupp.single i (n : ℤ) ⟶ d) :
    (actionLeftIsoShiftNegObj e E d).hom ≫ E.obj.map f =
      (β_ L.obj (E.obj.obj d)).hom ≫ E.obj.obj d ◁ e.hom ≫ (D i).tensorSheafι (E.obj.obj d) := by
  rw [Subsingleton.elim f (homOfLE (add_neg_single_le i d))]
  simp [actionLeftIsoShiftNegObj]

private theorem actionLeftIsoShiftNegObj_hom_naturality {E F : IwahoriBundle D n} {d d' : σ →₀ ℤ}
    (φ : E.obj.obj d ⟶ F.obj.obj d')
    (ψ : E.obj.obj (d + -Finsupp.single i (n : ℤ)) ⟶ F.obj.obj (d' + -Finsupp.single i (n : ℤ)))
    (h : E.obj.map (homOfLE (add_neg_single_le i d)) ≫ φ =
      ψ ≫ F.obj.map (homOfLE (add_neg_single_le i d'))) :
    L.obj ◁ φ ≫ (actionLeftIsoShiftNegObj e F d').hom =
      (actionLeftIsoShiftNegObj e E d).hom ≫ ψ := by
  have hp := (comp_periodIso_hom_eq_iff i _ (neg_add_cancel_right d _).symm _
    (neg_add_cancel_right d' _).symm).mpr h
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv] at hp
  simp [actionLeftIsoShiftNegObj, hp, whisker_exchange_assoc]

/-- Tensoring with a line bundle `L ≅ 𝒪_X(-Dᵢ)` is the fractional twist by `-n·i`. -/
def actionLeftIsoShiftNeg : actionLeft (IwahoriBundle D n) L ≅
    shiftFunctor (IwahoriBundle D n) (-Finsupp.single i (n : ℤ)) :=
  NatIso.ofComponents
    (fun E ↦ ObjectProperty.isoMk _ (NatIso.ofComponents (actionLeftIsoShiftNegObj e E) fun f ↦
      actionLeftIsoShiftNegObj_hom_naturality e _ _
        (E.obj.map_comp_map_eq_map_comp_map _ _ _ _)))
    fun φ ↦ by
      ext d : 3
      -- The components at `d` of `L ⊴ₗ φ` and of the twist of `φ` are `L ◁ φ(d)` and `φ(d - n·i)`
      -- by definition (`actionHomRight_hom_app`, `shiftFunctor_map_hom_app`).
      exact actionLeftIsoShiftNegObj_hom_naturality e _ _ (φ.hom.naturality _)

/-- The isomorphism `L ⊗ E(d) ≅ E(d - n·i)` for `L ≅ 𝒪_X(-Dᵢ)` identifies the inclusion
`E(d - n·i) ⟶ E(d)` with `E(d)(-Dᵢ) ⟶ E(d)`. This determines it, since the maps of the chain are
monomorphisms. -/
@[reassoc]
theorem actionLeftIsoShiftNeg_hom_app_map (E : IwahoriBundle D n) {d : σ →₀ ℤ}
    (f : d + -Finsupp.single i (n : ℤ) ⟶ d) :
    ((actionLeftIsoShiftNeg e).hom.app E).hom.app d ≫ E.obj.map f =
      (β_ L.obj (E.obj.obj d)).hom ≫ E.obj.obj d ◁ e.hom ≫ (D i).tensorSheafι (E.obj.obj d) :=
  actionLeftIsoShiftNegObj_hom_map e E d f

/-- The fractional twist by `n·i` is tensoring with `𝒪_X(Dᵢ)`, the dual of a line bundle
`L ≅ 𝒪_X(-Dᵢ)`. For `n = 1` this is the unit twist in the direction `i`. It is obtained from
`actionLeftIsoShiftNeg` by tensoring with `L.dual`. -/
def shiftIsoActionLeftDual : shiftFunctor (IwahoriBundle D n) (Finsupp.single i (n : ℤ)) ≅
    actionLeft (IwahoriBundle D n) L.dual :=
  let s := shiftFunctor (IwahoriBundle D n) (Finsupp.single i (n : ℤ))
  let A := actionLeft (IwahoriBundle D n) L.dual
  let unit : s ≅ s ⋙ actionLeft _ (𝟙_ (InvertibleSheaf X)) :=
    Functor.isoWhiskerLeft s (actionUnitNatIso _ _).symm
  let assoc : s ⋙ actionLeft _ (L.dual ⊗ L) ≅ (s ⋙ actionLeft _ L) ⋙ A :=
    Functor.isoWhiskerLeft s (actionLeftTensorIso _ L.dual L)
  unit ≪≫ Functor.isoWhiskerLeft s ((curriedAction _ _).mapIso L.dualTensorUnitIso.symm) ≪≫
    assoc ≪≫ Functor.isoWhiskerRight (Functor.isoWhiskerLeft s (actionLeftIsoShiftNeg e)) A ≪≫
      -- The target of the last factor is `𝟭 _ ⋙ A`, which is `A` by definition.
      Functor.isoWhiskerRight (shiftFunctorCompIsoId _ _ _ (add_neg_cancel _)) A

/-- The isomorphism `E⟦n·i⟧ ≅ L.dual ⊙ₗ E` inserts `L.dual ⊗ L ≅ 𝒪_X` and then applies
`actionLeftIsoShiftNeg` to `L ⊙ₗ E⟦n·i⟧`. -/
theorem shiftIsoActionLeftDual_hom_app (E : IwahoriBundle D n) :
    (shiftIsoActionLeftDual e).hom.app E =
      (λₗ[InvertibleSheaf X] _).inv ≫ L.dualTensorUnitIso.inv ⊵ₗ _ ≫ (αₗ _ _ _).hom ≫
        L.dual ⊴ₗ (actionLeftIsoShiftNeg e).hom.app _ ≫ L.dual ⊴ₗ
          (shiftFunctorCompIsoId _ (Finsupp.single i (n : ℤ)) _ (add_neg_cancel _)).hom.app E := by
  rw [← actionLeftTensorIso_hom_app]
  -- Both sides are now the composite which defines `shiftIsoActionLeftDual`.
  rfl

-- After the identification of `E⟦n·i⟧(d - n·i)` with `E(d)`, the component `θ` at `d` of
-- `actionLeftIsoShiftNeg` for `E⟦n·i⟧` extends the canonical map `L ⊗ E(d) ⟶ E(d)`. It is a
-- variable here so that its source and target are stated as members of `E`, not of `E⟦n·i⟧`.
private theorem whiskerLeft_map_actionLeftIsoShiftNeg (E : IwahoriBundle D n) {d : σ →₀ ℤ}
    (f : d ⟶ d + Finsupp.single i (n : ℤ))
    (g : d + -Finsupp.single i (n : ℤ) + Finsupp.single i (n : ℤ) ⟶ d)
    (θ : L.obj ⊗ E.obj.obj (d + Finsupp.single i (n : ℤ)) ⟶
      E.obj.obj (d + -Finsupp.single i (n : ℤ) + Finsupp.single i (n : ℤ)))
    (hθ : θ = ((actionLeftIsoShiftNeg e).hom.app (E⟦Finsupp.single i (n : ℤ)⟧)).hom.app d) :
    L.obj ◁ E.obj.map f ≫ θ ≫ E.obj.map g =
      (e.hom ≫ (D i).sheafιUnit) ▷ E.obj.obj d ≫ (λ_ (E.obj.obj d)).hom := by
  have h : θ ≫ E.obj.map (g ≫ f) = (β_ L.obj _).hom ≫ _ ◁ e.hom ≫ (D i).tensorSheafι _ := by
    subst hθ
    -- The members and maps of `E⟦n·i⟧` are those of `E` by definition (`shiftFunctor_obj_obj_map`).
    exact actionLeftIsoShiftNeg_hom_app_map e (E⟦Finsupp.single i (n : ℤ)⟧)
      (homOfLE (add_neg_single_le i d))
  rw [← cancel_mono (E.obj.map f), Category.assoc, Category.assoc, ← E.obj.map_comp, h,
    BraidedCategory.braiding_naturality_right_assoc, ← whisker_exchange_assoc,
    Scheme.IdealSheafData.tensorSheafι_naturality,
    Scheme.IdealSheafData.tensorSheafι_eq_whiskerLeft_sheafιUnit]
  simp only [comp_whiskerRight, Category.assoc, ← braiding_rightUnitor,
    BraidedCategory.braiding_naturality_left_assoc]

/-- The isomorphism `E(d + n·i) ≅ L.dual ⊗ E(d)` for `L ≅ 𝒪_X(-Dᵢ)` identifies the inclusion
`E(d) ⟶ E(d + n·i)` with tensoring by the section `𝒪_X ⟶ L.dual` which corresponds to the inclusion
`L ≅ 𝒪_X(-Dᵢ) ⟶ 𝒪_X`, that is, with `E(d) ⟶ E(d)(Dᵢ)`. -/
@[reassoc]
theorem map_shiftIsoActionLeftDual_hom_app (E : IwahoriBundle D n) {d : σ →₀ ℤ}
    (f : d ⟶ d + Finsupp.single i (n : ℤ)) :
    E.obj.map f ≫ ((shiftIsoActionLeftDual e).hom.app E).hom.app d =
      (λ_ (E.obj.obj d)).inv ≫ (L.dualTensorUnitIso.inv.hom ≫
        L.dual.obj ◁ (e.hom ≫ (D i).sheafιUnit) ≫ (ρ_ L.dual.obj).hom) ▷ E.obj.obj d := by
  let g : d + -Finsupp.single i (n : ℤ) + Finsupp.single i (n : ℤ) ⟶ d :=
    eqToHom (neg_add_cancel_right _ _)
  let θ : L.obj ⊗ E.obj.obj (d + Finsupp.single i (n : ℤ)) ⟶
      E.obj.obj (d + -Finsupp.single i (n : ℤ) + Finsupp.single i (n : ℤ)) :=
    ((actionLeftIsoShiftNeg e).hom.app (E⟦Finsupp.single i (n : ℤ)⟧)).hom.app d
  have key := whiskerLeft_map_actionLeftIsoShiftNeg e E f g θ rfl
  let u : 𝟙_ X.Modules ⟶ L.dual.obj ⊗ L.obj := L.dualTensorUnitIso.inv.hom
  have h : ((shiftIsoActionLeftDual e).hom.app E).hom.app d =
      (λ_ (E.obj.obj (d + Finsupp.single i (n : ℤ)))).inv ≫ u ▷ _ ≫ (α_ L.dual.obj L.obj _).hom ≫
        L.dual.obj ◁ θ ≫ L.dual.obj ◁ E.obj.map g := by
    rw [shiftIsoActionLeftDual_hom_app, ← shiftFunctorCompIsoId_hom_app_hom_app E
      (add_neg_cancel (Finsupp.single i (n : ℤ))) g]
    -- The action on members and morphisms is tensoring with the underlying modules by definition.
    rfl
  have h' : E.obj.map f ≫ (λ_ (E.obj.obj (d + Finsupp.single i (n : ℤ)))).inv ≫ u ▷ _ ≫
      (α_ L.dual.obj L.obj _).hom ≫ L.dual.obj ◁ θ ≫ L.dual.obj ◁ E.obj.map g =
        (λ_ (E.obj.obj d)).inv ≫ (u ≫ L.dual.obj ◁ (e.hom ≫ (D i).sheafιUnit) ≫
          (ρ_ L.dual.obj).hom) ▷ E.obj.obj d := by
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
      associator_naturality_right_assoc, ← whiskerLeft_comp, ← whiskerLeft_comp, key]
    simp
  -- `h'` is the goal with its middle object written as `L.dual ⊗ E(d)`, not as a value of
  -- `actionLeft _ L.dual`.
  rw [h]
  exact h'

/-- If `v + w = n·i`, the twist by `v` followed by the twist by `w` is tensoring with `𝒪_X(Dᵢ)`, the
dual of a line bundle `L ≅ 𝒪_X(-Dᵢ)`. For `n = 2` and `v = w` one step in the direction `i`, this is
the Atkin–Lehner relation: the unit twist is an involution up to tensoring with a line bundle. -/
def shiftCompShiftIsoActionLeftDual {v w : σ →₀ ℤ} (h : v + w = Finsupp.single i (n : ℤ)) :
    shiftFunctor (IwahoriBundle D n) v ⋙ shiftFunctor (IwahoriBundle D n) w ≅
      actionLeft (IwahoriBundle D n) L.dual :=
  (shiftFunctorAdd' _ v w _ h).symm ≪≫ shiftIsoActionLeftDual e

/-- The isomorphism `E⟦v⟧⟦w⟧ ≅ L.dual ⊙ₗ E` for `v + w = n·i` is the comparison
`E⟦v⟧⟦w⟧ ≅ E⟦n·i⟧` followed by `shiftIsoActionLeftDual`. -/
theorem shiftCompShiftIsoActionLeftDual_hom_app {v w : σ →₀ ℤ}
    (h : v + w = Finsupp.single i (n : ℤ)) (E : IwahoriBundle D n) :
    (shiftCompShiftIsoActionLeftDual e h).hom.app E =
      (shiftFunctorAdd' _ v w _ h).inv.app E ≫ (shiftIsoActionLeftDual e).hom.app E :=
  (rfl)

end Period

end IwahoriBundle

end

end AlgebraicGeometry

end TauCeti
