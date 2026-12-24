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
import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula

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
* `IwahoriBundle.shiftIsoActionLeftDual`: the twist by `n·i` is tensoring with `𝒪_X(Dᵢ)`;
* `IwahoriBundle.shiftCompShiftIsoActionLeftDual`: in rank two, the square of the unit twist in the
  direction `i` is tensoring with `𝒪_X(Dᵢ)`.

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
    IsIwahoriChain D n (Functor.translation v ⋙ F) where
  isFiniteLocallyFree d := hF.isFiniteLocallyFree (d + v)
  rank_eq d := hF.rank_eq (d + v)
  exists_cokernel_iso i f h :=
    hF.exists_cokernel_iso i ((Functor.translation v).map f) (by simp [h, add_right_comm])
  exists_iso_tensor i f h :=
    hF.exists_iso_tensor i ((Functor.translation v).map f) (by simp [h, add_right_comm])

/-- Tensoring an Iwahori chain with a line bundle gives an Iwahori chain. -/
theorem comp_tensorLeft (hF : IsIwahoriChain D n F) (L : InvertibleSheaf X) :
    IsIwahoriChain D n (F ⋙ tensorLeft L.obj) where
  isFiniteLocallyFree d := (((InvertibleSheaf.toFiniteLocallyFree X).obj L) ⊗
    (⟨F.obj d, hF.isFiniteLocallyFree d⟩ : FiniteLocallyFreeSheaf X)).property
  rank_eq d x := by
    have h := FiniteLocallyFreeSheaf.rank_tensor_apply
      ((InvertibleSheaf.toFiniteLocallyFree X).obj L) ⟨F.obj d, hF.isFiniteLocallyFree d⟩ x
    rw [hF.rank_eq, InvertibleSheaf.rank_toFiniteLocallyFree_apply, one_mul] at h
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
@[expose]
def twist (v : σ →₀ ℤ) : IwahoriBundle D n ⥤ IwahoriBundle D n :=
  ObjectProperty.lift _
    (ObjectProperty.ι _ ⋙ (Functor.whiskeringLeft _ _ _).obj (Functor.translation v))
    fun E ↦ E.property.translation_comp v

/-- The fractional twists form an action of `σ →₀ ℤ` on the category of Iwahori bundles, restricted
from the translation action on functors `(σ →₀ ℤ) ⥤ X.Modules`. -/
instance : HasShift (IwahoriBundle D n) (σ →₀ ℤ) :=
  letI := Functor.translationShift (σ →₀ ℤ) X.Modules
  (ObjectProperty.fullyFaithfulι _).hasShift (twist D n) fun _ ↦ Iso.refl _

/-- The shift by `v` is the fractional twist by `v`. -/
theorem shiftFunctor_eq (v : σ →₀ ℤ) : shiftFunctor (IwahoriBundle D n) v = twist D n v :=
  (rfl)

/-- The members of a fractional twist: `E⟦v⟧(d) = E(d + v)`. -/
@[simp]
theorem shift_obj_obj (E : IwahoriBundle D n) (v d : σ →₀ ℤ) :
    (E⟦v⟧).obj.obj d = E.obj.obj (d + v) :=
  (rfl)

/-- The maps of the chain `E⟦v⟧` are maps of the chain `E`. -/
theorem shift_obj_map (E : IwahoriBundle D n) (v : σ →₀ ℤ) {d d' : σ →₀ ℤ} (f : d ⟶ d')
    (g : d + v ⟶ d' + v) : (E⟦v⟧).obj.map f = E.obj.map g :=
  congrArg E.obj.map (Subsingleton.elim _ _)

/-- The component at `d` of the fractional twist by `v` of a morphism is its component at
`d + v`. -/
@[simp]
theorem shift_map_hom_app {E F : IwahoriBundle D n} (φ : E ⟶ F) (v d : σ →₀ ℤ) :
    (φ⟦v⟧').hom.app d = φ.hom.app (d + v) :=
  (rfl)

/-- The comparison `E⟦0⟧ ≅ E` is given by the maps of the chain. -/
theorem shiftFunctorZero_hom_app_hom_app (E : IwahoriBundle D n) {d : σ →₀ ℤ} (f : d + 0 ⟶ d) :
    ((shiftFunctorZero (IwahoriBundle D n) (σ →₀ ℤ)).hom.app E).hom.app d = E.obj.map f := by
  let := Functor.translationShift (σ →₀ ℤ) X.Modules
  have h := Functor.FullyFaithful.hasShift.map_zero_hom_app
    (ObjectProperty.fullyFaithfulι (IsIwahoriChain D n)) (twist D n) (fun _ ↦ Iso.refl _) E
  exact (congrArg (fun g ↦ NatTrans.app g d) h).trans ((Category.id_comp _).trans
    (Functor.translationShift_shiftFunctorZero_hom_app_app E.obj f))

/-- The comparison `E⟦v + w⟧ ≅ E⟦v⟧⟦w⟧` is given by the maps of the chain. -/
theorem shiftFunctorAdd_hom_app_hom_app (E : IwahoriBundle D n) {v w d : σ →₀ ℤ}
    (f : d + (v + w) ⟶ d + w + v) :
    ((shiftFunctorAdd (IwahoriBundle D n) v w).hom.app E).hom.app d = E.obj.map f := by
  let := Functor.translationShift (σ →₀ ℤ) X.Modules
  have h := Functor.FullyFaithful.hasShift.map_add_hom_app
    (ObjectProperty.fullyFaithfulι (IsIwahoriChain D n)) (twist D n) (fun _ ↦ Iso.refl _) v w E
  have h' : (𝟙 (E⟦v⟧).obj)⟦w⟧' = 𝟙 _ := (shiftFunctor _ w).map_id _
  refine (congrArg (fun g ↦ NatTrans.app g d) h).trans ?_
  refine Eq.trans ?_ (Functor.translationShift_shiftFunctorAdd_hom_app_app E.obj f)
  refine (Category.id_comp _).trans ((NatTrans.comp_app _ _ d).trans ?_)
  rw [Iso.refl_inv, Iso.refl_inv, NatTrans.id_app, NatTrans.id_app]
  exact (congrArg (_ ≫ ·) ((Category.comp_id _).trans (congrArg (NatTrans.app · d) h'))).trans
    (Category.comp_id _)

/-- The comparison `E ≅ E⟦0⟧` is given by the maps of the chain. -/
theorem shiftFunctorZero_inv_app_hom_app (E : IwahoriBundle D n) {d : σ →₀ ℤ} (f : d ⟶ d + 0) :
    ((shiftFunctorZero (IwahoriBundle D n) (σ →₀ ℤ)).inv.app E).hom.app d = E.obj.map f := by
  let g : d + 0 ⟶ d := eqToHom (add_zero d)
  have h : E.obj.map f ≫ E.obj.map g = 𝟙 _ := by
    rw [← E.obj.map_comp, Subsingleton.elim (f ≫ g) (𝟙 d), E.obj.map_id]
  refine (cancel_mono (E.obj.map g)).mp (Eq.trans ?_ h.symm)
  exact (congrArg (_ ≫ ·) (shiftFunctorZero_hom_app_hom_app E g)).symm.trans
    (congrArg (fun φ ↦ φ.hom.app d) ((shiftFunctorZero _ (σ →₀ ℤ)).inv_hom_id_app E))

/-- The comparison `E⟦v⟧⟦w⟧ ≅ E⟦v + w⟧` is given by the maps of the chain. -/
theorem shiftFunctorAdd_inv_app_hom_app (E : IwahoriBundle D n) {v w d : σ →₀ ℤ}
    (f : d + w + v ⟶ d + (v + w)) :
    ((shiftFunctorAdd (IwahoriBundle D n) v w).inv.app E).hom.app d = E.obj.map f := by
  let g : d + (v + w) ⟶ d + w + v := eqToHom (by rw [add_comm v w, add_assoc])
  have h : E.obj.map f ≫ E.obj.map g = 𝟙 _ := by
    rw [← E.obj.map_comp, Subsingleton.elim (f ≫ g) (𝟙 _), E.obj.map_id]
  refine (cancel_mono (E.obj.map g)).mp (Eq.trans ?_ h.symm)
  exact (congrArg (_ ≫ ·) (shiftFunctorAdd_hom_app_hom_app E g)).symm.trans
    (congrArg (fun φ ↦ φ.hom.app d) ((shiftFunctorAdd _ v w).inv_hom_id_app E))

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
theorem action_obj_obj (L : InvertibleSheaf X) (E : IwahoriBundle D n) (d : σ →₀ ℤ) :
    (L ⊙ₗ E).obj.obj d = L.obj ⊗ E.obj.obj d :=
  (rfl)

/-- The maps of the chain `L ⊙ₗ E` are those of `E` tensored with `L`. -/
@[simp]
theorem action_obj_map (L : InvertibleSheaf X) (E : IwahoriBundle D n) {d d' : σ →₀ ℤ}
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
private def actionShiftIso (L : InvertibleSheaf X) (v : σ →₀ ℤ) :
    shiftFunctor (IwahoriBundle D n) v ⋙ actionLeft _ L ≅
      actionLeft _ L ⋙ shiftFunctor (IwahoriBundle D n) v :=
  NatIso.ofComponents
    (fun E ↦ ObjectProperty.isoMk _
      (NatIso.ofComponents (fun d ↦ Iso.refl (L.obj ⊗ E.obj.obj (d + v))) fun f ↦
        (Category.comp_id _).trans (Category.id_comp _).symm))
    fun φ ↦ by
      ext d : 3
      exact (Category.comp_id _).trans (Category.id_comp _).symm

private theorem actionShiftIso_hom_app_hom_app (L : InvertibleSheaf X) (v : σ →₀ ℤ)
    (E : IwahoriBundle D n) (d : σ →₀ ℤ) :
    ((actionShiftIso L v).hom.app E).hom.app d = 𝟙 (L.obj ⊗ E.obj.obj (d + v)) :=
  (rfl)

/-- Tensoring with a line bundle commutes with the fractional twists. -/
@[no_expose]
instance (L : InvertibleSheaf X) :
    (actionLeft (IwahoriBundle D n) L).CommShift (σ →₀ ℤ) where
  commShiftIso := actionShiftIso L
  commShiftIso_zero := by
    refine Iso.ext (NatTrans.ext (funext fun E ↦ ?_))
    rw [Functor.CommShift.isoZero_hom_app]
    refine (Iso.eq_comp_inv ((shiftFunctorZero (IwahoriBundle D n) (σ →₀ ℤ)).app
      (L ⊙ₗ E))).mpr ?_
    ext d : 3
    exact (Category.id_comp _).trans
      ((shiftFunctorZero_hom_app_hom_app (L ⊙ₗ E) (eqToHom (add_zero d))).trans
        (congrArg (L.obj ◁ ·) (shiftFunctorZero_hom_app_hom_app E _)).symm)
  commShiftIso_add v w := by
    refine Iso.ext (NatTrans.ext (funext fun E ↦ ?_))
    rw [Functor.CommShift.isoAdd_hom_app, ← Category.assoc, ← Category.assoc]
    refine (Iso.eq_comp_inv ((shiftFunctorAdd (IwahoriBundle D n) v w).app (L ⊙ₗ E))).mpr ?_
    ext d : 3
    let f : d + (v + w) ⟶ d + w + v := eqToHom (by rw [add_comm v w, add_assoc])
    exact (Category.id_comp _).trans
      ((shiftFunctorAdd_hom_app_hom_app (L ⊙ₗ E) f).trans
        ((congrArg (L.obj ◁ ·) (shiftFunctorAdd_hom_app_hom_app E f)).symm.trans
          ((Category.comp_id _).trans (Category.comp_id _)).symm))

/-- The commutation of tensoring by a line bundle with fractional twists is the identity on every
member of the chain. -/
@[simp]
theorem commShiftIso_actionLeft_hom_app_hom_app (L : InvertibleSheaf X) (v : σ →₀ ℤ)
    (E : IwahoriBundle D n) (d : σ →₀ ℤ) :
    (((actionLeft (IwahoriBundle D n) L).commShiftIso v).hom.app E).hom.app d =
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
  rw [← cancel_mono (F.obj.map (homOfLE (add_neg_single_le i d'))), Category.assoc, Category.assoc,
    ← h, actionLeftIsoShiftNegObj_hom_map, ← Category.assoc _ _ φ, actionLeftIsoShiftNegObj_hom_map]
  simp only [BraidedCategory.braiding_naturality_right_assoc, Category.assoc]
  rw [← Scheme.IdealSheafData.tensorSheafι_naturality, whisker_exchange_assoc]

/-- Tensoring with a line bundle `L ≅ 𝒪_X(-Dᵢ)` is the fractional twist by `-n·i`. -/
def actionLeftIsoShiftNeg : actionLeft (IwahoriBundle D n) L ≅
    shiftFunctor (IwahoriBundle D n) (-Finsupp.single i (n : ℤ)) :=
  NatIso.ofComponents
    (fun E ↦ ObjectProperty.isoMk _ (NatIso.ofComponents (actionLeftIsoShiftNegObj e E) fun f ↦
      actionLeftIsoShiftNegObj_hom_naturality e _ _ (by
        rw [← E.obj.map_comp]
        exact (congrArg E.obj.map (Subsingleton.elim _ _)).trans (E.obj.map_comp _ _))))
    fun φ ↦ by
      ext d : 3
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
  calc
    s ≅ s ⋙ actionLeft _ (𝟙_ _) := Functor.isoWhiskerLeft s (actionUnitNatIso _ _).symm
    _ ≅ s ⋙ actionLeft _ (L.dual ⊗ L) :=
      Functor.isoWhiskerLeft s ((curriedAction _ _).mapIso L.dualTensorUnitIso.symm)
    _ ≅ (s ⋙ actionLeft _ L) ⋙ actionLeft _ L.dual :=
      Functor.isoWhiskerLeft s (((actionAssocNatIso _ _).app L.dual).app L)
    _ ≅ 𝟭 _ ⋙ actionLeft _ L.dual := Functor.isoWhiskerRight
      (Functor.isoWhiskerLeft s (actionLeftIsoShiftNeg e) ≪≫
        shiftFunctorCompIsoId _ _ _ (add_neg_cancel _)) _
    _ ≅ actionLeft _ L.dual := Functor.leftUnitor _

/-- The isomorphism `E⟦n·i⟧ ≅ L.dual ⊙ₗ E` inserts `L.dual ⊗ L ≅ 𝒪_X` and then applies
`actionLeftIsoShiftNeg` to `L ⊙ₗ E⟦n·i⟧`. -/
theorem shiftIsoActionLeftDual_hom_app (E : IwahoriBundle D n) :
    (shiftIsoActionLeftDual e).hom.app E =
      (λₗ[InvertibleSheaf X] _).inv ≫ L.dualTensorUnitIso.inv ⊵ₗ _ ≫ (αₗ _ _ _).hom ≫
        L.dual ⊴ₗ (actionLeftIsoShiftNeg e).hom.app _ ≫ L.dual ⊴ₗ
          (shiftFunctorCompIsoId _ (Finsupp.single i (n : ℤ)) _ (add_neg_cancel _)).hom.app E := by
  simp only [shiftIsoActionLeftDual, Functor.mapIso_symm, Iso.trans_def, Iso.trans_assoc,
    Functor.isoWhiskerRight_trans, Iso.trans_hom, Functor.isoWhiskerLeft_hom, Iso.symm_hom,
    Functor.mapIso_inv, Iso.app_hom, Functor.isoWhiskerRight_hom, NatTrans.comp_app,
    Functor.whiskerLeft_app, actionUnitNatIso_inv_app, curriedAction_map_app,
    actionAssocNatIso_hom_app_app_app, Functor.whiskerRight_app, curriedAction_obj_map,
    Functor.leftUnitor_hom_app]
  -- The left unitor of functors contributes a trailing identity.
  exact congrArg (_ ≫ _ ≫ _ ≫ _ ≫ ·) (Category.comp_id _)

/-- In rank two, twisting twice by one step in the direction `i` is tensoring with `𝒪_X(Dᵢ)`, the
dual of a line bundle `L ≅ 𝒪_X(-Dᵢ)`: the unit twist is an involution up to tensoring with a line
bundle. -/
def shiftCompShiftIsoActionLeftDual {L : InvertibleSheaf X} (e : L.obj ≅ (D i).sheaf) :
    shiftFunctor (IwahoriBundle D 2) (Finsupp.single i (1 : ℤ)) ⋙
        shiftFunctor (IwahoriBundle D 2) (Finsupp.single i (1 : ℤ)) ≅
      actionLeft (IwahoriBundle D 2) L.dual :=
  (shiftFunctorAdd' _ _ _ (Finsupp.single i ((2 : ℕ) : ℤ))
    (by rw [← Finsupp.single_add]; rfl)).symm ≪≫ shiftIsoActionLeftDual e

end Period

end IwahoriBundle

end

end AlgebraicGeometry

end TauCeti
