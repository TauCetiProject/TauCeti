/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.AlgebraicTopology.CyclicCategory.Factorization
public import TauCeti.AlgebraicTopology.CyclicObject.Basic
import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty
import TauCeti.AlgebraicTopology.CyclicCategory.Relations

/-!
# The operator presentation of cyclic objects

A functor `X : Λᵒᵖ ⥤ C` on Connes' cyclic category restricts to a simplicial object, and the
operators `t_n = X(τ_n)` satisfy the cyclic relations, so `X` has an underlying
`TauCeti.CyclicObject`. This file proves that nothing is lost: functors `Λᵒᵖ ⥤ C` are equivalent to
simplicial objects of `C` with cyclic operators.

In the other direction, let `X` be a simplicial object with cyclic operators `t_n`. Every morphism
of `Λ` is uniquely `τ_m ^ k ≫ φ` with `k : ℤ/(m + 1)` and `φ` a morphism of `Δ`, and it acts on
`X` by `X(φ) ≫ t_m ^ k` (`TauCeti.CyclicObject.connesMap`). The cyclic relations make this
functorial.

## Main definitions and results

* `TauCeti.ConnesCyclicObject.toCyclicObject`: the functor from `Λᵒᵖ ⥤ C` to cyclic objects in the
  operator presentation.
* `TauCeti.CyclicObject.toConnesCyclicObject`: the functor in the other direction.
* `TauCeti.ConnesCyclicObject.cyclicObjectEquivalence`: these are inverse equivalences.

Both functors commute with the passage to underlying simplicial objects, and `toCyclicObject`
commutes with postcomposition with a functor `C ⥤ D`.

## References

* J.-L. Loday and D. Quillen, *Cyclic homology and the Lie algebra homology of matrices*,
  Comment. Math. Helv. 59 (1984) 565-591, §1.
* T. Nikolaus and P. Scholze, *On topological cyclic homology*, Acta Math. 221 (2018) 203-409,
  Appendix B.
-/

public section

open CategoryTheory Opposite Simplicial

universe v v' u u'

namespace TauCeti

variable {C : Type u} [Category.{v} C]

namespace ConnesCyclicObject

open CyclicCategory

variable (C) in
/-- The operator presentation of a functor `X : Λᵒᵖ ⥤ C`: its restriction to `Δᵒᵖ`, with the cyclic
operators `t_n = X(τ_n)`. -/
@[expose, simps]
def toCyclicObject : ConnesCyclicObject C ⥤ CyclicObject C where
  -- The relations below are the images under `X` of the relations in `Λ`. They are stated with
  -- `fromSimplex.obj ⦋n⦌`, which is `mk n` only up to unfolding, so `rw [← X.map_comp]` does not
  -- apply and the functoriality of `X` is used in term mode.
  obj X :=
    { toSimplicial := (toSimplicial C).obj X
      t n := .of (X.map (τ n).op)
      t_pow n := X.map_τ_pow_len_succ n
      t_comp_δ_zero n := by
        rw [SimplicialObject.δ_def, SimplicialObject.δ_def]
        exact (X.map_comp _ _).symm.trans
          (congrArg (fun f ↦ X.map (Quiver.Hom.op f)) (δ_zero_comp_τ n))
      t_comp_δ_succ i := by
        rw [SimplicialObject.δ_def, SimplicialObject.δ_def]
        exact (X.map_comp _ _).symm.trans
          ((congrArg (fun f ↦ X.map (Quiver.Hom.op f)) (δ_succ_comp_τ _ i)).trans (X.map_comp _ _))
      t_comp_σ_zero n := by
        rw [SimplicialObject.σ_def, SimplicialObject.σ_def, pow_two, End.mul_asHom]
        exact (X.map_comp _ _).symm.trans
          ((congrArg (fun f ↦ X.map (Quiver.Hom.op f)) (σ_zero_comp_τ n)).trans
            ((X.map_comp _ _).trans
              ((congrArg (· ≫ _) (X.map_comp _ _)).trans (Category.assoc _ _ _))))
      t_comp_σ_succ i := by
        rw [SimplicialObject.σ_def, SimplicialObject.σ_def]
        exact (X.map_comp _ _).symm.trans
          ((congrArg (fun f ↦ X.map (Quiver.Hom.op f)) (σ_succ_comp_τ _ i)).trans
            (X.map_comp _ _)) }
  map f :=
    { toSimplicial := (toSimplicial C).map f
      t_comp_app n := f.naturality (τ n).op }

/-- Passing to the operator presentation does not change the underlying simplicial object. -/
lemma toCyclicObject_comp_forget :
    toCyclicObject C ⋙ CyclicObject.forget C = toSimplicial C :=
  rfl

/-- The faces of the operator presentation are the action of those of the simplex category. -/
lemma toCyclicObject_obj_toSimplicial_δ (X : ConnesCyclicObject C) {n : ℕ} (i : Fin (n + 2)) :
    ((toCyclicObject C).obj X).toSimplicial.δ i =
      X.map (fromSimplex.map (SimplexCategory.δ i)).op :=
  SimplicialObject.δ_def _ i

/-- The degeneracies of the operator presentation are the action of those of the simplex category.
-/
lemma toCyclicObject_obj_toSimplicial_σ (X : ConnesCyclicObject C) {n : ℕ} (i : Fin (n + 1)) :
    ((toCyclicObject C).obj X).toSimplicial.σ i =
      X.map (fromSimplex.map (SimplexCategory.σ i)).op :=
  SimplicialObject.σ_def _ i

/-- Passing to the operator presentation commutes with postcomposition. -/
lemma toCyclicObject_comp_whiskering {D : Type u'} [Category.{v'} D] (F : C ⥤ D) :
    toCyclicObject C ⋙ (CyclicObject.whiskering C D).obj F =
      (whiskering C D).obj F ⋙ toCyclicObject D :=
  rfl

end ConnesCyclicObject

namespace CyclicObject

open CyclicCategory

variable (X : CyclicObject C) {l m n : ℕ}

/-- The action of a morphism `f : [m] ⟶ [n]` of `Λ` on a cyclic object `X`: if `f = τ_m ^ k ≫ φ`
with `φ` a morphism of `Δ`, this is `X(φ) ≫ t_m ^ k`. -/
noncomputable def connesMap (f : CyclicCategory.mk m ⟶ CyclicCategory.mk n) :
    X.toSimplicial _⦋n⦌ ⟶ X.toSimplicial _⦋m⦌ :=
  X.toSimplicial.map (homEquiv m n f).2.op ≫ (X.t m ^ (homEquiv m n f).1.val).asHom

lemma connesMap_τZModPow_comp_ofSimplex (k : ZMod (m + 1)) (φ : ⦋m⦌ ⟶ ⦋n⦌) :
    X.connesMap (τZModPow m k ≫ ofSimplex φ) =
      X.toSimplicial.map φ.op ≫ (X.t m ^ k.val).asHom := by
  rw [connesMap, homEquiv_τZModPow_comp]

@[simp]
lemma connesMap_ofSimplex (φ : ⦋m⦌ ⟶ ⦋n⦌) :
    X.connesMap (ofSimplex φ) = X.toSimplicial.map φ.op := by
  simpa using X.connesMap_τZModPow_comp_ofSimplex 0 φ

@[simp]
lemma connesMap_fromSimplex_map (φ : ⦋m⦌ ⟶ ⦋n⦌) :
    X.connesMap (fromSimplex.map φ) = X.toSimplicial.map φ.op := by
  rw [← ofSimplex_eq, connesMap_ofSimplex]

@[simp]
lemma connesMap_id (n : ℕ) : X.connesMap (𝟙 (CyclicCategory.mk n)) = 𝟙 _ := by
  rw [← ofSimplex_id, connesMap_ofSimplex, op_id, CategoryTheory.Functor.map_id]

/-- The rotation `τ_m ^ k` of `Λ` acts on a cyclic object by `t_m ^ k`. -/
@[simp]
lemma connesMap_τZModPow (k : ZMod (m + 1)) :
    X.connesMap (τZModPow m k) = (X.t m ^ k.val).asHom := by
  simpa using X.connesMap_τZModPow_comp_ofSimplex k (𝟙 ⦋m⦌)

/-- Precomposing a morphism of `Λ` with `τ_m` composes its action with `t_m`. -/
lemma connesMap_τ_comp (f : CyclicCategory.mk m ⟶ CyclicCategory.mk n) :
    X.connesMap (τ m ≫ f) = X.connesMap f ≫ (X.t m).asHom := by
  obtain ⟨⟨k, φ⟩, rfl⟩ := (homEquiv m n).symm.surjective f
  have hpow : X.t m ^ (1 + k).val = X.t m * X.t m ^ k.val := by
    have hk : 1 + k = ((k.val + 1 : ℕ) : ZMod (m + 1)) := by simp [add_comm]
    rw [hk, ZMod.val_natCast, ← pow_eq_pow_mod _ (X.t_pow m), pow_succ']
  rw [homEquiv_symm_apply, ← τZModPow_one, ← Category.assoc, ← τZModPow_add,
    connesMap_τZModPow_comp_ofSimplex, connesMap_τZModPow_comp_ofSimplex, hpow, End.mul_asHom,
    Category.assoc]

@[simp]
lemma connesMap_τ (n : ℕ) : X.connesMap (τ n) = (X.t n).asHom := by
  simpa using X.connesMap_τ_comp (𝟙 (CyclicCategory.mk n))

private lemma connesMap_ofSimplex_δ_comp (f : CyclicCategory.mk (l + 1) ⟶ CyclicCategory.mk n)
    (i : Fin (l + 2)) :
    X.connesMap (ofSimplex (SimplexCategory.δ i) ≫ f) =
      X.connesMap f ≫ X.toSimplicial.δ i := by
  induction f using hom_induction generalizing i with
  | ofSimplex φ =>
    rw [← ofSimplex_comp, connesMap_ofSimplex, connesMap_ofSimplex, op_comp, Functor.map_comp,
      SimplicialObject.δ_def]
  | τ_comp f ih =>
    cases i using Fin.cases with
    | zero =>
      have h : ofSimplex (SimplexCategory.δ 0) ≫ τ (l + 1) =
          ofSimplex (SimplexCategory.δ (Fin.last (l + 1))) := by
        rw [ofSimplex_eq, ofSimplex_eq]
        exact δ_zero_comp_τ l
      rw [reassoc_of% h, ih, connesMap_τ_comp, Category.assoc, X.t_comp_δ_zero]
    | succ j =>
      have h : ofSimplex (SimplexCategory.δ j.succ) ≫ τ (l + 1) =
          τ l ≫ ofSimplex (SimplexCategory.δ j.castSucc) := by
        rw [ofSimplex_eq, ofSimplex_eq]
        exact δ_succ_comp_τ l j
      rw [reassoc_of% h, connesMap_τ_comp, ih, connesMap_τ_comp, Category.assoc,
        Category.assoc, X.t_comp_δ_succ]

private lemma connesMap_ofSimplex_σ_comp (f : CyclicCategory.mk l ⟶ CyclicCategory.mk n)
    (i : Fin (l + 1)) :
    X.connesMap (ofSimplex (SimplexCategory.σ i) ≫ f) =
      X.connesMap f ≫ X.toSimplicial.σ i := by
  induction f using hom_induction generalizing i with
  | ofSimplex φ =>
    rw [← ofSimplex_comp, connesMap_ofSimplex, connesMap_ofSimplex, op_comp, Functor.map_comp,
      SimplicialObject.σ_def]
  | τ_comp f ih =>
    cases i using Fin.cases with
    | zero =>
      have h : ofSimplex (SimplexCategory.σ 0) ≫ τ l =
          τ (l + 1) ≫ τ (l + 1) ≫ ofSimplex (SimplexCategory.σ (Fin.last l)) := by
        rw [ofSimplex_eq, ofSimplex_eq]
        exact σ_zero_comp_τ l
      rw [reassoc_of% h, connesMap_τ_comp, connesMap_τ_comp, ih, connesMap_τ_comp,
        Category.assoc, Category.assoc, Category.assoc, X.t_comp_σ_zero, pow_two, End.mul_asHom]
    | succ j =>
      cases l with
      | zero => exact j.elim0
      | succ l =>
        have h : ofSimplex (SimplexCategory.σ j.succ) ≫ τ (l + 1) =
            τ (l + 2) ≫ ofSimplex (SimplexCategory.σ j.castSucc) := by
          rw [ofSimplex_eq, ofSimplex_eq]
          exact σ_succ_comp_τ (l + 1) j
        rw [reassoc_of% h, connesMap_τ_comp, ih, connesMap_τ_comp, Category.assoc,
          Category.assoc, X.t_comp_σ_succ]

/-- Precomposing a morphism of `Λ` with a morphism `φ` of `Δ` composes its action with `X(φ)`. -/
lemma connesMap_ofSimplex_comp (φ : ⦋l⦌ ⟶ ⦋m⦌) (f : CyclicCategory.mk m ⟶ CyclicCategory.mk n) :
    X.connesMap (ofSimplex φ ≫ f) = X.connesMap f ≫ X.toSimplicial.map φ.op := by
  -- The `φ` with this property, for all `n` and `f`, form a multiplicative class of morphisms of
  -- `Δ` which contains the cofaces and the codegeneracies.
  let W : MorphismProperty SimplexCategory := fun a b φ ↦
    ∀ ⦃n : ℕ⦄ (f : CyclicCategory.mk b.len ⟶ CyclicCategory.mk n),
      X.connesMap (ofSimplex (m := a.len) (n := b.len) φ ≫ f) =
        X.connesMap f ≫ X.toSimplicial.map φ.op
  have : W.IsMultiplicative :=
    { id_mem a n f := by
        rw [op_id, CategoryTheory.Functor.map_id, Category.comp_id, ofSimplex_id, Category.id_comp]
      comp_mem φ ψ hφ hψ n f := by
        rw [op_comp, Functor.map_comp, ← Category.assoc, ← hψ, ← hφ, ← Category.assoc,
          ofSimplex_comp] }
  have hW : W = ⊤ := SimplexCategory.morphismProperty_eq_top W
    (fun i _ f ↦ X.connesMap_ofSimplex_δ_comp f i) (fun i _ f ↦ X.connesMap_ofSimplex_σ_comp f i)
  exact (hW ▸ MorphismProperty.top_apply φ : W φ) f

/-- The action of the morphisms of `Λ` on a cyclic object is contravariantly functorial. -/
@[simp, reassoc]
lemma connesMap_comp (f : CyclicCategory.mk l ⟶ CyclicCategory.mk m)
    (g : CyclicCategory.mk m ⟶ CyclicCategory.mk n) :
    X.connesMap (f ≫ g) = X.connesMap g ≫ X.connesMap f := by
  induction f using hom_induction with
  | ofSimplex φ => rw [connesMap_ofSimplex_comp, connesMap_ofSimplex]
  | τ_comp f ih => rw [Category.assoc, connesMap_τ_comp, connesMap_τ_comp, ih, Category.assoc]

variable {X} in
/-- A morphism of cyclic objects commutes with the actions of all morphisms of `Λ`. -/
@[reassoc (attr := simp)]
lemma Hom.connesMap_comp_app {Y : CyclicObject C} (f : X ⟶ Y)
    (g : CyclicCategory.mk m ⟶ CyclicCategory.mk n) :
    X.connesMap g ≫ f.toSimplicial.app (op ⦋m⦌) = f.toSimplicial.app (op ⦋n⦌) ≫ Y.connesMap g := by
  induction g using hom_induction with
  | ofSimplex φ => simp
  | τ_comp g ih => simp [reassoc_of% ih]

variable (C) in
/-- The functor `Λᵒᵖ ⥤ C` attached to a cyclic object in the operator presentation: `[n]` goes to
`X_n`, and a morphism `τ_m ^ k ≫ φ` of `Λ`, with `φ` in `Δ`, goes to `X(φ) ≫ t_m ^ k`
(`TauCeti.CyclicObject.connesMap`). -/
@[expose, simps]
noncomputable def toConnesCyclicObject : CyclicObject C ⥤ ConnesCyclicObject C where
  obj X :=
    { obj a := X.toSimplicial _⦋a.unop.len⦌
      map f := X.connesMap f.unop
      map_id a := X.connesMap_id a.unop.len
      map_comp f g := X.connesMap_comp g.unop f.unop }
  map f :=
    { app a := f.toSimplicial.app (op ⦋a.unop.len⦌)
      naturality _ _ g := Hom.connesMap_comp_app f g.unop }

variable (C) in
/-- The functor `Λᵒᵖ ⥤ C` attached to a cyclic object restricts to the underlying simplicial object
of that cyclic object. -/
@[expose, simps!]
noncomputable def toConnesCyclicObjectCompToSimplicialIso :
    toConnesCyclicObject C ⋙ ConnesCyclicObject.toSimplicial C ≅ forget C :=
  -- The identities have source and target `X_n` written in two ways, equal by unfolding
  -- `toConnesCyclicObject`, so they are cancelled in term mode.
  NatIso.ofComponents (fun X ↦ NatIso.ofComponents (fun a ↦ Iso.refl (X.toSimplicial.obj a)) fun f ↦
      (Category.comp_id _).trans
        ((X.connesMap_fromSimplex_map f.unop).trans (Category.id_comp _).symm))
    fun f ↦ by
      ext a
      exact (Category.comp_id _).trans (Category.id_comp _).symm

end CyclicObject

namespace ConnesCyclicObject

open CyclicCategory

/-- The action of a morphism of `Λ` on the operator presentation of `X : Λᵒᵖ ⥤ C` is the original
one. -/
@[simp]
lemma toCyclicObject_connesMap (X : ConnesCyclicObject C) {m n : ℕ} (f : mk m ⟶ mk n) :
    ((toCyclicObject C).obj X).connesMap f = X.map f.op := by
  induction f using hom_induction with
  | ofSimplex φ =>
    rw [CyclicObject.connesMap_ofSimplex, ofSimplex_eq]
    exact toSimplicial_obj_map X φ.op
  | τ_comp f ih =>
    rw [CyclicObject.connesMap_τ_comp, ih, op_comp]
    exact (X.map_comp f.op (τ m).op).symm

variable (C) in
/-- **The operator presentation of cyclic objects.** Functors `Λᵒᵖ ⥤ C` on Connes' cyclic category
are equivalent to simplicial objects of `C` with cyclic operators `t_n` satisfying the cyclic
relations, by `t_n = X(τ_n)`. The components of the unit and the counit are identities. -/
@[expose, simps! functor inverse unitIso_hom_app_app unitIso_inv_app_app
  counitIso_hom_app_toSimplicial_app counitIso_inv_app_toSimplicial_app]
noncomputable def cyclicObjectEquivalence : ConnesCyclicObject C ≌ CyclicObject C where
  functor := toCyclicObject C
  inverse := CyclicObject.toConnesCyclicObject C
  -- As in `toConnesCyclicObjectCompToSimplicialIso`, the components are identities between two
  -- spellings of the same object, cancelled in term mode.
  unitIso := NatIso.ofComponents (fun X ↦ NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦
    (Category.comp_id _).trans
      ((X.toCyclicObject_connesMap f.unop).symm.trans (Category.id_comp _).symm))
    fun f ↦ by
      ext a
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  counitIso := NatIso.ofComponents (fun X ↦ CyclicObject.isoMk
      ((CyclicObject.toConnesCyclicObjectCompToSimplicialIso C).app X)
      fun n ↦ (Category.comp_id _).trans ((X.connesMap_τ n).trans (Category.id_comp _).symm))
    fun f ↦ CyclicObject.hom_ext
      ((CyclicObject.toConnesCyclicObjectCompToSimplicialIso C).hom.naturality f)
  functor_unitIso_comp X := by
    ext a
    exact Category.comp_id _

instance : (toCyclicObject C).IsEquivalence :=
  (cyclicObjectEquivalence C).isEquivalence_functor

instance : (CyclicObject.toConnesCyclicObject C).IsEquivalence :=
  (cyclicObjectEquivalence C).isEquivalence_inverse

end ConnesCyclicObject

/-- Colimits of cyclic objects are computed on the underlying simplicial objects. -/
instance {J : Type*} [Category* J] [Limits.HasColimitsOfShape J C] :
    Limits.PreservesColimitsOfShape J (CyclicObject.forget C) :=
  Limits.preservesColimitsOfShape_of_natIso
    (CyclicObject.toConnesCyclicObjectCompToSimplicialIso C)

end TauCeti
