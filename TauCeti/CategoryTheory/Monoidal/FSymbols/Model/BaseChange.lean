/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Functor
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.Pentagon
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Transport
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic

/-!
# Base change of the F-symbol model

A ring homomorphism `f : R →+* S` gives a functor from `Model P` to `Model (P.map f)`:
it keeps the graded basis and applies `f` to each matrix entry. It uses pre-F-symbol data and
assumes no pentagon or monoidal structure on the model.

The functor is faithful exactly when `f` is injective and full exactly when `f` is surjective.
It is always essentially surjective, since objects only record finite graded bases. A ring
isomorphism therefore induces an equivalence of the underlying categories. The categorical
construction and its fullness and faithfulness criteria work over commutative semirings; the
additive and pairing statements use commutative rings. They hold also for the zero ring, and do
not assert abelian or semisimple structure over a general ring.

The bases of a tensor product and of the unit do not involve the coefficients, and `f` sends the
matrices of a tensor product of morphisms, of the associator and of the unitors of `P` to those of
`P.map f`. This holds for pre-F-symbols. For F-symbols `P` both models are monoidal categories, and
the functor is monoidal, with identities as tensorator and unit comparison. A ring isomorphism
therefore gives a monoidal equivalence, which over commutative rings is semilinear.

## Main definitions

* `TauCeti.FSymbols.Model.mapFunctor`: base change of the model of pre-F-symbols, and
  `TauCeti.FSymbols.Model.mapEquivalence` for a ring isomorphism.
* `TauCeti.FSymbols.Model.baseChange`: the same functor between the models of `P` and `P.map f` for
  F-symbols `P`, with its monoidal structure `TauCeti.FSymbols.Model.baseChangeMonoidal`.
* `TauCeti.FSymbols.Model.baseChangeEquivalence`: the monoidal equivalence of a ring isomorphism
  `f`. Its inverse keeps the bases and applies `f.symm` to the matrix entries.

## Main statements

* `TauCeti.FSymbols.Model.mapFunctor_faithful_iff` and `TauCeti.FSymbols.Model.mapFunctor_full_iff`:
  base change is faithful exactly when `f` is injective, and full exactly when `f` is surjective.
* `TauCeti.FSymbols.Model.mapFunctor_map_tensorHom`,
  `TauCeti.FSymbols.Model.mapFunctor_map_associator_hom`,
  `TauCeti.FSymbols.Model.mapFunctor_map_leftUnitor_hom` and
  `TauCeti.FSymbols.Model.mapFunctor_map_rightUnitor_hom`: base change respects the tensor product
  of morphisms, the associator and the unitors of pre-F-symbols.
* `TauCeti.FSymbols.Model.baseChange_map_smul`: base change is semilinear along `f`.
-/

public section

noncomputable section

open CategoryTheory Matrix
open scoped MonoidalCategory Kronecker

namespace TauCeti.FSymbols.Model

universe u v w

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {R : Type v} {S : Type w}

section CommSemiring

variable [CommSemiring R] [CommSemiring S] {N : FusionRules ι} (P : PreFSymbols R N)

/-- Base change of the model: keep each graded basis and apply the ring homomorphism to every
matrix entry. -/
@[expose]
def mapFunctor (f : R →+* S) : Model P ⥤ Model (P.map f) where
  obj X := ⟨X.basis⟩
  map g a := (g a).map f
  map_id _ := funext fun _ ↦ Matrix.map_one _ (map_zero f) (map_one f)
  map_comp _ _ := funext fun _ ↦ Matrix.map_mul

@[simp]
theorem mapFunctor_obj_basis (f : R →+* S) (X : Model P) (a : ι) :
    ((mapFunctor P f).obj X).basis a = X.basis a := rfl

@[simp]
theorem mapFunctor_map_apply (f : R →+* S) {X Y : Model P} (g : X ⟶ Y)
    (a : ι) (i : X.basis a) (j : Y.basis a) :
    (mapFunctor P f).map g a i j = f (g a i j) := rfl

/-- Base change preserves the distinguished simple object in each grade. -/
def mapFunctorSimpleIso (f : R →+* S) (a : ι) :
    (mapFunctor P f).obj (simple P a) ≅ simple (P.map f) a :=
  isoOfEquiv fun b ↦ by
    rw [mapFunctor_obj_basis]
    by_cases h : b = a
    · subst b
      exact Equiv.ofUnique _ _
    · letI := isEmpty_simple_basis (P := P) h
      letI := isEmpty_simple_basis (P := P.map f) h
      exact Equiv.equivOfIsEmpty _ _

/-- Every legal matrix entry of the distinguished-simple comparison hom is one.
The target basis vector forces its grade to be the simple object's grade. -/
@[simp]
theorem mapFunctorSimpleIso_hom_apply (f : R →+* S) (a b : ι)
    (i : ((mapFunctor P f).obj (simple P a)).basis b)
    (j : (simple (P.map f) a).basis b) :
    (mapFunctorSimpleIso P f a).hom b i j = 1 := by
  have hb : b = a := eq_of_simple_basis j
  subst b
  exact isoOfEquiv_hom_apply_of_subsingleton _ _ _ _

/-- Every legal matrix entry of the distinguished-simple comparison inverse is one.
The source basis vector forces its grade to be the simple object's grade. -/
@[simp]
theorem mapFunctorSimpleIso_inv_apply (f : R →+* S) (a b : ι)
    (i : (simple (P.map f) a).basis b)
    (j : ((mapFunctor P f).obj (simple P a)).basis b) :
    (mapFunctorSimpleIso P f a).inv b i j = 1 := by
  have hb : b = a := eq_of_simple_basis i
  subst b
  exact isoOfEquiv_inv_apply_of_subsingleton _ _ _ _

/-- Every object of the target model is in the essential image: its basis can also be read over
the source ring. -/
instance (f : R →+* S) : (mapFunctor P f).EssSurj where
  mem_essImage Y := by
    refine ⟨⟨Y.basis⟩, ⟨isoOfEquiv fun _ ↦ Equiv.refl _⟩⟩

/-- An injective coefficient homomorphism makes base change faithful. -/
theorem mapFunctor_faithful_of_injective (f : R →+* S) (hf : Function.Injective f) :
    (mapFunctor P f).Faithful where
  map_injective h := by
    ext a i j
    exact hf (congr_apply h a i j)

/-- Base change is faithful exactly when the coefficient homomorphism is injective. -/
theorem mapFunctor_faithful_iff (f : R →+* S) :
    (mapFunctor P f).Faithful ↔ Function.Injective f := by
  refine ⟨fun h r s hrs ↦ ?_, mapFunctor_faithful_of_injective P f⟩
  let _ := h
  have heq : (mapFunctor P f).map (fun _ _ _ ↦ r : simple P N.unit ⟶ simple P N.unit) =
      (mapFunctor P f).map (fun _ _ _ ↦ s) := by
    ext a _ _
    exact hrs
  exact congr_apply ((mapFunctor P f).map_injective heq) N.unit default default

/-- A surjective coefficient homomorphism makes base change full. -/
theorem mapFunctor_full_of_surjective (f : R →+* S) (hf : Function.Surjective f) :
    (mapFunctor P f).Full where
  map_surjective g := by
    choose lift hlift using hf
    exact ⟨fun a i j ↦ lift (g a i j), by ext a i j; exact hlift _⟩

/-- Base change is full exactly when the coefficient homomorphism is surjective. -/
theorem mapFunctor_full_iff (f : R →+* S) :
    (mapFunctor P f).Full ↔ Function.Surjective f := by
  refine ⟨fun h s ↦ ?_, mapFunctor_full_of_surjective P f⟩
  let _ := h
  obtain ⟨g, hg⟩ := (mapFunctor P f).map_surjective
    (X := simple P N.unit) (Y := simple P N.unit) (fun _ _ _ ↦ s)
  refine ⟨g N.unit default default, ?_⟩
  let i : (simple P N.unit).basis N.unit := default
  exact congr_apply hg N.unit i i

/-- A ring isomorphism induces an equivalence of the underlying model categories. Its functor is
the base change functor `mapFunctor P f.toRingHom`. Its inverse keeps the graded bases and applies
`f.symm` to every matrix entry: it is base change along `f.symm`, followed by the functor to the
model of `P` that keeps bases and matrices. The body is exposed so that the functor and the bases of
the objects in the image of the inverse unfold. -/
@[expose]
def mapEquivalence (f : R ≃+* S) : Model P ≌ Model (P.map f.toRingHom) where
  functor := mapFunctor P f.toRingHom
  inverse := mapFunctor (P.map f.toRingHom) f.symm.toRingHom ⋙ changeFunctor _ P
  -- Both composites keep the graded bases, by definition.
  unitIso := NatIso.ofComponents (fun X ↦ Iso.refl X) fun g ↦ by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    ext a i j
    exact (f.symm_apply_apply (g a i j)).symm
  counitIso := NatIso.ofComponents (fun Y ↦ Iso.refl Y) fun g ↦ by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    ext a i j
    exact f.apply_symm_apply (g a i j)
  functor_unitIso_comp X :=
    (Category.comp_id _).trans ((mapFunctor P f.toRingHom).map_id X)

/-- The equivalence induced by a coefficient isomorphism has the specified base change functor. -/
@[simp]
theorem mapEquivalence_functor (f : R ≃+* S) :
    (mapEquivalence P f).functor = mapFunctor P f.toRingHom := (rfl)

/-- The inverse of the equivalence induced by a coefficient isomorphism keeps the graded bases. -/
@[simp]
theorem mapEquivalence_inverse_obj_basis (f : R ≃+* S) (Y : Model (P.map f.toRingHom)) (a : ι) :
    ((mapEquivalence P f).inverse.obj Y).basis a = Y.basis a := rfl

/-- The inverse of the equivalence induced by a coefficient isomorphism `f` applies `f.symm` to
every matrix entry. -/
@[simp]
theorem mapEquivalence_inverse_map_apply (f : R ≃+* S) {X Y : Model (P.map f.toRingHom)}
    (g : X ⟶ Y) (a : ι) (i : X.basis a) (j : Y.basis a) :
    (mapEquivalence P f).inverse.map g a i j = f.symm (g a i j) := (rfl)

/-- The unit of the equivalence induced by a coefficient isomorphism is the identity matrix in every
grade. -/
@[simp]
theorem mapEquivalence_unitIso_hom_app_apply (f : R ≃+* S) (X : Model P) (a : ι) :
    (mapEquivalence P f).unitIso.hom.app X a = (1 : Matrix (X.basis a) (X.basis a) R) := (rfl)

/-- The inverse of the unit of the equivalence induced by a coefficient isomorphism is the identity
matrix in every grade. -/
@[simp]
theorem mapEquivalence_unitIso_inv_app_apply (f : R ≃+* S) (X : Model P) (a : ι) :
    (mapEquivalence P f).unitIso.inv.app X a = (1 : Matrix (X.basis a) (X.basis a) R) := (rfl)

/-- The counit of the equivalence induced by a coefficient isomorphism is the identity matrix in
every grade. -/
@[simp]
theorem mapEquivalence_counitIso_hom_app_apply (f : R ≃+* S) (Y : Model (P.map f.toRingHom))
    (a : ι) :
    (mapEquivalence P f).counitIso.hom.app Y a = (1 : Matrix (Y.basis a) (Y.basis a) S) := (rfl)

/-- The inverse of the counit of the equivalence induced by a coefficient isomorphism is the
identity matrix in every grade. -/
@[simp]
theorem mapEquivalence_counitIso_inv_app_apply (f : R ≃+* S) (Y : Model (P.map f.toRingHom))
    (a : ι) :
    (mapEquivalence P f).counitIso.inv.app Y a = (1 : Matrix (Y.basis a) (Y.basis a) S) := (rfl)

/-! ### The tensor product, the associator and the unitors

Base change keeps the bases of `X ⊗ Y` and of the unit object, by definition, so both sides of the
following equations are morphisms between the same objects. -/

section Tensor

variable {P} (f : R →+* S)

/-- Base change maps the isomorphism of a family of bijections to that of the same family. -/
theorem mapFunctor_map_isoOfEquiv_hom {X Y : Model P} (e : ∀ a, X.basis a ≃ Y.basis a) :
    (mapFunctor P f).map (isoOfEquiv e).hom =
      (isoOfEquiv (X := (mapFunctor P f).obj X) (Y := (mapFunctor P f).obj Y) e).hom := by
  funext a
  refine Eq.trans ?_ (isoOfEquiv_hom_apply (X := (mapFunctor P f).obj X)
    (Y := (mapFunctor P f).obj Y) e a).symm
  -- In grade `a`, base change applies `f` to the matrix, by definition of `mapFunctor`.
  exact (congrArg (fun M ↦ M.map f) (isoOfEquiv_hom_apply e a)).trans (PEquiv.map_toMatrix f _)

/-- Base change sends the tensor product of morphisms to the tensor product of the images. -/
theorem mapFunctor_map_tensorHom {X X' Y Y' : Model P} (g : X ⟶ X') (h : Y ⟶ Y') :
    (mapFunctor P f).map (g ⊗ₘ h) =
      ((mapFunctor P f).map g ⊗ₘ (mapFunctor P f).map h :
        (mapFunctor P f).obj X ⊗ (mapFunctor P f).obj Y ⟶
          (mapFunctor P f).obj X' ⊗ (mapFunctor P f).obj Y') := by
  funext c
  refine Eq.trans ?_ (tensorHom_apply ((mapFunctor P f).map g) ((mapFunctor P f).map h) c).symm
  -- In grade `c`, base change applies `f` to the matrix, by definition of `mapFunctor`.
  refine (congrArg (fun M ↦ M.map f) (tensorHom_apply g h c)).trans ?_
  rw [blockDiagonal'_map _ _ (map_zero f)]
  simp only [blockDiagonal'_map _ _ (map_zero f), map_kronecker,
    Matrix.map_one _ (map_zero f) (map_one f)]
  -- The blocks are `(g a).map f` and `(h b).map f`, by definition of `mapFunctor`.
  rfl

/-- Base change sends the associator to the associator. -/
theorem mapFunctor_map_associator_hom (X Y Z : Model P) :
    (mapFunctor P f).map (α_ X Y Z).hom =
      (α_ ((mapFunctor P f).obj X) ((mapFunctor P f).obj Y) ((mapFunctor P f).obj Z)).hom := by
  funext d
  refine Eq.trans ?_ (associator_hom_apply ((mapFunctor P f).obj X) ((mapFunctor P f).obj Y)
    ((mapFunctor P f).obj Z) d).symm
  -- In grade `d`, base change applies `f` to the matrix, by definition of `mapFunctor`.
  refine (congrArg (fun M ↦ M.map f) (associator_hom_apply X Y Z d)).trans ?_
  -- `mapFunctor` sends `X` to `⟨X.basis⟩` by definition.
  have hl : leftEquiv ((mapFunctor P f).obj X) ((mapFunctor P f).obj Y) ((mapFunctor P f).obj Z) d =
      leftEquiv X Y Z d := leftEquiv_mk_basis _ X Y Z d
  have hr : rightEquiv ((mapFunctor P f).obj X) ((mapFunctor P f).obj Y) ((mapFunctor P f).obj Z)
      d = rightEquiv X Y Z d := rightEquiv_mk_basis _ X Y Z d
  rw [hl, hr, ← submatrix_map, blockDiagonal'_map _ _ (map_zero f)]
  simp only [map_kronecker, Matrix.map_one _ (map_zero f) (map_one f), PreFSymbols.map_Finv,
    transpose_map]
  -- The two sides differ only in how the bases of the images are written.
  rfl

/-- Base change sends the left unitor to the left unitor. -/
theorem mapFunctor_map_leftUnitor_hom (X : Model P) :
    (mapFunctor P f).map (λ_ X).hom = (λ_ ((mapFunctor P f).obj X)).hom := by
  rw [leftUnitor_eq, leftUnitor_eq]
  refine (mapFunctor_map_isoOfEquiv_hom f (X := 𝟙_ (Model P) ⊗ X) _).trans ?_
  -- `mapFunctor` sends `X` to `⟨X.basis⟩` by definition.
  exact congrArg (fun e ↦ (isoOfEquiv e).hom)
    (funext fun c ↦ (leftUnitorEquiv_mk_basis (P.map f) X c).symm)

/-- Base change sends the right unitor to the right unitor. -/
theorem mapFunctor_map_rightUnitor_hom (X : Model P) :
    (mapFunctor P f).map (ρ_ X).hom = (ρ_ ((mapFunctor P f).obj X)).hom := by
  rw [rightUnitor_eq, rightUnitor_eq]
  refine (mapFunctor_map_isoOfEquiv_hom f (X := X ⊗ 𝟙_ (Model P)) _).trans ?_
  -- `mapFunctor` sends `X` to `⟨X.basis⟩` by definition.
  exact congrArg (fun e ↦ (isoOfEquiv e).hom)
    (funext fun c ↦ (rightUnitorEquiv_mk_basis (P.map f) X c).symm)

end Tensor

end CommSemiring

section Monoidal

variable [CommSemiring R] [CommSemiring S] {N : FusionRules ι} (P : FSymbols R N) (f : R →+* S)

/-- Base change of the monoidal model of F-symbols: the functor `TauCeti.FSymbols.Model.mapFunctor`,
with values in the model of the F-symbols `P.map f`. The body is exposed so that the bases of
`(baseChange P f).obj X` unfold to those of `X`. -/
@[expose]
def baseChange : Model P.toPreFSymbols ⥤ Model (P.map f).toPreFSymbols :=
  mapFunctor P.toPreFSymbols f

@[simp]
theorem baseChange_obj_basis (X : Model P.toPreFSymbols) (a : ι) :
    ((baseChange P f).obj X).basis a = X.basis a := rfl

@[simp]
theorem baseChange_map_apply {X Y : Model P.toPreFSymbols} (g : X ⟶ Y) (a : ι) :
    (baseChange P f).map g a = (g a).map f := rfl

/-- Every object of the model of `P.map f` is in the essential image of base change. -/
instance : (baseChange P f).EssSurj :=
  inferInstanceAs (mapFunctor P.toPreFSymbols f).EssSurj

/-- Base change is faithful exactly when the ring homomorphism is injective. -/
theorem baseChange_faithful_iff : (baseChange P f).Faithful ↔ Function.Injective f :=
  mapFunctor_faithful_iff P.toPreFSymbols f

/-- Base change is full exactly when the ring homomorphism is surjective. -/
theorem baseChange_full_iff : (baseChange P f).Full ↔ Function.Surjective f :=
  mapFunctor_full_iff P.toPreFSymbols f

/-- **Base change of the model of F-symbols is a monoidal functor.** Its unit comparison and its
tensorator are identities, since the bases of `𝟙_` and `X ⊗ Y` do not depend on the coefficients. -/
instance baseChangeMonoidal : (baseChange P f).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl (simple (P.map f).toPreFSymbols N.unit)
      μIso X Y := Iso.refl ((baseChange P f).obj X ⊗ (baseChange P f).obj Y)
      μIso_hom_natural_left g Z := by
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.tensorHom_id,
          ← (baseChange P f).map_id]
        -- `baseChange` is `mapFunctor` by definition.
        exact (mapFunctor_map_tensorHom f g (𝟙 Z)).symm
      μIso_hom_natural_right Z g := by
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom,
          ← (baseChange P f).map_id]
        -- `baseChange` is `mapFunctor` by definition.
        exact (mapFunctor_map_tensorHom f (𝟙 Z) g).symm
      associativity X Y Z := by
        -- The bases of `X ⊗ Y` and of the tensor product of the images agree by definition.
        refine (congrArg (· ≫ _) (MonoidalCategory.id_whiskerRight
          ((baseChange P f).obj X ⊗ (baseChange P f).obj Y) ((baseChange P f).obj Z))).trans ?_
        refine (Category.id_comp _).trans ((Category.id_comp _).trans ?_)
        -- `baseChange` is `mapFunctor` by definition.
        refine (mapFunctor_map_associator_hom f X Y Z).trans ?_
        refine Eq.trans ?_ (congrArg (_ ≫ ·) ((congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_id
          ((baseChange P f).obj X) ((baseChange P f).obj Y ⊗ (baseChange P f).obj Z))).trans
            (Category.id_comp _))).symm
        exact (Category.comp_id _).symm
      left_unitality X := by
        -- The unit comparison is the identity of `𝟙_`, since `𝟙_` is `simple _ N.unit` by
        -- definition.
        change _ = 𝟙 (𝟙_ (Model (P.map f).toPreFSymbols)) ▷ _ ≫ 𝟙 _ ≫ _
        rw [MonoidalCategory.id_whiskerRight]
        refine Eq.trans ?_ ((Category.id_comp _).trans (Category.id_comp _)).symm
        -- `baseChange` is `mapFunctor` by definition.
        exact (mapFunctor_map_leftUnitor_hom f X).symm
      right_unitality X := by
        -- The unit comparison is the identity of `𝟙_`, since `𝟙_` is `simple _ N.unit` by
        -- definition.
        change _ = _ ◁ 𝟙 (𝟙_ (Model (P.map f).toPreFSymbols)) ≫ 𝟙 _ ≫ _
        rw [MonoidalCategory.whiskerLeft_id]
        refine Eq.trans ?_ ((Category.id_comp _).trans (Category.id_comp _)).symm
        -- `baseChange` is `mapFunctor` by definition.
        exact (mapFunctor_map_rightUnitor_hom f X).symm }

/-- The unit comparison of base change is the identity. -/
@[simp]
theorem baseChange_ε :
    Functor.LaxMonoidal.ε (baseChange P f) = 𝟙 (simple (P.map f).toPreFSymbols N.unit) :=
  (rfl)

/-- The inverse of the unit comparison of base change is the identity. -/
@[simp]
theorem baseChange_η :
    Functor.OplaxMonoidal.η (baseChange P f) = 𝟙 (simple (P.map f).toPreFSymbols N.unit) :=
  (rfl)

/-- The tensorator of base change is the identity. -/
@[simp]
theorem baseChange_μ (X Y : Model P.toPreFSymbols) :
    Functor.LaxMonoidal.μ (baseChange P f) X Y = 𝟙 ((baseChange P f).obj (X ⊗ Y)) :=
  (rfl)

/-- The inverse of the tensorator of base change is the identity. -/
@[simp]
theorem baseChange_δ (X Y : Model P.toPreFSymbols) :
    Functor.OplaxMonoidal.δ (baseChange P f) X Y = 𝟙 ((baseChange P f).obj (X ⊗ Y)) :=
  (rfl)

/-- Base change sends `simple a` to `simple a`. -/
def baseChangeSimpleIso (a : ι) :
    (baseChange P f).obj (simple P.toPreFSymbols a) ≅ simple (P.map f).toPreFSymbols a :=
  mapFunctorSimpleIso P.toPreFSymbols f a

/-- Every legal matrix entry of the comparison of the simple objects is one. -/
@[simp]
theorem baseChangeSimpleIso_hom_apply (a b : ι)
    (i : ((baseChange P f).obj (simple P.toPreFSymbols a)).basis b)
    (j : (simple (P.map f).toPreFSymbols a).basis b) :
    (baseChangeSimpleIso P f a).hom b i j = 1 :=
  mapFunctorSimpleIso_hom_apply P.toPreFSymbols f a b i j

/-- Every legal matrix entry of the inverse comparison of the simple objects is one. -/
@[simp]
theorem baseChangeSimpleIso_inv_apply (a b : ι)
    (i : (simple (P.map f).toPreFSymbols a).basis b)
    (j : ((baseChange P f).obj (simple P.toPreFSymbols a)).basis b) :
    (baseChangeSimpleIso P f a).inv b i j = 1 :=
  mapFunctorSimpleIso_inv_apply P.toPreFSymbols f a b i j

/-- **A ring isomorphism gives a monoidal equivalence of models.** The equivalence
`Model P ≌ Model (P.map f)` applies `f` to the matrix entries, and its inverse applies `f.symm`. So
over commutative rings it is semilinear along `f` (`TauCeti.FSymbols.Model.baseChange_map_smul`).
The body is exposed so that the functor and the bases of the objects in the image of the inverse
unfold. -/
@[expose]
def baseChangeEquivalence (f : R ≃+* S) :
    Model P.toPreFSymbols ≌ Model (P.map f.toRingHom).toPreFSymbols where
  functor := baseChange P f.toRingHom
  inverse := (mapEquivalence P.toPreFSymbols f).inverse
  unitIso := (mapEquivalence P.toPreFSymbols f).unitIso
  counitIso := (mapEquivalence P.toPreFSymbols f).counitIso
  functor_unitIso_comp := (mapEquivalence P.toPreFSymbols f).functor_unitIso_comp

/-- The functor of the equivalence of a ring isomorphism is base change. -/
@[simp]
theorem baseChangeEquivalence_functor (f : R ≃+* S) :
    (baseChangeEquivalence P f).functor = baseChange P f.toRingHom := (rfl)

/-- The inverse of the equivalence of a ring isomorphism keeps the graded bases. -/
@[simp]
theorem baseChangeEquivalence_inverse_obj_basis (f : R ≃+* S)
    (Y : Model (P.map f.toRingHom).toPreFSymbols) (a : ι) :
    ((baseChangeEquivalence P f).inverse.obj Y).basis a = Y.basis a := rfl

/-- The inverse of the equivalence of a ring isomorphism `f` applies `f.symm` to every matrix
entry. -/
@[simp]
theorem baseChangeEquivalence_inverse_map_apply (f : R ≃+* S)
    {X Y : Model (P.map f.toRingHom).toPreFSymbols} (g : X ⟶ Y) (a : ι) (i : X.basis a)
    (j : Y.basis a) :
    (baseChangeEquivalence P f).inverse.map g a i j = f.symm (g a i j) := (rfl)

/-- The unit of the equivalence of a ring isomorphism is the identity matrix in every grade. -/
@[simp]
theorem baseChangeEquivalence_unitIso_hom_app_apply (f : R ≃+* S) (X : Model P.toPreFSymbols)
    (a : ι) :
    (baseChangeEquivalence P f).unitIso.hom.app X a = (1 : Matrix (X.basis a) (X.basis a) R) :=
  (rfl)

/-- The inverse of the unit of the equivalence of a ring isomorphism is the identity matrix in every
grade. -/
@[simp]
theorem baseChangeEquivalence_unitIso_inv_app_apply (f : R ≃+* S) (X : Model P.toPreFSymbols)
    (a : ι) :
    (baseChangeEquivalence P f).unitIso.inv.app X a = (1 : Matrix (X.basis a) (X.basis a) R) :=
  (rfl)

/-- The counit of the equivalence of a ring isomorphism is the identity matrix in every grade. -/
@[simp]
theorem baseChangeEquivalence_counitIso_hom_app_apply (f : R ≃+* S)
    (Y : Model (P.map f.toRingHom).toPreFSymbols) (a : ι) :
    (baseChangeEquivalence P f).counitIso.hom.app Y a = (1 : Matrix (Y.basis a) (Y.basis a) S) :=
  (rfl)

/-- The inverse of the counit of the equivalence of a ring isomorphism is the identity matrix in
every grade. -/
@[simp]
theorem baseChangeEquivalence_counitIso_inv_app_apply (f : R ≃+* S)
    (Y : Model (P.map f.toRingHom).toPreFSymbols) (a : ι) :
    (baseChangeEquivalence P f).counitIso.inv.app Y a = (1 : Matrix (Y.basis a) (Y.basis a) S) :=
  (rfl)

/-- The functor of the equivalence of a ring isomorphism is monoidal, as base change. -/
instance baseChangeEquivalenceMonoidal (f : R ≃+* S) :
    (baseChangeEquivalence P f).functor.Monoidal :=
  inferInstanceAs (baseChange P f.toRingHom).Monoidal

/-- The unit comparison of the equivalence of a ring isomorphism is the identity. -/
@[simp]
theorem baseChangeEquivalence_ε (f : R ≃+* S) :
    Functor.LaxMonoidal.ε (baseChangeEquivalence P f).functor =
      𝟙 (simple (P.map f.toRingHom).toPreFSymbols N.unit) :=
  (rfl)

/-- The inverse of the unit comparison of the equivalence of a ring isomorphism is the identity. -/
@[simp]
theorem baseChangeEquivalence_η (f : R ≃+* S) :
    Functor.OplaxMonoidal.η (baseChangeEquivalence P f).functor =
      𝟙 (simple (P.map f.toRingHom).toPreFSymbols N.unit) :=
  (rfl)

/-- The tensorator of the equivalence of a ring isomorphism is the identity. -/
@[simp]
theorem baseChangeEquivalence_μ (f : R ≃+* S) (X Y : Model P.toPreFSymbols) :
    Functor.LaxMonoidal.μ (baseChangeEquivalence P f).functor X Y =
      𝟙 ((baseChange P f.toRingHom).obj (X ⊗ Y)) :=
  (rfl)

/-- The inverse of the tensorator of the equivalence of a ring isomorphism is the identity. -/
@[simp]
theorem baseChangeEquivalence_δ (f : R ≃+* S) (X Y : Model P.toPreFSymbols) :
    Functor.OplaxMonoidal.δ (baseChangeEquivalence P f).functor X Y =
      𝟙 ((baseChange P f.toRingHom).obj (X ⊗ Y)) :=
  (rfl)

end Monoidal

section CommRing

variable [CommRing R] [CommRing S] {N : FusionRules ι}

section PreFSymbols

variable (P : PreFSymbols R N)

/-- Base change is additive. -/
instance (f : R →+* S) : (mapFunctor P f).Additive where
  map_add {X Y g h} := by
    ext a i j
    exact map_add f _ _

/-- The functor of the equivalence of a ring isomorphism is additive. -/
instance (f : R ≃+* S) : (mapEquivalence P f).functor.Additive :=
  inferInstanceAs (mapFunctor P f.toRingHom).Additive

/-- Base change is semilinear on morphisms with respect to its ring homomorphism. -/
@[simp]
theorem mapFunctor_map_smul (f : R →+* S) {X Y : Model P} (r : R) (g : X ⟶ Y) :
    (mapFunctor P f).map (r • g) = f r • (mapFunctor P f).map g := by
  ext a i j
  exact map_mul f _ _

/-- The scalar composition pairing of the split simple family commutes with base change.
This transports the scalar evaluations used by fusion bases and reconstruction. -/
theorem homPairingOfBijective_mapFunctor (f : R →+* S) (a : ι) {X : Model P}
    (g : simple P a ⟶ X) (h : X ⟶ simple P a) :
    homPairingOfBijective (bijective_algebraMap_simple (P := P.map f) a)
        ((mapFunctor P f).obj X)
        ((mapFunctorSimpleIso P f a).inv ≫ (mapFunctor P f).map g)
        ((mapFunctor P f).map h ≫ (mapFunctorSimpleIso P f a).hom) =
      f (homPairingOfBijective (bijective_algebraMap_simple (P := P) a) X g h) := by
  apply (homPairingOfBijective_eq_iff _ _ _).2
  have hcomp : (mapFunctor P f).map g ≫ (mapFunctor P f).map h =
      f (homPairingOfBijective (bijective_algebraMap_simple (P := P) a) X g h) •
        𝟙 ((mapFunctor P f).obj (simple P a)) := by
    have hid := (mapFunctor P f).map_id (simple P a)
    simpa only [Functor.map_comp, mapFunctor_map_smul, hid] using
      (congrArg (mapFunctor P f).map
        (homPairingOfBijective_smul_id (hS := bijective_algebraMap_simple (P := P) a) g h)).symm
  rw [Category.assoc, ← Category.assoc ((mapFunctor P f).map g), hcomp]
  simp

end PreFSymbols

variable (P : FSymbols R N) (f : R →+* S)

/-- Base change of the monoidal model is additive. -/
instance : (baseChange P f).Additive :=
  inferInstanceAs (mapFunctor P.toPreFSymbols f).Additive

/-- The functor of the monoidal equivalence of a ring isomorphism is additive. -/
instance (f : R ≃+* S) : (baseChangeEquivalence P f).functor.Additive :=
  inferInstanceAs (baseChange P f.toRingHom).Additive

/-- Base change of the monoidal model is semilinear on morphisms. -/
@[simp]
theorem baseChange_map_smul {X Y : Model P.toPreFSymbols} (r : R) (g : X ⟶ Y) :
    (baseChange P f).map (r • g) = f r • (baseChange P f).map g :=
  mapFunctor_map_smul P.toPreFSymbols f r g

end CommRing

end TauCeti.FSymbols.Model
