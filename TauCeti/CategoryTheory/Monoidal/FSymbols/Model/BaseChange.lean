/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Functor
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.Pentagon
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Transport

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

For F-symbols `P`, both models are monoidal categories, and the functor is monoidal: the bases of a
tensor product and of the unit do not involve the coefficients, so the tensorator and the unit
comparison are identities, and `f` sends the matrices of the associator and the unitors to those of
`P.map f`. A ring isomorphism therefore gives a monoidal equivalence, which is semilinear.

## Main definitions

* `TauCeti.FSymbols.Model.mapFunctor`: base change of the model of pre-F-symbols, and
  `TauCeti.FSymbols.Model.mapEquivalence` for a ring isomorphism.
* `TauCeti.FSymbols.Model.baseChange`: the same functor between the models of `P` and `P.map f` for
  F-symbols `P`, with its monoidal structure `TauCeti.FSymbols.Model.baseChangeMonoidal`.
* `TauCeti.FSymbols.Model.baseChangeEquivalence`: the semilinear monoidal equivalence of a ring
  isomorphism.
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

/-- A ring isomorphism induces an equivalence of the underlying model categories. Its forward
functor is the entrywise base change functor `mapFunctor P f.toRingHom`. -/
def mapEquivalence (f : R ≃+* S) : Model P ≌ Model (P.map f.toRingHom) := by
  letI := mapFunctor_faithful_of_injective P f.toRingHom f.injective
  letI := mapFunctor_full_of_surjective P f.toRingHom f.surjective
  letI : (mapFunctor P f.toRingHom).IsEquivalence := {}
  exact (mapFunctor P f.toRingHom).asEquivalence

/-- The equivalence induced by a coefficient isomorphism has the specified base change functor. -/
@[simp]
theorem mapEquivalence_functor (f : R ≃+* S) :
    (mapEquivalence P f).functor = mapFunctor P f.toRingHom := (rfl)

end CommSemiring

section Monoidal

variable [CommSemiring R] [CommSemiring S] {N : FusionRules ι} (P : FSymbols R N) (f : R →+* S)

/-- Base change of the monoidal model of F-symbols: the functor `TauCeti.FSymbols.Model.mapFunctor`,
with values in the model of the F-symbols `P.map f`. -/
@[expose]
def baseChange : Model P.toPreFSymbols ⥤ Model (P.map f).toPreFSymbols :=
  mapFunctor P.toPreFSymbols f

@[simp]
theorem baseChange_obj_basis (X : Model P.toPreFSymbols) (a : ι) :
    ((baseChange P f).obj X).basis a = X.basis a := rfl

@[simp]
theorem baseChange_map_apply {X Y : Model P.toPreFSymbols} (g : X ⟶ Y) (a : ι) :
    (baseChange P f).map g a = (g a).map f := rfl

variable {P}

/-- Base change maps the isomorphism of a family of bijections to that of the same family. -/
theorem baseChange_map_isoOfEquiv_hom {X Y : Model P.toPreFSymbols}
    (e : ∀ a, X.basis a ≃ Y.basis a) :
    (baseChange P f).map (isoOfEquiv e).hom =
      (isoOfEquiv (X := (baseChange P f).obj X) (Y := (baseChange P f).obj Y) e).hom := by
  funext a
  refine Eq.trans ?_ (isoOfEquiv_hom_apply (X := (baseChange P f).obj X)
    (Y := (baseChange P f).obj Y) e a).symm
  rw [baseChange_map_apply, isoOfEquiv_hom_apply]
  exact PEquiv.map_toMatrix f _

/-- The regrouping of the basis of `(X ⊗ Y) ⊗ Z` does not depend on the coefficients. -/
private theorem leftEquiv_baseChange (X Y Z : Model P.toPreFSymbols) (d : ι) :
    leftEquiv ((baseChange P f).obj X) ((baseChange P f).obj Y) ((baseChange P f).obj Z) d =
      leftEquiv X Y Z d :=
  Equiv.ext fun ⟨_, _, ⟨_, _, x, y, i⟩, z, j⟩ ↦
    (leftEquiv_apply ((baseChange P f).obj X) ((baseChange P f).obj Y) ((baseChange P f).obj Z)
      x y z i j).trans (leftEquiv_apply X Y Z x y z i j).symm

/-- The regrouping of the basis of `X ⊗ (Y ⊗ Z)` does not depend on the coefficients. -/
private theorem rightEquiv_baseChange (X Y Z : Model P.toPreFSymbols) (d : ι) :
    rightEquiv ((baseChange P f).obj X) ((baseChange P f).obj Y) ((baseChange P f).obj Z) d =
      rightEquiv X Y Z d :=
  Equiv.ext fun ⟨_, _, x, ⟨_, _, y, z, k⟩, l⟩ ↦
    (rightEquiv_apply ((baseChange P f).obj X) ((baseChange P f).obj Y) ((baseChange P f).obj Z)
      x y z k l).trans (rightEquiv_apply X Y Z x y z k l).symm

/-- The bijection removing the unit from `𝟙 ⊗ X` does not depend on the coefficients. -/
private theorem leftUnitorEquiv_baseChange (X : Model P.toPreFSymbols) (c : ι) :
    leftUnitorEquiv ((baseChange P f).obj X) c = leftUnitorEquiv X c := by
  refine Equiv.symm_bijective.injective (Equiv.ext fun x ↦ ?_)
  refine (leftUnitorEquiv_symm_apply ((baseChange P f).obj X) c x).trans
    (Eq.trans ?_ (leftUnitorEquiv_symm_apply X c x).symm)
  exact congrArg (fun s ↦ (⟨N.unit, c, s, x, N.unitLeft c⟩ : (𝟙_ (Model _) ⊗ X).basis c))
    (Subsingleton.elim (α := (simple P.toPreFSymbols N.unit).basis N.unit) _ _)

/-- The bijection removing the unit from `X ⊗ 𝟙` does not depend on the coefficients. -/
private theorem rightUnitorEquiv_baseChange (X : Model P.toPreFSymbols) (c : ι) :
    rightUnitorEquiv ((baseChange P f).obj X) c = rightUnitorEquiv X c := by
  refine Equiv.symm_bijective.injective (Equiv.ext fun x ↦ ?_)
  refine (rightUnitorEquiv_symm_apply ((baseChange P f).obj X) c x).trans
    (Eq.trans ?_ (rightUnitorEquiv_symm_apply X c x).symm)
  exact congrArg (fun s ↦ (⟨c, N.unit, x, s, N.unitRight c⟩ : (X ⊗ 𝟙_ (Model _)).basis c))
    (Subsingleton.elim (α := (simple P.toPreFSymbols N.unit).basis N.unit) _ _)

/-- Base change sends the tensor product of morphisms to the tensor product of the images. -/
private theorem baseChange_map_tensorHom {X X' Y Y' : Model P.toPreFSymbols} (g : X ⟶ X')
    (h : Y ⟶ Y') : (baseChange P f).map (g ⊗ₘ h) =
      ((baseChange P f).map g ⊗ₘ (baseChange P f).map h :
        (baseChange P f).obj X ⊗ (baseChange P f).obj Y ⟶
          (baseChange P f).obj X' ⊗ (baseChange P f).obj Y') := by
  funext c
  rw [baseChange_map_apply, tensorHom_apply]
  refine Eq.trans ?_ (tensorHom_apply ((baseChange P f).map g) ((baseChange P f).map h) c).symm
  rw [blockDiagonal'_map _ _ (map_zero f)]
  simp only [blockDiagonal'_map _ _ (map_zero f)]
  refine congrArg _ (funext fun a ↦ congrArg _ (funext fun b ↦ ?_))
  ext ⟨x, y, i⟩ ⟨x', y', i'⟩
  simp [kroneckerMap_apply, Matrix.one_apply, apply_ite f]

private theorem one_kronecker_map {l m n : Type*} [DecidableEq l] (M : Matrix m n R) :
    ((1 : Matrix l l R) ⊗ₖ M).map f = (1 : Matrix l l S) ⊗ₖ M.map f := by
  ext ⟨x, i⟩ ⟨x', j⟩
  simp [kroneckerMap_apply, Matrix.one_apply, apply_ite f]

/-- Base change sends the associator to the associator. -/
private theorem baseChange_map_associator_hom (X Y Z : Model P.toPreFSymbols) :
    (baseChange P f).map (α_ X Y Z).hom =
      (α_ ((baseChange P f).obj X) ((baseChange P f).obj Y) ((baseChange P f).obj Z)).hom := by
  funext d
  rw [baseChange_map_apply, associator_hom_apply]
  refine Eq.trans ?_ (associator_hom_apply ((baseChange P f).obj X) ((baseChange P f).obj Y)
    ((baseChange P f).obj Z) d).symm
  rw [leftEquiv_baseChange, rightEquiv_baseChange, ← submatrix_map,
    blockDiagonal'_map _ _ (map_zero f)]
  exact congrArg (fun M ↦ (blockDiagonal' M).submatrix _ _)
    (funext fun t ↦ (one_kronecker_map f (P.Finv t.1 t.2.1 t.2.2 d)ᵀ).trans <|
      congrArg (fun M ↦ (1 : Matrix _ _ S) ⊗ₖ Mᵀ)
        (PreFSymbols.map_Finv f P.toPreFSymbols t.1 t.2.1 t.2.2 d).symm)

variable (P)

/-- The data of the monoidal structure on base change: the unit comparison and the tensorator are
identities, since the bases of `𝟙_` and `X ⊗ Y` do not depend on the coefficients. -/
def baseChangeCoreMonoidal : (baseChange P f).CoreMonoidal where
  εIso := Iso.refl (simple (P.map f).toPreFSymbols N.unit)
  μIso X Y := Iso.refl ((baseChange P f).obj X ⊗ (baseChange P f).obj Y)
  μIso_hom_natural_left g Z := by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.tensorHom_id, baseChange_map_tensorHom,
      CategoryTheory.Functor.map_id]
  μIso_hom_natural_right Z g := by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom, baseChange_map_tensorHom,
      CategoryTheory.Functor.map_id]
  associativity X Y Z := by
    -- The bases of `X ⊗ Y` and of the tensor product of the images agree by definition.
    refine (congrArg (· ≫ _) (MonoidalCategory.id_whiskerRight
      ((baseChange P f).obj X ⊗ (baseChange P f).obj Y) ((baseChange P f).obj Z))).trans ?_
    refine (Category.id_comp _).trans ((Category.id_comp _).trans ?_)
    refine (baseChange_map_associator_hom f X Y Z).trans ?_
    refine Eq.trans ?_ (congrArg (_ ≫ ·) ((congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_id
      ((baseChange P f).obj X) ((baseChange P f).obj Y ⊗ (baseChange P f).obj Z))).trans
        (Category.id_comp _))).symm
    exact (Category.comp_id _).symm
  left_unitality X := by
    -- The unit comparison is the identity of `𝟙_`, since `𝟙_` is `simple _ N.unit` by definition.
    change _ = 𝟙 (𝟙_ (Model (P.map f).toPreFSymbols)) ▷ _ ≫ 𝟙 _ ≫ _
    rw [MonoidalCategory.id_whiskerRight]
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.id_comp _)).symm
    rw [leftUnitor_eq, leftUnitor_eq]
    refine Eq.trans ?_ (baseChange_map_isoOfEquiv_hom f (X := 𝟙_ (Model _) ⊗ X) _).symm
    exact congrArg (fun e ↦ (isoOfEquiv e).hom) (funext (leftUnitorEquiv_baseChange f X))
  right_unitality X := by
    -- The unit comparison is the identity of `𝟙_`, since `𝟙_` is `simple _ N.unit` by definition.
    change _ = _ ◁ 𝟙 (𝟙_ (Model (P.map f).toPreFSymbols)) ≫ 𝟙 _ ≫ _
    rw [MonoidalCategory.whiskerLeft_id]
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.id_comp _)).symm
    rw [rightUnitor_eq, rightUnitor_eq]
    refine Eq.trans ?_ (baseChange_map_isoOfEquiv_hom f (X := X ⊗ 𝟙_ (Model _)) _).symm
    exact congrArg (fun e ↦ (isoOfEquiv e).hom) (funext (rightUnitorEquiv_baseChange f X))

/-- **Base change of the model of F-symbols is a monoidal functor.** Its unit comparison and its
tensorator are identities. -/
instance baseChangeMonoidal : (baseChange P f).Monoidal :=
  (baseChangeCoreMonoidal P f).toMonoidal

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
`Model P ≌ Model (P.map f)` applies `f` to the matrix entries, so over commutative rings it is
semilinear along `f` (`TauCeti.FSymbols.Model.baseChange_map_smul`). -/
def baseChangeEquivalence (f : R ≃+* S) :
    Model P.toPreFSymbols ≌ Model (P.map f.toRingHom).toPreFSymbols :=
  mapEquivalence P.toPreFSymbols f

/-- The functor of the equivalence of a ring isomorphism is base change. -/
@[simp]
theorem baseChangeEquivalence_functor (f : R ≃+* S) :
    (baseChangeEquivalence P f).functor = baseChange P f.toRingHom := (rfl)

/-- The functor of the equivalence of a ring isomorphism is monoidal, as base change. -/
instance baseChangeEquivalenceMonoidal (f : R ≃+* S) :
    (baseChangeEquivalence P f).functor.Monoidal :=
  inferInstanceAs (baseChange P f.toRingHom).Monoidal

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

/-- Base change of the monoidal model is semilinear on morphisms. -/
@[simp]
theorem baseChange_map_smul {X Y : Model P.toPreFSymbols} (r : R) (g : X ⟶ Y) :
    (baseChange P f).map (r • g) = f r • (baseChange P f).map g :=
  mapFunctor_map_smul P.toPreFSymbols f r g

end CommRing

end TauCeti.FSymbols.Model
