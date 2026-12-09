/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Model
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Transport

/-!
# Base change of the linear F-symbol model

A ring homomorphism `f : R →+* S` gives a functor from `Model P.toPreFSymbols` to
`Model (P.map f).toPreFSymbols`:
it keeps the graded basis and applies `f` to each matrix entry. This is the underlying additive
functor needed for the monoidal base change of PresentationsOfMonoidalCategories §1.3. No monoidal
structure on the model is assumed here.

The functor is faithful exactly when `f` is injective and full exactly when `f` is surjective.
It is always essentially surjective, since objects only record finite graded bases. A ring
isomorphism therefore induces an equivalence of the underlying categories. The categorical
construction and its fullness and faithfulness criteria work over
commutative semirings; the additive and pairing statements use commutative rings. They hold
also for the zero ring, and do not assert abelian or semisimple structure over a general ring.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.FSymbols.Model

universe u v w

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {R : Type v} {S : Type w}

section CommSemiring

variable [CommSemiring R] [CommSemiring S] {N : FusionRules ι} (P : FSymbols R N)

/-- Base change of the model: keep each graded basis and apply the ring homomorphism to every
matrix entry. -/
@[expose]
def mapFunctor (f : R →+* S) : Model P.toPreFSymbols ⥤ Model (P.map f).toPreFSymbols where
  obj X := ⟨X.basis⟩
  map g a := (g a).map f
  map_id _ := funext fun _ ↦ Matrix.map_one _ (map_zero f) (map_one f)
  map_comp _ _ := funext fun _ ↦ Matrix.map_mul

@[simp]
theorem mapFunctor_obj_basis (f : R →+* S) (X : Model P.toPreFSymbols) (a : ι) :
    ((mapFunctor P f).obj X).basis a = X.basis a := rfl

@[simp]
theorem mapFunctor_map_apply (f : R →+* S) {X Y : Model P.toPreFSymbols} (g : X ⟶ Y)
    (a : ι) (i : X.basis a) (j : Y.basis a) :
    (mapFunctor P f).map g a i j = f (g a i j) := rfl

/-- Base change preserves the distinguished simple object in each grade. -/
def mapFunctorSimpleIso (f : R →+* S) (a : ι) :
    (mapFunctor P f).obj (simple P.toPreFSymbols a) ≅ simple (P.map f).toPreFSymbols a :=
  isoOfEquiv fun b ↦ by
    change (simple P.toPreFSymbols a).basis b ≃ (simple (P.map f).toPreFSymbols a).basis b
    by_cases h : b = a
    · subst b
      exact Equiv.ofUnique _ _
    · letI := isEmpty_simple_basis (P := P.toPreFSymbols) h
      letI := isEmpty_simple_basis (P := (P.map f).toPreFSymbols) h
      exact Equiv.equivOfIsEmpty _ _

/-- Every object of the target model is in the essential image: its basis can also be read over
the source ring. -/
instance (f : R →+* S) : (mapFunctor P f).EssSurj where
  mem_essImage Y := by
    refine ⟨⟨Y.basis⟩, ⟨isoOfEquiv fun _ ↦ Equiv.refl _⟩⟩

/-- An injective coefficient homomorphism makes base change faithful. -/
theorem mapFunctorFaithful (f : R →+* S) (hf : Function.Injective f) :
    (mapFunctor P f).Faithful where
  map_injective h := by
    ext a i j
    exact hf (congr_apply h a i j)

/-- Base change is faithful exactly when the coefficient homomorphism is injective. The reverse
implication tests scalar endomorphisms of the simple object in the unit grade. -/
theorem mapFunctor_faithful_iff (f : R →+* S) :
    (mapFunctor P f).Faithful ↔ Function.Injective f := by
  refine ⟨fun h r s hrs ↦ ?_, mapFunctorFaithful P f⟩
  let _ := h
  have heq : (mapFunctor P f).map
      (fun _ _ _ ↦ r : simple P.toPreFSymbols N.unit ⟶ simple P.toPreFSymbols N.unit) =
      (mapFunctor P f).map (fun _ _ _ ↦ s) := by
    ext a _ _
    exact hrs
  exact congr_apply ((mapFunctor P f).map_injective heq) N.unit default default

/-- A surjective coefficient homomorphism makes base change full: lift each matrix entry. -/
theorem mapFunctorFull (f : R →+* S) (hf : Function.Surjective f) :
    (mapFunctor P f).Full where
  map_surjective g := by
    choose lift hlift using hf
    exact ⟨fun a i j ↦ lift (g a i j), by ext a i j; exact hlift _⟩

/-- Base change is full exactly when the coefficient homomorphism is surjective. The reverse
implication lifts scalar endomorphisms of the simple object in the unit grade. -/
theorem mapFunctor_full_iff (f : R →+* S) :
    (mapFunctor P f).Full ↔ Function.Surjective f := by
  refine ⟨fun h s ↦ ?_, mapFunctorFull P f⟩
  let _ := h
  obtain ⟨g, hg⟩ := (mapFunctor P f).map_surjective
    (X := simple P.toPreFSymbols N.unit) (Y := simple P.toPreFSymbols N.unit) (fun _ _ _ ↦ s)
  refine ⟨g N.unit default default, ?_⟩
  let i : (simple P.toPreFSymbols N.unit).basis N.unit := default
  exact congr_apply hg N.unit i i

/-- A ring isomorphism induces an equivalence of the underlying model categories. This uses the
entrywise base change functor, so its forward map is the specified coefficient isomorphism. -/
@[expose]
def mapEquivalence (f : R ≃+* S) :
    Model P.toPreFSymbols ≌ Model (P.map f.toRingHom).toPreFSymbols := by
  letI := mapFunctorFaithful P f.toRingHom f.injective
  letI := mapFunctorFull P f.toRingHom f.surjective
  letI : (mapFunctor P f.toRingHom).IsEquivalence := {}
  exact (mapFunctor P f.toRingHom).asEquivalence

/-- The equivalence induced by a coefficient isomorphism has the specified base change functor. -/
@[simp]
theorem mapEquivalence_functor (f : R ≃+* S) :
    (mapEquivalence P f).functor = mapFunctor P f.toRingHom := rfl

end CommSemiring

section CommRing

variable [CommRing R] [CommRing S] {N : FusionRules ι} (P : FSymbols R N)

/-- Base change is additive. -/
instance (f : R →+* S) : (mapFunctor P f).Additive where
  map_add {X Y g h} := by
    ext a i j
    exact map_add f _ _

/-- Base change is semilinear on morphisms with respect to its ring homomorphism. -/
theorem mapFunctor_map_smul (f : R →+* S) {X Y : Model P.toPreFSymbols}
    (r : R) (g : X ⟶ Y) :
    (mapFunctor P f).map (r • g) = f r • (mapFunctor P f).map g := by
  ext a i j
  exact map_mul f _ _

/-- The scalar composition pairing of the split simple family commutes with base change.
This transports the scalar evaluations used by fusion bases and reconstruction. -/
theorem homPairingOfBijective_mapFunctor (f : R →+* S) (a : ι) {X : Model P.toPreFSymbols}
    (g : simple P.toPreFSymbols a ⟶ X) (h : X ⟶ simple P.toPreFSymbols a) :
    homPairingOfBijective (bijective_algebraMap_simple (P := (P.map f).toPreFSymbols) a)
        ((mapFunctor P f).obj X)
        ((mapFunctorSimpleIso P f a).inv ≫ (mapFunctor P f).map g)
        ((mapFunctor P f).map h ≫ (mapFunctorSimpleIso P f a).hom) =
      f (homPairingOfBijective (bijective_algebraMap_simple (P := P.toPreFSymbols) a) X g h) := by
  apply (homPairingOfBijective_eq_iff _ _ _).2
  have hcomp : (mapFunctor P f).map g ≫ (mapFunctor P f).map h =
      f (homPairingOfBijective (bijective_algebraMap_simple (P := P.toPreFSymbols) a) X g h) •
        𝟙 ((mapFunctor P f).obj (simple P.toPreFSymbols a)) := by
    have hid := (mapFunctor P f).map_id (simple P.toPreFSymbols a)
    simpa only [Functor.map_comp, mapFunctor_map_smul, hid] using
      (congrArg (mapFunctor P f).map
        (homPairingOfBijective_smul_id
          (hS := bijective_algebraMap_simple (P := P.toPreFSymbols) a) g h)).symm
  rw [Category.assoc, ← Category.assoc ((mapFunctor P f).map g), hcomp]
  simp

end CommRing

end TauCeti.FSymbols.Model
