/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Category.Cat.FinitePresentable
public import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
public import Mathlib.CategoryTheory.Presentable.StrongGenerator


/-!
# `Cat` is locally finitely presentable

The arrow category is a strong generator of `Cat`. Together with the direct
finite-presentation theorem, this proves local finite presentability at `ℵ₀`.
We also give explicit witnesses for the six finite categories used by the
canonical model structure.
-/

@[expose] public section

noncomputable section

universe v

namespace CategoryTheory.Cat

open CategoryTheory Limits FilteredColimitModel

/-- The arrow category `[1]`, in the universe of the ambient `Cat`. -/
abbrev arrowCat : Cat.{v, v} := Cat.of (ULift.{v} (Fin 2))

/-- The nonidentity arrow of `[1]`. -/
def arrowHom : _root_.ULift.up.{v, 0} (0 : Fin 2) ⟶ _root_.ULift.up.{v, 0} (1 : Fin 2) :=
  homOfLE (show (0 : Fin 2) ≤ 1 by decide)

/-- Eliminate the two objects of the lifted arrow category. -/
def arrowObjRec {motive : ULift.{v} (Fin 2) → Sort*}
    (zero : motive (_root_.ULift.up.{v, 0} (0 : Fin 2)))
    (one : motive (_root_.ULift.up.{v, 0} (1 : Fin 2))) :
    ∀ x, motive x
  | ⟨0⟩ => zero
  | ⟨1⟩ => one

/-- The canonical functor from the lifted two-object type to `Fin 2`. -/
def arrowCatDown : ULift.{v} (Fin 2) ⥤ Fin 2 where
  obj X := _root_.ULift.down X
  map f := homOfLE f.down.down

/-- The functor determined by an arrow of `C`. -/
def arrowFunctor {C : Cat.{v, v}} {X Y : C} (f : X ⟶ Y) : arrowCat.{v} ⥤ C :=
  arrowCatDown ⋙ ComposableArrows.mk₁ f

@[simp] lemma arrowFunctor_map {C : Cat.{v, v}} {X Y : C} (f : X ⟶ Y) :
    (arrowFunctor f).map arrowHom = f := rfl

@[simp] lemma arrowFunctor_obj_zero {C : Cat.{v, v}} {X Y : C} (f : X ⟶ Y) :
    (arrowFunctor f).obj (_root_.ULift.up.{v, 0} (0 : Fin 2)) = X := rfl

@[simp] lemma arrowFunctor_obj_one {C : Cat.{v, v}} {X Y : C} (f : X ⟶ Y) :
    (arrowFunctor f).obj (_root_.ULift.up.{v, 0} (1 : Fin 2)) = Y := rfl

/-- The unique object of the point. -/
def pointObj : Discrete (ULift.{v} PUnit.{v + 1}) :=
  Discrete.mk (_root_.ULift.up.{v, v} (PUnit.unit : PUnit.{v + 1}))

/-- Functors out of the point used to detect object equality. -/
def pointFunctor {C : Cat.{v, v}} (X : C) : Cat.of (Discrete (ULift.{v} PUnit.{v + 1})) ⥤ C :=
  (Functor.const _).obj X

@[simp] lemma arrowFunctor_comp {X Y : Cat.{v, v}} (i : X ⟶ Y) {A B : X} (f : A ⟶ B) :
    (arrowFunctor f).toCatHom ≫ i = (arrowFunctor (i.toFunctor.map f)).toCatHom := by
  apply Cat.Hom.ext
  refine Functor.hext (fun x ↦ by
    change ULift.{v} (Fin 2) at x
    induction x using arrowObjRec <;> rfl) ?_
  intro x y a
  change ULift.{v} (Fin 2) at x
  change ULift.{v} (Fin 2) at y
  induction x using arrowObjRec <;> induction y using arrowObjRec <;> cases a
  · rename_i down
    have h : down.down = (show (0 : Fin 2) ≤ 0 from le_rfl) := Subsingleton.elim _ _
    cases h
    apply heq_of_eq
    change i.toFunctor.map (𝟙 A) = 𝟙 (i.toFunctor.obj A)
    simp
  · rfl
  · rename_i down
    have h := down.down
    simp at h
  · rename_i down
    have h : down.down = (show (_root_.ULift.up.{v, 0} (1 : Fin 2)) ≤
      _root_.ULift.up.{v, 0} (1 : Fin 2) from le_rfl) := Subsingleton.elim _ _
    cases h
    apply heq_of_eq
    change i.toFunctor.map (𝟙 B) = 𝟙 (i.toFunctor.obj B)
    simp

@[simp] lemma pointFunctor_comp {X Y : Cat.{v, v}} (i : X ⟶ Y) (A : X) :
    (pointFunctor A).toCatHom ≫ i = (pointFunctor (i.toFunctor.obj A)).toCatHom := by
  apply Cat.Hom.ext
  change (pointFunctor A) ⋙ i.toFunctor = pointFunctor (i.toFunctor.obj A)
  refine Functor.hext (fun _ ↦ rfl) ?_
  intro x y f
  change Discrete (ULift.{v} PUnit.{v + 1}) at x
  change Discrete (ULift.{v} PUnit.{v + 1}) at y
  cases f
  rename_i down
  cases down
  apply heq_of_eq
  cat_disch

/-- The arrow category separates functors. -/
lemma arrow_isSeparating : (ObjectProperty.singleton arrowCat.{v}).IsSeparating := by
  intro X Y F G h
  apply Cat.Hom.ext
  have hobj : ∀ A, F.toFunctor.obj A = G.toFunctor.obj A := by
    intro A
    have hh := h arrowCat (by simp) (arrowFunctor (𝟙 A)).toCatHom
    exact Functor.congr_obj (congrArg Cat.Hom.toFunctor hh) (_root_.ULift.up.{v, 0} (0 : Fin 2))
  refine Functor.hext hobj ?_
  intro A B f
  have hh := h arrowCat (by simp) (arrowFunctor f).toCatHom
  exact congr_arg_heq (fun K : arrowCat ⟶ Y ↦ K.toFunctor.map arrowHom) hh

private lemma arrow_obj_injective_of_mono {X Y : Cat.{v, v}} (i : X ⟶ Y) [Mono i] :
    Function.Injective i.toFunctor.obj := by
  intro A B hAB
  have hp : (pointFunctor (i.toFunctor.obj A)).toCatHom =
      (pointFunctor (i.toFunctor.obj B)).toCatHom := by rw [hAB]
  rw [← pointFunctor_comp i A, ← pointFunctor_comp i B] at hp
  have hp' := (cancel_mono i).1 hp
  exact Functor.congr_obj (congrArg Cat.Hom.toFunctor hp') pointObj

private instance arrow_faithful_of_mono {X Y : Cat.{v, v}} (i : X ⟶ Y) [Mono i] :
    i.toFunctor.Faithful where
  map_injective := by
    intro A B f g hfg
    have heq : (arrowFunctor (i.toFunctor.map f)).toCatHom =
        (arrowFunctor (i.toFunctor.map g)).toCatHom := by rw [hfg]
    rw [← arrowFunctor_comp i f, ← arrowFunctor_comp i g] at heq
    have heq' := (cancel_mono i).1 heq
    have heq0 : arrowFunctor f = arrowFunctor g := congrArg Cat.Hom.toFunctor heq'
    have heq'' : HEq ((arrowFunctor f).map arrowHom) ((arrowFunctor g).map arrowHom) :=
      congr_arg_heq (fun K : arrowCat.{v} ⥤ X ↦ K.map arrowHom) heq0
    simpa using heq''

private lemma arrow_obj_surjective {X Y : Cat.{v, v}} (i : X ⟶ Y)
    (hfactor : ∀ {A B : Y} (f : A ⟶ B), ∃ H : arrowCat.{v} ⟶ X,
      H ≫ i = (arrowFunctor f).toCatHom) : Function.Surjective i.toFunctor.obj := by
  intro B
  obtain ⟨H, hH⟩ := hfactor (𝟙 B)
  refine ⟨H.toFunctor.obj (_root_.ULift.up.{v, 0} (0 : Fin 2)), ?_⟩
  exact Functor.congr_obj (congrArg Cat.Hom.toFunctor hH)
    (_root_.ULift.up.{v, 0} (0 : Fin 2))

private lemma arrow_full {X Y : Cat.{v, v}} (i : X ⟶ Y)
    (hfactor : ∀ {A B : Y} (f : A ⟶ B), ∃ H : arrowCat.{v} ⟶ X,
      H ≫ i = (arrowFunctor f).toCatHom)
    (object_injective : Function.Injective i.toFunctor.obj) : i.toFunctor.Full where
  map_surjective := by
    intro A B f
    obtain ⟨H, hH⟩ := hfactor f
    have h0 : H.toFunctor.obj (_root_.ULift.up.{v, 0} (0 : Fin 2)) = A :=
      object_injective (congrArg (fun K : arrowCat ⟶ Y ↦
        K.toFunctor.obj (_root_.ULift.up.{v, 0} (0 : Fin 2))) hH)
    have h1 : H.toFunctor.obj (_root_.ULift.up.{v, 0} (1 : Fin 2)) = B :=
      object_injective (congrArg (fun K : arrowCat ⟶ Y ↦
        K.toFunctor.obj (_root_.ULift.up.{v, 0} (1 : Fin 2))) hH)
    let a : TotalArrows arrowCat := ⟨_root_.ULift.up.{v, 0} (0 : Fin 2),
      _root_.ULift.up.{v, 0} (1 : Fin 2), arrowHom⟩
    let g := eqToHom h0.symm ≫ H.toFunctor.map arrowHom ≫ eqToHom h1
    refine ⟨g, ?_⟩
    apply totalArrows_hom_ext
    simp only [g, Functor.map_comp, eqToHom_map]
    calc
      _ = TotalArrows.map (H ≫ i) a :=
        totalArrows_eq_transport (TotalArrows.map (H ≫ i) a)
          (congrArg i.toFunctor.obj h0) (congrArg i.toFunctor.obj h1)
      _ = TotalArrows.map (arrowFunctor f).toCatHom a :=
        congrArg (fun K : arrowCat ⟶ Y ↦ TotalArrows.map K a) hH
      _ = _ := rfl

/-- A monomorphism through which every arrow factors is an isomorphism. -/
lemma arrow_isIso_of_mono {X Y : Cat.{v, v}} (i : X ⟶ Y) [Mono i]
    (hi : ∀ (G : Cat.{v, v}) (_ : ObjectProperty.singleton arrowCat.{v} G),
      Function.Surjective (fun (f : G ⟶ X) ↦ f ≫ i)) : IsIso i := by
  have hfactor : ∀ {A B : Y} (f : A ⟶ B), ∃ H : arrowCat.{v} ⟶ X,
      H ≫ i = (arrowFunctor f).toCatHom := by
    intro A B f
    exact hi arrowCat (by simp) (arrowFunctor f).toCatHom
  have object_injective := arrow_obj_injective_of_mono i
  have object_surjective := arrow_obj_surjective i hfactor
  let _ : i.toFunctor.Faithful := arrow_faithful_of_mono i
  let _ : i.toFunctor.Full := arrow_full i hfactor object_injective
  let _ : i.toFunctor.IsIso := { bijective_obj := ⟨object_injective, object_surjective⟩ }
  let e : X ≅ Y :=
    { hom := i
      inv := i.toFunctor.strictInv.toCatHom
      hom_inv_id := Cat.Hom.ext i.toFunctor.asIsomorphism.unit_eq.symm
      inv_hom_id := Cat.Hom.ext i.toFunctor.asIsomorphism.counit_eq }
  exact e.isIso_hom

/-- The arrow category is a strong generator of `Cat`. -/
lemma arrow_isStrongGenerator : (ObjectProperty.singleton arrowCat.{v}).IsStrongGenerator := by
  rw [ObjectProperty.isStrongGenerator_iff]
  exact ⟨arrow_isSeparating, fun X Y i _ hi ↦ arrow_isIso_of_mono i hi⟩

/-- `Cat` is locally small in its own universe. -/
instance locallySmallCat : LocallySmall.{v} Cat.{v, v} where
  hom_small _C _D := small_of_injective (f := Cat.Hom.toFunctor)
    (fun _ _ h ↦ Cat.Hom.ext h)

/-- `Cat` is locally finitely presentable at the finite cardinal. -/
instance isLocallyFinitelyPresentableCat : IsLocallyFinitelyPresentable.{v} Cat.{v, v} := by
  -- Unfold local finite presentability as presentability at the finite cardinal.
  change IsCardinalLocallyPresentable Cat.{v, v} Cardinal.aleph0
  rw [IsCardinalLocallyPresentable.iff_exists_isStrongGenerator]
  refine ⟨.singleton arrowCat, inferInstance, arrow_isStrongGenerator, ?_⟩
  simp only [ObjectProperty.singleton_le_iff, isCardinalPresentable_iff]
  exact isFinitelyPresentable_of_finCategory (ULift.{v} (Fin 2))

/-- The empty category. -/
abbrev emptyCat : Cat.{v, v} := Cat.of (ULiftHom.{v} (ULift.{v} PEmpty))

/-- The point. -/
abbrev pointCat : Cat.{v, v} := Cat.of (Discrete (ULift.{v} PUnit.{v + 1}))

/-- The two-point discrete category. -/
abbrev twoPointDiscreteCat : Cat.{v, v} := Cat.of (ULiftHom.{v} (ULift.{v} (Discrete Bool)))

/-- The parallel pair. -/
abbrev parallelPairCat : Cat.{v, v} := Cat.of (ULiftHom.{v} (ULift.{v} WalkingParallelPair))

/-- The walking isomorphism is a finite category. -/
instance finCategoryWalkingIso : FinCategory WalkingIso where
  fintypeObj := Fintype.ofEquiv Bool WalkingIso.equivBool.symm
  fintypeHom _ _ := Fintype.ofFinite _

/-- The category with two objects and one isomorphism between them. -/
abbrev walkingIsoCat : Cat.{v, v} := Cat.of (ULiftHom.{v} (ULift.{v} WalkingIso))

instance isFinitelyPresentableEmptyCat : IsFinitelyPresentable.{v} emptyCat.{v} :=
  isFinitelyPresentable_of_finCategory _

instance isFinitelyPresentablePointCat : IsFinitelyPresentable.{v} pointCat.{v} :=
  isFinitelyPresentable_of_finCategory _

instance isFinitelyPresentableTwoPointDiscreteCat :
    IsFinitelyPresentable.{v} twoPointDiscreteCat.{v} :=
  isFinitelyPresentable_of_finCategory _

instance isFinitelyPresentableArrowCat : IsFinitelyPresentable.{v} arrowCat.{v} :=
  isFinitelyPresentable_of_finCategory _

instance isFinitelyPresentableParallelPairCat : IsFinitelyPresentable.{v} parallelPairCat.{v} :=
  isFinitelyPresentable_of_finCategory _

instance isFinitelyPresentableWalkingIsoCat : IsFinitelyPresentable.{v} walkingIsoCat.{v} :=
  isFinitelyPresentable_of_finCategory _

end CategoryTheory.Cat
