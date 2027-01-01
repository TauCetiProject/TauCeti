/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.FiberedCategory.HomLift
public import Mathlib.CategoryTheory.Category.Pointed
public import Mathlib.CategoryTheory.IsoCat
public import Mathlib.CategoryTheory.Discrete.Basic
public import Mathlib.CategoryTheory.Category.Cat.Op
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Adjunction.Limits
import TauCeti.CategoryTheory.FiberedCategory.HomLift
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Strict

/-!
# Left and right covering functors

A left covering functor lifts each arrow uniquely once its source is fixed.
Uniqueness includes the other endpoint, even in a category with distinct isomorphic
objects. We therefore use the dependent sum of arrows out of a fixed object.
Right coverings are defined by duality.

## References

* Kerodon, §4.2.3, tags 01QH, 022L, 01QL, 01QM, 022M, 01QN.
-/

public section

open Opposite

namespace CategoryTheory.Functor

variable {E C D : Type*} [Category* E] [Category* C] [Category* D] (U : E ⥤ C)

/-- The action of a functor on arrows with fixed source and variable target. -/
def mapFrom (X : E) (arrow : Σ Y, X ⟶ Y) : Σ Z, U.obj X ⟶ Z :=
  ⟨U.obj arrow.1, U.map arrow.2⟩

/-- A left covering functor (discrete opfibration) uniquely lifts arrows out of each object. -/
class IsLeftCovering : Prop where
  /-- Both the target and the lift are unique. -/
  bijective (X : E) : Function.Bijective (U.mapFrom X)

/-- A right covering functor (discrete fibration) uniquely lifts arrows into each object. -/
class IsRightCovering : Prop where
  /-- Passing to the opposite category exchanges source and target. -/
  op : U.op.IsLeftCovering

theorem isRightCovering_iff_op : U.IsRightCovering ↔ U.op.IsLeftCovering :=
  ⟨fun h ↦ h.op, IsRightCovering.mk⟩

theorem mapFrom_eq_iff {X Y : E} {Z : C} (f : U.obj X ⟶ Z) (φ : X ⟶ Y) :
    U.mapFrom X ⟨Y, φ⟩ = ⟨Z, f⟩ ↔ U.IsHomLift f φ := by
  constructor
  · intro h
    obtain rfl : U.obj Y = Z := congrArg Sigma.fst h
    rw [← eq_of_heq (Sigma.mk.inj h).2]
    infer_instance
  · intro h
    obtain rfl := IsHomLift.codomain_eq U f φ
    rw [IsHomLift.eq_of_isHomLift U f φ]
    rfl

theorem isLeftCovering_iff :
    U.IsLeftCovering ↔ ∀ (X : E) {Z : C} (f : U.obj X ⟶ Z),
      ∃! arrow : Σ Y, X ⟶ Y, U.IsHomLift f arrow.2 := by
  simp only [← mapFrom_eq_iff]
  constructor
  · rintro ⟨h⟩ X Z f
    exact (Function.bijective_iff_existsUnique _).mp (h X) ⟨Z, f⟩
  · exact fun h ↦ ⟨fun X ↦ (Function.bijective_iff_existsUnique _).mpr fun ⟨_, f⟩ ↦ h X f⟩

variable (V : C ⥤ D)

instance [U.IsLeftCovering] [V.IsLeftCovering] : (U ⋙ V).IsLeftCovering where
  bijective X := (IsLeftCovering.bijective (U := V) (U.obj X)).comp
    (IsLeftCovering.bijective (U := U) X)

instance [U.IsRightCovering] [V.IsRightCovering] : (U ⋙ V).IsRightCovering where
  op := by
    have := IsRightCovering.op (U := U)
    have := IsRightCovering.op (U := V)
    exact inferInstanceAs (U.op ⋙ V.op).IsLeftCovering

theorem IsLeftCovering.of_comp [V.IsLeftCovering] [(U ⋙ V).IsLeftCovering] :
    U.IsLeftCovering where
  bijective X := by
    have h := IsLeftCovering.bijective (U := U ⋙ V) X
    refine ⟨fun _ _ he ↦ h.1 (congrArg (V.mapFrom _) he), fun f ↦ ?_⟩
    obtain ⟨g, hg⟩ := h.2 (V.mapFrom _ f)
    exact ⟨g, (IsLeftCovering.bijective (U := V) _).1 hg⟩

theorem isIso_iff_isLeftCovering :
    U.IsIso ↔ U.IsLeftCovering ∧ Function.Bijective U.obj := by
  constructor
  · intro h
    refine ⟨⟨fun X ↦ ⟨?_, ?_⟩⟩, U.bijective_obj⟩
    · rintro ⟨Y, f⟩ ⟨Z, g⟩ e
      obtain rfl := U.bijective_obj.1 (Sigma.mk.inj e).1
      exact Sigma.ext rfl (heq_of_eq (U.map_injective (eq_of_heq (Sigma.mk.inj e).2)))
    · rintro ⟨Z, f⟩
      obtain ⟨Y, rfl⟩ := U.bijective_obj.2 Z
      obtain ⟨g, rfl⟩ := U.map_surjective f
      exact ⟨⟨Y, g⟩, rfl⟩
  · rintro ⟨h, hb⟩
    refine ⟨⟨?_⟩, ⟨?_⟩, hb⟩
    · intro X Y f g e
      have he : U.mapFrom X ⟨Y, f⟩ = U.mapFrom X ⟨Y, g⟩ := by simp [mapFrom, e]
      exact eq_of_heq (Sigma.mk.inj ((h.bijective X).1 he)).2
    · intro X Y f
      obtain ⟨⟨Z, g⟩, e⟩ := (h.bijective X).2 ⟨U.obj Y, f⟩
      obtain rfl := hb.1 (Sigma.mk.inj e).1
      exact ⟨g, eq_of_heq (Sigma.mk.inj e).2⟩

theorem isIso_iff_isRightCovering :
    U.IsIso ↔ U.IsRightCovering ∧ Function.Bijective U.obj := by
  rw [isRightCovering_iff_op]
  have hb : Function.Bijective U.op.obj ↔ Function.Bijective U.obj :=
    ⟨fun h ↦ ⟨fun _ _ e ↦ congrArg unop (h.1 (congrArg op e)), fun Y ↦
      let ⟨X, e⟩ := h.2 (op Y)
      ⟨X.unop, congrArg unop e⟩⟩, fun h ↦ ⟨fun _ _ e ↦ congrArg op (h.1 (congrArg unop e)),
      fun Y ↦ let ⟨X, e⟩ := h.2 Y.unop
              ⟨op X, congrArg op e⟩⟩⟩
  rw [← hb, ← isIso_iff_isLeftCovering]
  constructor
  · intro h
    exact { bijective_obj := hb.mpr U.bijective_obj }
  · intro h
    exact { faithful := ⟨fun e ↦ congrArg Quiver.Hom.unop
              (U.op.map_injective (congrArg Quiver.Hom.op e))⟩
            full := ⟨fun f ↦ by
              obtain ⟨g, hg⟩ := U.op.map_surjective f.op
              exact ⟨g.unop, congrArg Quiver.Hom.unop hg⟩⟩
            bijective_obj := hb.mp U.op.bijective_obj }

private theorem outgoing_eq {A : Type*} [Category* A] [IsDiscrete A] (X : A)
    (a b : Σ Y, X ⟶ Y) : a = b := by
  obtain ⟨Y, f⟩ := a
  obtain ⟨Z, g⟩ := b
  obtain rfl := IsDiscrete.eq_of_hom f
  obtain rfl := IsDiscrete.eq_of_hom g
  rw [Subsingleton.elim f g]

/-- Over any discrete base, in particular the terminal category, only the total category matters. -/
theorem isLeftCovering_iff_isDiscrete [IsDiscrete C] :
    U.IsLeftCovering ↔ IsDiscrete E := by
  constructor
  · intro h
    have eq (X : E) (a b : Σ Y, X ⟶ Y) : a = b :=
      (h.bijective X).1 (outgoing_eq _ _ _)
    exact ⟨fun X Y ↦ ⟨fun f g ↦ eq_of_heq (Sigma.mk.inj (eq X ⟨Y, f⟩ ⟨Y, g⟩)).2⟩,
      fun {X Y} f ↦ (Sigma.mk.inj (eq X ⟨X, 𝟙 X⟩ ⟨Y, f⟩)).1⟩
  · intro h
    exact ⟨fun X ↦ ⟨fun _ _ _ ↦ outgoing_eq X _ _,
      fun b ↦ ⟨⟨X, 𝟙 X⟩, outgoing_eq _ _ _⟩⟩⟩

theorem isRightCovering_iff_isDiscrete [IsDiscrete C] :
    U.IsRightCovering ↔ IsDiscrete E := by
  rw [isRightCovering_iff_op, isLeftCovering_iff_isDiscrete]
  exact ⟨fun h ↦ ⟨fun X Y ↦ ⟨fun f g ↦ congrArg Quiver.Hom.unop (Subsingleton.elim f.op g.op)⟩,
    fun f ↦ congrArg unop (h.eq_of_hom f.op).symm⟩, fun _ ↦ inferInstance⟩

instance : (forget Pointed).IsLeftCovering where
  bijective X := by
    let lift (a : Σ Y, (forget Pointed).obj X ⟶ Y) : Σ Y, X ⟶ Y :=
      ⟨Pointed.of (a.2 X.point), ⟨fun x ↦ a.2 x, rfl⟩⟩
    apply Function.bijective_iff_has_inverse.mpr
    refine ⟨lift, ?_, fun _ ↦ rfl⟩
    rintro ⟨⟨Y, y⟩, ⟨f, hf⟩⟩
    change X → Y at f
    change f X.point = y at hf
    subst y
    rfl

theorem isRightCovering_iff :
    U.IsRightCovering ↔ ∀ (Y : E) {Z : C} (f : Z ⟶ U.obj Y),
      ∃! arrow : Σ X, X ⟶ Y, U.IsHomLift f arrow.2 := by
  have dual (Y : E) {Z : C} (f : Z ⟶ U.obj Y) :
      (∃! arrow : Σ X, op Y ⟶ X, U.op.IsHomLift f.op arrow.2) ↔
      ∃! arrow : Σ X, X ⟶ Y, U.IsHomLift f arrow.2 := by
    let e : (Σ X, op Y ⟶ X) ≃ (Σ X, X ⟶ Y) :=
      ⟨fun a ↦ ⟨a.1.unop, a.2.unop⟩, fun a ↦ ⟨op a.1, a.2.op⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    apply e.existsUnique_congr
    exact fun a ↦ IsHomLift.op_iff (p := U) f a.2.unop
  rw [isRightCovering_iff_op, isLeftCovering_iff]
  exact ⟨fun h Y _ f ↦ (dual Y f).mp (h _ _), fun h Y _ f ↦ (dual Y.unop f.unop).mpr (h _ _)⟩

open TauCeti StrictCategoricalPullback

private theorem leftCovering_snd (G : D ⥤ C) [U.IsLeftCovering] :
    (π₂ U G).IsLeftCovering where
  bijective X := by
    have compatible {Y : StrictCategoricalPullback U G} (φ : X ⟶ Y) :
        U.mapFrom X.fst ⟨Y.fst, φ.fst⟩ = ⟨G.obj Y.snd, eqToHom X.eq ≫ G.map φ.snd⟩ :=
      (U.mapFrom_eq_iff _ _).mpr (IsHomLift.of_commsq _ _ _ rfl Y.eq (by simp))
    constructor
    · rintro ⟨⟨A, B, h⟩, φ⟩ ⟨⟨A', B', h'⟩, ψ⟩ e
      change (⟨B, φ.snd⟩ : Σ Z, X.snd ⟶ Z) = ⟨B', ψ.snd⟩ at e
      obtain rfl := (Sigma.mk.inj e).1
      have hs := eq_of_heq (Sigma.mk.inj e).2
      have hf := (IsLeftCovering.bijective (U := U) X.fst).1
        ((compatible φ).trans (by rw [hs]; exact (compatible ψ).symm))
      obtain rfl : A = A' := (Sigma.mk.inj hf).1
      exact Sigma.ext rfl (heq_of_eq (hom_ext (eq_of_heq (Sigma.mk.inj hf).2) hs))
    · rintro ⟨B, g⟩
      obtain ⟨⟨A, f⟩, h⟩ := (U.isLeftCovering_iff.mp inferInstance X.fst
        (eqToHom X.eq ≫ G.map g)).exists
      have he := IsHomLift.codomain_eq U (eqToHom X.eq ≫ G.map g) f
      refine ⟨⟨⟨A, B, he⟩, ⟨f, g, ?_⟩⟩, rfl⟩
      simpa using (IsHomLift.commSq U (eqToHom X.eq ≫ G.map g) f).w

section

universe v u

variable {A B S T : Cat.{v, u}} {top : A ⟶ B} {left : A ⟶ S} {right : B ⟶ T}
  {bottom : S ⟶ T}

/-- Left covering functors are stable under base change in the category of categories. -/
theorem IsLeftCovering.of_isPullback (sq : IsPullback top left right bottom)
    [right.toFunctor.IsLeftCovering] : left.toFunctor.IsLeftCovering := by
  let F := right.toFunctor
  let G := bottom.toFunctor
  let comparison := lift top.toFunctor left.toFunctor (show top.toFunctor ⋙ F =
    left.toFunctor ⋙ G from congrArg Cat.Hom.toFunctor sq.w)
  let back := sq.lift (π₁ F G).toCatHom (π₂ F G).toCatHom
    (Cat.ext π₁_comp_eq_π₂_comp)
  have fst : back ≫ top = (π₁ F G).toCatHom := sq.lift_fst _ _ _
  have snd : back ≫ left = (π₂ F G).toCatHom := sq.lift_snd _ _ _
  let iso : IsoCat A (StrictCategoricalPullback F G) :=
    { functor := comparison
      inverse := back.toFunctor
      unit_eq := by
        suffices 𝟙 A = comparison.toCatHom ≫ back from congrArg Cat.Hom.toFunctor this
        apply sq.hom_ext
        · rw [Category.id_comp, Category.assoc, fst]
          rfl
        · rw [Category.id_comp, Category.assoc, snd]
          rfl
      counit_eq := functor_ext (congrArg Cat.Hom.toFunctor fst) (congrArg Cat.Hom.toFunctor snd) }
  have := (iso.functor.isIso_iff_isLeftCovering.mp iso.isIso_functor).1
  have := leftCovering_snd F G
  exact inferInstanceAs (iso.functor ⋙ π₂ F G).IsLeftCovering

/-- Right covering functors are stable under base change in the category of categories. -/
theorem IsRightCovering.of_isPullback (sq : IsPullback top left right bottom)
    [right.toFunctor.IsRightCovering] : left.toFunctor.IsRightCovering := by
  have : (Cat.opEquivalence.functor.map right).toFunctor.IsLeftCovering :=
    IsRightCovering.op (U := right.toFunctor)
  exact ⟨IsLeftCovering.of_isPullback (sq.map Cat.opEquivalence.functor)⟩

end

end CategoryTheory.Functor
