/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Quiver.Covering
public import Mathlib.CategoryTheory.FiberedCategory.HomLift
public import Mathlib.CategoryTheory.Category.Pointed
public import Mathlib.CategoryTheory.IsoCat
public import TauCeti.CategoryTheory.Discrete.Basic
import TauCeti.CategoryTheory.IsoCat

/-!
# Left and right covering functors

A left covering functor lifts each arrow uniquely once its source is fixed.
Uniqueness includes the other endpoint, even in a category with distinct isomorphic
objects. We therefore use the dependent sum of arrows out of a fixed object.
Right coverings are defined by duality.

## Main results

* `isLeftCovering_iff` and `isRightCovering_iff` characterize coverings by unique
  `IsHomLift` pairs. Both classes compose and cancel (`IsLeftCovering.of_comp`,
  `IsRightCovering.of_comp`).
* `isLeftCovering_iff_isDiscrete` characterizes coverings over discrete bases.
* `isIso_iff_isLeftCovering_and_bijective_obj` characterizes strict isomorphisms.
* The forgetful functor from pointed types is a left covering.

Base change is proved in `Limits.Shapes.Pullback.Categorical.Strict.Covering`.

## References

* Kerodon, §4.2.3, 01QH (definition), 022L (duality), 01QL (pointed types),
  01QM (discreteness), 022M (isomorphisms), 01QN (base change).
* The left covering condition is the star half of Mathlib's `Prefunctor.IsCovering`
  (Antoine Labelle and Rémi Bottinelli, `Mathlib.Combinatorics.Quiver.Covering`).
  Composition and cancellation follow `Prefunctor.IsCovering.comp` and
  `Prefunctor.IsCovering.of_comp_right`.
-/

public section

open Opposite

namespace CategoryTheory.Functor

variable {E C D : Type*} [Category* E] [Category* C] [Category* D] (U : E ⥤ C)

/-- A left covering functor (discrete opfibration) uniquely lifts arrows out of each object. -/
class IsLeftCovering : Prop where
  /-- The functor bijects arrows out of `X` with arrows out of `U.obj X`,
  including their targets. -/
  star_bijective (X : E) : Function.Bijective (U.toPrefunctor.star X)

/-- A right covering functor (discrete fibration) uniquely lifts arrows into each object. -/
class IsRightCovering : Prop where
  /-- The opposite functor is a left covering functor. -/
  op : U.op.IsLeftCovering

/-- A right covering is precisely a left covering on opposite categories. -/
theorem isRightCovering_iff_op : U.IsRightCovering ↔ U.op.IsLeftCovering :=
  ⟨fun h ↦ h.op, IsRightCovering.mk⟩

/-- Equality in the star records exactly the lift of the specified outgoing arrow. -/
theorem star_eq_iff_isHomLift {X Y : E} {Z : C} (f : U.obj X ⟶ Z) (φ : X ⟶ Y) :
    U.toPrefunctor.star X ⟨Y, φ⟩ = ⟨Z, f⟩ ↔ U.IsHomLift f φ := by
  constructor
  · intro h
    obtain rfl : U.obj Y = Z := congrArg Sigma.fst h
    rw [← eq_of_heq (Sigma.mk.inj h).2]
    exact inferInstanceAs (U.IsHomLift (U.map φ) φ)
  · intro h
    obtain rfl := IsHomLift.codomain_eq U f φ
    rw [IsHomLift.eq_of_isHomLift U f φ]
    rfl

/-- Equality in the costar records exactly the lift of the specified incoming arrow. -/
theorem costar_eq_iff_isHomLift {X Y : E} {Z : C} (f : Z ⟶ U.obj Y) (φ : X ⟶ Y) :
    U.toPrefunctor.costar Y ⟨X, φ⟩ = ⟨Z, f⟩ ↔ U.IsHomLift f φ := by
  constructor
  · intro h
    obtain rfl : U.obj X = Z := congrArg Sigma.fst h
    rw [← eq_of_heq (Sigma.mk.inj h).2]
    exact inferInstanceAs (U.IsHomLift (U.map φ) φ)
  · intro h
    obtain rfl := IsHomLift.domain_eq U f φ
    rw [IsHomLift.eq_of_isHomLift U f φ]
    rfl

/-- Left coverings give a unique target and lift for every arrow out of `U.obj X`. -/
theorem isLeftCovering_iff :
    U.IsLeftCovering ↔ ∀ (X : E) {Z : C} (f : U.obj X ⟶ Z),
      ∃! arrow : Σ Y, X ⟶ Y, U.IsHomLift f arrow.2 := by
  simp only [← star_eq_iff_isHomLift]
  constructor
  · rintro ⟨h⟩ X Z f
    exact (Function.bijective_iff_existsUnique _).mp (h X) ⟨Z, f⟩
  · exact fun h ↦ ⟨fun X ↦ (Function.bijective_iff_existsUnique _).mpr fun ⟨_, f⟩ ↦ h X f⟩

private def opStarEquivCostar {A : Type*} [Category* A] (Y : A) :
    Quiver.Star (op Y) ≃ Quiver.Costar Y :=
  ⟨fun a ↦ ⟨a.1.unop, a.2.unop⟩, fun a ↦ ⟨op a.1, a.2.op⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Right coverings induce bijections on arrows with a prescribed target. -/
theorem isRightCovering_iff_bijective_costar :
    U.IsRightCovering ↔ ∀ Y, Function.Bijective (U.toPrefunctor.costar Y) := by
  -- Conjugate the opposite star map by reversing incoming arrows at both ends.
  constructor
  · intro h Y
    exact (opStarEquivCostar (U.obj Y)).bijective.comp
      ((h.op.star_bijective (op Y)).comp (opStarEquivCostar Y).symm.bijective)
  · intro h
    exact ⟨⟨fun Y ↦ (opStarEquivCostar (U.obj Y.unop)).symm.bijective.comp
      ((h Y.unop).comp (opStarEquivCostar Y.unop).bijective)⟩⟩

private def starEquivOpCostar {A : Type*} [Category* A] (X : A) :
    Quiver.Star X ≃ Quiver.Costar (op X) :=
    ⟨fun a ↦ ⟨op a.1, a.2.op⟩, fun a ↦ ⟨a.1.unop, a.2.unop⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- A left covering becomes a right covering on passing to opposites, and conversely. -/
theorem isLeftCovering_iff_op : U.IsLeftCovering ↔ U.op.IsRightCovering := by
  rw [isRightCovering_iff_bijective_costar]
  constructor
  · intro h X
    exact (starEquivOpCostar (U.obj X.unop)).bijective.comp
      ((h.star_bijective X.unop).comp (starEquivOpCostar X.unop).symm.bijective)
  · intro h
    exact ⟨fun X ↦ (starEquivOpCostar (U.obj X)).symm.bijective.comp
      ((h (op X)).comp (starEquivOpCostar X).bijective)⟩

/-- Right coverings give a unique source and lift for every arrow into `U.obj Y`. -/
theorem isRightCovering_iff :
    U.IsRightCovering ↔ ∀ (Y : E) {Z : C} (f : Z ⟶ U.obj Y),
      ∃! arrow : Σ X, X ⟶ Y, U.IsHomLift f arrow.2 := by
  simp only [isRightCovering_iff_bijective_costar, ← costar_eq_iff_isHomLift]
  exact ⟨fun h Y _ f ↦ (Function.bijective_iff_existsUnique _).mp (h Y) ⟨_, f⟩,
    fun h Y ↦ (Function.bijective_iff_existsUnique _).mpr fun ⟨_, f⟩ ↦ h Y f⟩

variable (V : C ⥤ D)

instance [U.IsLeftCovering] [V.IsLeftCovering] : (U ⋙ V).IsLeftCovering where
  star_bijective X := (IsLeftCovering.star_bijective (U := V) (U.obj X)).comp
    (IsLeftCovering.star_bijective (U := U) X)

instance [U.IsRightCovering] [V.IsRightCovering] : (U ⋙ V).IsRightCovering where
  op := by
    have := IsRightCovering.op (U := U)
    have := IsRightCovering.op (U := V)
    exact inferInstanceAs (U.op ⋙ V.op).IsLeftCovering

/-- If `V` and `U ⋙ V` are left coverings, then so is `U`. -/
theorem IsLeftCovering.of_comp [V.IsLeftCovering] [(U ⋙ V).IsLeftCovering] :
    U.IsLeftCovering where
  star_bijective X := (Function.Bijective.of_comp_iff'
    (IsLeftCovering.star_bijective (U := V) (U.obj X)) (U.toPrefunctor.star X)).mp
      (IsLeftCovering.star_bijective (U := U ⋙ V) X)

/-- If `V` and `U ⋙ V` are right coverings, then so is `U`. -/
theorem IsRightCovering.of_comp [V.IsRightCovering] [(U ⋙ V).IsRightCovering] :
    U.IsRightCovering := by
  have := IsRightCovering.op (U := V)
  have : (U.op ⋙ V.op).IsLeftCovering := IsRightCovering.op (U := U ⋙ V)
  exact ⟨IsLeftCovering.of_comp U.op V.op⟩

private theorem star_eq_sigma_map (X : E) :
    U.toPrefunctor.star X = Sigma.map U.obj (fun Y ↦ U.map (X := X) (Y := Y)) := rfl

/-- Strict isomorphisms are exactly the left coverings bijective on objects. -/
theorem isIso_iff_isLeftCovering_and_bijective_obj :
    U.IsIso ↔ U.IsLeftCovering ∧ Function.Bijective U.obj := by
  constructor
  · intro h
    refine ⟨⟨fun X ↦ ?_⟩, U.bijective_obj⟩
    rw [star_eq_sigma_map]
    exact ⟨U.bijective_obj.1.sigma_map fun _ ↦ U.map_injective,
      U.bijective_obj.2.sigma_map fun _ ↦ U.map_surjective⟩
  · rintro ⟨h, hb⟩
    refine ⟨⟨?_⟩, ⟨?_⟩, hb⟩
    · intro X Y
      have hinj : Function.Injective (Sigma.map U.obj (fun Y ↦ U.map (X := X) (Y := Y))) :=
        by rw [← star_eq_sigma_map]; exact (h.star_bijective X).1
      exact hinj.of_sigma_map Y
    · intro X Y f
      obtain ⟨⟨Z, g⟩, e⟩ := (h.star_bijective X).2 ⟨U.obj Y, f⟩
      obtain rfl := hb.1 (Sigma.mk.inj e).1
      exact ⟨g, eq_of_heq (Sigma.mk.inj e).2⟩

/-- Strict isomorphisms are exactly the right coverings bijective on objects. -/
theorem isIso_iff_isRightCovering_and_bijective_obj :
    U.IsIso ↔ U.IsRightCovering ∧ Function.Bijective U.obj := by
  rw [isRightCovering_iff_op]
  have hb : Function.Bijective U.op.obj ↔ Function.Bijective U.obj :=
    ⟨fun h ↦ equivToOpposite.symm.bijective.comp (h.comp equivToOpposite.bijective),
      fun h ↦ equivToOpposite.bijective.comp (h.comp equivToOpposite.symm.bijective)⟩
  rw [← hb, ← isIso_iff_isLeftCovering_and_bijective_obj]
  exact ⟨fun _ ↦ U.asIsomorphism.op.isIso_functor,
    fun _ ↦ U.op.asIsomorphism.unop.isIso_functor⟩

instance [U.IsIso] : U.IsLeftCovering :=
  (U.isIso_iff_isLeftCovering_and_bijective_obj.mp inferInstance).1

instance [U.IsIso] : U.IsRightCovering :=
  (U.isIso_iff_isRightCovering_and_bijective_obj.mp inferInstance).1

/-- A functor to a discrete category is a left covering iff its source is discrete. -/
theorem isLeftCovering_iff_isDiscrete [IsDiscrete C] :
    U.IsLeftCovering ↔ IsDiscrete E := by
  constructor
  · intro h
    have eq (X : E) (a b : Σ Y, X ⟶ Y) : a = b :=
      (h.star_bijective X).1 (Subsingleton.elim _ _)
    exact ⟨fun X Y ↦ ⟨fun f g ↦ eq_of_heq (Sigma.mk.inj (eq X ⟨Y, f⟩ ⟨Y, g⟩)).2⟩,
      fun {X Y} f ↦ (Sigma.mk.inj (eq X ⟨X, 𝟙 X⟩ ⟨Y, f⟩)).1⟩
  · intro h
    exact ⟨fun X ↦ ⟨fun _ _ _ ↦ Subsingleton.elim _ _,
      fun b ↦ ⟨⟨X, 𝟙 X⟩, Subsingleton.elim _ _⟩⟩⟩

/-- A functor to a discrete category is a right covering iff its source is discrete. -/
theorem isRightCovering_iff_isDiscrete [IsDiscrete C] :
    U.IsRightCovering ↔ IsDiscrete E := by
  rw [isRightCovering_iff_op, isLeftCovering_iff_isDiscrete]
  exact ⟨fun h ↦ ⟨fun X Y ↦ ⟨fun f g ↦ congrArg Quiver.Hom.unop (Subsingleton.elim f.op g.op)⟩,
    fun f ↦ congrArg unop (h.eq_of_hom f.op).symm⟩, fun _ ↦ inferInstance⟩

/-- The forgetful functor from pointed types to types is a left covering. -/
instance : (forget Pointed).IsLeftCovering where
  star_bijective X := by
    let lift (a : Σ Y, (forget Pointed).obj X ⟶ Y) : Σ Y, X ⟶ Y :=
      ⟨Pointed.of (a.2 X.point), ⟨fun x ↦ a.2 x, rfl⟩⟩
    apply Function.bijective_iff_has_inverse.mpr
    refine ⟨lift, ?_, fun _ ↦ rfl⟩
    rintro ⟨⟨Y, y⟩, ⟨f, hf⟩⟩
    -- Reduce the pointed type projections so that the target point can be substituted.
    change X → Y at f
    change f X.point = y at hf
    subst y
    rfl

end CategoryTheory.Functor
