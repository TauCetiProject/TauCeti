/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.CategoryTheory.Linear.ShiftClosure.Functor
public import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# Homogeneous coefficients as shifted natural transformations

Suppose the full morphism modules of a graded category are linear over a graded
commutative algebra `A`. A homogeneous coefficient `a` of degree `d` gives a natural
transformation from the identity of the formal shift closure to its native shift by `d`.
Its component is the map `X → X{-d}` with underlying morphism `a • 𝟙 X`.

`coefficientAction` is linear on each coefficient piece. Its components multiply by
native shifted composition, commute with all homogeneous morphisms without signs,
and commute with shifts and linear graded functors. Composition on either side of
a homogeneous morphism recovers the original coefficient action on the full hom
module. Thus passage to degree-zero morphisms with formal shifts retains coefficients
of nonzero degree.

This is the unsigned internal grading convention: the centrality formula has no
Koszul sign, even for odd coefficients and odd morphisms.
-/

public section

namespace TauCeti.GradedShiftClosure

open CategoryTheory

universe v u w wA

variable {k : Type w} [CommRing k] {A : Type wA} [CommRing A] [Algebra k A]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [Linear A C]
  (G : HomGrading k C) (𝒜 : ℤ → Submodule k A)
  [∀ X Y : C, IsScalarTower k A (X ⟶ Y)]
  [∀ X Y : C, SetLike.GradedSMul 𝒜 (G.hom X Y).piece]

/-- A homogeneous coefficient acts naturally as a map into the opposite internal shift.
The degree-`d` piece acts by maps `X → X{-d}`, or `X → X⟦d⟧` in native notation. -/
def coefficientAction (d : ℤ) :
    𝒜 d →ₗ[k] (𝟭 (GradedShiftClosure G) ⟶
      CategoryTheory.shiftFunctor (GradedShiftClosure G) d) where
  toFun a :=
    { app X := (shiftedHomEquiv G X X d).symm ⟨(a : A) • 𝟙 X.obj, by
        rw [homGrading_piece]
        simpa only [add_sub_cancel_right, add_zero, vadd_eq_add] using
          SetLike.GradedSMul.smul_mem (A := 𝒜) a.property (G.id_mem X.obj)⟩
      naturality {X Y} f := by
        apply Subtype.ext
        simp only [Functor.id_map, val_comp, shiftedHomEquiv_symm_apply_val,
          nativeShiftFunctor_map_val]
        simp }
  map_add' a b := by
    ext X
    apply Subtype.ext
    dsimp
    simp [add_smul]
  map_smul' r a := by
    ext X
    apply Subtype.ext
    dsimp
    simp [smul_assoc]

/-- The action component is scalar multiplication of the original identity. -/
@[simp] theorem coefficientAction_app_val {d : ℤ} (a : 𝒜 d) (X : GradedShiftClosure G) :
    ((coefficientAction G 𝒜 d a).app X).val = (a : A) • 𝟙 X.obj := by
  simp only [coefficientAction, LinearMap.coe_mk, AddHom.coe_mk,
    shiftedHomEquiv_symm_apply_val]

/-- The coefficient action is uniquely determined by its underlying scalar identities. -/
theorem eq_coefficientAction_iff {d : ℤ} (a : 𝒜 d)
    (α : 𝟭 (GradedShiftClosure G) ⟶ CategoryTheory.shiftFunctor (GradedShiftClosure G) d) :
    α = coefficientAction G 𝒜 d a ↔
      ∀ X, (α.app X).val = (a : A) • 𝟙 X.obj := by
  constructor
  · rintro rfl
    exact coefficientAction_app_val G 𝒜 a
  · intro h
    ext X
    apply Subtype.ext
    simpa only [coefficientAction_app_val] using h X

/-- Homogeneous coefficients commute with every homogeneous morphism, unsigned. -/
theorem coefficientAction_central {d e : ℤ} (a : 𝒜 d)
    {X Y : GradedShiftClosure G} (f : ShiftedHom X Y e) :
    ShiftedHom.comp ((coefficientAction G 𝒜 d a).app X) f (add_comm e d) =
      f.comp ((coefficientAction G 𝒜 d a).app Y) rfl := by
  apply Subtype.ext
  simp only [shiftedHom_comp_val, coefficientAction_app_val, Linear.smul_comp,
    Linear.comp_smul]
  exact congrArg ((a : A) • ·)
    ((Category.id_comp f.val).trans (Category.comp_id f.val).symm)

/-- Shifting a coefficient map does not change its scalar identity. The equality
includes the canonical comparison between the two orders of applying shifts. -/
theorem coefficientAction_shift {d : ℤ} (a : 𝒜 d) (X : GradedShiftClosure G) (n : ℤ) :
    (shiftFunctor G n).map ((coefficientAction G 𝒜 d a).app X) ≫
        eqToHom (by
          simp only [shiftFunctor_eq, shiftFunctor_obj, shiftObj]
          congr 1
          omega) =
      (coefficientAction G 𝒜 d a).app ((shiftFunctor G n).obj X) := by
  apply Subtype.ext
  simp only [val_comp, shiftFunctor_map_val, coefficientAction_app_val, val_eqToHom]
  exact Category.comp_id ((a : A) • 𝟙 X.obj)

section GradedAlgebra

variable [GradedAlgebra 𝒜]

/-- The unit coefficient acts as the canonical map into the zero shift. -/
@[simp] theorem coefficientAction_one (X : GradedShiftClosure G) :
    (coefficientAction G 𝒜 0 ⟨1, SetLike.one_mem_graded 𝒜⟩).app X =
      (shiftFunctorZeroIso G).inv.app X := by
  apply Subtype.ext
  simp

/-- Multiplication of homogeneous coefficients is native shifted composition.
The comparison in `ShiftedHom.comp` accounts for addition of the shifts. -/
theorem coefficientAction_mul {d e : ℤ} (a : 𝒜 d) (b : 𝒜 e)
    (X : GradedShiftClosure G) :
    (coefficientAction G 𝒜 (d + e)
      ⟨(a : A) * (b : A), SetLike.mul_mem_graded a.property b.property⟩).app X =
        ShiftedHom.comp ((coefficientAction G 𝒜 d a).app X)
          ((coefficientAction G 𝒜 e b).app X) (add_comm e d) := by
  apply Subtype.ext
  simp only [shiftedHom_comp_val, coefficientAction_app_val, Linear.smul_comp]
  exact (mul_smul (a : A) (b : A) (𝟙 X.obj)).trans
    (congrArg ((a : A) • ·) (Category.id_comp ((b : A) • 𝟙 X.obj))).symm

end GradedAlgebra

section Functor

universe v' u'

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [Linear A D]
  [∀ X Y : D, IsScalarTower k A (X ⟶ Y)]
  (F : C ⥤ D) [F.Linear A]
  (H : HomGrading k D)
  [∀ X Y : D, SetLike.GradedSMul 𝒜 (H.hom X Y).piece]
  (hF : ∀ {X Y : C} {p : ℤ} {f : X ⟶ Y},
    f ∈ (G.hom X Y).piece p → F.map f ∈ (H.hom (F.obj X) (F.obj Y)).piece p)

/-- A linear graded functor preserves the shifted coefficient maps, using the
object comparison that commutes its formal-shift extension with shifts. -/
theorem map_coefficientAction {d : ℤ} (a : 𝒜 d) (X : GradedShiftClosure G) :
    (F.mapGradedShiftClosure G H hF).map ((coefficientAction G 𝒜 d a).app X) =
      (coefficientAction H 𝒜 d a).app ((F.mapGradedShiftClosure G H hF).obj X) := by
  apply Subtype.ext
  simp only [Functor.mapGradedShiftClosure_map_val, coefficientAction_app_val,
    Functor.map_smul]
  exact congrArg ((a : A) • ·) (F.map_id X.obj)

end Functor

end TauCeti.GradedShiftClosure
