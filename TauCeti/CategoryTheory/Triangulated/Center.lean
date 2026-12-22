/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Mathlib.RingTheory.Nilpotent.Basic
public import TauCeti.CategoryTheory.Center.Linear
public import TauCeti.CategoryTheory.Triangulated.ThickPower

/-!
# Objects on which a central element acts nilpotently

An element `z` of the centre `CatCenter C` of a preadditive category is a natural endomorphism of
the identity functor. It acts *nilpotently* on an object `X` if `(z ^ n).app X = 0` for some `n`
(`CategoryTheory.CatCenter.isNilpotentOn`). Since the centre is commutative, the elements acting
nilpotently on a fixed object are closed under addition and under multiplication by arbitrary
elements.

In a pretriangulated category these objects contain the zero objects and are closed under retracts
and extensions. If `z` commutes with the shift, that is, `z.app (X⟦a⟧) = (z.app X)⟦a⟧'`, they form a
triangulated subcategory closed under retracts. The cone `Z` of the action of `z` on an object `X`
is annihilated by `z ^ 2`. Conversely, if `z` acts nilpotently on `X`, then `X` lies in every
subcategory closed under retracts and fibres containing `Z`.

These are the triangulated facts behind Balmer's description of the thick tensor ideal generated
by the cone of an endomorphism of the unit of a tensor triangulated category, where `z` is the
action of that endomorphism on all objects.

## Main results

* `CategoryTheory.CatCenter.isNilpotentOn.add`: the elements acting nilpotently on an object are
  closed under addition.
* `CategoryTheory.CatCenter.isTriangulated_isNilpotentOn`: for `z` commuting with the shifts,
  the objects on which `z` acts nilpotently form a triangulated subcategory, which is also closed
  under retracts.
* `CategoryTheory.CatCenter.sq_app_eq_zero_of_distTriang`: `z ^ 2` annihilates the cone of the
  action of `z`.
* `CategoryTheory.ObjectProperty.prop_of_trW_of_isNilpotentOn`: an object on which `z` acts
  nilpotently is built from the cone of the action of `z` on it.

## References

* P. Balmer, *Spectra, spectra, spectra – tensor triangular spectra versus Zariski spectra of
  endomorphism rings*, Algebr. Geom. Topol. 10 (2010), Proposition 2.13 and Theorem 2.15.
-/

public section

namespace CategoryTheory

open Limits Pretriangulated ZeroObject

namespace CatCenter

section HasZeroMorphisms

variable {C : Type*} [Category* C] [HasZeroMorphisms C]

/-- The objects on which a central element `z` acts nilpotently: `(z ^ n).app X = 0` for some
natural number `n`. -/
def isNilpotentOn (z : CatCenter C) : ObjectProperty C :=
  fun X ↦ ∃ n : ℕ, (z ^ n).app X = 0

lemma isNilpotentOn_iff {z : CatCenter C} {X : C} :
    z.isNilpotentOn X ↔ ∃ n : ℕ, (z ^ n).app X = 0 := Iff.rfl

/-- Every central element acts nilpotently on a zero object. -/
lemma isNilpotentOn_of_isZero (z : CatCenter C) {X : C} (hX : IsZero X) : z.isNilpotentOn X :=
  ⟨0, hX.eq_of_src _ _⟩

/-- The objects on which a central element acts nilpotently are closed under retracts. -/
instance isStableUnderRetracts_isNilpotentOn (z : CatCenter C) :
    z.isNilpotentOn.IsStableUnderRetracts where
  of_retract {X Y} e := by
    rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [← Category.id_comp ((z ^ n).app X), ← e.retract, Category.assoc,
      (z ^ n).naturality e.r, hn, zero_comp, comp_zero]

end HasZeroMorphisms

section Preadditive

variable {C : Type*} [Category* C] [Preadditive C]

/-- A central element acts nilpotently on `X` exactly when its component at `X` is a nilpotent
element of the endomorphism ring of `X`. -/
lemma isNilpotentOn_iff_isNilpotent {z : CatCenter C} {X : C} :
    z.isNilpotentOn X ↔ IsNilpotent (End.of (z.app X)) := by
  have h (n : ℕ) : (End.of (z.app X)) ^ n = End.of ((z ^ n).app X) := by
    rw [← appAlgHom_asHom (R := ℤ), ← appAlgHom_asHom (R := ℤ), map_pow]
  simp only [isNilpotentOn_iff, IsNilpotent, h]
  exact exists_congr fun n ↦ ⟨fun h ↦ End.ext h, fun h ↦ congrArg End.asHom h⟩

/-- `CategoryTheory.CatCenter.isNilpotentOn_iff_isNilpotent`, read through the evaluation ring
homomorphism at `X`. -/
private lemma isNilpotentOn_iff_isNilpotent_appAlgHom {z : CatCenter C} {X : C} :
    z.isNilpotentOn X ↔ IsNilpotent (appAlgHom ℤ X z) := by
  rw [isNilpotentOn_iff_isNilpotent, ← appAlgHom_asHom (R := ℤ)]

/-- If `z` acts nilpotently on `X`, then so does every multiple `z * w`. -/
lemma isNilpotentOn.mul_right {z : CatCenter C} {X : C} (hz : z.isNilpotentOn X)
    (w : CatCenter C) : (z * w).isNilpotentOn X := by
  rw [isNilpotentOn_iff_isNilpotent_appAlgHom, map_mul] at *
  exact ((Commute.all z w).map (appAlgHom ℤ X)).isNilpotent_mul_right hz

/-- If `z` and `w` act nilpotently on `X`, then so does `z + w`. -/
lemma isNilpotentOn.add {z w : CatCenter C} {X : C} (hz : z.isNilpotentOn X)
    (hw : w.isNilpotentOn X) : (z + w).isNilpotentOn X := by
  rw [isNilpotentOn_iff_isNilpotent_appAlgHom, map_add] at *
  exact ((Commute.all z w).map (appAlgHom ℤ X)).isNilpotent_add hz hw

/-- A positive power of `z` acts nilpotently on `X` exactly when `z` does. -/
lemma isNilpotentOn_pow_iff {z : CatCenter C} {X : C} {n : ℕ} (hn : n ≠ 0) :
    (z ^ n).isNilpotentOn X ↔ z.isNilpotentOn X := by
  rw [isNilpotentOn_iff_isNilpotent_appAlgHom, isNilpotentOn_iff_isNilpotent_appAlgHom, map_pow]
  exact IsNilpotent.pow_iff_pos hn

end Preadditive

section Shift

variable {C : Type*} [Category* C] [HasShift C ℤ]

/-- A central element commuting with the shifts has the shifted component on a shifted object. -/
lemma app_shift (z : CatCenter C) [NatTrans.CommShift z.asHom ℤ] (X : C) (a : ℤ) :
    z.app (X⟦a⟧) = (z.app X)⟦a⟧' := by
  simpa using (NatTrans.shift_app_comm z.asHom a X).symm

/-- A central element commuting with the shifts has powers commuting with the shifts. -/
lemma pow_app_shift (z : CatCenter C) [NatTrans.CommShift z.asHom ℤ] (X : C) (a : ℤ) (n : ℕ) :
    (z ^ n).app (X⟦a⟧) = ((z ^ n).app X)⟦a⟧' := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_app, mul_app, ih, app_shift, Functor.map_comp]

end Shift

section Pretriangulated

variable {C : Type*} [Category* C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The objects on which a central element acts nilpotently are closed under extensions: if
`z ^ m` annihilates `T.obj₁` and `z ^ n` annihilates `T.obj₃`, then `z ^ (n + m)` annihilates
`T.obj₂`. -/
instance isTriangulatedClosed₂_isNilpotentOn (z : CatCenter C) :
    z.isNilpotentOn.IsTriangulatedClosed₂ :=
  .mk' fun T hT ⟨m, hm⟩ ⟨n, hn⟩ ↦ by
    obtain ⟨k, hk⟩ := Triangle.coyoneda_exact₂ T hT ((z ^ n).app T.obj₂) (by
      rw [← (z ^ n).naturality, hn, comp_zero])
    refine ⟨n + m, ?_⟩
    rw [pow_add, mul_app, hk, Category.assoc, (z ^ m).naturality, hm, zero_comp, comp_zero]

/-- For a central element commuting with the shifts, the objects on which it acts nilpotently
form a triangulated subcategory. It is closed under retracts by
`CategoryTheory.CatCenter.isStableUnderRetracts_isNilpotentOn`. -/
instance isTriangulated_isNilpotentOn (z : CatCenter C) [NatTrans.CommShift z.asHom ℤ] :
    z.isNilpotentOn.IsTriangulated where
  exists_zero := ⟨0, isZero_zero C, z.isNilpotentOn_of_isZero (isZero_zero C)⟩
  isStableUnderShiftBy a := ⟨fun X ⟨n, hn⟩ ↦ ⟨n, by
    rw [pow_app_shift, hn, Functor.map_zero]⟩⟩

/-- **The square of a central element annihilates the cone of its action** (Balmer 2010,
Proposition 2.13). Let `z` commute with the shifts, and let `X ⟶ X ⟶ Z ⟶ X⟦1⟧` be a
distinguished triangle whose first morphism is the action of `z` on `X`. Then `z ^ 2` acts as
zero on `Z`. -/
theorem sq_app_eq_zero_of_distTriang (z : CatCenter C) [NatTrans.CommShift z.asHom ℤ] {X Z : C}
    {g : X ⟶ Z} {h : Z ⟶ X⟦(1 : ℤ)⟧} (hT : Triangle.mk (z.app X) g h ∈ distTriang C) :
    (z ^ 2).app Z = 0 := by
  -- The action of `z` on `Z` vanishes after `h`, so it factors through `g`.
  obtain ⟨k, hk⟩ := Triangle.coyoneda_exact₃ _ hT (z.app Z) (by
    simpa [← z.naturality, ← app_shift] using comp_distTriang_mor_zero₃₁ _ hT)
  rw [pow_two, mul_app]
  nth_rw 1 [hk]
  rw [Triangle.mk_mor₂, Category.assoc, z.naturality g]
  simpa using k ≫= comp_distTriang_mor_zero₁₂ _ hT

/-- The cone of the action of `z` is an object on which `z` acts nilpotently. -/
theorem isNilpotentOn_of_distTriang (z : CatCenter C) [NatTrans.CommShift z.asHom ℤ] {X Z : C}
    {g : X ⟶ Z} {h : Z ⟶ X⟦(1 : ℤ)⟧} (hT : Triangle.mk (z.app X) g h ∈ distTriang C) :
    z.isNilpotentOn Z :=
  ⟨2, z.sq_app_eq_zero_of_distTriang hT⟩

end Pretriangulated

end CatCenter

namespace ObjectProperty

variable {C : Type*} [Category* C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **Objects are built from the cone of a nilpotent central action** (Balmer 2010, proof of
Theorem 2.15). Let `P` be closed under fibres and retracts, for example a thick
subcategory. If the action of a central element `z` on `X` has its cone in `P` and `z`
acts nilpotently on `X`, then `X` is in `P`. -/
theorem prop_of_trW_of_isNilpotentOn {P : ObjectProperty C} [P.IsTriangulatedClosed₁]
    [P.IsStableUnderRetracts] {z : CatCenter C} {X : C} (h : P.trW (z.app X))
    (hz : z.isNilpotentOn X) : P X := by
  obtain ⟨n, hn⟩ := hz
  have : P.Nonempty := by
    obtain ⟨Z, _, _, _, hZ⟩ := h
    exact ⟨Z, hZ⟩
  refine (P.prop_iff_exists_factorsThrough_pow (f := CatCenter.appAlgHom ℤ X z)
    (by rwa [CatCenter.appAlgHom_asHom])).2 ⟨n, ?_⟩
  rw [← map_pow, CatCenter.appAlgHom_asHom, hn]
  exact FactorsThrough.zero P X X

end ObjectProperty

end CategoryTheory
