/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import Mathlib.CategoryTheory.Shift.CommShift
public import Mathlib.RingTheory.Nilpotent.Basic
public import TauCeti.CategoryTheory.Center.Linear

/-!
# Objects on which a central element acts nilpotently

An element `z` of the centre `CatCenter C` of a preadditive category is a natural endomorphism of
the identity functor. It acts *nilpotently* on an object `X` if `(z ^ n).app X = 0` for some `n`
(`CategoryTheory.CatCenter.isNilpotentOn`). These objects contain the zero objects and are closed
under retracts. Since the centre is commutative, the elements acting nilpotently on a fixed object
are closed under addition and under multiplication by arbitrary elements.

If `z` commutes with the shift, its components on shifted objects are the shifted components:
`z.app (X⟦a⟧) = (z.app X)⟦a⟧'`, and likewise for the powers of `z`.

## Main results

* `CategoryTheory.CatCenter.isNilpotentOn_iff_isNilpotent`: `z` acts nilpotently on `X` exactly
  when its component at `X` is a nilpotent endomorphism.
* `CategoryTheory.CatCenter.isNilpotentOn.add`: the elements acting nilpotently on an object are
  closed under addition.
* `CategoryTheory.CatCenter.pow_app_shift`: the powers of a central element commuting with the
  shifts commute with the shifts.

## References

* P. Balmer, *Spectra, spectra, spectra – tensor triangular spectra versus Zariski spectra of
  endomorphism rings*, Algebr. Geom. Topol. 10 (2010), Theorem 2.15.
-/

public section

namespace CategoryTheory

open Limits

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

/-- A central element acts nilpotently on `X` exactly when its image under the evaluation ring
homomorphism at `X` is nilpotent. -/
private lemma isNilpotentOn_iff_isNilpotent_appAlgHom {z : CatCenter C} {X : C} :
    z.isNilpotentOn X ↔ IsNilpotent (appAlgHom ℤ X z) := by
  simp only [isNilpotentOn_iff, IsNilpotent, End.ext_iff, ← map_pow, appAlgHom_asHom,
    End.zero_asHom]

/-- A central element acts nilpotently on `X` exactly when its component at `X` is a nilpotent
element of the endomorphism ring of `X`. -/
lemma isNilpotentOn_iff_isNilpotent {z : CatCenter C} {X : C} :
    z.isNilpotentOn X ↔ IsNilpotent (End.of (z.app X)) := by
  have h : appAlgHom ℤ X z = End.of (z.app X) := End.ext (by simp)
  rw [isNilpotentOn_iff_isNilpotent_appAlgHom, h]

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

end CatCenter

end CategoryTheory
