/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.Monoidal
public import TauCeti.CategoryTheory.Monoidal.TensorPow.MonoidalFunctor
import TauCeti.CategoryTheory.Monoidal.EqToHom

/-!
# Tensor powers of the generating object of the Temperley–Lieb category

The object `of n` of the Temperley–Lieb category `TauCeti.TLCat R δ` is the `n`-th tensor power of
`of 1`, and the isomorphisms `tensorPowAddIso` between tensor powers of `of 1` are the transports
along equalities of objects. So a strong monoidal functor sends `of n` to the `n`-th tensor power of
its value on `of 1`, compatibly with the addition of numbers of points.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.TLCat

universe u

variable {R : Type u} [CommRing R] {δ : R}

/-- The `n`-th tensor power of `of 1` is `of n`. -/
@[simp]
theorem tensorPow_of_one (n : ℕ) : tensorPow (of 1 : TLCat R δ) n = of n := by
  induction n with
  | zero => rw [tensorPow_zero, tensorUnit_eq]
  | succ n ih => rw [tensorPow_succ, ih, tensorObj_of, Nat.add_comm]

/-- The multiplication of tensor powers of `of 1` is the transport along the equality of objects. -/
theorem tensorPowAddIso_of_one_hom (m n : ℕ) :
    (tensorPowAddIso (of 1 : TLCat R δ) m n).hom =
      eqToHom (by simp [tensorObj_of, Nat.add_comm]) := by
  induction m with
  | zero => rw [tensorPowAddIso_zero, leftUnitor_hom]
  | succ m ih =>
    rw [tensorPowAddIso_succ_hom, ih, associator_hom, whiskerLeft_eqToHom, eqToHom_trans]

variable {D : Type*} [Category* D] [MonoidalCategory D] (F : TLCat R δ ⥤ D) [F.Monoidal]

/-- A strong monoidal functor sends `of n` to the `n`-th tensor power of its value on `of 1`. -/
@[expose]
noncomputable def mapObjIso (n : ℕ) : F.obj (of n) ≅ tensorPow (F.obj (of 1)) n :=
  F.mapIso (eqToIso (tensorPow_of_one n).symm) ≪≫ F.mapTensorPowIso (of 1) n

theorem mapObjIso_hom (n : ℕ) :
    (mapObjIso F n).hom =
      F.map (eqToHom (tensorPow_of_one n).symm) ≫ (F.mapTensorPowIso (of 1) n).hom := (rfl)

theorem mapObjIso_inv (n : ℕ) :
    (mapObjIso F n).inv =
      (F.mapTensorPowIso (of 1) n).inv ≫ F.map (eqToHom (tensorPow_of_one n)) := (rfl)

/-- **The isomorphisms `mapObjIso` are compatible with the addition of numbers of points.** The
transport is along `m + n = n + m`, the order in which `tensorPowAddIso` adds its exponents. -/
theorem μ_comp_mapObjIso_hom (m n : ℕ) :
    Functor.LaxMonoidal.μ F (of m) (of n) ≫
        F.map (eqToHom (congrArg of (Nat.add_comm m n))) ≫ (mapObjIso F (n + m)).hom =
      ((mapObjIso F m).hom ⊗ₘ (mapObjIso F n).hom) ≫ (tensorPowAddIso (F.obj (of 1)) m n).hom := by
  have h := F.μ_comp_map_tensorPowAddIso_hom_comp_mapTensorPowIso_hom (of 1) m n
  rw [tensorPowAddIso_of_one_hom] at h
  simp only [mapObjIso_hom]
  rw [← tensorHom_comp_tensorHom, Category.assoc, ← h, Functor.LaxMonoidal.μ_natural_assoc]
  simp only [← F.map_comp_assoc, eqToHom_tensorHom_eqToHom, eqToHom_trans]

end TauCeti.TLCat
