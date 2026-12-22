/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Augment
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Truncation and augmentation of chain complexes

Mathlib's `ChainComplex.truncate` drops the term in degree `0` of an `ℕ`-indexed chain complex.
Iterating it `m` times drops the first `m` terms: the term in degree `k` of the result is the
term of the original complex in degree `k + m` (`ChainComplex.truncate_iterate_obj_X`).
Isomorphic complexes have isomorphic iterated truncations
(`ChainComplex.truncateIterateMapIso`), with the components of the original isomorphism
(`ChainComplex.truncateIterateMapIso_hom_f`).

Mathlib's `ChainComplex.augment` puts a map `f : K.X 0 ⟶ X` with `K.d 1 0 ≫ f = 0` below a
complex `K`, shifting `K` up by one degree. The augmented complex is exact in degree `0` exactly
when `f` is an epimorphism (`ChainComplex.augment_exactAt_zero_iff`), in degree `1` exactly when
`K.X 1 ⟶ K.X 0 ⟶ X` is exact (`ChainComplex.augment_exactAt_one_iff`), and in degree `n + 2`
exactly when `K` is exact in degree `n + 1` (`ChainComplex.augment_exactAt_add_two_iff`).
-/

public section

open CategoryTheory Limits

universe v u

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {ι : Type*} {c : ComplexShape ι}

/-- A component of a morphism of homological complexes, conjugated by `eqToHom`s, can be moved
along an equality of degrees `a = b`. -/
theorem eqToHom_comp_f_comp_eqToHom {K L : HomologicalComplex C c} (g : K ⟶ L) {a b : ι}
    (h : a = b) {A B : C} (p : A = K.X a) (q : L.X a = B) :
    eqToHom p ≫ g.f a ≫ eqToHom q =
      eqToHom (p.trans (congrArg K.X h)) ≫ g.f b ≫ eqToHom ((congrArg L.X h).symm.trans q) := by
  subst h; rfl

end HomologicalComplex

namespace ChainComplex

variable {C : Type u} [Category.{v} C]

section Truncate

variable [HasZeroMorphisms C]

/-- Dropping the first `m` terms of a chain complex puts its term in degree `k + m` in
degree `k`. -/
theorem truncate_iterate_obj_X (K : ChainComplex C ℕ) (m k : ℕ) :
    (truncate.obj^[m] K).X k = K.X (k + m) := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih => exact (ih (k + 1)).trans (congrArg K.X (by omega))

/-- Dropping the first `m` terms of isomorphic complexes gives isomorphic complexes. -/
def truncateIterateMapIso {K L : ChainComplex C ℕ} (e : K ≅ L) :
    ∀ m : ℕ, truncate.obj^[m] K ≅ truncate.obj^[m] L
  | 0 => e
  | m + 1 => truncate.mapIso (truncateIterateMapIso e m)

variable {K L : ChainComplex C ℕ} (e : K ≅ L)

/-- Dropping no terms of isomorphic complexes gives back the isomorphism. -/
@[simp]
theorem truncateIterateMapIso_zero : truncateIterateMapIso e 0 = e := by
  rw [truncateIterateMapIso]

/-- Dropping `m + 1` terms of isomorphic complexes truncates the isomorphism obtained by dropping
`m` terms. -/
theorem truncateIterateMapIso_succ (m : ℕ) :
    truncateIterateMapIso e (m + 1) = truncate.mapIso (truncateIterateMapIso e m) := by
  rw [truncateIterateMapIso]

/-- The component in degree `k` of `ChainComplex.truncateIterateMapIso e m` is the component of
`e` in degree `k + m`. -/
theorem truncateIterateMapIso_hom_f (m k : ℕ) :
    (truncateIterateMapIso e m).hom.f k =
      eqToHom (truncate_iterate_obj_X K m k) ≫ e.hom.f (k + m) ≫
        eqToHom (truncate_iterate_obj_X L m k).symm := by
  induction m generalizing k with
  | zero =>
    rw [truncateIterateMapIso_zero]
    -- `truncate.obj^[0] K` is `K` and `k + 0` is `k` by definition, so both `eqToHom`s are
    -- identities.
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  | succ m ih =>
    -- both sides are the component of `e.hom` in degree `k + 1 + m = k + (m + 1)`, conjugated by
    -- `eqToHom`s
    rw [truncateIterateMapIso_succ]
    exact (ih (k + 1)).trans (HomologicalComplex.eqToHom_comp_f_comp_eqToHom e.hom (by omega) _ _)

/-- The component in degree `k` of the inverse of `ChainComplex.truncateIterateMapIso e m` is
the component of the inverse of `e` in degree `k + m`. -/
theorem truncateIterateMapIso_inv_f (m k : ℕ) :
    (truncateIterateMapIso e m).inv.f k =
      eqToHom (truncate_iterate_obj_X L m k) ≫ e.inv.f (k + m) ≫
        eqToHom (truncate_iterate_obj_X K m k).symm := by
  induction m generalizing k with
  | zero =>
    rw [truncateIterateMapIso_zero]
    -- `truncate.obj^[0] K` is `K` and `k + 0` is `k` by definition, so both `eqToHom`s are
    -- identities.
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  | succ m ih =>
    -- both sides are the component of `e.inv` in degree `k + 1 + m = k + (m + 1)`, conjugated by
    -- `eqToHom`s
    rw [truncateIterateMapIso_succ]
    exact (ih (k + 1)).trans (HomologicalComplex.eqToHom_comp_f_comp_eqToHom e.inv (by omega) _ _)

end Truncate

/-! ### Exactness of an augmented complex -/

section Augment

section Preadditive

variable [Preadditive C] [HasZeroObject C] (K : ChainComplex C ℕ) {X : C} (f : K.X 0 ⟶ X)
  (w : K.d 1 0 ≫ f = 0)

/-- An augmented complex is exact in degree `0` exactly when the augmentation is an
epimorphism. -/
theorem augment_exactAt_zero_iff : (K.augment f w).ExactAt 0 ↔ Epi f :=
  -- the differential of `K.augment f w` out of degree `1` is `f` by definition
  (HomologicalComplex.exactAt_iff' _ 1 0 0 (by simp) (by simp)).trans
    (ShortComplex.exact_iff_epi _ ((K.augment f w).shape 0 0 (by simp)))

end Preadditive

variable [HasZeroMorphisms C] (K : ChainComplex C ℕ) {X : C} (f : K.X 0 ⟶ X)
  (w : K.d 1 0 ≫ f = 0)

/-- An augmented complex is exact in degree `1` exactly when the complex and the augmentation are
exact at the term of the complex in degree `0`. -/
theorem augment_exactAt_one_iff :
    (K.augment f w).ExactAt 1 ↔ (ShortComplex.mk (K.d 1 0) f w).Exact :=
  -- the terms and differentials of `K.augment f w` in degrees `2`, `1` and `0` are those of the
  -- right-hand side by definition
  HomologicalComplex.exactAt_iff' _ 2 1 0 (by simp) (by simp)

/-- An augmented complex is exact in degree `n + 2` exactly when the complex is exact in degree
`n + 1`. -/
theorem augment_exactAt_add_two_iff (n : ℕ) :
    (K.augment f w).ExactAt (n + 2) ↔ K.ExactAt (n + 1) :=
  -- above degree `1`, the terms and differentials of `K.augment f w` are those of `K`, shifted
  -- up by one degree, by definition
  (HomologicalComplex.exactAt_iff' _ (n + 3) (n + 2) (n + 1) (by simp) (by simp)).trans
    (HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp)).symm

end Augment

end ChainComplex
