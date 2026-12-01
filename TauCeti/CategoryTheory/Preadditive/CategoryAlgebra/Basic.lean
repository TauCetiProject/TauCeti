/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.LinearAlgebra.DFinsupp

import Mathlib.Algebra.Ring.Associator
import Mathlib.Data.DFinsupp.Small

/-!
# Category algebras

A preadditive category gives a nonunital ring of finitely supported morphism matrices.
Multiplication composes entries in diagrammatic order. A linear structure over a semiring
gives an entrywise module structure. If there are finitely many objects, the matrix of
identity morphisms on the diagonal is a unit, and a linear structure over a commutative
semiring makes the ring an algebra over that semiring.

See Harada, *Perfect categories I*, pp. 338–339, for the finite-support construction and
Mitchell, *Rings with several objects*, §7, p. 33, for the finite-object ring.
The multiplication adapts the bilinear extension of composition on single entries from
Haruhisa Enomoto's [Tau Ceti PR #47945](https://github.com/TauCetiProject/TauCeti/pull/47945).
It extends `Preadditive.compHom` in both arguments using `DFinsupp.sumAddHom`.
Associativity compares `AddMonoidHom.mulLeft₃` and `AddMonoidHom.mulRight₃` on single entries.

Product entries are computed without a finite object type by `mul_apply_eq_sum_of_notMem`,
which sums over any finite set of intermediate objects containing the nonzero composite terms,
and by `mul_apply_eq_sum_support_image`, which sums over the targets of the supported entries
of the left factor. For a finite object type, `mul_apply` sums over all objects.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

namespace TauCeti

universe u v w

/-- The direct sum of the morphism groups of a preadditive category, with diagrammatic
matrix multiplication. The representation is exposed for compilation of the inherited
additive and function-like operations. -/
@[expose] def CategoryAlgebra (C : Type u) [Category.{v} C] [Preadditive C] : Type (max u v) :=
  Π₀ p : C × C, p.1 ⟶ p.2

namespace CategoryAlgebra

variable {C : Type u} [Category.{v} C] [Preadditive C]

instance : DFunLike (CategoryAlgebra C) (C × C) (fun p ↦ p.1 ⟶ p.2) :=
  inferInstanceAs (DFunLike (Π₀ p : C × C, p.1 ⟶ p.2) _ _)

instance : AddCommGroup (CategoryAlgebra C) :=
  inferInstanceAs (AddCommGroup (Π₀ p : C × C, p.1 ⟶ p.2))

/-- The category algebra is small in any universe in which both objects and morphisms
are small. -/
instance [Small.{w} C] [LocallySmall.{w} C] : Small.{w} (CategoryAlgebra C) := by
  let (p : C × C) : Small.{w} (p.1 ⟶ p.2) := inferInstance
  exact inferInstanceAs (Small.{w} (Π₀ p : C × C, p.1 ⟶ p.2))

/-- Two matrices are equal if all their entries are equal. -/
@[ext]
theorem ext {a b : CategoryAlgebra C} (h : ∀ p, a p = b p) : a = b :=
  DFunLike.ext a b h

/-- Evaluation at an entry is additive. -/
def evalAddHom (X Y : C) : CategoryAlgebra C →+ (X ⟶ Y) :=
  DFinsupp.evalAddMonoidHom (X, Y)

@[simp]
theorem evalAddHom_apply (X Y : C) (a : CategoryAlgebra C) :
    evalAddHom X Y a = a (X, Y) := (rfl)

@[simp]
theorem sum_apply {ι : Type*} (s : Finset ι) (a : ι → CategoryAlgebra C) (p : C × C) :
    (∑ i ∈ s, a i) p = ∑ i ∈ s, a i p := by
  simpa only [evalAddHom_apply] using map_sum (evalAddHom p.1 p.2) a s

@[simp]
theorem zero_apply (p : C × C) : (0 : CategoryAlgebra C) p = 0 := by
  simpa only [evalAddHom_apply] using (evalAddHom p.1 p.2).map_zero

@[simp]
theorem add_apply (a b : CategoryAlgebra C) (p : C × C) : (a + b) p = a p + b p := by
  simpa only [evalAddHom_apply] using (evalAddHom p.1 p.2).map_add a b

@[simp]
theorem neg_apply (a : CategoryAlgebra C) (p : C × C) : (-a) p = -a p := by
  simpa only [evalAddHom_apply] using (evalAddHom p.1 p.2).map_neg a

@[simp]
theorem sub_apply (a b : CategoryAlgebra C) (p : C × C) : (a - b) p = a p - b p := by
  simpa only [evalAddHom_apply] using (evalAddHom p.1 p.2).map_sub a b

@[simp]
theorem nsmul_apply (n : ℕ) (a : CategoryAlgebra C) (p : C × C) :
    (n • a) p = n • a p := by
  simpa only [evalAddHom_apply] using (evalAddHom p.1 p.2).map_nsmul n a

@[simp]
theorem zsmul_apply (n : ℤ) (a : CategoryAlgebra C) (p : C × C) :
    (n • a) p = n • a p := by
  simpa only [evalAddHom_apply] using (evalAddHom p.1 p.2).map_zsmul n a

/-- Insert a morphism into one entry of a matrix. -/
noncomputable def single (p : C × C) (f : p.1 ⟶ p.2) : CategoryAlgebra C := by
  classical
  exact DFinsupp.single p f

/-- Insertion into a fixed entry is additive. -/
noncomputable def singleAddHom (X Y : C) : (X ⟶ Y) →+ CategoryAlgebra C := by
  classical
  exact DFinsupp.singleAddHom (fun q : C × C ↦ q.1 ⟶ q.2) (X, Y)

@[simp]
theorem singleAddHom_apply (X Y : C) (f : X ⟶ Y) :
    singleAddHom X Y f = single (X, Y) f := (rfl)

@[simp]
theorem single_zero (p : C × C) : single p 0 = 0 := by
  simpa only [singleAddHom_apply] using (singleAddHom p.1 p.2).map_zero

@[simp]
theorem single_add (p : C × C) (f g : p.1 ⟶ p.2) :
    single p (f + g) = single p f + single p g := by
  simpa only [singleAddHom_apply] using (singleAddHom p.1 p.2).map_add f g

@[simp]
theorem single_neg (p : C × C) (f : p.1 ⟶ p.2) : single p (-f) = -single p f := by
  simpa only [singleAddHom_apply] using (singleAddHom p.1 p.2).map_neg f

@[simp]
theorem single_sub (p : C × C) (f g : p.1 ⟶ p.2) :
    single p (f - g) = single p f - single p g := by
  simpa only [singleAddHom_apply] using (singleAddHom p.1 p.2).map_sub f g

-- Prefer the intrinsic group actions when the semiring action also matches.
@[simp high]
theorem single_nsmul (p : C × C) (n : ℕ) (f : p.1 ⟶ p.2) :
    single p (n • f) = n • single p f := by
  simpa only [singleAddHom_apply] using (singleAddHom p.1 p.2).map_nsmul n f

@[simp high]
theorem single_zsmul (p : C × C) (n : ℤ) (f : p.1 ⟶ p.2) :
    single p (n • f) = n • single p f := by
  simpa only [singleAddHom_apply] using (singleAddHom p.1 p.2).map_zsmul n f

@[simp]
theorem single_apply_same (p : C × C) (f : p.1 ⟶ p.2) : single p f p = f := by
  classical
  exact DFinsupp.single_eq_same (β := fun q : C × C ↦ q.1 ⟶ q.2)

@[simp]
theorem single_apply_of_ne {p q : C × C} (h : q ≠ p) (f : p.1 ⟶ p.2) :
    single p f q = 0 := by
  classical
  exact DFinsupp.single_eq_of_ne (β := fun q : C × C ↦ q.1 ⟶ q.2) h

/-- An additive map out of the category algebra is determined by its values on single entries. -/
@[ext]
theorem addHom_ext {M : Type*} [AddZeroClass M] {f g : CategoryAlgebra C →+ M}
    (h : ∀ p a, f (single p a) = g (single p a)) : f = g := by
  classical
  exact DFinsupp.addHom_ext h

/-- Extend a family of additive maps on morphism groups to an additive map on matrices. -/
noncomputable def sumAddHom {M : Type*} [AddCommMonoid M]
    (f : ∀ p : C × C, (p.1 ⟶ p.2) →+ M) : CategoryAlgebra C →+ M := by
  classical
  exact DFinsupp.sumAddHom f

@[simp]
theorem sumAddHom_single {M : Type*} [AddCommMonoid M]
    (f : ∀ p : C × C, (p.1 ⟶ p.2) →+ M) (p : C × C) (a : p.1 ⟶ p.2) :
    sumAddHom f (single p a) = f p a := by
  classical
  exact DFinsupp.sumAddHom_single f p a

private noncomputable def mulEntry (p q : C × C) :
    (p.1 ⟶ p.2) →+ (q.1 ⟶ q.2) →+ CategoryAlgebra C := by
  classical
  exact if h : p.2 = q.1 then
    (AddMonoidHom.compr₂ compHom (singleAddHom p.1 q.2)).comp (rightComp _ (eqToHom h))
  else 0

/-- Composition with a fixed left factor applies by definition; Mathlib states no
application lemma for `Preadditive.leftComp`. -/
private theorem leftComp_apply {X Y : C} (Z : C) (f : X ⟶ Y) (g : Y ⟶ Z) :
    leftComp Z f g = f ≫ g := (rfl)

/-- Composition with a fixed right factor applies by definition; Mathlib states no
application lemma for `Preadditive.rightComp`. -/
private theorem rightComp_apply (X : C) {Y Z : C} (g : Y ⟶ Z) (f : X ⟶ Y) :
    rightComp X g f = f ≫ g := (rfl)

/-- Bundled composition applies by definition; Mathlib states no application lemma for
`Preadditive.compHom`. -/
private theorem compHom_apply {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    compHom f g = f ≫ g := (rfl)

/-- On composable positions, the entry product inserts the composite. -/
private theorem mulEntry_same {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    mulEntry (X, Y) (Y, Z) f g = single (X, Z) (f ≫ g) := by
  rw [mulEntry, dite_eq_left rfl]
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.compr₂_apply, rightComp_apply, eqToHom_refl,
    Category.comp_id, compHom_apply, singleAddHom_apply]

private noncomputable def mulHom : CategoryAlgebra C →+ CategoryAlgebra C →+ CategoryAlgebra C :=
  sumAddHom fun p ↦
    { toFun := fun f ↦ sumAddHom fun q ↦ mulEntry p q f
      map_zero' := addHom_ext fun q g ↦ by simp
      map_add' := fun f f' ↦ addHom_ext fun q g ↦ by simp }

/-- Diagrammatic matrix multiplication composes the entry from `X` to `Y` in the left
factor with the entry from `Y` to `Z` in the right factor and sums over `Y`.
See `mul_apply_eq_sum_of_notMem` for the entry formula. -/
@[no_expose] noncomputable instance : Mul (CategoryAlgebra C) := ⟨fun a b ↦ mulHom a b⟩

private theorem mul_def (a b : CategoryAlgebra C) : a * b = mulHom a b := (rfl)

noncomputable instance : NonUnitalNonAssocRing (CategoryAlgebra C) where
  __ := (inferInstance : AddCommGroup (CategoryAlgebra C))
  __ := (inferInstance : Mul (CategoryAlgebra C))
  zero_mul a := by simp only [mul_def, map_zero, AddMonoidHom.zero_apply]
  mul_zero a := by simp only [mul_def, map_zero]
  left_distrib a b c := by simp only [mul_def, map_add]
  right_distrib a b c := by simp only [mul_def, map_add, AddMonoidHom.add_apply]

private theorem single_mul_single_eq (p q : C × C) (f : p.1 ⟶ p.2) (g : q.1 ⟶ q.2) :
    single p f * single q g = mulEntry p q f g := by
  rw [mul_def, mulHom, sumAddHom_single]
  exact sumAddHom_single (fun q ↦ mulEntry p q f) q g

/-- Single entries at composable positions multiply by composing the morphisms. -/
@[simp]
theorem single_mul_single_same {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    single (X, Y) f * single (Y, Z) g = single (X, Z) (f ≫ g) := by
  rw [single_mul_single_eq, mulEntry_same]

/-- Single entries at noncomposable positions multiply to zero. -/
@[simp]
theorem single_mul_single_of_ne {X Y Z W : C} (h : Y ≠ Z) (f : X ⟶ Y) (g : Z ⟶ W) :
    single (X, Y) f * single (Z, W) g = 0 := by
  rw [single_mul_single_eq]
  simp [mulEntry, h]

private theorem single_mul_assoc {X Y Z W U V : C} (f : X ⟶ Y) (g : Z ⟶ W) (h : U ⟶ V) :
    single (X, Y) f * single (Z, W) g * single (U, V) h =
      single (X, Y) f * (single (Z, W) g * single (U, V) h) := by
  by_cases h₁ : Y = Z
  · subst Z
    by_cases h₂ : W = U
    · subst U
      simp only [single_mul_single_same, Category.assoc]
    · simp only [single_mul_single_same, single_mul_single_of_ne h₂, mul_zero]
  · by_cases h₂ : W = U
    · subst U
      simp only [single_mul_single_same, single_mul_single_of_ne h₁, zero_mul]
    · simp only [single_mul_single_of_ne h₁, single_mul_single_of_ne h₂, zero_mul, mul_zero]

noncomputable instance : NonUnitalRing (CategoryAlgebra C) where
  __ := (inferInstance : NonUnitalNonAssocRing (CategoryAlgebra C))
  mul_assoc := by
    suffices AddMonoidHom.mulLeft₃ (R := CategoryAlgebra C) = AddMonoidHom.mulRight₃ from
      (AddMonoidHom.mulLeft₃_eq_mulRight₃_iff_associative.mp this).assoc
    apply addHom_ext
    rintro ⟨X, Y⟩ f
    apply addHom_ext
    rintro ⟨Z, W⟩ g
    apply addHom_ext
    rintro ⟨U, V⟩ h
    simpa only [AddMonoidHom.mulLeft₃_apply, AddMonoidHom.mulRight₃_apply] using
      single_mul_assoc f g h

/-- Left multiplication by a single entry composes with the row at its target. -/
@[simp]
theorem single_mul_apply_same {X Y Z : C} (f : X ⟶ Y) (b : CategoryAlgebra C) :
    (single (X, Y) f * b) (X, Z) = f ≫ b (Y, Z) := by
  let lhs := (evalAddHom X Z).comp (AddMonoidHom.mulLeft (single (X, Y) f))
  let rhs := (leftComp Z f).comp (evalAddHom Y Z)
  have h : lhs = rhs := by
    apply addHom_ext
    rintro ⟨U, V⟩ g
    simp only [lhs, rhs, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft, evalAddHom_apply,
      leftComp_apply]
    by_cases hYU : Y = U
    · subst U
      by_cases hZV : Z = V
      · subst V
        simp
      · have hn {W : C} : (W, Z) ≠ (W, V) := fun h ↦ hZV (congrArg Prod.snd h)
        simp [hn]
    · have hn : (Y, Z) ≠ (U, V) := fun h ↦ hYU (congrArg Prod.fst h)
      simp [hYU, hn]
  simpa only [lhs, rhs, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft, evalAddHom_apply,
    leftComp_apply] using DFunLike.congr_fun h b

/-- Left multiplication by a single entry vanishes outside its source row. -/
@[simp]
theorem single_mul_apply_of_ne {X Y W Z : C} (h : W ≠ X) (f : X ⟶ Y) (b : CategoryAlgebra C) :
    (single (X, Y) f * b) (W, Z) = 0 := by
  let lhs := (evalAddHom W Z).comp (AddMonoidHom.mulLeft (single (X, Y) f))
  have he : lhs = 0 := by
    apply addHom_ext
    rintro ⟨U, V⟩ g
    simp only [lhs, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft, evalAddHom_apply,
      AddMonoidHom.zero_apply]
    by_cases hYU : Y = U
    · subst U
      have hn : (W, Z) ≠ (X, V) := fun e ↦ h (congrArg Prod.fst e)
      simp [hn]
    · simp [hYU]
  simpa only [lhs, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft, evalAddHom_apply,
    AddMonoidHom.zero_apply] using DFunLike.congr_fun he b

/-- The finite set of positions with nonzero entries. -/
noncomputable def support (a : CategoryAlgebra C) : Finset (C × C) := by
  classical
  exact DFinsupp.support a

@[simp]
theorem mem_support_iff {a : CategoryAlgebra C} {p : C × C} : p ∈ a.support ↔ a p ≠ 0 := by
  classical
  exact DFinsupp.mem_support_iff

/-- A matrix is the sum of its nonzero entries. -/
theorem sum_single_support (a : CategoryAlgebra C) : ∑ p ∈ a.support, single p (a p) = a := by
  classical
  exact DFinsupp.sum_single (f := a)

/-- The extension of a family of additive maps sums their values on the supported entries. -/
theorem sumAddHom_apply {M : Type*} [AddCommMonoid M]
    (f : ∀ p : C × C, (p.1 ⟶ p.2) →+ M) (a : CategoryAlgebra C) :
    sumAddHom f a = ∑ p ∈ a.support, f p (a p) := by
  classical
  exact DFinsupp.sumAddHom_apply f a

/-- Each entry of the product is the sum along any finite set containing all its
nonzero composite terms. -/
theorem mul_apply_eq_sum_of_notMem (a b : CategoryAlgebra C) (X Z : C) (s : Finset C)
    (hs : ∀ Y ∉ s, a (X, Y) ≫ b (Y, Z) = 0) :
    (a * b) (X, Z) = ∑ Y ∈ s, a (X, Y) ≫ b (Y, Z) := by
  classical
  conv_lhs => rw [← sum_single_support a]
  rw [Finset.sum_mul, ← evalAddHom_apply, map_sum]
  have hrow : (∑ p ∈ s.map (Function.Embedding.sectR X C), a (X, p.2) ≫ b (p.2, Z)) =
      ∑ Y ∈ s, a (X, Y) ≫ b (Y, Z) := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun Y _ ↦ by rw [Function.Embedding.sectR_apply]
  rw [← hrow]
  refine Finset.sum_congr_of_eq_on_inter ?_ ?_ ?_
  · rintro ⟨U, Y⟩ _ hout
    by_cases h : X = U
    · subst U
      rw [evalAddHom_apply, single_mul_apply_same]
      exact hs Y (fun hy ↦ hout (Finset.mem_map.mpr ⟨Y, hy, Function.Embedding.sectR_apply ..⟩))
    · rw [evalAddHom_apply, single_mul_apply_of_ne h]
  · rintro p hp hout
    obtain ⟨Y, _, rfl⟩ := Finset.mem_map.mp hp
    rw [Function.Embedding.sectR_apply] at hout ⊢
    have hy : a (X, Y) = 0 := not_ne_iff.mp (mt mem_support_iff.mpr hout)
    rw [hy, zero_comp]
  · rintro p _ hp
    obtain ⟨Y, _, rfl⟩ := Finset.mem_map.mp hp
    rw [Function.Embedding.sectR_apply, evalAddHom_apply, single_mul_apply_same]

open scoped Classical in
/-- A product entry is the sum over the targets of the supported entries of the left factor. -/
theorem mul_apply_eq_sum_support_image (a b : CategoryAlgebra C) (X Z : C) :
    (a * b) (X, Z) = ∑ Y ∈ a.support.image Prod.snd, a (X, Y) ≫ b (Y, Z) := by
  apply mul_apply_eq_sum_of_notMem
  intro Y hY
  have h : (X, Y) ∉ a.support := fun hp ↦ hY (Finset.mem_image.mpr ⟨(X, Y), hp, rfl⟩)
  rw [not_ne_iff.mp (mt mem_support_iff.mpr h), zero_comp]

/-- Product entries for a category with a finite object type. -/
theorem mul_apply [Fintype C] (a b : CategoryAlgebra C) (X Z : C) :
    (a * b) (X, Z) = ∑ Y : C, a (X, Y) ≫ b (Y, Z) :=
  mul_apply_eq_sum_of_notMem a b X Z Finset.univ (by simp)

/-- Right multiplication by a single entry composes with the column at its source. -/
@[simp]
theorem mul_single_apply_same {X Y Z : C} (a : CategoryAlgebra C) (f : Y ⟶ Z) :
    (a * single (Y, Z) f) (X, Z) = a (X, Y) ≫ f := by
  rw [mul_apply_eq_sum_of_notMem _ _ _ _ {Y}]
  · simp
  · intro U hU
    have h : (U, Z) ≠ (Y, Z) := fun e ↦ hU (Finset.mem_singleton.mpr (congrArg Prod.fst e))
    simp [h]

/-- Right multiplication by a single entry vanishes outside its target column. -/
@[simp]
theorem mul_single_apply_of_ne {X Y Z W : C} (h : W ≠ Z) (a : CategoryAlgebra C) (f : Y ⟶ Z) :
    (a * single (Y, Z) f) (X, W) = 0 := by
  rw [mul_apply_eq_sum_of_notMem _ _ _ _ ∅]
  · simp
  · intro U _
    have hn : (U, W) ≠ (Y, Z) := fun e ↦ h (congrArg Prod.snd e)
    simp [hn]

/-- Multiplying by single entries on both sides keeps one entry, composed with both
morphisms. With identity morphisms on diagonal positions, it cuts out the entry at `(X, Y)`. -/
@[simp]
theorem single_mul_mul_single {W X Y Z : C} (f : W ⟶ X) (a : CategoryAlgebra C) (g : Y ⟶ Z) :
    single (W, X) f * a * single (Y, Z) g = single (W, Z) (f ≫ a (X, Y) ≫ g) := by
  ext ⟨U, V⟩
  by_cases hV : V = Z
  · subst V
    rw [mul_single_apply_same]
    by_cases hU : U = W
    · subst U
      rw [single_mul_apply_same, single_apply_same, Category.assoc]
    · rw [single_mul_apply_of_ne hU, zero_comp,
        single_apply_of_ne (fun e ↦ hU (congrArg Prod.fst e))]
  · rw [mul_single_apply_of_ne hV, single_apply_of_ne (fun e ↦ hV (congrArg Prod.snd e))]

section Finite

variable [Finite C]

private noncomputable def diagonalIdentity : CategoryAlgebra C :=
  letI := Fintype.ofFinite C
  ∑ X : C, single (X, X) (𝟙 X)

private theorem diagonalIdentity_eq_sum [Fintype C] :
    (diagonalIdentity : CategoryAlgebra C) = ∑ X : C, single (X, X) (𝟙 X) :=
  congrArg (fun i : Fintype C ↦ (@Finset.univ C i).sum (fun X ↦ single (X, X) (𝟙 X)))
    (Subsingleton.elim _ _)

private theorem diagonalIdentity_apply_diag (X : C) :
    (diagonalIdentity : CategoryAlgebra C) (X, X) = 𝟙 X := by
  let := Fintype.ofFinite C
  rw [diagonalIdentity_eq_sum, ← evalAddHom_apply, map_sum, Finset.sum_eq_single X]
  · exact single_apply_same _ _
  · intro Y _ h
    exact single_apply_of_ne (fun e ↦ h (congrArg Prod.fst e).symm) _
  · simp

private theorem diagonalIdentity_apply_of_ne {X Y : C} (h : X ≠ Y) :
    (diagonalIdentity : CategoryAlgebra C) (X, Y) = 0 := by
  let := Fintype.ofFinite C
  rw [diagonalIdentity_eq_sum, ← evalAddHom_apply, map_sum]
  exact Finset.sum_eq_zero fun Z _ ↦ single_apply_of_ne
    (fun e ↦ h ((congrArg Prod.fst e).trans (congrArg Prod.snd e).symm)) _

/-- For a finite object type, the unit has identity morphisms on the diagonal and zero
elsewhere. -/
@[no_expose] noncomputable instance : One (CategoryAlgebra C) := ⟨diagonalIdentity⟩

private theorem one_def : (1 : CategoryAlgebra C) = diagonalIdentity := (rfl)

private theorem one_mul_aux (a : CategoryAlgebra C) : 1 * a = a := by
  rw [one_def]
  apply ext
  rintro ⟨X, Z⟩
  rw [mul_apply_eq_sum_of_notMem _ _ _ _ {X}
    (fun Y h ↦ by simp [diagonalIdentity_apply_of_ne (by simpa [ne_comm] using h)])]
  simp [diagonalIdentity_apply_diag]

private theorem mul_one_aux (a : CategoryAlgebra C) : a * 1 = a := by
  rw [one_def]
  apply ext
  rintro ⟨X, Z⟩
  rw [mul_apply_eq_sum_of_notMem _ _ _ _ {Z}
    (fun Y h ↦ by simp [diagonalIdentity_apply_of_ne (by simpa using h)])]
  simp [diagonalIdentity_apply_diag]

noncomputable instance : Ring (CategoryAlgebra C) where
  __ := (inferInstance : NonUnitalRing (CategoryAlgebra C))
  __ := (inferInstance : One (CategoryAlgebra C))
  one_mul := by exact one_mul_aux
  mul_one := by exact mul_one_aux
  natCast := fun n ↦ n • (1 : CategoryAlgebra C)
  natCast_zero := zero_nsmul _
  natCast_succ := fun n ↦ succ_nsmul _ n
  intCast := fun n ↦ n • (1 : CategoryAlgebra C)
  intCast_ofNat := fun n ↦ natCast_zsmul _ n
  intCast_negSucc := fun n ↦ negSucc_zsmul _ n

/-- The unit is the sum of the diagonal identities. -/
theorem one_eq_sum_single [Fintype C] : (1 : CategoryAlgebra C) = ∑ X : C, single (X, X) (𝟙 X) :=
  diagonalIdentity_eq_sum

/-- At a diagonal position, the unit matrix has the identity morphism. -/
@[simp]
theorem one_apply_eq (X : C) : (1 : CategoryAlgebra C) (X, X) = 𝟙 X :=
  diagonalIdentity_apply_diag X

/-- The unit matrix vanishes off the diagonal. -/
@[simp]
theorem one_apply_of_ne {X Y : C} (h : X ≠ Y) : (1 : CategoryAlgebra C) (X, Y) = 0 :=
  diagonalIdentity_apply_of_ne h

/-- A natural-number cast has the corresponding multiple of the identity on the diagonal. -/
@[simp]
theorem natCast_apply_eq (n : ℕ) (X : C) : (n : CategoryAlgebra C) (X, X) = n • 𝟙 X := by
  rw [← nsmul_one, ← evalAddHom_apply]
  simp only [map_nsmul, evalAddHom_apply, one_apply_eq]

/-- A natural-number cast vanishes off the diagonal. -/
@[simp]
theorem natCast_apply_of_ne (n : ℕ) {X Y : C} (h : X ≠ Y) :
    (n : CategoryAlgebra C) (X, Y) = 0 := by
  rw [← nsmul_one, ← evalAddHom_apply]
  simp only [map_nsmul, evalAddHom_apply, one_apply_of_ne h, smul_zero]

/-- An integer cast has the corresponding multiple of the identity on the diagonal. -/
@[simp]
theorem intCast_apply_eq (n : ℤ) (X : C) : (n : CategoryAlgebra C) (X, X) = n • 𝟙 X := by
  rw [← zsmul_one, ← evalAddHom_apply]
  simp only [map_zsmul, evalAddHom_apply, one_apply_eq]

/-- An integer cast vanishes off the diagonal. -/
@[simp]
theorem intCast_apply_of_ne (n : ℤ) {X Y : C} (h : X ≠ Y) :
    (n : CategoryAlgebra C) (X, Y) = 0 := by
  rw [← zsmul_one, ← evalAddHom_apply]
  simp only [map_zsmul, evalAddHom_apply, one_apply_of_ne h, smul_zero]

end Finite

section Linear

variable {R : Type*} [Semiring R] [Linear R C]

/-- Scalars act entrywise on the morphism matrices of an `R`-linear category. -/
instance : Module R (CategoryAlgebra C) :=
  inferInstanceAs (Module R (Π₀ p : C × C, p.1 ⟶ p.2))

@[simp]
theorem smul_apply (r : R) (a : CategoryAlgebra C) (p : C × C) :
    (r • a) p = r • a p := (rfl)

@[simp]
theorem single_smul (p : C × C) (r : R) (f : p.1 ⟶ p.2) :
    single p (r • f) = r • single p f := by
  classical
  exact DFinsupp.single_smul (β := fun q : C × C ↦ q.1 ⟶ q.2) (i := p) r f

/-- Evaluation at an entry as an `R`-linear map. -/
def evalLinearMap (X Y : C) : CategoryAlgebra C →ₗ[R] (X ⟶ Y) :=
  DFinsupp.lapply (M := fun p : C × C ↦ p.1 ⟶ p.2) (X, Y)

@[simp]
theorem evalLinearMap_apply (X Y : C) (a : CategoryAlgebra C) :
    (evalLinearMap (R := R) X Y) a = a (X, Y) := (rfl)

/-- Insertion into a fixed entry as an `R`-linear map. -/
noncomputable def singleLinearMap (X Y : C) : (X ⟶ Y) →ₗ[R] CategoryAlgebra C := by
  classical
  exact DFinsupp.lsingle (M := fun p : C × C ↦ p.1 ⟶ p.2) (X, Y)

@[simp]
theorem singleLinearMap_apply (X Y : C) (f : X ⟶ Y) :
    (singleLinearMap (R := R) X Y) f = single (X, Y) f := (rfl)

/-- Extend a family of `R`-linear maps on morphism modules to an `R`-linear map on matrices. -/
noncomputable def sumLinearMap {M : Type*} [AddCommMonoid M] [Module R M]
    (f : ∀ p : C × C, (p.1 ⟶ p.2) →ₗ[R] M) : CategoryAlgebra C →ₗ[R] M := by
  classical
  exact DFinsupp.lsum ℕ f

@[simp]
theorem sumLinearMap_single {M : Type*} [AddCommMonoid M] [Module R M]
    (f : ∀ p : C × C, (p.1 ⟶ p.2) →ₗ[R] M) (p : C × C) (a : p.1 ⟶ p.2) :
    sumLinearMap f (single p a) = f p a := by
  classical
  exact DFinsupp.lsum_single ℕ f p a

/-- An `R`-linear map out of the category algebra is determined by its values on single
entries. -/
@[ext]
theorem linearMap_ext {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : CategoryAlgebra C →ₗ[R] M} (h : ∀ p a, f (single p a) = g (single p a)) : f = g := by
  classical
  exact DFinsupp.lhom_ext h

private theorem smul_mul_aux (r : R) (a b : CategoryAlgebra C) : r • a * b = r • (a * b) := by
  classical
  ext ⟨X, Z⟩
  have hs : ∀ Y ∉ a.support.image Prod.snd, a (X, Y) = 0 := fun Y hY ↦
    not_ne_iff.mp fun h ↦ hY (Finset.mem_image.mpr ⟨(X, Y), mem_support_iff.mpr h, rfl⟩)
  rw [mul_apply_eq_sum_of_notMem (r • a) b X Z (a.support.image Prod.snd)
      (fun Y hY ↦ by rw [smul_apply, hs Y hY, smul_zero, zero_comp]),
    smul_apply, mul_apply_eq_sum_of_notMem a b X Z (a.support.image Prod.snd)
      (fun Y hY ↦ by rw [hs Y hY, zero_comp]), Finset.smul_sum]
  simp only [smul_apply, Linear.smul_comp]

private theorem mul_smul_aux (r : R) (a b : CategoryAlgebra C) : a * r • b = r • (a * b) := by
  classical
  ext ⟨X, Z⟩
  have hs : ∀ Y ∉ a.support.image Prod.snd, a (X, Y) = 0 := fun Y hY ↦
    not_ne_iff.mp fun h ↦ hY (Finset.mem_image.mpr ⟨(X, Y), mem_support_iff.mpr h, rfl⟩)
  rw [mul_apply_eq_sum_of_notMem a (r • b) X Z (a.support.image Prod.snd)
      (fun Y hY ↦ by rw [hs Y hY, zero_comp]),
    smul_apply, mul_apply_eq_sum_of_notMem a b X Z (a.support.image Prod.snd)
      (fun Y hY ↦ by rw [hs Y hY, zero_comp]), Finset.smul_sum]
  simp only [smul_apply, Linear.comp_smul]

/-- Scalars pull out of a left factor, giving `smul_mul_assoc` for any object type. -/
instance : IsScalarTower R (CategoryAlgebra C) (CategoryAlgebra C) :=
  ⟨fun r a b ↦ by simpa only [smul_eq_mul] using smul_mul_aux r a b⟩

/-- Scalars pull out of a right factor, giving `mul_smul_comm` for any object type. -/
instance : SMulCommClass R (CategoryAlgebra C) (CategoryAlgebra C) :=
  ⟨fun r a b ↦ by simpa only [smul_eq_mul] using (mul_smul_aux r a b).symm⟩

end Linear

section Algebra

variable [Finite C] {R : Type*} [CommSemiring R] [Linear R C]

/-- For a finite object type, an `R`-linear structure over a commutative semiring `R`
makes the category ring an `R`-algebra with entrywise scalar multiplication. -/
noncomputable instance : Algebra R (CategoryAlgebra C) :=
  Algebra.ofModule (A := CategoryAlgebra C) smul_mul_assoc mul_smul_comm

/-- A scalar is represented by its multiple of the identity at each diagonal position. -/
@[simp]
theorem algebraMap_apply_eq (r : R) (X : C) :
    (algebraMap R (CategoryAlgebra C) r) (X, X) = r • 𝟙 X := by
  simp [Algebra.algebraMap_eq_smul_one]

/-- The matrix representing a scalar vanishes off the diagonal. -/
@[simp]
theorem algebraMap_apply_of_ne (r : R) {X Y : C} (h : X ≠ Y) :
    (algebraMap R (CategoryAlgebra C) r) (X, Y) = 0 := by
  simp [Algebra.algebraMap_eq_smul_one, h]

end Algebra

end CategoryAlgebra

end TauCeti
