/-
Copyright (c) 2026 jcguu95. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
-- Prepared by jcguu95@gmail.com, aided by Muse Spark, Codex, Claude.
module

public import TauCeti.Algebra.Lie.Heisenberg.VertexAlgebra.Basic

/-! # Ordered creation words and their complete Fock fields

A letter `(i, h)` denotes the negative oscillator mode `h(-i-1)`. Ordered words
create states in the existing symmetric-algebra Fock space. Their fields are the
corresponding nested normal products of Hasse derivatives of the free boson fields.
The state formula, spanning theorem and linear-map extensionality hold over any
commutative ring, without a basis or a bilinear form. The field formula uses the
existing formal vertex algebra of a symmetric bilinear form and unique divisibility.
-/

public section

noncomputable section

open scoped VertexOperator

namespace TauCeti.HeisenbergFockSpace.Words

open TauCeti.HeisenbergFockSpace

variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H]

/-- The state obtained by applying an ordered word of negative oscillator generators. -/
def stateWord (xs : List (ℕ × H)) : HeisenbergFockSpace R H :=
  (xs.map fun x ↦ SymmetricAlgebra.ι R (ℕ →₀ H) (Finsupp.single x.1 x.2)).prod

/-- The empty creation word is the vacuum. -/
@[simp] theorem stateWord_nil : stateWord (R := R) (H := H) [] = 1 := by
  simp only [stateWord, List.map_nil, List.prod_nil]

/-- A creation word is obtained by multiplying its first creation state. -/
theorem stateWord_cons (x : ℕ × H) (xs : List (ℕ × H)) :
    stateWord (x :: xs) =
      SymmetricAlgebra.ι R (ℕ →₀ H) (Finsupp.single x.1 x.2) * stateWord xs := by
  simp only [stateWord, List.map_cons, List.prod_cons]

/-- Concatenating creation words multiplies their states in the existing Fock algebra. -/
theorem stateWord_append (xs ys : List (ℕ × H)) :
    stateWord (R := R) (xs ++ ys) = stateWord xs * stateWord ys := by
  simp only [stateWord, List.map_append, List.prod_append]

/-- Hasse derivative fields are normally ordered in the same order as the creation word. -/
def wordField (B : LinearMap.BilinForm R H) (xs : List (ℕ × H)) :
    VertexOperator R (HeisenbergFockSpace R H) :=
  VertexOperator.nthProductWord (bosonField B)
    (xs.map fun x ↦ (x.2, -(x.1 : ℤ) - 1))

/-- The empty normal-ordered word is the identity field. -/
@[simp] theorem wordField_nil (B : LinearMap.BilinForm R H) :
    wordField B [] = VertexOperator.idField := by
  simp only [wordField, List.map_nil, VertexOperator.nthProductWord_nil]

/-- The recursive complete normal-ordered field of a creation word. -/
theorem wordField_cons (B : LinearMap.BilinForm R H) (x : ℕ × H) (xs : List (ℕ × H)) :
    wordField B (x :: xs) = VertexOperator.normalOrder
      (VertexOperator.hasseDeriv x.1 (bosonField B x.2)) (wordField B xs) := by
  simp only [wordField, List.map_cons, VertexOperator.nthProductWord_cons,
    VertexOperator.nthProduct_neg_natCast_sub_one]

/-- The polynomial creation index `i` corresponds exactly to oscillator mode `-i-1`. -/
theorem modeOperator_stateWord (B : LinearMap.BilinForm R H)
    (x : ℕ × H) (xs : List (ℕ × H)) :
    modeOperator B (-(x.1 : ℤ) - 1) x.2 (stateWord xs) = stateWord (x :: xs) := by
  rw [modeOperator_neg_natCast_sub_one_apply, stateWord_cons]

/-- An entire creation word is the ordered action of its negative oscillator modes. -/
theorem stateWord_eq_foldr_modeOperator (B : LinearMap.BilinForm R H)
    (xs : List (ℕ × H)) :
    stateWord xs = xs.foldr (fun x p ↦ modeOperator B (-(x.1 : ℤ) - 1) x.2 p) 1 := by
  induction xs with
  | nil => exact stateWord_nil
  | cons x xs ih => rw [List.foldr_cons, ← ih, modeOperator_stateWord]

/-- Every ordered creation word has its complete normal-ordered state field. -/
theorem field_stateWord [HasUniqueDiv (HeisenbergFockSpace R H)]
    (B : LinearMap.BilinForm R H) (hB : B.IsSymm) (xs : List (ℕ × H)) :
    (formalVertexAxioms B hB).field (stateWord xs) = wordField B xs := by
  induction xs with
  | nil =>
    rw [stateWord_nil, wordField_nil, ← formalVertexAxioms_vacuum B hB,
      FormalVertexAxioms.field_vacuum]
  | cons x xs ih =>
    rw [← modeOperator_stateWord B x xs, wordField_cons,
      formalVertexAxioms_field_modeOperator_apply,
      VertexOperator.nthProduct_neg_natCast_sub_one, ih]

/-- Ordered creation words span every Fock state, without a basis or bilinear form. -/
theorem span_range_stateWord :
    Submodule.span R (Set.range (stateWord (R := R) (H := H))) = ⊤ := by
  apply eq_top_of_one_mem (0 : LinearMap.BilinForm R H)
  · exact Submodule.subset_span ⟨[], stateWord_nil⟩
  · intro n hn h p hp
    have hi : n = -(((-n - 1).toNat : ℕ) : ℤ) - 1 := by omega
    rw [hi]
    apply Submodule.mapsTo_span (f := modeOperator (0 : LinearMap.BilinForm R H)
      (-(((-n - 1).toNat : ℕ) : ℤ) - 1) h) _ hp
    rintro _ ⟨xs, rfl⟩
    exact ⟨((-n - 1).toNat, h) :: xs, (modeOperator_stateWord _ _ _).symm⟩

end TauCeti.HeisenbergFockSpace.Words
