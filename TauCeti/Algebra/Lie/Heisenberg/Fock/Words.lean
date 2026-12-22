/-
Copyright (c) 2026 jcguu95. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
-- Prepared by jcguu95@gmail.com, aided by Muse Spark, Codex, Claude.
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Basic

/-! # Ordered creation words in the Heisenberg Fock space

A letter `(i, h)` denotes the negative oscillator mode `h(-i-1)`. Ordered words
create states in the symmetric-algebra Fock space. Their product formula and
spanning theorem hold over any commutative ring, without a basis or bilinear form.
-/

public section

noncomputable section

namespace TauCeti.HeisenbergFockSpace

variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H]

/-- The state obtained by applying an ordered word of negative oscillator generators. -/
def stateWord (xs : List (ℕ × H)) : HeisenbergFockSpace R H :=
  (xs.map fun x ↦ SymmetricAlgebra.ι R (ℕ →₀ H) (Finsupp.single x.1 x.2)).prod

/-- The empty creation word is the vacuum. -/
@[simp] theorem stateWord_nil : stateWord (R := R) (H := H) [] = 1 := by
  simp only [stateWord, List.map_nil, List.prod_nil]

/-- A creation word is obtained by multiplying its first creation state. -/
@[simp] theorem stateWord_cons (x : ℕ × H) (xs : List (ℕ × H)) :
    stateWord (x :: xs) =
      SymmetricAlgebra.ι R (ℕ →₀ H) (Finsupp.single x.1 x.2) * stateWord xs := by
  simp only [stateWord, List.map_cons, List.prod_cons]

/-- Concatenating creation words multiplies their states in the existing Fock algebra. -/
@[simp] theorem stateWord_append (xs ys : List (ℕ × H)) :
    stateWord (R := R) (xs ++ ys) = stateWord xs * stateWord ys := by
  simp only [stateWord, List.map_append, List.prod_append]

/-- The polynomial creation index `i` corresponds exactly to oscillator mode `-i-1`. -/
theorem modeOperator_neg_natCast_sub_one_stateWord (B : LinearMap.BilinForm R H)
    (x : ℕ × H) (xs : List (ℕ × H)) :
    modeOperator B (-(x.1 : ℤ) - 1) x.2 (stateWord xs) = stateWord (x :: xs) := by
  rw [modeOperator_neg_natCast_sub_one_apply, stateWord_cons]

/-- An entire creation word is the ordered action of its negative oscillator modes. -/
theorem stateWord_eq_foldr_modeOperator (B : LinearMap.BilinForm R H)
    (xs : List (ℕ × H)) :
    stateWord xs = xs.foldr (fun x p ↦ modeOperator B (-(x.1 : ℤ) - 1) x.2 p) 1 := by
  induction xs with
  | nil => exact stateWord_nil
  | cons x xs ih => rw [List.foldr_cons, ← ih, modeOperator_neg_natCast_sub_one_stateWord]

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
    exact ⟨((-n - 1).toNat, h) :: xs, (modeOperator_neg_natCast_sub_one_stateWord _ _ _).symm⟩

end TauCeti.HeisenbergFockSpace
