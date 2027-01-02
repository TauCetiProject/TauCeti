/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Sort
public import TauCeti.Data.Finset.Inversions
import TauCeti.Data.Fin.Tuple.Sort
import TauCeti.Order.Monotone.Basic

/-!
# The standardization of a word

The standardization `Tuple.standardize i` of a word `i : Fin n → α` over a linearly ordered
alphabet is the permutation of `Fin n` that sends a position `x` to the rank of the pair
`(i x, x)` in the lexicographic order: the letters are replaced by their ranks, and equal letters
are ranked from left to right. It is the inverse of Mathlib's stable sort `Tuple.sort i`.

## Main definitions

* `Tuple.standardize`: the standardization of a word.

## Main statements

* `Tuple.standardize_lt_standardize_iff`: `standardize i x < standardize i y` exactly when
  `(i x, x) < (i y, y)` in the lexicographic order.
* `Tuple.inversions_standardize`: a word and its standardization have the same inversions.
* `Tuple.pairwise_ofFn_standardize`: equal letters receive increasing ranks from left to right.
* `Tuple.standardize_eq_iff`: a permutation `w` is the standardization of `i` exactly when
  `w x < w y` implies `(i x, x) < (i y, y)`.
* `Tuple.standardize_eq_one_iff`: the standardization of `i` is the identity exactly when `i` is
  monotone.
* `Tuple.standardize_comp_eq_self_iff`: for a monotone `g`, the standardization of `g ∘ w` is the
  permutation `w` exactly when `w⁻¹` is increasing on the level sets of `g`.
* `Tuple.monotone_comp_standardize_inv`: the word `i ∘ (standardize i)⁻¹` is monotone.
* `Tuple.standardize_eq_standardize_iff`: two words have the same standardization exactly when the
  weak inequalities between their letters agree at all pairs of positions `x < y`.
* `Tuple.standardize_comp_of_strictMono`: a strictly monotone relabelling of the letters does not
  change the standardization.
* `Tuple.standardize_comp_swap`: exchanging two adjacent entries of different values composes
  the standardization with their transposition.
* `Tuple.standardize_mul_standardize`: the product of the standardizations of `i` and `j` is the
  standardization of the word `x ↦ (i (standardize j x), j x)` in the lexicographic order.

## References

* R. P. Stanley, *Generalized riffle shuffles and quasisymmetric functions*,
  arXiv:math/9912025v4; Annals of Combinatorics 5 (2001), 479-491.
-/

public section

namespace Tuple

variable {n : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- The standardization of a word `i : Fin n → α`: the permutation that sends a position `x` to
the rank of `(i x, x)` in the lexicographic order, so that equal letters are ranked from left to
right. It is the inverse of the stable sort `Tuple.sort i`. -/
def standardize (i : Fin n → α) : Equiv.Perm (Fin n) :=
  (sort i)⁻¹

theorem standardize_def (i : Fin n → α) : standardize i = (sort i)⁻¹ := (rfl)

/-- The standardization of `i` compares two positions `x` and `y` as the lexicographic order
compares `(i x, x)` and `(i y, y)`. -/
theorem standardize_lt_standardize_iff (i : Fin n → α) (x y : Fin n) :
    standardize i x < standardize i y ↔ toLex (i x, x) < toLex (i y, y) := by
  -- `graphEquiv₁ i r` is the pair `toLex (i r, r)` of the graph of `i`.
  have h : StrictMono fun r ↦ toLex (i (sort i r), sort i r) :=
    fun r s hrs ↦ Subtype.coe_lt_coe.2 (eq_sort_iff'.1 rfl hrs)
  simpa [standardize_def] using (h.lt_iff_lt (a := (sort i)⁻¹ x) (b := (sort i)⁻¹ y)).symm

/-- For positions `x < y`, the standardization of `i` is smaller at `y` than at `x` exactly when
the word `i` is: equal letters are ranked from left to right. -/
theorem standardize_lt_standardize_iff_of_lt (i : Fin n → α) {x y : Fin n} (hxy : x < y) :
    standardize i y < standardize i x ↔ i y < i x := by
  simp [standardize_lt_standardize_iff, Prod.Lex.toLex_lt_toLex, hxy.not_gt]

/-- Reading the word `w` in the order `ρ` and standardizing preserves the strict comparison of
two positions whose reading positions are in weakly increasing order. -/
theorem standardize_comp_lt_standardize_comp_iff_of_symm_le {ι : Type*}
    (w : ι → α) (ρ : Fin n ≃ ι) {x y : ι}
    (hxy : ρ.symm x ≤ ρ.symm y) :
    standardize (w ∘ ρ) (ρ.symm y) < standardize (w ∘ ρ) (ρ.symm x) ↔ w y < w x := by
  rcases hxy.lt_or_eq with hxy | hxy
  · simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
      standardize_lt_standardize_iff_of_lt (w ∘ ρ) hxy
  · obtain rfl := ρ.symm.injective hxy
    simp only [lt_self_iff_false]

/-- **A word and its standardization have the same inversions**: the pairs of positions `x < y` in
`s` at which the letters decrease. -/
@[simp]
theorem inversions_standardize (i : Fin n → α) (s : Finset (Fin n)) :
    s.inversions (standardize i) = s.inversions i := by
  ext ⟨x, y⟩
  simp +contextual [Finset.mem_inversions, standardize_lt_standardize_iff_of_lt]

/-- For positions `x ≤ y`, the standardization of `i` weakly increases from `x` to `y` exactly when
the word `i` does. -/
theorem standardize_le_standardize_iff {i : Fin n → α} {x y : Fin n} (hxy : x ≤ y) :
    standardize i x ≤ standardize i y ↔ i x ≤ i y := by
  rw [← not_lt, standardize_lt_standardize_iff, not_lt, Prod.Lex.toLex_le_toLex]
  simp [hxy, ← le_iff_lt_or_eq]

/-- Among the letters of the standardization of `v`, those standing for equal letters of `v` occur
in increasing order. The letter `k` of the standardization stands for `v (Tuple.sort v k)`, the
`k`-th smallest letter of `v`, counting from `0`. -/
theorem pairwise_ofFn_standardize (v : Fin n → α) :
    (List.ofFn (standardize v)).Pairwise fun a b =>
      (v ∘ sort v) a = (v ∘ sort v) b → a ≤ b := by
  refine List.pairwise_ofFn.mpr fun x y hxy h => (standardize_le_standardize_iff hxy.le).mpr ?_
  simpa [standardize_def] using h.le

/-- Reading the word `w` in the order `ρ` and standardizing preserves the weak comparison of two
positions whose reading positions are in weakly increasing order. -/
theorem standardize_comp_le_standardize_comp_iff_of_symm_le {ι : Type*}
    {w : ι → α} {ρ : Fin n ≃ ι} {x y : ι} (hxy : ρ.symm x ≤ ρ.symm y) :
    standardize (w ∘ ρ) (ρ.symm x) ≤ standardize (w ∘ ρ) (ρ.symm y) ↔ w x ≤ w y := by
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
    standardize_le_standardize_iff (i := w ∘ ρ) hxy

/-- A permutation `w` is the standardization of `i` exactly when `w x < w y` implies
`(i x, x) < (i y, y)` in the lexicographic order. -/
theorem standardize_eq_iff {i : Fin n → α} {w : Equiv.Perm (Fin n)} :
    standardize i = w ↔ ∀ x y, w x < w y → toLex (i x, x) < toLex (i y, y) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro rfl x y hxy
    exact (standardize_lt_standardize_iff i x y).1 hxy
  rw [standardize_def, inv_eq_iff_eq_inv, eq_comm, eq_sort_iff']
  intro r s hrs
  -- `graphEquiv₁ i x` is the pair `toLex (i x, x)` of the graph of `i`.
  exact Subtype.coe_lt_coe.1 (h (w⁻¹ r) (w⁻¹ s) (by simpa using hrs))

/-- The standardization of `i` is the identity exactly when `i` is monotone. -/
theorem standardize_eq_one_iff {i : Fin n → α} : standardize i = 1 ↔ Monotone i := by
  rw [standardize_def, inv_eq_one]
  exact sort_eq_refl_iff_monotone

/-- A permutation, read as a word, is its own standardization. -/
@[simp]
theorem standardize_coe (w : Equiv.Perm (Fin n)) : standardize w = w := by
  rw [standardize_def, sort_perm, inv_inv]

/-- For a monotone `g`, a permutation `w` is recovered as the standardization of the word `g ∘ w`
exactly when its inverse is increasing on every level set of `g`. -/
theorem standardize_comp_eq_self_iff {g : Fin n → α} (hg : Monotone g) {w : Equiv.Perm (Fin n)} :
    standardize (g ∘ w) = w ↔ ∀ ⦃a b : Fin n⦄, a < b → g a = g b → w⁻¹ a < w⁻¹ b := by
  have hcomp : (g ∘ w) ∘ ⇑w⁻¹ = g := by rw [Equiv.Perm.inv_def, Equiv.comp_symm_eq]
  rw [standardize_def, inv_eq_iff_eq_inv, eq_comm, eq_sort_iff, hcomp, and_iff_right hg]
  -- What remains is stability, with weak inequalities.
  simpa [IsStable] using w⁻¹.injective.forall_le_imp_le_iff_forall_lt_imp_lt (f := g)

/-- The word `i` read in the order of the inverse of its standardization is monotone. -/
theorem monotone_comp_standardize_inv (i : Fin n → α) : Monotone (i ∘ ⇑(standardize i)⁻¹) := by
  rw [standardize_def, inv_inv]
  exact monotone_sort i

/-- **Two words have the same standardization exactly when they compare alike**: for all positions
`x < y`, the letters at `x` and `y` weakly increase in the one word exactly when they do in the
other. The two words may be over different alphabets. -/
theorem standardize_eq_standardize_iff {i : Fin n → α} {j : Fin n → β} :
    standardize i = standardize j ↔ ∀ x y, x < y → (i x ≤ i y ↔ j x ≤ j y) := by
  refine ⟨fun h x y hxy ↦ ?_, fun h ↦ standardize_eq_iff.2 fun x y hxy ↦ ?_⟩
  · rw [← standardize_le_standardize_iff hxy.le, h, standardize_le_standardize_iff hxy.le]
  · rw [standardize_lt_standardize_iff, Prod.Lex.toLex_lt_toLex] at hxy
    rw [Prod.Lex.toLex_lt_toLex]
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · simpa [hlt, ← le_iff_lt_or_eq, h x y hlt] using hxy
    · simp at hxy
    · simpa [hgt.not_gt, ← not_le, h y x hgt] using hxy

/-- A strictly monotone relabelling of the letters of a word does not change its standardization. -/
theorem standardize_comp_of_strictMono {f : α → β} (hf : StrictMono f) (i : Fin n → α) :
    standardize (f ∘ i) = standardize i :=
  standardize_eq_standardize_iff.2 fun _ _ _ ↦ hf.le_iff_le

/-- The product of the standardizations of two words `i` and `j` is the standardization of the
word `x ↦ (i (standardize j x), j x)` on the alphabet `α × β` with the lexicographic order. -/
theorem standardize_mul_standardize (i : Fin n → α) (j : Fin n → β) :
    standardize i * standardize j = standardize fun x ↦ toLex (i (standardize j x), j x) := by
  refine (standardize_eq_iff.2 fun x y hxy ↦ ?_).symm
  simp only [Equiv.Perm.mul_apply, standardize_lt_standardize_iff, Prod.Lex.toLex_lt_toLex,
    toLex_inj, Prod.mk.injEq] at hxy ⊢
  tauto

/-- Exchanging two adjacent entries of different values composes the standardization with their
transposition. -/
theorem standardize_comp_swap {v : Fin n → α} {i j : Fin n} (hij : (j : ℕ) = i + 1)
    (hv : v i ≠ v j) :
    standardize (v ∘ Equiv.swap i j) = standardize v * Equiv.swap i j := by
  rw [standardize_def, sort_comp_swap hij hv, mul_inv_rev, Equiv.swap_inv, ← standardize_def]

end Tuple
