/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.NumberTheory.Zsqrtd.PClose
import TauCeti.Algebra.BigOperators.ZPow

/-!
# Tables with two exponents

A table with two exponents organises a sum of complex tensors so that it can be truncated under
the two errors of `P`-closeness (`TauCeti.IsPClose`): a small error and a Gaussian integer multiple
of `2 ^ P`. Tensors of one format are functions `ι → ℂ` on a type `ι` of coordinates. A table
`T : TauCeti.TwoExponentTable R C ι` has finitely many rows `R` and columns `C`, a tensor
`T.entry i j` in each row `i` and column `j`, a real row exponent `T.rowExp i` and an integer column
exponent `T.colExp j`, subject to two conditions:

* every coordinate of `T.entry i j` lies in `2 ^ T.colExp j • ℤ[i]`;
* every coordinate of the row sum `∑ j, T.entry i j` has norm at most `2 ^ (-T.rowExp i)`.

So the row exponents measure how small the rows are, and the column exponents how divisible the
columns are. The total of the table is the sum `∑ i, ∑ j, T.entry i j` of all its tensors.

Tables are closed under products. The tensors `T.entry i j ⊗ T'.entry i' j'`, with row exponents
`T.rowExp i + T'.rowExp i'` and column exponents `T.colExp j + T'.colExp j'`, form a table with rows
`R × R'` and columns `C × C'` (`TauCeti.TwoExponentTable.prod`), and its total is the product of
the totals. The same holds for the product of a finite family of tables
(`TauCeti.TwoExponentTable.pi`); for the constant family `fun _ : Fin k ↦ T` this is the `k`-th
power of `T`, with rows `Fin k → R` and columns `Fin k → C`, whose total is the `k`-th tensor power
of the total of `T`.

A table can be trimmed: dropping the rows with large row exponent and the columns with large column
exponent changes the total only by the two errors of `P`-closeness. The dropped rows contribute a
small error, because their row sums are small, and the dropped columns of the kept rows contribute
a Gaussian integer multiple of `2 ^ P`, because their entries are divisible by `2 ^ P`.
Quantitatively, if at most `2 ^ b` rows are dropped, all with `T.rowExp i ≥ P + b`, and every
dropped column has `T.colExp j ≥ P`, the total is `P`-close to the sum of the kept entries. For
instance, a table with at most `2 ^ b` rows may keep only the rows with `T.rowExp i ≤ P + b` and
the columns with `T.colExp j ≤ P`.

Rows and columns may be empty types; a table with no rows or no columns has total `0`.

## Main definitions

* `TauCeti.TwoExponentTable R C ι`: tables with rows `R`, columns `C` and tensors `ι → ℂ`.
* `TauCeti.TwoExponentTable.total`: the sum of all the tensors of a table.
* `TauCeti.TwoExponentTable.prod`: the product of two tables.
* `TauCeti.TwoExponentTable.pi`: the product of a finite family of tables, in particular the
  powers of a table.

## Main results

* `TauCeti.TwoExponentTable.total_prod`, `TauCeti.TwoExponentTable.total_pi`: the total of a
  product is the product of the totals.
* `TauCeti.TwoExponentTable.exists_entry_eq_two_pow_mul`: the entries of a column of column
  exponent at least `P` are Gaussian integer multiples of `2 ^ P`.
* `TauCeti.TwoExponentTable.isPClose_total_of_sum_le`: trimming changes the total by the two errors
  of `P`-closeness when the dropped rows have row bounds `2 ^ (-T.rowExp i)` of sum at most `2⁻ᴾ`.
* `TauCeti.TwoExponentTable.isPClose_total_of_card_le`: the same when at most `2 ^ b` rows are
  dropped, all with row exponent at least `P + b`.
-/

public section

namespace TauCeti

open Finset

/-- A table with two exponents on the format `ι`, with rows `R` and columns `C`. It has a tensor
`entry i j : ι → ℂ` in each row `i` and column `j`, a real row exponent `rowExp i` and an integer
column exponent `colExp j`. Every coordinate of `entry i j` lies in `2 ^ colExp j • ℤ[i]`, and every
coordinate of the row sum `∑ j, entry i j` has norm at most `2 ^ (-rowExp i)`. -/
@[ext]
structure TwoExponentTable (R C ι : Type*) [Fintype C] where
  /-- The tensor in row `i` and column `j`. -/
  entry : R → C → ι → ℂ
  /-- The row exponent: the coordinates of the sum of row `i` have norm at most
  `2 ^ (-rowExp i)`. -/
  rowExp : R → ℝ
  /-- The column exponent: the coordinates of the tensors of column `j` lie in
  `2 ^ colExp j • ℤ[i]`. -/
  colExp : C → ℤ
  /-- Every coordinate of `entry i j` is `2 ^ colExp j` times a Gaussian integer. -/
  exists_entry_eq (i : R) (j : C) (x : ι) : ∃ g : GaussianInt, entry i j x = 2 ^ colExp j * g
  /-- Every coordinate of the sum of row `i` has norm at most `2 ^ (-rowExp i)`. -/
  norm_sum_entry_le (i : R) (x : ι) : ‖∑ j, entry i j x‖ ≤ (2 : ℝ) ^ (-rowExp i)

namespace TwoExponentTable

variable {R C ι R' C' ι' : Type*} [Fintype C] [Fintype C']

section Total

variable [Fintype R]

/-- The total of a table: the sum `∑ i, ∑ j, T.entry i j` of all its tensors. -/
def total (T : TwoExponentTable R C ι) (x : ι) : ℂ :=
  ∑ i, ∑ j, T.entry i j x

theorem total_apply (T : TwoExponentTable R C ι) (x : ι) :
    T.total x = ∑ i, ∑ j, T.entry i j x :=
  (rfl)

end Total

section Products

/-- The product of two tables: the tensors `T.entry i j ⊗ T'.entry i' j'` on the format `ι × ι'`,
with rows `R × R'`, columns `C × C'`, row exponents `T.rowExp i + T'.rowExp i'` and column exponents
`T.colExp j + T'.colExp j'`. -/
def prod (T : TwoExponentTable R C ι) (T' : TwoExponentTable R' C' ι') :
    TwoExponentTable (R × R') (C × C') (ι × ι') where
  entry i j x := T.entry i.1 j.1 x.1 * T'.entry i.2 j.2 x.2
  rowExp i := T.rowExp i.1 + T'.rowExp i.2
  colExp j := T.colExp j.1 + T'.colExp j.2
  exists_entry_eq i j x := by
    obtain ⟨g, hg⟩ := T.exists_entry_eq i.1 j.1 x.1
    obtain ⟨g', hg'⟩ := T'.exists_entry_eq i.2 j.2 x.2
    refine ⟨g * g', ?_⟩
    rw [hg, hg', GaussianInt.toComplex_mul, zpow_add₀ two_ne_zero]
    ring
  norm_sum_entry_le i x := by
    -- The row sum of a product is the product of the row sums.
    have h : ∑ j : C × C', T.entry i.1 j.1 x.1 * T'.entry i.2 j.2 x.2 =
        (∑ j, T.entry i.1 j x.1) * ∑ j, T'.entry i.2 j x.2 := by
      rw [Fintype.sum_mul_sum, Fintype.sum_prod_type]
    rw [h, norm_mul, neg_add, Real.rpow_add two_pos]
    exact mul_le_mul (T.norm_sum_entry_le _ _) (T'.norm_sum_entry_le _ _) (norm_nonneg _)
      (by positivity)

@[simp]
theorem prod_entry (T : TwoExponentTable R C ι) (T' : TwoExponentTable R' C' ι') (i : R × R')
    (j : C × C') (x : ι × ι') :
    (T.prod T').entry i j x = T.entry i.1 j.1 x.1 * T'.entry i.2 j.2 x.2 :=
  (rfl)

@[simp]
theorem prod_rowExp (T : TwoExponentTable R C ι) (T' : TwoExponentTable R' C' ι') (i : R × R') :
    (T.prod T').rowExp i = T.rowExp i.1 + T'.rowExp i.2 :=
  (rfl)

@[simp]
theorem prod_colExp (T : TwoExponentTable R C ι) (T' : TwoExponentTable R' C' ι') (j : C × C') :
    (T.prod T').colExp j = T.colExp j.1 + T'.colExp j.2 :=
  (rfl)

/-- The total of a product of two tables is the product of the totals. -/
@[simp]
theorem total_prod [Fintype R] [Fintype R'] (T : TwoExponentTable R C ι)
    (T' : TwoExponentTable R' C' ι') (x : ι × ι') :
    (T.prod T').total x = T.total x.1 * T'.total x.2 := by
  simp only [total_apply, prod_entry, Fintype.sum_prod_type, Fintype.sum_mul_sum]

variable {L : Type*} [Fintype L] [DecidableEq L] {Rs Cs ιs : L → Type*} [∀ l, Fintype (Cs l)]

/-- The product of a finite family of tables `T l`: the tensors `⊗_l (T l).entry (i l) (j l)` on
the format `∀ l, ιs l`, with rows `∀ l, Rs l`, columns `∀ l, Cs l`, row exponents
`∑ l, (T l).rowExp (i l)` and column exponents `∑ l, (T l).colExp (j l)`. For the constant family
`fun _ : Fin k ↦ T` this is the `k`-th power of `T`. -/
def pi (T : ∀ l, TwoExponentTable (Rs l) (Cs l) (ιs l)) :
    TwoExponentTable (∀ l, Rs l) (∀ l, Cs l) (∀ l, ιs l) where
  entry i j x := ∏ l, (T l).entry (i l) (j l) (x l)
  rowExp i := ∑ l, (T l).rowExp (i l)
  colExp j := ∑ l, (T l).colExp (j l)
  exists_entry_eq i j x := by
    choose g hg using fun l ↦ (T l).exists_entry_eq (i l) (j l) (x l)
    refine ⟨∏ l, g l, ?_⟩
    rw [map_prod, Finset.prod_congr rfl fun l _ ↦ hg l, prod_mul_distrib,
      prod_zpow_eq_zpow_sum_of_isUnit _ (isUnit_iff_ne_zero.2 two_ne_zero)]
  norm_sum_entry_le i x := by
    -- The row sum of a product is the product of the row sums.
    rw [← Fintype.prod_sum (fun l c ↦ (T l).entry (i l) c (x l)), norm_prod, ← sum_neg_distrib,
      Real.rpow_sum_of_pos two_pos]
    exact prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun l _ ↦ (T l).norm_sum_entry_le _ _

@[simp]
theorem pi_entry (T : ∀ l, TwoExponentTable (Rs l) (Cs l) (ιs l)) (i : ∀ l, Rs l) (j : ∀ l, Cs l)
    (x : ∀ l, ιs l) : (pi T).entry i j x = ∏ l, (T l).entry (i l) (j l) (x l) :=
  (rfl)

@[simp]
theorem pi_rowExp (T : ∀ l, TwoExponentTable (Rs l) (Cs l) (ιs l)) (i : ∀ l, Rs l) :
    (pi T).rowExp i = ∑ l, (T l).rowExp (i l) :=
  (rfl)

@[simp]
theorem pi_colExp (T : ∀ l, TwoExponentTable (Rs l) (Cs l) (ιs l)) (j : ∀ l, Cs l) :
    (pi T).colExp j = ∑ l, (T l).colExp (j l) :=
  (rfl)

/-- The total of a product of a finite family of tables is the product of the totals. -/
@[simp]
theorem total_pi [∀ l, Fintype (Rs l)] (T : ∀ l, TwoExponentTable (Rs l) (Cs l) (ιs l))
    (x : ∀ l, ιs l) :
    (pi T).total x = ∏ l, (T l).total (x l) := by
  simp only [total_apply, pi_entry, Fintype.prod_sum]

end Products

section Trimming

variable [Fintype R] [DecidableEq R]

omit [Fintype R] [DecidableEq R] in
/-- The entries of a column whose column exponent is at least `P` are Gaussian integer multiples of
`2 ^ P`. -/
theorem exists_entry_eq_two_pow_mul (T : TwoExponentTable R C ι) {P : ℕ} {j : C}
    (hj : (P : ℤ) ≤ T.colExp j) (i : R) (x : ι) :
    ∃ g : GaussianInt, T.entry i j x = 2 ^ P * g := by
  obtain ⟨g, hg⟩ := T.exists_entry_eq i j x
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hj)
  refine ⟨2 ^ n * g, ?_⟩
  rw [hg, eq_add_of_sub_eq' hn, zpow_add₀ two_ne_zero, zpow_natCast, zpow_natCast,
    GaussianInt.toComplex_mul, map_pow, map_ofNat, mul_assoc]

/-- **Trimming a table.** Keep the rows in `s` and the columns in `t`. If the bounds
`2 ^ (-T.rowExp i)` of the dropped rows add up to at most `2⁻ᴾ` and every dropped column has
column exponent at least `P`, then the total of the table is `P`-close to the sum of the kept
entries, at every coordinate. -/
theorem isPClose_total_of_sum_le (T : TwoExponentTable R C ι) {P : ℕ} {s : Finset R}
    {t : Finset C} (hs : ∑ i ∈ sᶜ, (2 : ℝ) ^ (-T.rowExp i) ≤ ((2 : ℝ) ^ P)⁻¹)
    (ht : ∀ j ∉ t, (P : ℤ) ≤ T.colExp j) (x : ι) :
    IsPClose P (T.total x) (∑ i ∈ s, ∑ j ∈ t, T.entry i j x) := by
  classical
  -- The total differs from the kept sum by the dropped columns of the kept rows, a multiple of
  -- `2 ^ P`, and by the sums of the dropped rows, which are small.
  have hdiff : T.total x - ∑ i ∈ s, ∑ j ∈ t, T.entry i j x =
      ∑ i ∈ s, ∑ j ∈ tᶜ, T.entry i j x + ∑ i ∈ sᶜ, ∑ j, T.entry i j x := by
    rw [total_apply, ← sum_add_sum_compl s,
      Finset.sum_congr rfl fun i _ ↦ (sum_add_sum_compl t fun j ↦ T.entry i j x).symm,
      sum_add_distrib]
    ring
  have hmul : ∃ g : GaussianInt, ∑ i ∈ s, ∑ j ∈ tᶜ, T.entry i j x = 2 ^ P * g := by
    refine sum_induction (fun i ↦ ∑ j ∈ tᶜ, T.entry i j x)
      (fun y ↦ ∃ g : GaussianInt, y = 2 ^ P * g) ?_ ⟨0, by simp⟩
      fun i _ ↦ sum_induction (T.entry i · x) (fun y ↦ ∃ g : GaussianInt, y = 2 ^ P * g) ?_
        ⟨0, by simp⟩ fun j hj ↦ T.exists_entry_eq_two_pow_mul (ht j (mem_compl.1 hj)) i x
    all_goals
      rintro _ _ ⟨g, rfl⟩ ⟨g', rfl⟩
      exact ⟨g + g', by rw [GaussianInt.toComplex_add, mul_add]⟩
  obtain ⟨g, hg⟩ := hmul
  refine isPClose_iff.2 ⟨g, ∑ i ∈ sᶜ, ∑ j, T.entry i j x, by rw [hdiff, hg],
    (norm_sum_le _ _).trans ?_⟩
  exact (sum_le_sum fun i _ ↦ T.norm_sum_entry_le i x).trans hs

/-- **Trimming a table.** Keep the rows in `s` and the columns in `t`. If at most `2 ^ b` rows are
dropped, every dropped row has row exponent at least `P + b`, and every dropped column has column
exponent at least `P`, then the total of the table is `P`-close to the sum of the kept entries, at
every coordinate. For instance, keep the rows with `T.rowExp i ≤ P + b` and the columns with
`T.colExp j ≤ P`, when the table has at most `2 ^ b` rows. -/
theorem isPClose_total_of_card_le (T : TwoExponentTable R C ι) {P : ℕ} {b : ℝ} {s : Finset R}
    {t : Finset C} (hcard : (#sᶜ : ℝ) ≤ 2 ^ b) (hs : ∀ i ∉ s, P + b ≤ T.rowExp i)
    (ht : ∀ j ∉ t, (P : ℤ) ≤ T.colExp j) (x : ι) :
    IsPClose P (T.total x) (∑ i ∈ s, ∑ j ∈ t, T.entry i j x) := by
  refine T.isPClose_total_of_sum_le ?_ ht x
  -- Each dropped row has bound at most `2 ^ (-(P + b))`, and there are at most `2 ^ b` of them.
  calc ∑ i ∈ sᶜ, (2 : ℝ) ^ (-T.rowExp i)
      ≤ ∑ _i ∈ sᶜ, (2 : ℝ) ^ (-(P + b)) :=
        sum_le_sum fun i hi ↦ Real.rpow_le_rpow_of_exponent_le one_le_two
          (neg_le_neg (hs i (mem_compl.1 hi)))
    _ = #sᶜ * (2 : ℝ) ^ (-(P + b)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ b * (2 : ℝ) ^ (-(P + b)) := by gcongr
    _ = ((2 : ℝ) ^ P)⁻¹ := by
      rw [← Real.rpow_add two_pos, show b + -(P + b) = -(P : ℝ) by ring,
        Real.rpow_neg zero_le_two, Real.rpow_natCast]

end Trimming

end TwoExponentTable

end TauCeti
