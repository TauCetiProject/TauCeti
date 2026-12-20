/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Basic.Complex.Basic

/-!
# Spectral splitting of Cayley–Dickson block matrices

The Cayley–Dickson doubling `A → CD(A)` produces a Gram matrix with block structure
`H = fromBlocks D X (-X) D`. This file proves that such matrices have a factored
characteristic polynomial: `χ(H) = χ(D + iX) · χ(D − iX)`.

This is a **purely algebraic** factorization of the characteristic polynomial.
When `D` and `X` are real (i.e. `Dᴴ = D` and `Xᴴ = −X`), the two factors
`D + iX` and `D − iX` are conjugate transposes and their eigenvalues pair
as complex conjugates; for general complex blocks no such pairing holds.

We also define the **concrete CD sign tower** (the normalized sign table ε_k at
each level) and prove two inductive results about it:

* The **sign counting formula**: `2 · negCount(cdTower k) = dim · (dim − 1)`,
  i.e. the total number of −1 entries in the `2^k × 2^k` sign table equals
  `C(2^k, 2)`. This count includes both diagonal entries `ε(i, i) = −1` for
  imaginary units and off-diagonal entries.
* The **column/row cancellation lemma**: the column and row sums of the sign
  table vanish for all non-identity indices at every tower level.

Note: `IsNormalizedSignTable` captures the sign normalization properties of the
CD multiplication table (first row and column all +1, all entries ±1). It does
**not** encode a cocycle identity `ε(a,b)·ε(ab,c) = ε(a,bc)·ε(b,c)`; the CD
twist is not a group 2-cocycle in the cohomological sense.

## Main results

### Abstract spectral splitting

* `TauCeti.CayleyDickson.Spectral.blockConjugation`: the block conjugation
  `Q · [[D,X],[-X,D]] · Q' = 2 · ((D+iX) ⊕ (D-iX))`.
* `TauCeti.CayleyDickson.Spectral.cdSpectralSplitting`: the characteristic
  polynomial of `[[D,X],[-X,D]]` factors as `χ(D+iX) · χ(D-iX)`.
* `TauCeti.CayleyDickson.Spectral.traceIdentity`: `Tr([[D,X],[-X,D]]) = 2 · Tr(D)`.
* `TauCeti.CayleyDickson.Spectral.hermitianBlock`: if `D` is Hermitian and `X` is
  skew-Hermitian, then `D + iX` is Hermitian.

### Concrete CD sign tower

* `TauCeti.CayleyDickson.CDTower.cdDouble`: the CD doubling rule for sign tables.
* `TauCeti.CayleyDickson.CDTower.cdTower`: the iterated tower from the trivial base.
* `TauCeti.CayleyDickson.CDTower.cdDouble_normalizedSignTable`: doubling preserves
  the normalized sign table structure.
* `TauCeti.CayleyDickson.CDTower.negCount_cdDouble_formula`:
  `neg(cdDouble ε) = 2·neg(ε) + n²`.
* `TauCeti.CayleyDickson.CDTower.negCount_cdTower`:
  `2 · neg(cdTower k) = dim · (dim − 1)`.
* `TauCeti.CayleyDickson.CDTower.col_sum_eq_zero`:
  column sums vanish for non-identity columns.
* `TauCeti.CayleyDickson.CDTower.row_sum_eq_zero`:
  row sums vanish for non-identity rows.

## References

* R. D. Schafer, "On the algebras formed by the Cayley-Dickson process", 1954.
* J. C. Baez, "The Octonions", Bull. AMS 39 (2002), 145–205, §2.2.
-/

public section

open Matrix Complex

/-! ## Part I: Abstract spectral splitting -/

namespace TauCeti.CayleyDickson.Spectral

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Block conjugation -/

/-- Left multiplication: `Q · H` where `Q = fromBlocks 1 (-iI) 1 (iI)` and
`H = fromBlocks D X (-X) D`. -/
private theorem leftProduct (D X : Matrix n n ℂ) :
    fromBlocks (1 : Matrix n n ℂ) (-(I • 1)) 1 (I • 1) *
    fromBlocks D X (-X) D =
    fromBlocks (D + I • X) (X - I • D) (D - I • X) (X + I • D) := by
  simp only [fromBlocks_multiply, one_mul, neg_mul, mul_neg, neg_neg,
             smul_mul_assoc, sub_eq_add_neg]

/-- Right multiplication: `(Q · H) · Q'` where
`Q' = fromBlocks 1 1 (iI) (-iI)`. -/
private theorem rightProduct (D X : Matrix n n ℂ) :
    fromBlocks (D + I • X) (X - I • D) (D - I • X) (X + I • D) *
    fromBlocks (1 : Matrix n n ℂ) 1 (I • 1) (-(I • 1)) =
    fromBlocks (2 • (D + I • X)) 0 0 (2 • (D - I • X)) := by
  simp only [fromBlocks_multiply, mul_one, mul_neg, mul_smul_comm, smul_add,
             smul_sub, smul_smul, I_mul_I, neg_one_smul, sub_neg_eq_add]
  congr 1 <;> abel

/-- **Block conjugation**: `Q · [[D,X],[-X,D]] · Q' = 2 · ((D+iX) ⊕ (D-iX))`. -/
theorem blockConjugation (D X : Matrix n n ℂ) :
    fromBlocks (1 : Matrix n n ℂ) (-(I • 1)) 1 (I • 1) *
    (fromBlocks D X (-X) D *
     fromBlocks 1 1 (I • 1) (-(I • 1))) =
    2 • fromBlocks (D + I • X) 0 0 (D - I • X) := by
  rw [← mul_assoc, leftProduct, rightProduct]
  ext (i | i) (j | j) <;> simp [fromBlocks, two_smul]

/-! ### Invertibility of Q -/

private abbrev Q' (n : Type*) [Fintype n] [DecidableEq n] : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  fromBlocks (1 : Matrix n n ℂ) 1 (I • 1) (-(I • 1))

private lemma Q_mul_Q' :
    fromBlocks (1 : Matrix n n ℂ) (-(I • 1)) 1 (I • 1) * Q' n =
    (2 : ℂ) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) := by
  simp only [Q', fromBlocks_multiply, one_mul, mul_one, smul_mul_assoc, smul_smul,
             I_mul_I, neg_one_smul]
  ext (i | i) (j | j) <;>
    simp [fromBlocks, Matrix.one_apply, Sum.inl.injEq, Sum.inr.injEq,
          smul_eq_mul, I_mul_I] <;>
    split_ifs <;> norm_num

private lemma Q'_mul_Q :
    Q' n * fromBlocks (1 : Matrix n n ℂ) (-(I • 1)) 1 (I • 1) =
    (2 : ℂ) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) := by
  simp only [Q', fromBlocks_multiply, one_mul, mul_one, smul_mul_assoc,
             Algebra.mul_smul_comm]
  ext (i | i) (j | j) <;>
    simp [fromBlocks, Matrix.one_apply, Sum.inl.injEq, Sum.inr.injEq,
          smul_eq_mul, I_mul_I] <;>
    split_ifs <;> norm_num

private lemma Q_mul_half_Q' :
    fromBlocks (1 : Matrix n n ℂ) (-(I • 1)) 1 (I • 1) * ((2 : ℂ)⁻¹ • Q' n) = 1 := by
  rw [Algebra.mul_smul_comm, Q_mul_Q', smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

private lemma half_Q'_mul_Q :
    ((2 : ℂ)⁻¹ • Q' n) * fromBlocks (1 : Matrix n n ℂ) (-(I • 1)) 1 (I • 1) = 1 := by
  rw [smul_mul_assoc, Q'_mul_Q, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

private noncomputable def QUnit (n : Type*) [Fintype n] [DecidableEq n] :
    (Matrix (n ⊕ n) (n ⊕ n) ℂ)ˣ where
  val := fromBlocks (1 : Matrix n n ℂ) (-(I • 1)) 1 (I • 1)
  inv := (2 : ℂ)⁻¹ • Q' n
  val_inv := Q_mul_half_Q'
  inv_val := half_Q'_mul_Q

private theorem QUnit_inv_val :
    (↑(QUnit n) : Matrix _ _ ℂ)⁻¹ = (2 : ℂ)⁻¹ • Q' n :=
  Matrix.inv_eq_right_inv Q_mul_half_Q'

/-! ### Similarity and spectral splitting -/

private lemma blockConjEntries (D X : Matrix n n ℂ) :
    fromBlocks (1 : Matrix n n ℂ) (-(I • 1)) 1 (I • 1) *
    fromBlocks D X (-X) D * Q' n =
    (2 : ℂ) • fromBlocks (D + I • X) 0 0 (D - I • X) := by
  simp only [Q', fromBlocks_multiply, one_mul, mul_one, neg_mul, mul_neg, neg_neg,
             smul_mul_assoc, Algebra.mul_smul_comm]
  ext (i | i) (j | j) <;> simp [fromBlocks, smul_eq_mul, ← mul_assoc, I_mul_I] <;> ring

private lemma QConjH (D X : Matrix n n ℂ) :
    (↑(QUnit n) : Matrix _ _ ℂ) * fromBlocks D X (-X) D *
    (↑(QUnit n) : Matrix _ _ ℂ)⁻¹ =
    fromBlocks (D + I • X) 0 0 (D - I • X) := by
  rw [QUnit_inv_val, Algebra.mul_smul_comm]
  change (2 : ℂ)⁻¹ •
    (fromBlocks (1 : Matrix n n ℂ) (-(I • 1)) 1 (I • 1) *
     fromBlocks D X (-X) D * Q' n) = _
  rw [blockConjEntries, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-- **CD Spectral Splitting Theorem**: The characteristic polynomial of a CD-structured
block matrix `[[D, X], [-X, D]]` factors as `χ(D+iX) · χ(D-iX)`.

This is a purely algebraic factorization valid for any complex matrices `D` and `X`.
When applied to real blocks (Hermitian `D`, skew-Hermitian `X`), the factors
`D ± iX` are conjugate transposes and their eigenvalues pair as conjugates. -/
theorem cdSpectralSplitting (D X : Matrix n n ℂ) :
    (fromBlocks D X (-X) D).charpoly =
    (D + I • X).charpoly * (D - I • X).charpoly := by
  have hconj := Matrix.charpoly_units_conj (QUnit n) (fromBlocks D X (-X) D)
  rw [QConjH] at hconj
  rw [← hconj]
  exact Matrix.charpoly_fromBlocks_zero₂₁ _ 0 _

/-! ### Trace and Hermitian corollaries -/

omit [DecidableEq n] in
/-- **Trace identity**: `Tr([[D,X],[-X,D]]) = 2 · Tr(D)`. -/
theorem traceIdentity (D X : Matrix n n ℂ) :
    trace (fromBlocks D X (-X) D) = 2 * trace D := by
  rw [trace_fromBlocks]; ring

/-- If `D` is Hermitian and `X` is skew-Hermitian, then `D + iX` is Hermitian:
`(D + iX)ᴴ = D + iX`. -/
theorem hermitianBlock {n : Type*}
    (D X : Matrix n n ℂ) (hD : Dᴴ = D) (hX : Xᴴ = -X) :
    (D + I • X)ᴴ = D + I • X := by
  simp only [conjTranspose_add, conjTranspose_smul, hD, hX,
    Complex.star_def, Complex.conj_I, neg_smul, smul_neg, neg_neg]

end TauCeti.CayleyDickson.Spectral

/-! ## Part II: Concrete CD sign tower -/

namespace TauCeti.CayleyDickson.CDTower

/-! ### Core definitions -/

/-- The CD doubling rule for sign tables: given a sign table `ε` on `Fin n`,
produce the doubled sign table on `Fin (n + n)` via the 4-block rule:
- UL: `ε(i, j)` (identity)
- UR: `ε(j − n, i)` (right multiplication)
- LL: `conjSign(j) · ε(i − n, j)` (conjugation)
- LR: `−conjSign(j − n) · ε(j − n, i − n)` (anti-conjugated right mult) -/
def cdDouble {n : ℕ} (eps : Fin n → Fin n → ℤ) : Fin (n + n) → Fin (n + n) → ℤ :=
  fun i j =>
    if hi : i.val < n then
      if hj : j.val < n then
        eps ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else
        eps ⟨j.val - n, by omega⟩ ⟨i.val, hi⟩
    else
      if hj : j.val < n then
        (if j.val = 0 then 1 else -1) * eps ⟨i.val - n, by omega⟩ ⟨j.val, hj⟩
      else
        -((if j.val = n then 1 else -1) * eps ⟨j.val - n, by omega⟩ ⟨i.val - n, by omega⟩)

/-- Dimension of the CD tower at level `k`. Equals `2^k` but defined recursively
so that `cdTowerDim (k + 1) = cdTowerDim k + cdTowerDim k` holds definitionally. -/
def cdTowerDim : ℕ → ℕ
  | 0 => 1
  | k + 1 => cdTowerDim k + cdTowerDim k

@[simp] theorem cdTowerDim_eq (k : ℕ) : cdTowerDim k = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [cdTowerDim, ih, pow_succ]; ring

/-- The CD tower: iterated doubling from the trivial `1×1` sign table.
Level 0 is `Fin 1` (ℝ), level 1 is `Fin 2` (ℂ), etc. -/
def cdTower : (k : ℕ) → (Fin (cdTowerDim k) → Fin (cdTowerDim k) → ℤ)
  | 0 => fun _ _ => 1
  | k + 1 => cdDouble (cdTower k)

/-- A normalized sign table for the CD product: first row all +1 (identity acts
trivially on the right), first column all +1 (identity acts trivially on the left),
and all entries are ±1. This does not encode a group 2-cocycle identity. -/
structure IsNormalizedSignTable {n : ℕ} (eps : Fin n → Fin n → ℤ) : Prop where
  row0 : ∀ i j : Fin n, i.val = 0 → eps i j = 1
  col0 : ∀ i j : Fin n, j.val = 0 → eps i j = 1
  pm1  : ∀ i j : Fin n, eps i j = 1 ∨ eps i j = -1

/-! ### Block simplification lemmas -/

@[simp] theorem cdDouble_UL {n : ℕ} (eps : Fin n → Fin n → ℤ) (i j : Fin n) :
    cdDouble eps (Fin.castAdd n i) (Fin.castAdd n j) = eps i j := by
  unfold cdDouble; simp only [Fin.val_castAdd]
  rw [dite_eq_left i.isLt, dite_eq_left j.isLt]

@[simp] theorem cdDouble_UR {n : ℕ} (eps : Fin n → Fin n → ℤ) (i j : Fin n) :
    cdDouble eps (Fin.castAdd n i) (Fin.natAdd n j) = eps j i := by
  unfold cdDouble; simp only [Fin.val_castAdd, Fin.val_natAdd]
  rw [dite_eq_left i.isLt, dite_eq_right (by omega : ¬(n + ↑j < n))]; simp

@[simp] theorem cdDouble_LL {n : ℕ} (eps : Fin n → Fin n → ℤ) (i j : Fin n) :
    cdDouble eps (Fin.natAdd n i) (Fin.castAdd n j) =
    (if j.val = 0 then 1 else -1) * eps i j := by
  unfold cdDouble; simp only [Fin.val_castAdd, Fin.val_natAdd]
  rw [dite_eq_right (by omega : ¬(n + ↑i < n)), dite_eq_left j.isLt]; simp

@[simp] theorem cdDouble_LR {n : ℕ} (eps : Fin n → Fin n → ℤ) (i j : Fin n) :
    cdDouble eps (Fin.natAdd n i) (Fin.natAdd n j) =
    -((if j.val = 0 then 1 else -1) * eps j i) := by
  unfold cdDouble; simp only [Fin.val_natAdd]
  rw [dite_eq_right (by omega : ¬(n + ↑i < n)), dite_eq_right (by omega : ¬(n + ↑j < n))]; simp

/-! ### Sign table preservation -/

private lemma pm_mul_pm {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a * b = 1 ∨ a * b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

private lemma neg_pm {a : ℤ} (ha : a = 1 ∨ a = -1) : -a = 1 ∨ -a = -1 := by
  rcases ha with rfl | rfl <;> simp

private lemma ite_pm (p : Prop) [Decidable p] :
    (if p then (1 : ℤ) else -1) = 1 ∨ (if p then (1 : ℤ) else -1) = -1 := by
  by_cases h : p <;> simp [h]

/-- `cdDouble` preserves the normalized sign table structure: row-0 all +1, col-0
all +1, all entries ±1. This is the core of the inductive tower construction. -/
theorem cdDouble_normalizedSignTable {n : ℕ} {eps : Fin n → Fin n → ℤ}
    (h : IsNormalizedSignTable eps) : IsNormalizedSignTable (cdDouble eps) where
  row0 := by
    intro i j hi; unfold cdDouble
    by_cases h1 : i.val < n
    · rw [dite_eq_left h1]
      by_cases h2 : j.val < n
      · rw [dite_eq_left h2]; exact h.row0 ⟨i.val, h1⟩ ⟨j.val, h2⟩ hi
      · rw [dite_eq_right h2]; exact h.col0 ⟨j.val - n, by omega⟩ ⟨i.val, h1⟩ hi
    · exfalso; omega
  col0 := by
    intro i j hj; unfold cdDouble
    by_cases h1 : i.val < n
    · rw [dite_eq_left h1]
      by_cases h2 : j.val < n
      · rw [dite_eq_left h2]; exact h.col0 ⟨i.val, h1⟩ ⟨j.val, h2⟩ hj
      · exfalso; omega
    · rw [dite_eq_right h1]
      by_cases h2 : j.val < n
      · rw [dite_eq_left h2, ite_eq_left hj, one_mul]
        exact h.col0 ⟨i.val - n, by omega⟩ ⟨j.val, h2⟩ hj
      · exfalso; omega
  pm1 := by
    intro i j; unfold cdDouble
    by_cases h1 : i.val < n
    · rw [dite_eq_left h1]
      by_cases h2 : j.val < n
      · rw [dite_eq_left h2]; exact h.pm1 _ _
      · rw [dite_eq_right h2]; exact h.pm1 _ _
    · rw [dite_eq_right h1]
      by_cases h2 : j.val < n
      · rw [dite_eq_left h2]; exact pm_mul_pm (ite_pm _) (h.pm1 _ _)
      · rw [dite_eq_right h2]; exact neg_pm (pm_mul_pm (ite_pm _) (h.pm1 _ _))

private lemma trivial_normalizedSignTable :
    IsNormalizedSignTable (fun (_ _ : Fin 1) => (1 : ℤ)) where
  row0 := fun _ _ _ => rfl
  col0 := fun _ _ _ => rfl
  pm1  := fun _ _ => Or.inl rfl

/-- Every level of the CD tower is a valid normalized sign table. -/
theorem cdTower_normalizedSignTable (k : ℕ) : IsNormalizedSignTable (cdTower k) := by
  induction k with
  | zero => exact trivial_normalizedSignTable
  | succ k ih => exact cdDouble_normalizedSignTable ih

/-! ### Sign counting -/

/-- Count of negative entries in a row of a sign table. -/
def rowNegCount {n : ℕ} (eps : Fin n → Fin n → ℤ) (i : Fin n) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter fun j => eps i j = -1).card

/-- Total count of negative entries in a sign table. -/
def negCount {n : ℕ} (eps : Fin n → Fin n → ℤ) : ℕ :=
  ∑ i : Fin n, rowNegCount eps i

/-! #### Pointwise indicator identities -/

private lemma ind_conj_add {e : ℤ} {j_val : ℕ}
    (he : e = 1 ∨ e = -1) (hj0 : j_val = 0 → e = 1) :
    (if (if j_val = 0 then (1:ℤ) else -1) * e = -1 then (1:ℤ) else 0) +
    (if e = -1 then (1:ℤ) else 0) = if j_val ≠ 0 then 1 else 0 := by
  by_cases hj : j_val = 0 <;> [simp [hj, hj0 hj]; rcases he with rfl | rfl <;> simp [hj]]

private lemma ind_neg_conj_sub {e : ℤ} {j_val : ℕ}
    (he : e = 1 ∨ e = -1) (hj0 : j_val = 0 → e = 1) :
    (if -((if j_val = 0 then (1:ℤ) else -1) * e) = -1 then (1:ℤ) else 0) -
    (if e = -1 then (1:ℤ) else 0) = if j_val = 0 then 1 else 0 := by
  by_cases hj : j_val = 0 <;> [simp [hj, hj0 hj]; rcases he with rfl | rfl <;> simp [hj]]

/-! #### Finite sum helpers -/

private lemma fin_val_eq_zero_iff {n : ℕ} (hn : 0 < n) (j : Fin n) :
    j.val = 0 ↔ j = ⟨0, hn⟩ := ⟨fun h => Fin.ext h, fun h => by rw [h]⟩

private lemma sum_ind_zero (n : ℕ) :
    ∑ j : Fin n, (if (j : Fin n).val = 0 then (1:ℤ) else 0) =
    if 0 < n then 1 else 0 := by
  by_cases hn : 0 < n
  · simp_rw [fin_val_eq_zero_iff hn, Finset.sum_ite_eq', Finset.mem_univ]; simp [hn]
  · have hn0 : n = 0 := by omega
    subst hn0; simp

private lemma sum_ind_nonzero (n : ℕ) :
    ∑ j : Fin n, (if (j : Fin n).val ≠ 0 then (1:ℤ) else 0) =
    ↑n - (if 0 < n then 1 else 0) := by
  have h3 : ∀ j : Fin n,
      (if (j : Fin n).val ≠ 0 then (1:ℤ) else 0) =
      1 - (if (j : Fin n).val = 0 then 1 else 0) := by
    intro j; by_cases h : j.val = 0 <;> simp [h]
  simp_rw [h3, Finset.sum_sub_distrib, sum_ind_zero]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

private lemma n_mul_pred (n : ℕ) :
    (↑n : ℤ) * (↑n - (if 0 < n then 1 else 0)) = ↑n * (↑n - 1) := by
  by_cases hn : 0 < n
  · simp [hn]
  · have hn0 : n = 0 := by omega
    subst hn0; simp

private lemma n_mul_ind (n : ℕ) :
    (↑n : ℤ) * (if 0 < n then 1 else 0) = ↑n := by
  by_cases hn : 0 < n
  · simp [hn]
  · have hn0 : n = 0 := by omega
    subst hn0; simp

/-- **Sign counting recurrence (∀n)**: for any normalized sign table `ε` on `Fin n`,
`negCount(cdDouble ε) = 2 · negCount(ε) + n²`. -/
theorem negCount_cdDouble_formula {n : ℕ} {eps : Fin n → Fin n → ℤ}
    (h : IsNormalizedSignTable eps) :
    negCount (cdDouble eps) = 2 * negCount eps + n * n := by
  suffices hsuff : (negCount (cdDouble eps) : ℤ) = ↑(2 * negCount eps + n * n) by
    exact_mod_cast hsuff
  push_cast
  simp only [negCount, rowNegCount]; simp_rw [Finset.card_filter]; push_cast
  rw [Fin.sum_univ_add]
  simp_rw [Fin.sum_univ_add, cdDouble_UL, cdDouble_UR, cdDouble_LL, cdDouble_LR,
    Finset.sum_add_distrib]
  set N := ∑ i : Fin n, ∑ j : Fin n, (if eps i j = -1 then (1:ℤ) else 0) with hN
  have hUR : ∑ i : Fin n, ∑ j : Fin n, (if eps j i = -1 then (1:ℤ) else 0) = N :=
    Finset.sum_comm
  have hLL : (∑ i : Fin n, ∑ j : Fin n,
      (if (if (j : Fin n).val = 0 then (1:ℤ) else -1) * eps i j = -1 then 1 else 0)) + N =
      ↑n * (↑n - 1) := by
    rw [hN, ← Finset.sum_add_distrib]; simp_rw [← Finset.sum_add_distrib]
    simp_rw [ind_conj_add (h.pm1 _ _) (fun hj => h.col0 _ _ hj), sum_ind_nonzero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    exact n_mul_pred n
  have hLR : (∑ i : Fin n, ∑ j : Fin n,
      (if -((if (j : Fin n).val = 0 then (1:ℤ) else -1) * eps j i) = -1 then 1 else 0)) -
      (∑ i : Fin n, ∑ j : Fin n, (if eps j i = -1 then (1:ℤ) else 0)) = ↑n := by
    rw [← Finset.sum_sub_distrib]; simp_rw [← Finset.sum_sub_distrib]
    simp_rw [ind_neg_conj_sub (h.pm1 _ _) (fun hj => h.row0 _ _ hj), sum_ind_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    exact n_mul_ind n
  linarith

/-- **Master counting formula (∀k)**: `2 · negCount(cdTower k) = dim · (dim − 1)`,
i.e. the total number of −1 entries in the sign table equals `C(2^k, 2)`.
This includes diagonal entries `ε(i, i) = −1` for `i ≥ 1` as well as
off-diagonal negative entries. -/
theorem negCount_cdTower (k : ℕ) :
    2 * (negCount (cdTower k) : ℤ) =
    (cdTowerDim k : ℤ) * ((cdTowerDim k : ℤ) - 1) := by
  induction k with
  | zero => simp [cdTower, cdTowerDim, negCount, rowNegCount]
  | succ k ih =>
    simp only [cdTower, cdTowerDim]
    rw [negCount_cdDouble_formula (cdTower_normalizedSignTable k)]
    push_cast; nlinarith

/-! ### Column and row cancellation -/

private lemma cdTowerDim_pos (k : ℕ) : 0 < cdTowerDim k := by
  rw [cdTowerDim_eq]; positivity

/-- Decompose a conjSign-weighted sum:
`Σ_b (if b=0 then 1 else −1) · f(b) = 2 · f(0) − Σ f`. -/
private lemma conjSign_sum {n : ℕ} (f : Fin n → ℤ) (hn : 0 < n) :
    ∑ b : Fin n, (if (b : Fin n).val = 0 then (1 : ℤ) else -1) * f b =
    2 * f ⟨0, hn⟩ - ∑ b : Fin n, f b := by
  have h : ∀ b : Fin n,
      (if b.val = 0 then (1 : ℤ) else -1) * f b =
      -(f b) + 2 * (if b = ⟨0, hn⟩ then f b else 0) := by
    intro b; by_cases hb : b.val = 0
    · have : b = ⟨0, hn⟩ := Fin.ext hb; subst this; simp; ring
    · have : b ≠ ⟨0, hn⟩ := fun h' => hb (by rw [h'])
      simp only [show ¬(b.val = 0) from hb, ite_false, this, ite_false]; ring
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-! #### Column cancellation for old columns (j < n) -/

private theorem cancel_col_old (k : ℕ) (j : Fin (cdTowerDim k)) (hj : j.val ≠ 0) :
    ∑ i : Fin (cdTowerDim k + cdTowerDim k),
      cdDouble (cdTower k) i (Fin.castAdd (cdTowerDim k) j) = 0 := by
  rw [Fin.sum_univ_add]
  simp_rw [cdDouble_UL, cdDouble_LL]
  rw [← Finset.sum_add_distrib]
  simp only [hj, ite_false]
  exact Finset.sum_eq_zero (fun a _ => by ring)

/-! #### Column cancellation for new columns (j ≥ n) -/

private theorem cancel_col_new (k : ℕ)
    (ihrow : ∀ i : Fin (cdTowerDim k), i.val ≠ 0 →
      ∑ j : Fin (cdTowerDim k), cdTower k i j = 0)
    (j' : Fin (cdTowerDim k)) :
    ∑ i : Fin (cdTowerDim k + cdTowerDim k),
      cdDouble (cdTower k) i (Fin.natAdd (cdTowerDim k) j') = 0 := by
  rw [Fin.sum_univ_add]
  simp_rw [cdDouble_UR, cdDouble_LR, Finset.sum_neg_distrib, ← Finset.mul_sum]
  by_cases hj0 : j'.val = 0
  · rw [ite_eq_left hj0]; linarith
  · rw [ite_eq_right hj0]; linarith [ihrow j' hj0]

/-! #### Row cancellation for old rows (i < n) -/

private theorem cancel_row_old (k : ℕ)
    (ihcol : ∀ j : Fin (cdTowerDim k), j.val ≠ 0 →
      ∑ i : Fin (cdTowerDim k), cdTower k i j = 0)
    (ihrow : ∀ i : Fin (cdTowerDim k), i.val ≠ 0 →
      ∑ j : Fin (cdTowerDim k), cdTower k i j = 0)
    (i : Fin (cdTowerDim k)) (hi : i.val ≠ 0) :
    ∑ j : Fin (cdTowerDim k + cdTowerDim k),
      cdDouble (cdTower k) (Fin.castAdd (cdTowerDim k) i) j = 0 := by
  rw [Fin.sum_univ_add]
  simp_rw [cdDouble_UL, cdDouble_UR]
  linarith [ihrow i hi, ihcol i hi]

/-! #### Row cancellation for new rows (i ≥ n) -/

private theorem cancel_row_new (k : ℕ)
    (ihcol : ∀ j : Fin (cdTowerDim k), j.val ≠ 0 →
      ∑ i : Fin (cdTowerDim k), cdTower k i j = 0)
    (ihrow : ∀ i : Fin (cdTowerDim k), i.val ≠ 0 →
      ∑ j : Fin (cdTowerDim k), cdTower k i j = 0)
    (i' : Fin (cdTowerDim k)) :
    ∑ j : Fin (cdTowerDim k + cdTowerDim k),
      cdDouble (cdTower k) (Fin.natAdd (cdTowerDim k) i') j = 0 := by
  rw [Fin.sum_univ_add]
  simp_rw [cdDouble_LL, cdDouble_LR, Finset.sum_neg_distrib]
  have hc := cdTower_normalizedSignTable k
  have hn := cdTowerDim_pos k
  rw [conjSign_sum (fun b => cdTower k i' b) hn,
      conjSign_sum (fun b => cdTower k b i') hn]
  simp only [show cdTower k i' ⟨0, hn⟩ = 1 from hc.col0 i' ⟨0, hn⟩ rfl,
              show cdTower k ⟨0, hn⟩ i' = 1 from hc.row0 ⟨0, hn⟩ i' rfl]
  by_cases hi0 : i'.val = 0
  · have s1 : ∑ b, cdTower k i' b = ↑(cdTowerDim k) := by
      conv_lhs => arg 2; ext b; rw [show i' = ⟨0, hn⟩ from Fin.ext hi0, hc.row0 _ _ rfl]
      simp [Finset.sum_const, Fintype.card_fin]
    have s2 : ∑ b, cdTower k b i' = ↑(cdTowerDim k) := by
      conv_lhs => arg 2; ext b; rw [show i' = ⟨0, hn⟩ from Fin.ext hi0, hc.col0 _ _ rfl]
      simp [Finset.sum_const, Fintype.card_fin]
    linarith
  · linarith [ihrow i' hi0, ihcol i' hi0]

/-- Combined column and row cancellation: both column and row sums vanish for all
non-identity indices, proved by simultaneous induction on the tower level. -/
private theorem cancel_combined (k : ℕ) :
    (∀ j : Fin (cdTowerDim k), j.val ≠ 0 →
      ∑ i : Fin (cdTowerDim k), cdTower k i j = 0) ∧
    (∀ i : Fin (cdTowerDim k), i.val ≠ 0 →
      ∑ j : Fin (cdTowerDim k), cdTower k i j = 0) := by
  induction k with
  | zero =>
    exact ⟨fun j hj => absurd (show j.val = 0 from Nat.lt_one_iff.mp j.isLt) hj,
           fun i hi => absurd (show i.val = 0 from Nat.lt_one_iff.mp i.isLt) hi⟩
  | succ k ih =>
    obtain ⟨ihcol, ihrow⟩ := ih
    -- cdTowerDim (k+1) = cdTowerDim k + cdTowerDim k definitionally
    set N := cdTowerDim k
    constructor
    · intro j hj
      change ∑ i, cdDouble (cdTower k) i j = 0
      have hj_lt : j.val < N + N := j.isLt
      by_cases hjn : j.val < N
      · have hjeq : j = Fin.castAdd N ⟨j.val, hjn⟩ := Fin.ext (by simp)
        rw [hjeq]; exact cancel_col_old k ⟨j.val, hjn⟩ hj
      · have hj' : j.val - N < N := by omega
        have hjeq : j = Fin.natAdd N ⟨j.val - N, hj'⟩ :=
          Fin.ext (by simp [Fin.natAdd]; omega)
        rw [hjeq]; exact cancel_col_new k ihrow ⟨j.val - N, hj'⟩
    · intro i hi
      change ∑ j, cdDouble (cdTower k) i j = 0
      have hi_lt : i.val < N + N := i.isLt
      by_cases hin : i.val < N
      · have hieq : i = Fin.castAdd N ⟨i.val, hin⟩ := Fin.ext (by simp)
        rw [hieq]; exact cancel_row_old k ihcol ihrow ⟨i.val, hin⟩ hi
      · have hi' : i.val - N < N := by omega
        have hieq : i = Fin.natAdd N ⟨i.val - N, hi'⟩ :=
          Fin.ext (by simp [Fin.natAdd]; omega)
        rw [hieq]; exact cancel_row_new k ihcol ihrow ⟨i.val - N, hi'⟩

/-- **Column sum cancellation**: column sums of the CD sign table vanish for
non-identity columns at every level of the CD tower. -/
theorem col_sum_eq_zero (k : ℕ) (j : Fin (cdTowerDim k)) (hj : j.val ≠ 0) :
    ∑ i : Fin (cdTowerDim k), cdTower k i j = 0 :=
  (cancel_combined k).1 j hj

/-- **Row sum cancellation**: row sums of the CD sign table vanish for non-identity
rows at every level of the CD tower. Equivalently, for `i ≥ 1`,
`∑ⱼ ε(i, j) = 0`. -/
theorem row_sum_eq_zero (k : ℕ) (i : Fin (cdTowerDim k)) (hi : i.val ≠ 0) :
    ∑ j : Fin (cdTowerDim k), cdTower k i j = 0 :=
  (cancel_combined k).2 i hi

end TauCeti.CayleyDickson.CDTower
