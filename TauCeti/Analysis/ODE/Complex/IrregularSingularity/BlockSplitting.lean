/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
import TauCeti.LinearAlgebra.Matrix.Charpoly.Sylvester
import TauCeti.RingTheory.PowerSeries.Matrix.Gauge

/-!
# Formal gauge transformations and formal block splitting

Let `R` be a commutative ring. A linear system `z^(r+1) Y′ = A(z) Y` of Poincaré rank `r` at
`z = 0` with formal coefficients is given by a square matrix `A` over `R⟦X⟧`. A matrix `T` over
`R⟦X⟧` is a *formal gauge transformation* from the system with matrix `B` to the one with matrix
`A` when `X^(r+1) T′ = A T - T B`, with the derivative taken entrywise
(`TauCeti.IsFormalGauge r A B T`); then `Y = T Y₀` solves the `A`-system whenever `Y₀` solves the
`B`-system. Gauge transformations compose (`TauCeti.IsFormalGauge.mul`).

Let `p : ι → κ` label the indices, and let the constant term `A(0)` be block diagonal for `p`, with
diagonal blocks `TauCeti.leadingBlock A p a` whose characteristic polynomials are pairwise
coprime. For `r ≥ 1` the formal block splitting theorem
(`TauCeti.existsUnique_formalBlockSplitting`) says that there is exactly one pair `(T, B)` with
`T(0) = 1`, every coefficient of positive order of `T` vanishing on the diagonal blocks, `B` block
diagonal, and `X^(r+1) T′ = A T - T B`. So the system splits formally into systems of the sizes of
the blocks.

The coefficient of `Xᵏ` of the equation determines the coefficients `Tₖ` and `Bₖ` from those of
lower order: the term of order `k` of `X^(r+1) T′` is `(k - r) Tₖ₋ᵣ`, of lower order since
`r ≥ 1`, the diagonal blocks of the equation give `Bₖ`, and the off-diagonal blocks are the
Sylvester equation `A(0) Tₖ - Tₖ A(0) = (known)`, uniquely solvable by the coprimality of the
blocks (`Matrix.existsUnique_mul_sub_mul_eq_of_blockDiagonal`). Solutions modulo `X^(k+1)` are
therefore unique, every solution modulo `X^(k+1)` extends to one modulo `X^(k+2)`, and the
solutions modulo all powers of `X` fit together to the splitting. For `r = 0` the statement
fails: the order-one equation of the entry `(0, 1)` of the system `[[1, X], [0, 0]]` reads
`t₁ = t₁ + 1`.

## Main definitions

* `Matrix.formalDeriv T`: the entrywise formal derivative of a matrix of power series.
* `TauCeti.IsFormalGauge r A B T`: `X^(r+1) T′ = A T - T B`.
* `TauCeti.leadingBlock A p a`: the block of the constant term `A(0)` on the indices labelled `a`.

## Main results

* `Matrix.formalDeriv_mul`: the Leibniz rule for the entrywise derivative.
* `TauCeti.isFormalGauge_one`, `TauCeti.IsFormalGauge.mul`: the identity is a gauge
  transformation from every system to itself, and gauge transformations compose.
* `TauCeti.existsUnique_formalBlockSplitting`: the formal block splitting.

## References

* W. Wasow, *Linear Turning Point Theory*, Applied Mathematical Sciences 54, Springer, 1985, §2.3,
  p. 16, for the formal block diagonalization, adapted here to the irregular point and to
  coefficients in a commutative ring.
* M. Loday-Richaud, *Divergent Series, Summability and Resurgence II*, Lecture Notes in
  Mathematics 2154, Springer, 2016, (3.8), p. 76, for the homological system.
-/

public section

open PowerSeries

namespace Matrix

section CommSemiring

variable {l m n R : Type*} [CommSemiring R]

/-- The entrywise formal derivative of a matrix of power series. -/
noncomputable def formalDeriv (T : Matrix m n R⟦X⟧) : Matrix m n R⟦X⟧ :=
  T.map fun f ↦ d⁄dX f

/-- The derivative is taken entry by entry. -/
theorem formalDeriv_def (T : Matrix m n R⟦X⟧) : T.formalDeriv = T.map fun f ↦ d⁄dX f :=
  (rfl)

/-- The entries of the derivative are the derivatives of the entries. -/
@[simp]
theorem formalDeriv_apply (T : Matrix m n R⟦X⟧) (i : m) (j : n) :
    T.formalDeriv i j = d⁄dX (T i j) :=
  (rfl)

/-- The derivative of the zero matrix vanishes. -/
@[simp]
theorem formalDeriv_zero : (0 : Matrix m n R⟦X⟧).formalDeriv = 0 := by
  ext
  simp

/-- The derivative is additive. -/
@[simp]
theorem formalDeriv_add (T U : Matrix m n R⟦X⟧) :
    (T + U).formalDeriv = T.formalDeriv + U.formalDeriv := by
  ext
  simp

/-- The derivative of the identity matrix vanishes. -/
@[simp]
theorem formalDeriv_one [DecidableEq n] : (1 : Matrix n n R⟦X⟧).formalDeriv = 0 :=
  Derivation.map_matrix_one d⁄dX

/-- The derivative of a matrix of constants vanishes. -/
@[simp]
theorem formalDeriv_map_C (M : Matrix m n R) : (M.map C).formalDeriv = 0 := by
  ext
  simp

/-- The Leibniz rule for a scalar multiple. -/
@[simp]
theorem formalDeriv_smul (f : R⟦X⟧) (T : Matrix m n R⟦X⟧) :
    (f • T).formalDeriv = d⁄dX f • T + f • T.formalDeriv := by
  ext i j : 1
  simp only [formalDeriv_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    Derivation.leibniz]
  ring

/-- The Leibniz rule for the entrywise derivative of a matrix product. -/
theorem formalDeriv_mul [Fintype m] (T : Matrix l m R⟦X⟧) (U : Matrix m n R⟦X⟧) :
    (T * U).formalDeriv = T.formalDeriv * U + T * U.formalDeriv :=
  Derivation.map_matrix_mul d⁄dX T U

/-- The coefficient matrices of the derivative: `(T′)ₖ = (k + 1) Tₖ₊₁`. -/
theorem map_coeff_formalDeriv (T : Matrix m n R⟦X⟧) (k : ℕ) :
    T.formalDeriv.map (coeff k) = (k + 1) • T.map (coeff (k + 1)) :=
  map_coeff_map_derivative T k

end CommSemiring

/-- The derivative commutes with subtraction. -/
@[simp]
theorem formalDeriv_sub {m n R : Type*} [CommRing R] (T U : Matrix m n R⟦X⟧) :
    (T - U).formalDeriv = T.formalDeriv - U.formalDeriv := by
  ext
  simp

end Matrix

namespace TauCeti

open Matrix

section Gauge

variable {l m n R : Type*} [CommRing R] [Fintype m] [Fintype n]

/-- `T` is a formal gauge transformation of Poincaré rank `r` from `B` to `A`:
`X^(r+1) T′ = A T - T B`, so that `Y = T Y₀` solves `z^(r+1) Y′ = A Y` when
`z^(r+1) Y₀′ = B Y₀`. -/
def IsFormalGauge (r : ℕ) (A : Matrix m m R⟦X⟧) (B : Matrix n n R⟦X⟧) (T : Matrix m n R⟦X⟧) :
    Prop :=
  (X ^ (r + 1) : R⟦X⟧) • T.formalDeriv = A * T - T * B

/-- The defining equation of a formal gauge transformation. -/
theorem isFormalGauge_iff {r : ℕ} {A : Matrix m m R⟦X⟧} {B : Matrix n n R⟦X⟧}
    {T : Matrix m n R⟦X⟧} :
    IsFormalGauge r A B T ↔ (X ^ (r + 1) : R⟦X⟧) • T.formalDeriv = A * T - T * B :=
  Iff.rfl

/-- The identity is a formal gauge transformation from every system to itself. -/
theorem isFormalGauge_one [DecidableEq m] (r : ℕ) (A : Matrix m m R⟦X⟧) :
    IsFormalGauge r A A 1 := by
  rw [isFormalGauge_iff, formalDeriv_one, smul_zero, Matrix.mul_one, Matrix.one_mul, sub_self]

/-- Formal gauge transformations compose: if `T` carries `B` to `A` and `U` carries `C` to `B`,
then `T * U` carries `C` to `A`. -/
theorem IsFormalGauge.mul [Fintype l] {r : ℕ} {A : Matrix m m R⟦X⟧} {B : Matrix n n R⟦X⟧}
    {C : Matrix l l R⟦X⟧} {T : Matrix m n R⟦X⟧} {U : Matrix n l R⟦X⟧} (hT : IsFormalGauge r A B T)
    (hU : IsFormalGauge r B C U) : IsFormalGauge r A C (T * U) := by
  rw [isFormalGauge_iff] at hT hU ⊢
  rw [formalDeriv_mul, smul_add, ← Matrix.smul_mul, ← Matrix.mul_smul, hT, hU]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel

end Gauge

section Splitting

variable {ι κ R : Type*}

/-- The leading block of `A` at the label `a` of a partition `p` of the indices: the constant
terms of the entries with both indices labelled `a`. -/
def leadingBlock [Semiring R] (A : Matrix ι ι R⟦X⟧) (p : ι → κ) (a : κ) :
    Matrix {i // p i = a} {i // p i = a} R :=
  (A.map constantCoeff).submatrix Subtype.val Subtype.val

/-- The leading block is a submatrix of the constant term. -/
theorem leadingBlock_def [Semiring R] (A : Matrix ι ι R⟦X⟧) (p : ι → κ) (a : κ) :
    leadingBlock A p a = (A.map constantCoeff).submatrix Subtype.val Subtype.val :=
  (rfl)

/-- The leading block is the diagonal block of the constant term. -/
theorem leadingBlock_eq_toSquareBlock [Semiring R] (A : Matrix ι ι R⟦X⟧) (p : ι → κ) (a : κ) :
    leadingBlock A p a = (A.map constantCoeff).toSquareBlock p a :=
  (rfl)

/-- The entries of the leading block are the constant terms of the entries of `A`. -/
@[simp]
theorem leadingBlock_apply [Semiring R] (A : Matrix ι ι R⟦X⟧) (p : ι → κ) (a : κ)
    (i j : {i // p i = a}) : leadingBlock A p a i j = constantCoeff (A i j) :=
  (rfl)

variable [CommRing R]

/-- The term `X^(r+1) D′` of order `k` vanishes when the coefficients of `D` vanish below
order `k`, since `r ≥ 1`. -/
private theorem map_coeff_X_pow_smul_formalDeriv {r k : ℕ} (hr : 1 ≤ r) {D : Matrix ι ι R⟦X⟧}
    (hD : ∀ j < k, D.map (coeff j) = 0) :
    ((X ^ (r + 1) : R⟦X⟧) • D.formalDeriv).map (coeff k) = 0 := by
  ext a b
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, coeff_X_pow_mul', Matrix.zero_apply]
  split_ifs with h
  · have hk : k - (r + 1) + 1 = k - r := by omega
    have := congrFun (congrFun (hD (k - r) (by omega)) a) b
    simp only [Matrix.map_apply, Matrix.zero_apply] at this
    rw [formalDeriv_apply, coeff_derivative, hk, this, zero_mul]
  · rfl

variable [Fintype ι]

/-- The coefficient of order `k` of the gauge equation depends on the coefficients of order below
`k` of `T` and `B` only through the term `A(0) Tₖ - Tₖ B(0) - T(0) Bₖ`. -/
private theorem map_coeff_residual {r k : ℕ} (hr : 1 ≤ r) (A : Matrix ι ι R⟦X⟧)
    {T T' B B' : Matrix ι ι R⟦X⟧} (hT : ∀ j < k, (T - T').map (coeff j) = 0)
    (hB : ∀ j < k, (B - B').map (coeff j) = 0) :
    (A * T - T * B - (X ^ (r + 1) : R⟦X⟧) • T.formalDeriv).map (coeff k) =
      (A * T' - T' * B' - (X ^ (r + 1) : R⟦X⟧) • T'.formalDeriv).map (coeff k) +
        (A.map constantCoeff * (T - T').map (coeff k) -
          (T - T').map (coeff k) * B.map constantCoeff -
            T'.map constantCoeff * (B - B').map (coeff k)) := by
  have e : A * T - T * B - (X ^ (r + 1) : R⟦X⟧) • T.formalDeriv =
      (A * T' - T' * B' - (X ^ (r + 1) : R⟦X⟧) • T'.formalDeriv) +
        (A * (T - T') - (T - T') * B - T' * (B - B') -
          (X ^ (r + 1) : R⟦X⟧) • (T - T').formalDeriv) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, formalDeriv_sub, smul_sub]
    abel
  rw [e]
  generalize T - T' = D at hT ⊢
  generalize B - B' = E at hB ⊢
  simp only [Matrix.map_add _ (map_add (coeff k)), Matrix.map_sub _ (map_sub (coeff k))]
  rw [map_coeff_matrix_mul_of_forall_lt_right _ hT,
    map_coeff_matrix_mul_of_forall_lt_left _ hT, map_coeff_matrix_mul_of_forall_lt_right _ hB,
    map_coeff_X_pow_smul_formalDeriv hr hT, sub_zero]

variable [DecidableEq ι]

/-- `(T, B)` has the shape of the block splitting of `A` for `p` and solves the gauge equation
modulo `X ^ N`. -/
private def IsSplittingMod (r N : ℕ) (A : Matrix ι ι R⟦X⟧) (p : ι → κ) (T B : Matrix ι ι R⟦X⟧) :
    Prop :=
  T.map constantCoeff = 1 ∧ (∀ i j, p i = p j → ∀ n, 1 ≤ n → coeff n (T i j) = 0) ∧
    (∀ i j, p i ≠ p j → B i j = 0) ∧
    ∀ k < N, (A * T - T * B - (X ^ (r + 1) : R⟦X⟧) • T.formalDeriv).map (coeff k) = 0

private theorem IsSplittingMod.mono {r N N' : ℕ} {A : Matrix ι ι R⟦X⟧} {p : ι → κ}
    {T B : Matrix ι ι R⟦X⟧} (h : IsSplittingMod r N A p T B) (hN : N' ≤ N) :
    IsSplittingMod r N' A p T B :=
  ⟨h.1, h.2.1, h.2.2.1, fun k hk ↦ h.2.2.2 k (hk.trans_le hN)⟩

/-- The constant term of the gauge equation forces `B(0) = A(0)`. -/
private theorem IsSplittingMod.map_constantCoeff {r N : ℕ} {A : Matrix ι ι R⟦X⟧} {p : ι → κ}
    {T B : Matrix ι ι R⟦X⟧} (h : IsSplittingMod r N A p T B) (hN : 1 ≤ N) :
    B.map constantCoeff = A.map constantCoeff := by
  have h₀ := h.2.2.2 0 hN
  rw [coeff_zero_eq_constantCoeff, Matrix.map_sub _ (map_sub _), Matrix.map_sub _ (map_sub _),
    Matrix.map_mul, Matrix.map_mul, h.1, Matrix.mul_one, Matrix.one_mul] at h₀
  have hs : ((X ^ (r + 1) : R⟦X⟧) • T.formalDeriv).map constantCoeff = 0 := by
    ext
    simp
  rw [hs, sub_zero, sub_eq_zero] at h₀
  exact h₀.symm

/-- The constant pair `T = 1`, `B = A(0)` solves the gauge equation modulo `X`. -/
private theorem isSplittingMod_one {r : ℕ} {A : Matrix ι ι R⟦X⟧} {p : ι → κ}
    (hM : ∀ i j, p i ≠ p j → A.map constantCoeff i j = 0) :
    IsSplittingMod r 1 A p 1 ((A.map constantCoeff).map C) := by
  refine ⟨Matrix.map_one _ (map_zero _) (map_one _), fun i j _ n hn ↦ ?_, fun i j hij ↦ ?_,
    fun k hk ↦ ?_⟩
  · rw [Matrix.one_apply]
    split_ifs <;> simp [coeff_one, Nat.one_le_iff_ne_zero.1 hn]
  · rw [Matrix.map_apply, hM i j hij, map_zero]
  · obtain rfl : k = 0 := by omega
    rw [formalDeriv_one, smul_zero, sub_zero, Matrix.mul_one, Matrix.one_mul,
      coeff_zero_eq_constantCoeff, Matrix.map_sub _ (map_sub _), Matrix.map_map, sub_eq_zero]
    ext
    simp

/-- A splitting solves the gauge equation modulo every power of `X`. -/
private theorem IsSplittingMod.of_isFormalGauge {r : ℕ} {A : Matrix ι ι R⟦X⟧} {p : ι → κ}
    {T B : Matrix ι ι R⟦X⟧} (hT₀ : T.map constantCoeff = 1)
    (hT : ∀ i j, p i = p j → ∀ n, 1 ≤ n → coeff n (T i j) = 0) (hB : ∀ i j, p i ≠ p j → B i j = 0)
    (hg : IsFormalGauge r A B T) (N : ℕ) : IsSplittingMod r N A p T B :=
  ⟨hT₀, hT, hB, fun _ _ ↦ by rw [sub_eq_zero.2 hg.symm, Matrix.map_zero _ (map_zero _)]⟩

variable [DecidableEq κ]

/-- Solutions modulo `X ^ N` agree modulo `X ^ N`. -/
private theorem IsSplittingMod.map_coeff_sub_eq_zero {r N : ℕ} (hr : 1 ≤ r) {A : Matrix ι ι R⟦X⟧}
    {p : ι → κ} (hM : ∀ i j, p i ≠ p j → A.map constantCoeff i j = 0)
    (hc : ∀ a b, a ≠ b → IsCoprime ((A.map constantCoeff).toSquareBlock p a).charpoly
      ((A.map constantCoeff).toSquareBlock p b).charpoly)
    {T B T' B' : Matrix ι ι R⟦X⟧} (h : IsSplittingMod r N A p T B)
    (h' : IsSplittingMod r N A p T' B') {k : ℕ} (hk : k < N) :
    (T - T').map (coeff k) = 0 ∧ (B - B').map (coeff k) = 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  have key := map_coeff_residual hr A (fun j hj ↦ (ih j hj (hj.trans hk)).1)
    (fun j hj ↦ (ih j hj (hj.trans hk)).2)
  rw [h.2.2.2 k hk, h'.2.2.2 k hk, zero_add, h'.1, Matrix.one_mul,
    h.map_constantCoeff (by omega)] at key
  set d := (T - T').map (coeff k)
  set e := (B - B').map (coeff k)
  have hd : ∀ i j, p i = p j → d i j = 0 := by
    intro i j hij
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · have h₁ := congrFun (congrFun h.1 i) j
      have h₂ := congrFun (congrFun h'.1 i) j
      simp only [Matrix.map_apply] at h₁ h₂
      simp [d, h₁, h₂]
    · simp [d, h.2.1 i j hij k hk0, h'.2.1 i j hij k hk0]
  have hsyl : A.map constantCoeff * d - d * A.map constantCoeff = e := by
    rw [← sub_eq_zero, ← key]
  have he : e = 0 := by
    ext i j
    by_cases hij : p i = p j
    · rw [← hsyl, mul_sub_mul_apply_eq_zero_of_blockDiagonal hM hd hij, Matrix.zero_apply]
    · simp [e, h.2.2.1 i j hij, h'.2.2.1 i j hij]
  rw [he] at hsyl
  refine ⟨(existsUnique_mul_sub_mul_eq_of_blockDiagonal hM hc (Z := 0)
    fun _ _ _ ↦ rfl).unique ⟨hd, hsyl⟩ ⟨fun _ _ _ ↦ rfl, by simp⟩, he⟩

/-- A solution modulo `X ^ k` extends to a solution modulo `X ^ (k + 1)`. -/
private theorem IsSplittingMod.exists_succ {r k : ℕ} (hr : 1 ≤ r) {A : Matrix ι ι R⟦X⟧}
    {p : ι → κ} (hM : ∀ i j, p i ≠ p j → A.map constantCoeff i j = 0)
    (hc : ∀ a b, a ≠ b → IsCoprime ((A.map constantCoeff).toSquareBlock p a).charpoly
      ((A.map constantCoeff).toSquareBlock p b).charpoly)
    {T B : Matrix ι ι R⟦X⟧} (h : IsSplittingMod r k A p T B) :
    ∃ T' B', IsSplittingMod r (k + 1) A p T' B' := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨_, _, isSplittingMod_one hM⟩
  set Q := (A * T - T * B - (X ^ (r + 1) : R⟦X⟧) • T.formalDeriv).map (coeff k)
  obtain ⟨D, ⟨hD, hDQ⟩, -⟩ := existsUnique_mul_sub_mul_eq_of_blockDiagonal hM hc
    (Z := of fun i j ↦ if p i = p j then 0 else -Q i j) fun i j hij ↦ by simp [hij]
  set E : Matrix ι ι R := of fun i j ↦ if p i = p j then Q i j else 0
  -- The correction `Xᵏ D` of `T` and `Xᵏ E` of `B` only changes the coefficients of order `k`.
  have hTd (j : ℕ) : (T + (X ^ k : R⟦X⟧) • D.map C - T).map (coeff j) = if j = k then D else 0 := by
    rw [add_sub_cancel_left, map_coeff_X_pow_smul_map_C]
  have hBd (j : ℕ) : (B + (X ^ k : R⟦X⟧) • E.map C - B).map (coeff j) = if j = k then E else 0 := by
    rw [add_sub_cancel_left, map_coeff_X_pow_smul_map_C]
  have hres (j : ℕ) (hj : j ≤ k) := map_coeff_residual (k := j) (T' := T) (B' := B)
    (T := T + (X ^ k : R⟦X⟧) • D.map C) (B := B + (X ^ k : R⟦X⟧) • E.map C) hr A
    (fun i hi ↦ by rw [hTd i]; simp [show i ≠ k by omega])
    (fun i hi ↦ by rw [hBd i]; simp [show i ≠ k by omega])
  have hB₀ : (B + (X ^ k : R⟦X⟧) • E.map C).map constantCoeff = A.map constantCoeff := by
    rw [← h.map_constantCoeff hk, ← sub_eq_zero, ← Matrix.map_sub _ (map_sub _),
      ← coeff_zero_eq_constantCoeff, hBd]
    simp [show 0 ≠ k by omega]
  refine ⟨T + (X ^ k : R⟦X⟧) • D.map C, B + (X ^ k : R⟦X⟧) • E.map C, ?_, ?_, ?_, fun j hj ↦ ?_⟩
  · rw [← h.1, ← sub_eq_zero, ← Matrix.map_sub _ (map_sub _), ← coeff_zero_eq_constantCoeff, hTd]
    simp [show 0 ≠ k by omega]
  · intro i j hij n hn
    simp [h.2.1 i j hij n hn, hD i j hij]
  · intro i j hij
    simp [h.2.2.1 i j hij, E, hij]
  · rw [hres j (by omega), hTd, hBd]
    rcases (Nat.lt_succ_iff.1 hj).lt_or_eq with hjk | rfl
    · simp [h.2.2.2 j hjk, hjk.ne]
    · simp only [↓reduceIte]
      rw [hB₀, h.1, Matrix.one_mul, hDQ]
      ext i j
      by_cases hij : p i = p j <;> simp [E, Q, hij]

/-- **Existence of the formal block splitting**, as the limit of the solutions modulo the powers
of `X`. -/
private theorem exists_formalBlockSplitting {r : ℕ} (hr : 1 ≤ r) {A : Matrix ι ι R⟦X⟧}
    {p : ι → κ} (hM : ∀ i j, p i ≠ p j → A.map constantCoeff i j = 0)
    (hc : ∀ a b, a ≠ b → IsCoprime ((A.map constantCoeff).toSquareBlock p a).charpoly
      ((A.map constantCoeff).toSquareBlock p b).charpoly) :
    ∃ T B : Matrix ι ι R⟦X⟧, T.map constantCoeff = 1 ∧
      (∀ i j, p i = p j → ∀ n, 1 ≤ n → coeff n (T i j) = 0) ∧
      (∀ i j, p i ≠ p j → B i j = 0) ∧ IsFormalGauge r A B T := by
  have hex (N : ℕ) : ∃ TB : Matrix ι ι R⟦X⟧ × Matrix ι ι R⟦X⟧,
      IsSplittingMod r (N + 1) A p TB.1 TB.2 := by
    induction N with
    | zero => exact ⟨(1, (A.map constantCoeff).map C), by
        rw [zero_add]
        exact isSplittingMod_one hM⟩
    | succ N ih =>
      obtain ⟨_, h⟩ := ih
      obtain ⟨T, B, h'⟩ := h.exists_succ hr hM hc
      exact ⟨(T, B), h'⟩
  choose S hS using hex
  -- The solutions modulo `X ^ (k + 1)` and modulo `X ^ (N + 1)` agree in order `k ≤ N`.
  have hcoh (k N : ℕ) (hkN : k ≤ N) :
      ((S N).1 - (S k).1).map (coeff k) = 0 ∧ ((S N).2 - (S k).2).map (coeff k) = 0 :=
    ((hS N).mono (by omega)).map_coeff_sub_eq_zero hr hM hc (hS k) (Nat.lt_succ_self k)
  set T : Matrix ι ι R⟦X⟧ := of fun i j ↦ mk fun k ↦ coeff k ((S k).1 i j)
  set B : Matrix ι ι R⟦X⟧ := of fun i j ↦ mk fun k ↦ coeff k ((S k).2 i j)
  have hTk (k j : ℕ) (hj : j ≤ k) : (T - (S k).1).map (coeff j) = 0 := by
    ext a b
    have := congrFun (congrFun (hcoh j k hj).1 a) b
    simp only [Matrix.map_apply, Matrix.sub_apply, map_sub, Matrix.zero_apply, sub_eq_zero] at this
    simp [T, this]
  have hBk (k j : ℕ) (hj : j ≤ k) : (B - (S k).2).map (coeff j) = 0 := by
    ext a b
    have := congrFun (congrFun (hcoh j k hj).2 a) b
    simp only [Matrix.map_apply, Matrix.sub_apply, map_sub, Matrix.zero_apply, sub_eq_zero] at this
    simp [B, this]
  refine ⟨T, B, ?_, fun i j hij n hn ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · ext a b
    simpa [T] using congrFun (congrFun (hS 0).1 a) b
  · simpa [T] using (hS n).2.1 i j hij n hn
  · ext k
    simpa [B] using congrArg (coeff k) ((hS k).2.2.1 i j hij)
  · rw [isFormalGauge_iff, eq_comm, ← sub_eq_zero]
    refine matrix_ext fun k ↦ ?_
    rw [map_coeff_residual hr A (fun j hj ↦ hTk k j hj.le) (fun j hj ↦ hBk k j hj.le),
      (hS k).2.2.2 k (Nat.lt_succ_self k), hTk k k le_rfl, hBk k k le_rfl]
    simp

/-- **Formal block splitting** over a commutative ring: if the constant term of `A` is block
diagonal for the partition `p` and its diagonal blocks have pairwise coprime characteristic
polynomials, then for `r ≥ 1` there is exactly one pair `(T, B)` with `T(0) = 1`, the
coefficients of `T` of positive order vanishing on the diagonal blocks, `B` block diagonal, and
`X^(r+1) T′ = A T - T B`. -/
theorem existsUnique_formalBlockSplitting {r : ℕ} (hr : 1 ≤ r) (A : Matrix ι ι R⟦X⟧) (p : ι → κ)
    (hblock : ∀ i j, p i ≠ p j → constantCoeff (A i j) = 0)
    (hspec : ∀ a b, a ≠ b → IsCoprime (leadingBlock A p a).charpoly (leadingBlock A p b).charpoly) :
    ∃! TB : Matrix ι ι R⟦X⟧ × Matrix ι ι R⟦X⟧,
      TB.1.map constantCoeff = 1 ∧
      (∀ i j, p i = p j → ∀ n, 1 ≤ n → coeff n (TB.1 i j) = 0) ∧
      (∀ i j, p i ≠ p j → TB.2 i j = 0) ∧ IsFormalGauge r A TB.2 TB.1 := by
  have hM : ∀ i j, p i ≠ p j → A.map constantCoeff i j = 0 := fun i j hij ↦ by
    rw [Matrix.map_apply, hblock i j hij]
  simp only [leadingBlock_eq_toSquareBlock] at hspec
  obtain ⟨T, B, h⟩ := exists_formalBlockSplitting hr hM hspec
  refine ⟨(T, B), h, fun ⟨T', B'⟩ h' ↦ ?_⟩
  have hk (k : ℕ) := IsSplittingMod.map_coeff_sub_eq_zero hr hM hspec
    (IsSplittingMod.of_isFormalGauge h'.1 h'.2.1 h'.2.2.1 h'.2.2.2 (k + 1))
    (IsSplittingMod.of_isFormalGauge h.1 h.2.1 h.2.2.1 h.2.2.2 (k + 1)) (Nat.lt_succ_self k)
  refine Prod.ext (sub_eq_zero.1 (matrix_ext fun k ↦ ?_)) (sub_eq_zero.1 (matrix_ext fun k ↦ ?_))
  · rw [(hk k).1, Matrix.map_zero _ (map_zero _)]
  · rw [(hk k).2, Matrix.map_zero _ (map_zero _)]

end Splitting

end TauCeti
