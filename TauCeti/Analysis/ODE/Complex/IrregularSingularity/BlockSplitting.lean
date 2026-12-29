/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.RingTheory.PowerSeries.Matrix.Basic
public import TauCeti.RingTheory.PowerSeries.Matrix.Derivative
import TauCeti.Data.Nat.Recursion
import TauCeti.LinearAlgebra.Matrix.Charpoly.Sylvester
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# Formal gauge transformations and formal block splitting

A linear system `z^(r+1) Y′ = A(z) Y` of Poincaré rank `r` at `0` is given by a square matrix `A`
of formal power series. A matrix `T` carries the system with matrix `B` to the one with matrix `A`
when it solves the homological equation

```text
X^(r+1) T′ = A T - T B,
```

for then `Y = T Y₀` solves the `A`-system whenever `Y₀` solves the `B`-system. This file defines
this relation (`TauCeti.IsFormalGauge`), over any commutative ring `R`, and proves the formal block
splitting of a system whose leading term `A(0)` is block diagonal with diagonal blocks of pairwise
coprime characteristic polynomials: for `r ≥ 1` there is exactly one gauge `T` with `T(0) = 1`,
whose coefficients of positive order are block-off-diagonal, to a block-diagonal system `B`.

Comparing the coefficients of `Xᵏ`, the term of order `k` of `X^(r+1) T′` is `(k - r) T_{k-r}`,
which involves only earlier coefficients because `r ≥ 1`. For `k ≥ 1` the equation of order `k`
reads `A₀ T_k - T_k A₀ - B_k = W_k` with `W_k` given by the coefficients of order below `k`. Its
block-diagonal part determines `B_k`, and its block-off-diagonal part is a Sylvester equation on
each pair of blocks, uniquely solvable because their characteristic polynomials are coprime
(`Matrix.existsUnique_mul_sub_mul_eq_of_isCoprime_toBlock`). At `r = 0` the splitting may fail:
the term `(k - r) T_{k-r}` then involves `T_k` itself
(`TauCeti.not_exists_formalBlockSplitting_rank_zero`).

## Main definitions

* `TauCeti.IsFormalGauge r A B T`: `X^(r+1) T′ = A T - T B`, with the entrywise derivative
  `Matrix.formalDeriv`. The two systems can have different sizes.
* `TauCeti.leadingBlock A p a`: the diagonal block of `A(0)` with label `a`.

## Main results

* `TauCeti.isFormalGauge_one_iff`: the identity is a gauge transformation from `B` to `A` exactly
  when `A = B`.
* `TauCeti.IsFormalGauge.mul`, `TauCeti.IsFormalGauge.inv`: gauge transformations compose, and
  the inverse of an invertible one is a gauge transformation in the opposite direction.
* `TauCeti.isFormalGauge_iff_matrixGauge`: for an invertible `T`, the homological equation is the
  gauge action `Derivation.matrixGauge` along the derivation `X^(r+1) d⁄dX`.
* `TauCeti.isFormalGauge_iff_coeff`: the homological equation coefficient by coefficient.
* `TauCeti.IsFormalGauge.map_constantCoeff_eq`: a gauge transformation with `T(0) = 1` relates
  systems with the same leading term.
* `TauCeti.isFormalGauge_diagonal_iff`: the gauge equation between diagonal systems is entrywise.
* `TauCeti.existsUnique_formalBlockSplitting`: the formal block splitting, over any commutative
  ring, for `r ≥ 1`.
* `TauCeti.not_exists_formalBlockSplitting_rank_zero`: at `r = 0` the system `[[1, X], [0, 0]]`
  has no block splitting.

## References

* W. Wasow, *Linear Turning Point Theory*, Applied Mathematical Sciences 54, Springer, 1985, §2.3,
  p. 16: the formal block diagonalization, adapted here to an irregular singular point and to
  coefficients in a commutative ring.
* M. Loday-Richaud, *Divergent Series, Summability and Resurgence II: Simple and Multiple
  Summability*, Lecture Notes in Mathematics 2154, Springer, 2016, the homological system (3.8),
  p. 76.
-/

public section

open Finset Matrix PowerSeries

namespace TauCeti

variable {R ι : Type*} [CommRing R] [Fintype ι]

/-! ### Formal gauge transformations -/

section Gauge

variable {l m n : Type*} [Fintype m] [Fintype n]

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

variable {r : ℕ} {A B T : Matrix ι ι R⟦X⟧}

/-- The identity is a gauge transformation from `B` to `A` exactly when `A = B`. -/
@[simp]
theorem isFormalGauge_one_iff [DecidableEq ι] : IsFormalGauge r A B 1 ↔ A = B := by
  rw [isFormalGauge_iff, formalDeriv_one, smul_zero, Matrix.mul_one, Matrix.one_mul,
    eq_comm, sub_eq_zero]

/-- The identity is a gauge transformation from every system to itself. -/
theorem isFormalGauge_one [DecidableEq ι] (r : ℕ) (A : Matrix ι ι R⟦X⟧) :
    IsFormalGauge r A A 1 :=
  isFormalGauge_one_iff.2 rfl

/-- Formal gauge transformations compose: if `T` carries `B` to `A` and `U` carries `C` to `B`,
then `T * U` carries `C` to `A`. -/
theorem IsFormalGauge.mul [Fintype l] {r : ℕ} {A : Matrix m m R⟦X⟧} {B : Matrix n n R⟦X⟧}
    {C : Matrix l l R⟦X⟧} {T : Matrix m n R⟦X⟧} {U : Matrix n l R⟦X⟧} (hT : IsFormalGauge r A B T)
    (hU : IsFormalGauge r B C U) : IsFormalGauge r A C (T * U) := by
  rw [isFormalGauge_iff] at hT hU ⊢
  rw [formalDeriv_mul, smul_add, ← Matrix.smul_mul, ← Matrix.mul_smul, hT, hU]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel

/-- Applying a ring homomorphism to every coefficient preserves the formal gauge equation. -/
theorem IsFormalGauge.map {S : Type*} [CommRing S]
    {A : Matrix m m R⟦X⟧} {B : Matrix n n R⟦X⟧} {T : Matrix m n R⟦X⟧}
    (h : IsFormalGauge r A B T) (f : R →+* S) :
    IsFormalGauge r (A.map (PowerSeries.map f)) (B.map (PowerSeries.map f))
      (T.map (PowerSeries.map f)) := by
  have he := congrArg (Matrix.map · (PowerSeries.map f)) (isFormalGauge_iff.mp h)
  rw [Matrix.map_smul' _ _ _ (map_mul _), map_pow, map_X,
    Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul] at he
  rw [isFormalGauge_iff, ← he]
  congr 1
  ext i j
  simp only [formalDeriv_apply, Matrix.map_apply, derivative_map]

/-- For an invertible `g`, the homological equation `X^(r+1) g′ = A g - g B` says that the gauge
action `Derivation.matrixGauge` of `g` along the derivation `X^(r+1) d⁄dX` carries `-B` to `-A`. -/
theorem isFormalGauge_iff_matrixGauge [DecidableEq ι] {g : GL ι R⟦X⟧} :
    IsFormalGauge r A B g ↔
      ((X ^ (r + 1) : R⟦X⟧) • (d⁄dX : Derivation R R⟦X⟧ R⟦X⟧)).matrixGauge g (-B) = -A := by
  have hmap : (g : Matrix ι ι R⟦X⟧).map ⇑((X ^ (r + 1) : R⟦X⟧) • (d⁄dX : Derivation R R⟦X⟧ R⟦X⟧)) =
      (X ^ (r + 1) : R⟦X⟧) • (g : Matrix ι ι R⟦X⟧).map d⁄dX := by
    ext i j
    rw [map_apply, FunLike.coe_smul, Pi.smul_apply, Matrix.smul_apply, map_apply]
  rw [Derivation.matrixGauge_eq_iff, hmap, isFormalGauge_iff, formalDeriv_def,
    Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add, neg_add_eq_sub]

/-- The inverse of an invertible gauge transformation from `B` to `A` is a gauge transformation
from `A` to `B`. -/
theorem IsFormalGauge.inv [DecidableEq ι] {g : GL ι R⟦X⟧} (hg : IsFormalGauge r A B g) :
    IsFormalGauge r B A ↑g⁻¹ :=
  isFormalGauge_iff_matrixGauge.2
    ((Derivation.matrixGauge_inv_eq_iff _).2 (isFormalGauge_iff_matrixGauge.1 hg))

/-- **The homological equation coefficient by coefficient.** `T` is a gauge transformation from
`B` to `A` exactly when, for every `k`, `(k - r) T_{k-r}` (read as `0` for `k ≤ r`) is the
coefficient `∑_{i + j = k} (Aᵢ Tⱼ - Tᵢ Bⱼ)` of `Xᵏ` in `A T - T B`. -/
theorem isFormalGauge_iff_coeff {A : Matrix m m R⟦X⟧} {B : Matrix n n R⟦X⟧}
    {T : Matrix m n R⟦X⟧} : IsFormalGauge r A B T ↔ ∀ k,
    (if r < k then (k - r) • T.map (coeff (k - r)) else 0) =
      ∑ x ∈ antidiagonal k, (A.map (coeff x.1) * T.map (coeff x.2) -
        T.map (coeff x.1) * B.map (coeff x.2)) := by
  have hcoeff (k : ℕ) : (A * T - T * B).map (coeff k) = ∑ x ∈ antidiagonal k,
      (A.map (coeff x.1) * T.map (coeff x.2) - T.map (coeff x.1) * B.map (coeff x.2)) := by
    rw [Matrix.map_sub _ (map_sub _), map_coeff_matrix_mul, map_coeff_matrix_mul,
      ← sum_sub_distrib]
  rw [isFormalGauge_iff, formalDeriv_def]
  refine ⟨fun h k ↦ ?_, fun h ↦ matrix_ext fun k ↦ ?_⟩
  · rw [← map_coeff_X_pow_smul_map_derivative, h, hcoeff]
  · rw [map_coeff_X_pow_smul_map_derivative, hcoeff, h k]

/-- A gauge transformation `T` with `T(0) = 1` from `B` to `A` relates systems with the same leading
term: `B(0) = A(0)`. -/
theorem IsFormalGauge.map_constantCoeff_eq [DecidableEq ι] (h : IsFormalGauge r A B T)
    (hT : T.map constantCoeff = 1) : B.map constantCoeff = A.map constantCoeff := by
  have h₀ := isFormalGauge_iff_coeff.1 h 0
  simp only [not_lt_zero, ↓reduceIte, HasAntidiagonal.antidiagonal_zero, sum_singleton,
    coeff_zero_eq_constantCoeff, hT, Matrix.mul_one, Matrix.one_mul] at h₀
  exact (sub_eq_zero.1 h₀.symm).symm

/-- **The gauge equation between diagonal systems is entrywise.** The equation
`X^(r+1) T′ = diag(a) T - T diag(b)` consists of the scalar equations
`X^(r+1) Tᵢⱼ′ = (aᵢ - bⱼ) Tᵢⱼ`. -/
theorem isFormalGauge_diagonal_iff [DecidableEq m] [DecidableEq n] {a : m → R⟦X⟧}
    {b : n → R⟦X⟧} {T : Matrix m n R⟦X⟧} :
    IsFormalGauge r (diagonal a) (diagonal b) T ↔
      ∀ i j, X ^ (r + 1) * d⁄dX (T i j) = (a i - b j) * T i j := by
  simp only [isFormalGauge_iff, ← Matrix.ext_iff, Matrix.smul_apply, formalDeriv_apply,
    Matrix.sub_apply, diagonal_mul, mul_diagonal, smul_eq_mul, sub_mul, mul_comm (T _ _)]

end Gauge

section LeadingBlock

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

end LeadingBlock

/-! ### Formal block splitting -/

section BlockSplitting

variable [DecidableEq ι] {κ : Type*} {p : ι → κ}

/-- The coefficient of order `k` of `X^(r+1) T′`, for the coefficient matrices `(s k).1` of `T`. -/
private def gaugeLHS (r : ℕ) (s : ℕ → Matrix ι ι R × Matrix ι ι R) (k : ℕ) : Matrix ι ι R :=
  if r < k then (k - r) • (s (k - r)).1 else 0

/-- The coefficient of order `k` of `A T - T B`, for the coefficient matrices `(s k).1` of `T` and
`(s k).2` of `B`. -/
private noncomputable def gaugeRHS (A : Matrix ι ι R⟦X⟧) (s : ℕ → Matrix ι ι R × Matrix ι ι R)
    (k : ℕ) : Matrix ι ι R :=
  ∑ x ∈ antidiagonal k, (A.map (coeff x.1) * (s x.2).1 - (s x.1).1 * (s x.2).2)

/-- The conditions on the coefficients `x = (T_k, B_k)` of order `k` of a block splitting
together with the homological equation of order `k`. -/
private def SplittingStep (r : ℕ) (A : Matrix ι ι R⟦X⟧) (p : ι → κ) (k : ℕ)
    (s : ℕ → Matrix ι ι R × Matrix ι ι R) (x : Matrix ι ι R × Matrix ι ι R) : Prop :=
  ((if k = 0 then x.1 = 1 else ∀ i j, p i = p j → x.1 i j = 0) ∧
    ∀ i j, p i ≠ p j → x.2 i j = 0) ∧
  gaugeLHS r (Function.update s k x) k = gaugeRHS A (Function.update s k x) k

/-- The equation of order `k` only involves the coefficients of order at most `k`. -/
private theorem splittingStep_congr {r k : ℕ} {A : Matrix ι ι R⟦X⟧}
    {f g : ℕ → Matrix ι ι R × Matrix ι ι R} (x : Matrix ι ι R × Matrix ι ι R)
    (hfg : ∀ j < k, f j = g j) :
    SplittingStep r A p k f x ↔ SplittingStep r A p k g x := by
  have hu : ∀ j ≤ k, Function.update f k x j = Function.update g k x j := fun j hj ↦ by
    rcases hj.lt_or_eq with hj | rfl
    · rw [Function.update_of_ne hj.ne, Function.update_of_ne hj.ne, hfg j hj]
    · simp
  have hl : gaugeLHS r (Function.update f k x) k = gaugeLHS r (Function.update g k x) k := by
    unfold gaugeLHS
    split_ifs with h
    · rw [hu _ (Nat.sub_le k r)]
    · rfl
  have hr : gaugeRHS A (Function.update f k x) k = gaugeRHS A (Function.update g k x) k := by
    refine sum_congr rfl fun y hy ↦ ?_
    rw [mem_antidiagonal] at hy
    rw [hu y.1 (by omega), hu y.2 (by omega)]
  unfold SplittingStep
  rw [hl, hr]

/-- At order `0` the conditions are `T₀ = 1` and `B₀ = A₀`. -/
private theorem splittingStep_zero_iff {r : ℕ} {A : Matrix ι ι R⟦X⟧}
    (hblock : ∀ i j, p i ≠ p j → constantCoeff (A i j) = 0)
    (s : ℕ → Matrix ι ι R × Matrix ι ι R) (x : Matrix ι ι R × Matrix ι ι R) :
    SplittingStep r A p 0 s x ↔ x = (1, A.map (coeff 0)) := by
  obtain ⟨T₀, B₀⟩ := x
  simp only [SplittingStep, gaugeLHS, not_lt_zero, ↓reduceIte, gaugeRHS,
    HasAntidiagonal.antidiagonal_zero, sum_singleton, Function.update_self, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨rfl, -⟩, h⟩
    rw [Matrix.mul_one, Matrix.one_mul, eq_comm, sub_eq_zero] at h
    exact ⟨rfl, h.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨rfl, fun i j hij ↦ by simp [hblock i j hij]⟩, by simp⟩

/-- In the equation of order `k ≥ 1`, with `T₀ = 1` and `B₀ = A₀`, the coefficients `(T_k, B_k)`
enter only through `A₀ T_k - T_k A₀ - B_k`. -/
private theorem gaugeRHS_update {A : Matrix ι ι R⟦X⟧} {k : ℕ} (hk : k ≠ 0)
    {s : ℕ → Matrix ι ι R × Matrix ι ι R} (hs : s 0 = (1, A.map (coeff 0)))
    (x : Matrix ι ι R × Matrix ι ι R) :
    gaugeRHS A (Function.update s k x) k = gaugeRHS A (Function.update s k 0) k +
      (A.map (coeff 0) * x.1 - x.1 * A.map (coeff 0) - x.2) := by
  rw [← sub_eq_iff_eq_add', gaugeRHS, gaugeRHS, ← sum_sub_distrib,
    sum_eq_add_of_mem (0, k) (k, 0) (by simp) (by simp) (by simp [hk])]
  · -- Only the pairs `(0, k)` and `(k, 0)` involve the coefficients of order `k`.
    simp only [Function.update_self, Function.update_of_ne hk.symm, hs, Prod.fst_zero,
      Prod.snd_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul]
    abel
  · rintro ⟨i, j⟩ hij ⟨h₁, h₂⟩
    rw [mem_antidiagonal] at hij
    have hi : i ≠ k := fun hi ↦ h₂ (by rw [Prod.mk.injEq]; omega)
    have hj : j ≠ k := fun hj ↦ h₁ (by rw [Prod.mk.injEq]; omega)
    simp [Function.update_of_ne hi, Function.update_of_ne hj]

/-- Each step of the recursion has exactly one solution, once the earlier steps are solved. -/
private theorem existsUnique_splittingStep [DecidableEq κ] {r : ℕ} (hr : r ≠ 0)
    {A : Matrix ι ι R⟦X⟧}
    (hblock : ∀ i j, p i ≠ p j → constantCoeff (A i j) = 0)
    (hspec : Pairwise fun a b ↦
      IsCoprime (leadingBlock A p a).charpoly
        (leadingBlock A p b).charpoly)
    (k : ℕ) (s : ℕ → Matrix ι ι R × Matrix ι ι R)
    (hs : ∀ j < k, SplittingStep r A p j s (s j)) :
    ∃! x, SplittingStep r A p k s x := by
  have hA₀ : A.map (coeff 0) = A.map constantCoeff := by
    simp [coeff_zero_eq_constantCoeff]
  rcases eq_or_ne k 0 with rfl | hk
  · exact ⟨(1, A.map (coeff 0)), (splittingStep_zero_iff hblock s _).2 rfl,
      fun x ↦ (splittingStep_zero_iff hblock s x).1⟩
  · -- At order `k ≥ 1`, with `T₀ = 1` and `B₀ = A₀`, the equation reads
    -- `A₀ T_k - T_k A₀ - B_k = W` with `W` given by the earlier coefficients.
    have hs₀ : s 0 = (1, A.map (coeff 0)) :=
      (splittingStep_zero_iff hblock s (s 0)).1 (hs 0 (Nat.pos_of_ne_zero hk))
    have hl (x : Matrix ι ι R × Matrix ι ι R) :
        gaugeLHS r (Function.update s k x) k = gaugeLHS r s k := by
      unfold gaugeLHS
      split_ifs with h
      · rw [Function.update_of_ne (by omega)]
      · rfl
    have hstep (x : Matrix ι ι R × Matrix ι ι R) : SplittingStep r A p k s x ↔
        ((∀ i j, p i = p j → x.1 i j = 0) ∧ ∀ i j, p i ≠ p j → x.2 i j = 0) ∧
          A.map (coeff 0) * x.1 - x.1 * A.map (coeff 0) - x.2 =
            gaugeLHS r s k - gaugeRHS A (Function.update s k 0) k := by
      simp only [SplittingStep, hk, ↓reduceIte]
      rw [hl, gaugeRHS_update hk hs₀, eq_sub_iff_add_eq',
        eq_comm (a := gaugeLHS r s k)]
    simp only [hstep]
    rw [hA₀]
    exact existsUnique_mul_sub_mul_sub_eq_of_isCoprime_toBlock
      (fun i j hij ↦ by rw [map_apply]; exact hblock i j hij) hspec _

/-- **Formal block splitting.** Over a commutative ring `R`, let `r ≥ 1` and let `A` be a square
matrix of power series whose constant term `A(0)` is block diagonal for the partition `p` of the
indices, with pairwise coprime characteristic polynomials of the diagonal blocks. Then there is
exactly one pair `(T, B)` with `T(0) = 1`, every coefficient of positive order of `T`
block-off-diagonal, `B` block diagonal, and `X^(r+1) T′ = A T - T B`. -/
theorem existsUnique_formalBlockSplitting [DecidableEq κ] {r : ℕ} (hr : r ≠ 0)
    (A : Matrix ι ι R⟦X⟧) (p : ι → κ) (hblock : ∀ i j, p i ≠ p j → constantCoeff (A i j) = 0)
    (hspec : Pairwise fun a b ↦
      IsCoprime (leadingBlock A p a).charpoly
        (leadingBlock A p b).charpoly) :
    ∃! TB : Matrix ι ι R⟦X⟧ × Matrix ι ι R⟦X⟧,
      TB.1.map constantCoeff = 1 ∧
      (∀ i j, p i = p j → ∀ n ≠ 0, coeff n (TB.1 i j) = 0) ∧
      (∀ i j, p i ≠ p j → TB.2 i j = 0) ∧ IsFormalGauge r A TB.2 TB.1 := by
  -- Pass to the sequence of coefficient matrices `(T_k, B_k)`.
  let e : Matrix ι ι R⟦X⟧ × Matrix ι ι R⟦X⟧ → ℕ → Matrix ι ι R × Matrix ι ι R :=
    fun TB k ↦ (TB.1.map (coeff k), TB.2.map (coeff k))
  have he : Function.Bijective e := by
    refine ⟨fun TB TB' h ↦ Prod.ext (matrix_ext fun k ↦ congrArg Prod.fst (congrFun h k))
      (matrix_ext fun k ↦ congrArg Prod.snd (congrFun h k)), fun s ↦ ?_⟩
    refine ⟨(matrixOfCoefficients (fun k ↦ (s k).1), matrixOfCoefficients (fun k ↦ (s k).2)),
      funext fun k ↦ ?_⟩
    simp [e]
  have hiff (TB : Matrix ι ι R⟦X⟧ × Matrix ι ι R⟦X⟧) :
      (TB.1.map constantCoeff = 1 ∧ (∀ i j, p i = p j → ∀ n ≠ 0, coeff n (TB.1 i j) = 0) ∧
        (∀ i j, p i ≠ p j → TB.2 i j = 0) ∧ IsFormalGauge r A TB.2 TB.1) ↔
      ∀ k, SplittingStep r A p k (e TB) (e TB k) := by
    simp only [SplittingStep, Function.update_eq_self, forall_and]
    rw [← and_assoc, ← and_assoc, isFormalGauge_iff_coeff]
    refine and_congr (and_congr ⟨fun ⟨h₀, h₁⟩ k ↦ ?_, fun h ↦ ⟨?_, fun i j hij n hn ↦ ?_⟩⟩
      ⟨fun h k i j hij ↦ by simp [e, h i j hij], fun h i j hij ↦ ext fun k ↦ by
        simpa [e] using h k i j hij⟩) ?_
    · split_ifs with hk
      · subst hk
        simpa [e, coeff_zero_eq_constantCoeff] using h₀
      · exact fun i j hij ↦ h₁ i j hij k hk
    · simpa [e, coeff_zero_eq_constantCoeff] using h 0
    · have := h n
      simp only [hn, ↓reduceIte] at this
      exact this i j hij
    · -- The homological equation of order `k` in `SplittingStep`, unfolded.
      simp only [gaugeLHS, gaugeRHS, e]
  refine (existsUnique_congr hiff).2
    ((he.existsUnique_iff (p := fun s ↦ ∀ k, SplittingStep r A p k s (s k))).1 ?_)
  exact Nat.existsUnique_forall_of_existsUnique _ (fun k f g x ↦ splittingStep_congr x)
    (existsUnique_splittingStep hr hblock hspec)

/-- **The block splitting needs `r ≥ 1`.** At Poincaré rank `0`, over a nontrivial commutative
ring, the system `A = [[1, X], [0, 0]]` has no gauge transformation `T` with `T(0) = 1` to a
diagonal system, although `A(0) = diag(1, 0)` is diagonal with the coprime characteristic
polynomials `x - 1` and `x` on its two `1 × 1` blocks: the equation of order `1` of the entry
`(0, 1)` reads `t₁ = t₁ + 1` for the coefficient `t₁` of `X` in `T₀₁`. -/
theorem not_exists_formalBlockSplitting_rank_zero [Nontrivial R] :
    ¬∃ TB : Matrix (Fin 2) (Fin 2) R⟦X⟧ × Matrix (Fin 2) (Fin 2) R⟦X⟧,
      TB.1.map constantCoeff = 1 ∧ (∀ i j, i ≠ j → TB.2 i j = 0) ∧
        IsFormalGauge 0 !![1, X; 0, 0] TB.2 TB.1 := by
  rintro ⟨⟨T, B⟩, hT₀, hB, h⟩
  have hT (i j : Fin 2) : constantCoeff (T i j) = if i = j then 1 else 0 := by
    have := congrFun₂ hT₀ i j
    rwa [Matrix.map_apply, Matrix.one_apply] at this
  have hB₀₁ : B 0 1 = 0 := hB 0 1 zero_ne_one
  -- The equation of order `0` at `(1, 1)` gives `B₀(1, 1) = 0`, and then the equation of order `1`
  -- at `(0, 1)` gives `1 = 0`.
  have h₀ : constantCoeff (B 1 1) = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, hT, hB₀₁] using
      congrFun₂ (isFormalGauge_iff_coeff.1 h 0) 1 1
  have h₁ : coeff 1 (T 0 1) = coeff 1 (T 0 1) + 1 := by
    simpa [Finset.Nat.antidiagonal_succ, Matrix.mul_apply, Fin.sum_univ_two, hT, hB₀₁, h₀] using
      congrFun₂ (isFormalGauge_iff_coeff.1 h 1) 0 1
  exact one_ne_zero (left_eq_add.1 h₁)

end BlockSplitting

end TauCeti
