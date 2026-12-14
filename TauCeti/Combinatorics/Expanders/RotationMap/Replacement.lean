/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Expanders.RotationMap.ZigZag

import TauCeti.Analysis.Convex.DoublyStochasticMatrix
import TauCeti.Combinatorics.Expanders.RotationMap.Power

/-!
# The replacement product of rotation maps

Let `R : V × P → V × P` be a rotation map whose ports `P` are the vertices of a second rotation
map `S : P × Q → P × Q`. The replacement product `TauCeti.replacement R S` is a rotation map on
the vertices `V × P` with ports `Option Q`: the port `some i` at `(v, k)` takes a step of `S`
inside the cloud `{v} × P`, while the port `none` takes the step of `R` between clouds. It is
involutive whenever `R` and `S` are (`TauCeti.replacement_involutive`).

Its normalized adjacency matrix is `M = (D + 1)⁻¹ • (A + D • B)`, where `D = Fintype.card Q`,
`A` is the permutation matrix of `R` on `V × P`, and `B = 1 ⊗ₖ normAdj S` acts by `normAdj S`
inside each cloud (`Equiv.Perm.normAdj_replacement`). Its cubed spectral parameter satisfies the
Reingold–Vadhan–Wigderson bound `TauCeti.secondEigenvalue_replacement_pow_three_le`, and with
nonempty inner port type `Q` the replacement product preserves spectral parameter strictly below
`1` (`TauCeti.secondEigenvalue_replacement_lt_one`).

## Main definitions

* `TauCeti.replacement`: the replacement product of two rotation maps.

## Main results

* `TauCeti.replacement_involutive`: the replacement product of involutive rotation maps is
  involutive.
* `Equiv.Perm.normAdj_replacement`: the normalized adjacency matrix decomposition of the
  replacement product.
* `TauCeti.secondEigenvalue_replacement_pow_three_le`: the Reingold–Vadhan–Wigderson cubed
  spectral parameter bound for the replacement product.
* `TauCeti.secondEigenvalue_replacement_lt_one`: with nonempty inner port type `Q`, the
  replacement product preserves spectral parameter strictly below `1`.

## Implementation notes

Expanding `M ^ 3` separates the zig-zag word `B * A * B = normAdj (zigZag R S)` with weight
`p = D ^ 2 / (D + 1) ^ 3` from the remaining seven degree-three words in `A` and `B`, whose
convex combination `C` is doubly stochastic. Combining `secondEigenvalue_zigZag_le` with the
doubly stochastic quadratic-form bound on `C` and `secondEigenvalue_rotationPower` at exponent `3`
yields the cubed spectral bound (note that the published statement of Theorem 6.4 in
Reingold–Vadhan–Wigderson prints `p` and `1 - p` swapped, whereas the decomposition in its proof
gives `p * f + (1 - p)` as formalized here).

## References

* O. Reingold, S. Vadhan and A. Wigderson, *Entropy waves, the zig-zag graph product, and new
  constant-degree expanders*, Annals of Mathematics 155 (2002), Definition 6.3 and Theorem 6.4,
  p. 183. [arXiv:math/0406038](https://arxiv.org/abs/math/0406038)
* S. Hoory, N. Linial and A. Wigderson, *Expander graphs and their applications*, Bulletin of the
  American Mathematical Society 43 (2006), Section 9.3, p. 510.
-/

public section

open scoped BigOperators Matrix Kronecker

namespace TauCeti

variable {V P Q : Type*}

/-- The replacement product of `R` (vertices `V`, ports `P`) and `S` (vertices `P`, ports `Q`).
On `(V × P) × Option Q`, each port `some i` follows `S` inside the cloud `{v} × P` and the port
`none` follows `R` between clouds. -/
def replacement (R : V × P → V × P) (S : P × Q → P × Q) :
    (V × P) × Option Q → (V × P) × Option Q
  | (x, some i) => let a := S (x.2, i); ((x.1, a.1), some a.2)
  | (x, none) => (R x, none)

/-- Along port `some i`, the replacement product follows `S` inside the cloud. -/
@[simp] theorem replacement_apply_some (R : V × P → V × P) (S : P × Q → P × Q)
    (x : V × P) (i : Q) :
    replacement R S (x, some i) = let a := S (x.2, i); ((x.1, a.1), some a.2) := (rfl)

/-- Along port `none`, the replacement product follows `R` between clouds. -/
@[simp] theorem replacement_apply_none (R : V × P → V × P) (S : P × Q → P × Q) (x : V × P) :
    replacement R S (x, none) = (R x, none) := (rfl)

/-- The replacement product of two involutive rotation maps is involutive. -/
theorem replacement_involutive {R : V × P → V × P} {S : P × Q → P × Q}
    (hR : Function.Involutive R) (hS : Function.Involutive S) :
    Function.Involutive (replacement R S) := by
  rintro ⟨⟨v, k⟩, i | _⟩
  · simp only [replacement_apply_none, hR _]
  · simp only [replacement_apply_some, Prod.mk.eta, hS _]

end TauCeti

namespace Equiv.Perm

variable {V P Q : Type*} [DecidableEq V] [DecidableEq P] [Fintype Q]

/-- The normalized adjacency matrix of the replacement product of a permutation `R` of `V × P`
with `S : P × Q → P × Q` is `(D + 1)⁻¹ • (A + D • B)`, where `D = Fintype.card Q`, `A` is the
permutation matrix of `R`, and `B = 1 ⊗ₖ normAdj S` acts by `normAdj S` inside each cloud.
Neither involutivity nor nonempty ports is needed. -/
theorem normAdj_replacement (R : Equiv.Perm (V × P)) (S : P × Q → P × Q) :
    TauCeti.normAdj (TauCeti.replacement R S) =
      ((Fintype.card Q : ℝ) + 1)⁻¹ •
        (R.permMatrix ℝ +
          (Fintype.card Q : ℝ) • ((1 : Matrix V V ℝ) ⊗ₖ TauCeti.normAdj S)) := by
  ext ⟨v, k⟩ ⟨w, l⟩
  simp only [TauCeti.normAdj_apply, TauCeti.adjCount_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.kroneckerMap_apply, smul_eq_mul, Fintype.card_option, Nat.cast_add, Nat.cast_one,
    div_eq_inv_mul, Finset.card_filter, Fintype.sum_option, TauCeti.replacement_apply_none,
    TauCeti.replacement_apply_some, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
  congr 1
  congr 1
  · by_cases h : R (v, k) = (w, l) <;> simp [h]
  · cases isEmpty_or_nonempty Q
    · simp
    · have hQ : (Fintype.card Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      by_cases hvw : v = w
      · subst hvw
        simp only [Matrix.one_apply_eq, one_mul, Prod.mk.injEq, true_and, ← mul_assoc,
          mul_inv_cancel₀ hQ]
      · simp [Matrix.one_apply_ne hvw, hvw]

end Equiv.Perm

namespace TauCeti

variable {V P Q : Type*} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype Q]

/-- Expanding the cube of the normalized adjacency matrix of the replacement product separates the
zig-zag term `normAdj (zigZag R S)` from seven degree-three words in `A` and `B`. -/
private theorem normAdj_replacement_pow_three (R : Equiv.Perm (V × P)) (S : P × Q → P × Q) :
    normAdj (replacement R S) ^ 3 =
      (((Fintype.card Q : ℝ) + 1) ^ 3)⁻¹ •
        ((Fintype.card Q : ℝ) ^ 2 • normAdj (zigZag R S) +
          R.permMatrix ℝ * R.permMatrix ℝ * R.permMatrix ℝ +
          (Fintype.card Q : ℝ) •
            (R.permMatrix ℝ * R.permMatrix ℝ * ((1 : Matrix V V ℝ) ⊗ₖ normAdj S)) +
          (Fintype.card Q : ℝ) •
            (R.permMatrix ℝ * ((1 : Matrix V V ℝ) ⊗ₖ normAdj S) * R.permMatrix ℝ) +
          (Fintype.card Q : ℝ) •
            (((1 : Matrix V V ℝ) ⊗ₖ normAdj S) * R.permMatrix ℝ * R.permMatrix ℝ) +
          (Fintype.card Q : ℝ) ^ 2 •
            (R.permMatrix ℝ * ((1 : Matrix V V ℝ) ⊗ₖ normAdj S) *
              ((1 : Matrix V V ℝ) ⊗ₖ normAdj S)) +
          (Fintype.card Q : ℝ) ^ 2 •
            (((1 : Matrix V V ℝ) ⊗ₖ normAdj S) * ((1 : Matrix V V ℝ) ⊗ₖ normAdj S) *
              R.permMatrix ℝ) +
          (Fintype.card Q : ℝ) ^ 3 •
            (((1 : Matrix V V ℝ) ⊗ₖ normAdj S) * ((1 : Matrix V V ℝ) ⊗ₖ normAdj S) *
              ((1 : Matrix V V ℝ) ⊗ₖ normAdj S))) := by
  rw [R.normAdj_replacement S, smul_pow, inv_pow, R.normAdj_zigZag S]
  congr 1
  simp only [pow_succ, pow_zero, one_mul, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, mul_assoc]
  abel

/-- Reingold–Vadhan–Wigderson convex decomposition of the cubed normalized adjacency matrix:
`normAdj (replacement R S) ^ 3 = p • normAdj (zigZag R S) + (1 - p) • C` for a doubly stochastic
matrix `C`, where `p = D² / (D + 1)³` and `D = Fintype.card Q`. -/
private theorem exists_mem_doublyStochastic_normAdj_replacement_pow_three
    {R : V × P → V × P} {S : P × Q → P × Q}
    (hR : Function.Involutive R) (hS : Function.Involutive S) :
    ∃ C ∈ doublyStochastic ℝ (V × P),
      normAdj (replacement R S) ^ 3 =
        ((Fintype.card Q : ℝ) ^ 2 / ((Fintype.card Q : ℝ) + 1) ^ 3) •
          normAdj (zigZag R S) +
        (1 - (Fintype.card Q : ℝ) ^ 2 / ((Fintype.card Q : ℝ) + 1) ^ 3) • C := by
  set d : ℝ := (Fintype.card Q : ℝ)
  set A : Matrix (V × P) (V × P) ℝ := hR.toPerm.permMatrix ℝ
  have hA : A ∈ doublyStochastic ℝ (V × P) := permMatrix_mem_doublyStochastic
  cases isEmpty_or_nonempty Q
  · refine ⟨A ^ 3, pow_mem hA 3, ?_⟩
    simpa [d, A] using congrArg (· ^ 3) (hR.toPerm.normAdj_replacement S)
  set B : Matrix (V × P) (V × P) ℝ := (1 : Matrix V V ℝ) ⊗ₖ normAdj S
  have hB : B ∈ doublyStochastic ℝ (V × P) := by
    have h1 : (1 : Matrix V V ℝ) ∈ doublyStochastic ℝ V := one_mem _
    have hS' := normAdj_mem_doublyStochastic hS
    refine mem_doublyStochastic_iff_sum.2 ⟨fun _ _ ↦ mul_nonneg
      (nonneg_of_mem_doublyStochastic h1) (nonneg_of_mem_doublyStochastic hS'),
      fun ⟨v, k⟩ ↦ by
        simp only [B, Fintype.sum_prod_type, Matrix.kronecker_apply, ← Finset.mul_sum,
          sum_row_of_mem_doublyStochastic h1, sum_row_of_mem_doublyStochastic hS', mul_one],
      fun ⟨w, l⟩ ↦ by
        simp only [B, Fintype.sum_prod_type, Matrix.kronecker_apply, ← Finset.mul_sum,
          sum_col_of_mem_doublyStochastic h1, sum_col_of_mem_doublyStochastic hS', mul_one]⟩
  let w : Fin 7 → ℝ := ![1, d, d, d, d ^ 2, d ^ 2, d ^ 3]
  let M : Fin 7 → Matrix (V × P) (V × P) ℝ :=
    ![A * A * A, A * A * B, A * B * A, B * A * A, A * B * B, B * B * A, B * B * B]
  have hw0 (i : Fin 7) : 0 ≤ w i := by fin_cases i <;> dsimp [w] <;> positivity
  have hM (i : Fin 7) : M i ∈ doublyStochastic ℝ (V × P) := by
    fin_cases i <;> exact mul_mem (mul_mem (by assumption) (by assumption)) (by assumption)
  set s : ℝ := ∑ i, w i
  have hs_eq : s = 1 + 3 * d + 2 * d ^ 2 + d ^ 3 := by
    simp only [s, Fin.sum_univ_succ, Fin.sum_univ_zero, w, Matrix.cons_val_zero,
      Matrix.cons_val_succ]; ring
  have hs : 0 < s := by rw [hs_eq]; positivity
  refine ⟨Finset.univ.centerMass w M, convex_doublyStochastic.centerMass_mem
    (fun i _ ↦ hw0 i) hs (fun i _ ↦ hM i), ?_⟩
  have hpow := normAdj_replacement_pow_three hR.toPerm S
  simp only [Function.Involutive.coe_toPerm] at hpow
  have hsum : ∑ i, w i • M i = A * A * A + d • (A * A * B) + d • (A * B * A) +
      d • (B * A * A) + d ^ 2 • (A * B * B) + d ^ 2 • (B * B * A) + d ^ 3 • (B * B * B) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, w, M, Matrix.cons_val_zero,
      Matrix.cons_val_succ, one_smul, add_zero]; abel
  have h1 : (d + 1) ^ 3 - d ^ 2 = s := by rw [hs_eq]; ring
  have hcoef : (1 - d ^ 2 / (d + 1) ^ 3) * s⁻¹ = ((d + 1) ^ 3)⁻¹ := by
    rw [one_sub_div (by positivity), h1, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hs.ne',
      one_mul]
  rw [hpow, Finset.centerMass, smul_smul, hcoef, hsum, div_eq_inv_mul, ← smul_smul, ← smul_add]
  congr 1; abel

/-- **Spectral bound for the replacement product** (Reingold–Vadhan–Wigderson, Theorem 6.4):
for involutive rotation maps `R` and `S`, with `D = Fintype.card Q` and `p = D² / (D + 1)³`,
the cubed spectral parameter of `replacement R S` is at most
`p * zigZagBound (secondEigenvalue R) (secondEigenvalue S) + (1 - p)`. -/
theorem secondEigenvalue_replacement_pow_three_le {R : V × P → V × P} {S : P × Q → P × Q}
    (hR : Function.Involutive R) (hS : Function.Involutive S) :
    secondEigenvalue (replacement R S) ^ 3 ≤
      (Fintype.card Q : ℝ) ^ 2 / ((Fintype.card Q : ℝ) + 1) ^ 3 *
          zigZagBound (secondEigenvalue R) (secondEigenvalue S) +
        (1 - (Fintype.card Q : ℝ) ^ 2 / ((Fintype.card Q : ℝ) + 1) ^ 3) := by
  obtain ⟨C, hC, hdecomp⟩ := exists_mem_doublyStochastic_normAdj_replacement_pow_three hR hS
  set p : ℝ := (Fintype.card Q : ℝ) ^ 2 / ((Fintype.card Q : ℝ) + 1) ^ 3
  have hp0 : 0 ≤ p := by positivity
  have hp1 : 0 ≤ 1 - p := by
    have hnum : (Fintype.card Q : ℝ) ^ 2 ≤ ((Fintype.card Q : ℝ) + 1) ^ 3 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card Q)]
    exact sub_nonneg.2 ((div_le_one (by positivity)).2 hnum)
  rw [← secondEigenvalue_rotationPower (replacement_involutive hR hS) (Nat.succ_ne_zero 2),
    secondEigenvalue_le_iff, normAdj_rotationPower, hdecomp]
  intro x hx hx1
  have hxx : x ⬝ᵥ x ≤ 1 := by simpa only [dotProduct, sq] using hx1
  have hZ := (abs_dotProduct_normAdj_mulVec_le_secondEigenvalue (zigZag R S) hx hx1).trans
    (secondEigenvalue_zigZag_le hR hS)
  have hCx := (Matrix.abs_dotProduct_mulVec_le_of_mem_doublyStochastic hC x).trans hxx
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul]
  calc |p * (x ⬝ᵥ (normAdj (zigZag R S) *ᵥ x)) + (1 - p) * (x ⬝ᵥ (C *ᵥ x))|
      ≤ |p * (x ⬝ᵥ (normAdj (zigZag R S) *ᵥ x))| + |(1 - p) * (x ⬝ᵥ (C *ᵥ x))| := abs_add_le _ _
    _ = p * |x ⬝ᵥ (normAdj (zigZag R S) *ᵥ x)| + (1 - p) * |x ⬝ᵥ (C *ᵥ x)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hp0, abs_of_nonneg hp1]
    _ ≤ p * zigZagBound (secondEigenvalue R) (secondEigenvalue S) + (1 - p) := by
        nlinarith

/-- With a nonempty inner port type `Q`, the replacement product of two involutive rotation maps
with spectral parameters below `1` has spectral parameter below `1`. -/
theorem secondEigenvalue_replacement_lt_one [Nonempty Q] {R : V × P → V × P} {S : P × Q → P × Q}
    (hR : Function.Involutive R) (hS : Function.Involutive S) (ha : secondEigenvalue R < 1)
    (hb : secondEigenvalue S < 1) : secondEigenvalue (replacement R S) < 1 := by
  have hf : zigZagBound (secondEigenvalue R) (secondEigenvalue S) < 1 := by
    have hb2 : secondEigenvalue S ^ 2 < 1 := by nlinarith [secondEigenvalue_nonneg S]
    have hpos : 0 < (1 - secondEigenvalue S ^ 2) * (1 - secondEigenvalue R) :=
      mul_pos (by linarith) (by linarith)
    have hle := zigZagBound_le_one_sub (secondEigenvalue S)
      (abs_le.2 ⟨by linarith [secondEigenvalue_nonneg R], ha.le⟩)
    linarith
  have hp : 0 < (Fintype.card Q : ℝ) ^ 2 / ((Fintype.card Q : ℝ) + 1) ^ 3 := by
    have hQ : (0 : ℝ) < Fintype.card Q := Nat.cast_pos.2 Fintype.card_pos
    positivity
  have h3 : secondEigenvalue (replacement R S) ^ 3 < 1 := by
    have hle := secondEigenvalue_replacement_pow_three_le hR hS
    nlinarith
  nlinarith [secondEigenvalue_nonneg (replacement R S),
    sq_nonneg (secondEigenvalue (replacement R S))]

end TauCeti
