/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Hessenberg.Defs
public import TauCeti.NumericalAnalysis.BackwardError.TwoSided.Reflection
import TauCeti.Data.List.OfFn

/-!
# Backward stability of the Householder reduction to Hessenberg form

The Householder reduction takes a square matrix `A` of order `n` to upper Hessenberg form in
`n - 2` stages (none when `n ≤ 2`). Stage `k` takes the current computed matrix `B_k` and the exact
reflector `P_k = I - v_k v_kᵀ`, `v_kᵀ v_k = 2`, whose vector vanishes at the coordinates `0, …, k`
and which annihilates column `k` of `B_k` below the subdiagonal. The similarity `P_k B_k P_k` is
computed with a computed vector `v_k'`, `|v_k' - v_k| ≤ η |v_k|`, by rank-one updates of the columns
and then of the rows (`TauCeti.IsComputedTwoSidedReflection`), and the entries of column `k` below
the subdiagonal are set to `0`.

Under the standard model with unit roundoff `u` and `(n + 2) u < 1`, the computed `H = B_(n-2)` is
upper Hessenberg and is an exact orthogonal similarity of a nearby matrix: `Q H Qᵀ = A + ΔA` with
`Q = P_0 ⋯ P_(n-3)` and `‖ΔA‖_F ≤ ((1 + 2 K + K²)^(n-2) - 1) ‖A‖_F`, where
`K = 2 η (2 + η) + (1 + 2 (1 + η)²) γ_(n+2)` is the error constant of one reflector applied with a
computed vector (`TauCeti.IsComputedRankOneUpdate.norm_sub_reflection_mulVec_le`).

The zeros created by the earlier stages need no exact arithmetic to survive: a column `j < k`
vanishes at the coordinates `> j + 1`, while `v_k'` vanishes at the coordinates `≤ k`, so the
computed inner product of the column pass is zero, and the standard model maps an exact `0` to `0`.
As for Householder QR, the reflectors are those of the computed matrices `B_k`, and the accuracy
`η` of the computed vectors is a hypothesis.

## Main definitions

* `TauCeti.IsHessenbergStage rnd u η k v B B'`: `B'` is computed from `B` by stage `k` of the
  Householder reduction to Hessenberg form, with exact reflector vector `v`.
* `TauCeti.IsHessenbergRun rnd u η A v B`: the matrices `B 0 = A, …, B (n - 2)` are those of a
  computed run of the reduction, with exact reflector vectors `v k`.

## Main results

* `TauCeti.IsHessenbergStage.apply_eq_zero`: a stage keeps the zeros below the subdiagonal of the
  earlier columns and creates those of its own column.
* `TauCeti.IsHessenbergRun.apply_eq_zero`: after `k` stages the first `k` columns vanish below the
  subdiagonal.
* `TauCeti.IsHessenbergRun.exists_eq`: backward stability of the Householder reduction to
  Hessenberg form.

## References

* L. N. Trefethen, D. Bau, *Numerical Linear Algebra*, SIAM, 1997, Theorem 26.1, p. 200.
* J. W. Demmel, *Applied Numerical Linear Algebra*, SIAM, 1997, §4.4.6, pp. 164–166, and
  Theorem 3.5, p. 124.
-/

public section

open Matrix

namespace TauCeti

variable {rnd : ℝ → ℝ} {u η : ℝ} {n : ℕ}

/-- Stage `k` of the Householder reduction to Hessenberg form, under the standard model with unit
roundoff `u`, takes the current matrix `B` to `B'`. The exact reflector `P = I - v vᵀ`, with `v`
zero at the coordinates `0, …, k` and `vᵀ v = 2`, annihilates column `k` of `B` below the
subdiagonal, and these entries of `B'` are zero. The rest of `B'` is a computed two-sided
reflection `P B P` with a computed vector of entrywise relative accuracy `η`
(`TauCeti.IsComputedTwoSidedReflection`). -/
def IsHessenbergStage (rnd : ℝ → ℝ) (u η : ℝ) {n : ℕ} (k : Fin n) (v : Fin n → ℝ)
    (B B' : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i : Fin n, (i : ℕ) ≤ k → v i = 0) ∧ v ⬝ᵥ v = 2 ∧
    (∀ i : Fin n, (k : ℕ) + 1 < i →
      (((unitaryGroupOf.reflection isHermitian_one v : GL (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ) *ᵥ B.col k) i = 0 ∧ B' i k = 0) ∧
    IsComputedTwoSidedReflection rnd u η v B B'

/-- Unfolding `IsHessenbergStage`. -/
theorem isHessenbergStage_iff {k : Fin n} {v : Fin n → ℝ} {B B' : Matrix (Fin n) (Fin n) ℝ} :
    IsHessenbergStage rnd u η k v B B' ↔
      (∀ i : Fin n, (i : ℕ) ≤ k → v i = 0) ∧ v ⬝ᵥ v = 2 ∧
        (∀ i : Fin n, (k : ℕ) + 1 < i →
          (((unitaryGroupOf.reflection isHermitian_one v : GL (Fin n) ℝ) :
            Matrix (Fin n) (Fin n) ℝ) *ᵥ B.col k) i = 0 ∧ B' i k = 0) ∧
        IsComputedTwoSidedReflection rnd u η v B B' := Iff.rfl

/-- A computed run of the Householder reduction to Hessenberg form on a square matrix `A` of order
`n`: matrices `B 0 = A, …, B (n - 2)` and exact reflector vectors `v 0, …, v (n - 3)`, where stage
`k` takes `B k` to `B (k + 1)`. The computed Hessenberg matrix is `B (n - 2)`. -/
def IsHessenbergRun (rnd : ℝ → ℝ) (u η : ℝ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin (n - 2) → Fin n → ℝ) (B : Fin (n - 2 + 1) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  B 0 = A ∧ ∀ k : Fin (n - 2),
    IsHessenbergStage rnd u η (Fin.castLE (n.sub_le 2) k) (v k) (B k.castSucc) (B k.succ)

/-- Unfolding `IsHessenbergRun`. -/
theorem isHessenbergRun_iff {A : Matrix (Fin n) (Fin n) ℝ} {v : Fin (n - 2) → Fin n → ℝ}
    {B : Fin (n - 2 + 1) → Matrix (Fin n) (Fin n) ℝ} :
    IsHessenbergRun rnd u η A v B ↔
      B 0 = A ∧ ∀ k : Fin (n - 2),
        IsHessenbergStage rnd u η (Fin.castLE (n.sub_le 2) k) (v k) (B k.castSucc) (B k.succ) :=
  Iff.rfl

namespace IsHessenbergStage

variable {k : Fin n} {v : Fin n → ℝ} {B B' : Matrix (Fin n) (Fin n) ℝ}

/-- **The zero pattern of a stage.** An entry of `B'` below the subdiagonal in a column `j ≤ k` is
zero, provided that for `j < k` column `j` of `B` vanishes below the subdiagonal. -/
theorem apply_eq_zero (h : IsHessenbergStage rnd u η k v B B') {i j : Fin n} (hjk : j ≤ k)
    (hij : (j : ℕ) + 1 < i) (hB : j < k → ∀ l : Fin n, (j : ℕ) + 1 < l → B l j = 0) :
    B' i j = 0 := by
  obtain ⟨hv0, -, hk, hrefl⟩ := h
  rcases hjk.eq_or_lt with rfl | hjk
  · exact (hk i hij).2
  obtain ⟨v', C, hv', hc, hr⟩ := isComputedTwoSidedReflection_iff.mp hrefl
  -- The computed vector vanishes where the exact one does.
  have hv'0 (l : Fin n) (hl : (l : ℕ) ≤ k) : v' l = 0 := by
    simpa [hv0 l hl] using hv' l
  -- The column pass keeps the zeros of column `j`: this column is supported on the coordinates
  -- `≤ j + 1 ≤ k`, where `v'` vanishes, so the computed inner product is `0`.
  have hC (l : Fin n) (hl : (j : ℕ) + 1 < l) : C l j = 0 := by
    have hzero (p : Fin n) : v' p * B.col j p = 0 := by
      by_cases hp : (p : ℕ) ≤ k
      · rw [hv'0 p hp, zero_mul]
      · rw [col_apply, hB hjk p (by omega), mul_zero]
    simpa only [col_apply] using
      (hc j).apply_eq_zero (i := l) (by rw [col_apply, hB hjk l hl]) (.inr hzero)
  -- The row pass keeps the zero in column `j`, where `v'` vanishes.
  obtain ⟨y, hy, hB'⟩ := hr i
  have hyj : y j = 0 :=
    hy.apply_eq_zero (by rw [row_apply, hC i hij]) (.inl (hv'0 j (by omega)))
  rcases hB' j with he | ⟨he, -⟩ <;> rw [he]
  exact hyj

end IsHessenbergStage

namespace IsHessenbergRun

variable {A : Matrix (Fin n) (Fin n) ℝ} {v : Fin (n - 2) → Fin n → ℝ}
  {B : Fin (n - 2 + 1) → Matrix (Fin n) (Fin n) ℝ}

/-- After the stages `0, …, k - 1` the columns `j < k` vanish below the subdiagonal. -/
theorem apply_eq_zero (h : IsHessenbergRun rnd u η A v B) (k : Fin (n - 2 + 1)) {i j : Fin n}
    (hjk : (j : ℕ) < k) (hij : (j : ℕ) + 1 < i) : B k i j = 0 := by
  induction k using Fin.induction generalizing i with
  | zero => exact absurd hjk (Nat.not_lt_zero _)
  | succ k ih =>
    refine (h.2 k).apply_eq_zero (Fin.le_def.2 ?_) hij fun hj l hl ↦ ih ?_ hl
    · simp only [Fin.val_succ, Fin.val_castLE] at hjk ⊢
      omega
    · simpa only [Fin.lt_def, Fin.val_castLE, Fin.val_castSucc] using hj

open scoped Matrix.Norms.Frobenius in
/-- **Backward stability of the Householder reduction to Hessenberg form.** Let
`B 0 = A, …, B (n - 2)` be a computed run on a square matrix `A` of order `n`, with exact reflectors
`P_k = I - v_k v_kᵀ` and computed vectors of entrywise relative accuracy `η`, and let
`(n + 2) u < 1`. Then the computed matrix `B (n - 2)` is upper Hessenberg, `Q = P_0 ⋯ P_(n-3)` is
orthogonal, and `Q (B (n - 2)) Qᵀ = A + ΔA` for a matrix `ΔA` with
`‖ΔA‖ ≤ ((1 + 2 K + K²)^(n-2) - 1) ‖A‖` in the Frobenius norm, where
`K = 2 η (2 + η) + (1 + 2 (1 + η)²) γ_(n+2)`. -/
theorem exists_eq (h : IsHessenbergRun rnd u η A v B) (hn : ((n + 2 : ℕ) : ℝ) * u < 1) :
    let K := 2 * η * (2 + η) + (1 + 2 * (1 + η) ^ 2) * roundingGamma u (n + 2)
    let Q := (List.ofFn fun k ↦ ((unitaryGroupOf.reflection isHermitian_one (v k) :
      GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)).prod
    (B (Fin.last (n - 2))).IsUpperHessenberg ∧ Qᵀ * Q = 1 ∧
      ∃ ΔA : Matrix (Fin n) (Fin n) ℝ, A + ΔA = Q * B (Fin.last (n - 2)) * Qᵀ ∧
        ‖ΔA‖ ≤ ((1 + 2 * K + K ^ 2) ^ (n - 2) - 1) * ‖A‖ := by
  intro K Q
  set P : Fin (n - 2) → Matrix (Fin n) (Fin n) ℝ := fun k ↦
    ((unitaryGroupOf.reflection isHermitian_one (v k) : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
  have hP (k : Fin (n - 2)) : (P k)ᴴ * P k = 1 :=
    Unitary.star_mul_self_of_mem (unitaryGroupOf.val_reflection_one_mem_unitary (v k))
  have hQ : Q ∈ unitaryGroup (Fin n) ℝ :=
    list_prod_mem_unitaryGroup (List.forall_mem_ofFn_iff.2 hP)
  -- Each stage is a two-sided step with relative error `2 K + K²`.
  choose E hBE hE using fun k ↦ (h.2 k).2.2.2.exists_eq (h.2 k).2.1 hn
  obtain ⟨ΔA, hBN, hΔ⟩ := exists_eq_conj_of_two_sided_steps P hP B E
    (fun k ↦ by rw [hBE k, unitaryGroupOf.conjTranspose_val_reflection_one]) hE
  rw [h.1] at hBN hΔ
  -- The reflectors are symmetric, so the accumulated product `P_(n-3) ⋯ P_0` is `Qᵀ`.
  have hrev : (List.ofFn fun k : Fin (n - 2) ↦ P k.rev).prod = Qᴴ := by
    rw [conjTranspose_list_prod, List.map_ofFn, List.reverse_ofFn]
    simp only [P, Function.comp_def, unitaryGroupOf.conjTranspose_val_reflection_one]
  refine ⟨isUpperHessenberg_fin_iff.2 fun i j hij ↦ h.apply_eq_zero _ ?_ hij,
    by simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      mem_unitaryGroup_iff'.1 hQ, ΔA, ?_, by simpa only [add_assoc] using hΔ⟩
  · rw [Fin.val_last]
    omega
  · rw [hBN, hrev, conjTranspose_conjTranspose, ← conjTranspose_eq_transpose_of_trivial,
      ← star_eq_conjTranspose, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      mem_unitaryGroup_iff.1 hQ, Matrix.one_mul, Matrix.mul_assoc, mem_unitaryGroup_iff.1 hQ,
      Matrix.mul_one]

end IsHessenbergRun

end TauCeti
