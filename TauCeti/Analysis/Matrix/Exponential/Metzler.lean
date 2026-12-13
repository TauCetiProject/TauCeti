/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import TauCeti.LinearAlgebra.Matrix.Communication

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Notation
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# The sign of the exponential of a Metzler matrix

For a real square matrix `B`, the exponential `exp (t • B)` has nonnegative entries for every
time `t ≥ 0` if and only if `B` is Metzler, that is, its off-diagonal entries are nonnegative
(`Matrix.exp_smul_nonneg_iff_isMetzler`). Consequently `exp (t • Q)` is a row-stochastic matrix
for every `t ≥ 0` if and only if `Q` is a Q-matrix (`Matrix.exp_smul_mem_rowStochastic_iff`):
the Q-matrices are exactly the matrices whose exponentials are the transition matrices
`P(t) = exp (t • Q)` of a continuous-time Markov chain on finitely many states.

If `B` is Metzler, then `B + c • 1` is entrywise nonnegative for a large enough `c`, every term of
its exponential series is nonnegative, and `exp B = exp (B + c • 1) * exp (-c • 1)` with
`exp (-c • 1) = e^(-c) • 1`. Conversely, an off-diagonal entry of `exp (t • B)` vanishes at `t = 0`
and has derivative `B i j` there, so it cannot stay nonnegative for small `t > 0` unless
`0 ≤ B i j`. The row sums are handled the same way: a matrix `M` with `M *ᵥ v = 0` has
`exp M *ᵥ v = v`, and conversely the derivative at `0` of the constant row sums of `exp (t • Q)` is
the row sum of `Q`.

The same shift decides which entries are strictly positive. The exponential series of the
nonnegative matrix `A = B + c • 1` is a sum of nonnegative terms, so its entry `(i, j)` is
positive exactly when the entry `(i, j)` of some power `A ^ k` is, that is when `j` is reached from
`i` through positive entries of `A`. Its off-diagonal entries are those of `B`, so for `t > 0` the
entry `(i, j)` of `exp (t • B)` is positive exactly when `i` leads to `j` for `B`
(`Matrix.IsMetzler.exp_smul_apply_pos_iff`). In particular the transition matrix `exp (t • Q)` of an
irreducible Q-matrix has strictly positive entries at every time `t > 0`: unlike a discrete-time
chain, a continuous-time chain has no periodicity.

## Main results

* `Matrix.exp_apply_nonneg_of_nonneg`: the exponential of an entrywise nonnegative real matrix is
  entrywise nonnegative.
* `Matrix.IsMetzler.exp_apply_nonneg`: the exponential of a Metzler matrix is entrywise
  nonnegative.
* `Matrix.exp_smul_nonneg_iff_isMetzler`: `exp (t • B)` is entrywise nonnegative for every
  `t ≥ 0` if and only if `B` is Metzler.
* `Matrix.exp_apply_pos_iff_exists_pow_apply_pos`: an entry of the exponential of an entrywise
  nonnegative real matrix is positive exactly when that entry of some power is positive.
* `Matrix.IsMetzler.exp_apply_pos_iff`, `Matrix.IsMetzler.exp_smul_apply_pos_iff`: for a Metzler
  matrix `B` and a time `t > 0`, the entry `(i, j)` of `exp (t • B)` is positive exactly when `i`
  leads to `j` (`Matrix.LeadsTo`).
* `Matrix.IsMetzler.exp_apply_self_pos`: the diagonal entries of the exponential of a Metzler
  matrix are positive.
* `Matrix.IsIrreducibleGenerator.exp_smul_apply_pos`: for a Metzler irreducible generator, every
  entry of `exp (t • B)` is positive at every time `t > 0`.
* `Matrix.IsQMatrix.exp_smul_mem_rowStochastic`: the exponential of a Q-matrix at a time `t ≥ 0`
  is row-stochastic.
* `Matrix.exp_smul_mem_rowStochastic_iff`: `exp (t • Q)` is row-stochastic for every `t ≥ 0` if
  and only if `Q` is a Q-matrix.

## References

* D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, second edition, American
  Mathematical Society, 2017, Section 20.1, equations (20.5) and (20.6), for the exponential of a
  Q-matrix as a stochastic matrix.
* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, Section 2.1, and Chapter 3 for
  the positivity of the transition probabilities between communicating states.
-/

public section

open NormedSpace Filter Topology

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The exponential of an entrywise nonnegative real matrix is entrywise nonnegative. -/
theorem exp_apply_nonneg_of_nonneg {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) (i j : n) :
    0 ≤ exp A i j :=
  (exp_series_hasSum_exp_apply A i j).nonneg fun k ↦ by
    rw [Rat.smul_def]
    exact mul_nonneg (by positivity) (pow_apply_nonneg hA k i j)

open scoped Matrix.Norms.Operator in
/-- The exponential of a Metzler matrix is entrywise nonnegative. -/
theorem IsMetzler.exp_apply_nonneg {B : Matrix n n ℝ} (hB : B.IsMetzler) (i j : n) :
    0 ≤ exp B i j := by
  obtain ⟨c, hc⟩ := isMetzler_iff_exists_add_smul_one_nonneg.mp hB
  have hexp : exp B = Real.exp (-c) • exp (B + c • 1) := by
    conv_lhs => rw [← add_neg_cancel_right B (c • 1), ← neg_smul]
    exact exp_add_real_smul_one (A := Matrix n n ℝ) _ _
  rw [hexp, Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg (Real.exp_pos _).le (exp_apply_nonneg_of_nonneg hc i j)

/-- An entry of the exponential of an entrywise nonnegative real matrix `A` is positive exactly
when the same entry of some power `A ^ k`, `k = 0` included, is positive. -/
theorem exp_apply_pos_iff_exists_pow_apply_pos {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (i j : n) : 0 < exp A i j ↔ ∃ k, 0 < (A ^ k) i j := by
  have hsum := exp_series_hasSum_exp_apply A i j
  have hnonneg (k : ℕ) : 0 ≤ (k.factorial⁻¹ : ℚ) • (A ^ k) i j := by
    rw [Rat.smul_def]
    exact mul_nonneg (by positivity) (pow_apply_nonneg hA k i j)
  have hpos (k : ℕ) : 0 < (k.factorial⁻¹ : ℚ) • (A ^ k) i j ↔ 0 < (A ^ k) i j := by
    rw [Rat.smul_def]
    exact mul_pos_iff_of_pos_left (by positivity)
  simp_rw [← hpos]
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ hk.trans_le (le_hasSum hsum k fun l _ ↦ hnonneg l)⟩
  -- A series of nonnegative terms that all vanish sums to `0`.
  by_contra! hle
  exact h.ne' (hsum.unique ((hasSum_zero_iff_of_nonneg hnonneg).mpr
    (funext fun k ↦ le_antisymm (hle k) (hnonneg k))))

open scoped Matrix.Norms.Operator in
/-- **Positive entries of the exponential of a Metzler matrix.** For a Metzler matrix `B`, the
entry `(i, j)` of `exp B` is positive exactly when state `i` leads to state `j` through positive
off-diagonal entries of `B`. -/
theorem IsMetzler.exp_apply_pos_iff {B : Matrix n n ℝ} (hB : B.IsMetzler) (i j : n) :
    0 < exp B i j ↔ B.LeadsTo i j := by
  obtain ⟨c, hc⟩ := isMetzler_iff_exists_add_smul_one_nonneg.mp hB
  -- `exp (B + c • 1) = e^c • exp B`, and `B + c • 1` is entrywise nonnegative with the same
  -- off-diagonal entries as `B`.
  have hexp : exp (B + c • 1) = Real.exp c • exp B := exp_add_real_smul_one (A := Matrix n n ℝ) _ _
  have hentry : exp (B + c • 1) i j = Real.exp c * exp B i j := by simp [hexp]
  rw [← mul_pos_iff_of_pos_left (Real.exp_pos c), ← hentry,
    exp_apply_pos_iff_exists_pow_apply_pos hc, ← leadsTo_iff_exists_pow_apply_pos hc,
    smul_one_eq_diagonal, leadsTo_add_diagonal_iff]

/-- **Positivity of transition probabilities.** For a Metzler matrix `B` and a time `t > 0`, the
entry `(i, j)` of `exp (t • B)` is positive exactly when state `i` leads to state `j` through
positive off-diagonal entries of `B`. In particular, whether it is positive does not depend on
`t > 0`. -/
theorem IsMetzler.exp_smul_apply_pos_iff {B : Matrix n n ℝ} (hB : B.IsMetzler) {t : ℝ}
    (ht : 0 < t) (i j : n) : 0 < exp (t • B) i j ↔ B.LeadsTo i j := by
  rw [(hB.smul ht.le).exp_apply_pos_iff, leadsTo_smul_iff ht]

/-- The diagonal entries of the exponential of a Metzler matrix are positive. For a Q-matrix `Q`
and a time `t ≥ 0` this applies to the Metzler matrix `t • Q`: every diagonal entry of the
transition matrix `exp (t • Q)` is positive. -/
theorem IsMetzler.exp_apply_self_pos {B : Matrix n n ℝ} (hB : B.IsMetzler) (i : n) :
    0 < exp B i i :=
  (hB.exp_apply_pos_iff i i).mpr (LeadsTo.refl B i)

/-- For a Metzler matrix `B` that is an irreducible generator, in particular an irreducible
Q-matrix, every entry of `exp (t • B)` is positive at every time `t > 0`. -/
theorem IsIrreducibleGenerator.exp_smul_apply_pos {B : Matrix n n ℝ}
    (h : B.IsIrreducibleGenerator) (hB : B.IsMetzler) {t : ℝ} (ht : 0 < t) (i j : n) :
    0 < exp (t • B) i j :=
  (hB.exp_smul_apply_pos_iff ht i j).mpr (isIrreducibleGenerator_iff.mp h i j)

/-- **Positivity of the exponential of a Metzler matrix.** The exponential `exp (t • B)` of a
real square matrix is entrywise nonnegative at every time `t ≥ 0` if and only if `B` is
Metzler. -/
theorem exp_smul_nonneg_iff_isMetzler (B : Matrix n n ℝ) :
    (∀ t : ℝ, 0 ≤ t → ∀ i j, 0 ≤ exp (t • B) i j) ↔ B.IsMetzler := by
  refine ⟨fun h ↦ isMetzler_iff.mpr fun i j hij ↦ ?_, fun hB t ht ↦ (hB.smul ht).exp_apply_nonneg⟩
  -- The entry vanishes at `t = 0` and is nonnegative for `t ≥ 0`, so its right derivative
  -- `B i j` at `0` is nonnegative.
  refine IsLocalMinOn.hasDerivWithinAt_Ici_nonneg
    (eventually_mem_nhdsWithin.mono fun t (ht : 0 ≤ t) ↦ ?_)
    ((hasDerivAt_exp_smul_apply B i j (0 : ℝ)).congr_deriv
      (by rw [zero_smul, exp_zero, one_mul])).hasDerivWithinAt
  rw [zero_smul, exp_zero, one_apply_ne hij]
  exact h t ht i j

/-- The exponential `exp (t • Q)` of a Q-matrix at a time `t ≥ 0` is a row-stochastic matrix. -/
theorem IsQMatrix.exp_smul_mem_rowStochastic {Q : Matrix n n ℝ} (hQ : Q.IsQMatrix) {t : ℝ}
    (ht : 0 ≤ t) : exp (t • Q) ∈ rowStochastic ℝ n :=
  mem_rowStochastic.mpr ⟨(hQ.isMetzler.smul ht).exp_apply_nonneg,
    exp_mulVec_eq_self_of_mulVec_eq_zero (by rw [smul_mulVec, hQ.mulVec_one_eq_zero, smul_zero])⟩

/-- **The exponential of a Q-matrix is stochastic.** The exponential `exp (t • Q)` of a real square
matrix is a row-stochastic matrix at every time `t ≥ 0` if and only if `Q` is a Q-matrix. -/
theorem exp_smul_mem_rowStochastic_iff (Q : Matrix n n ℝ) :
    (∀ t : ℝ, 0 ≤ t → exp (t • Q) ∈ rowStochastic ℝ n) ↔ Q.IsQMatrix := by
  refine ⟨fun h ↦ ⟨(exp_smul_nonneg_iff_isMetzler Q).mp fun t ht i j ↦
    nonneg_of_mem_rowStochastic (h t ht), fun i ↦ ?_⟩,
    fun hQ t ht ↦ hQ.exp_smul_mem_rowStochastic ht⟩
  -- The row sum `g t = ∑ j, exp (t • Q) i j` is constant on `[0, ∞)` and has right derivative
  -- `∑ j, Q i j` at `0`, which is therefore both nonnegative and nonpositive.
  have hd : HasDerivWithinAt (fun t : ℝ ↦ ∑ j, exp (t • Q) i j) (∑ j, Q i j) (Set.Ici 0) 0 :=
    (HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_exp_smul_apply Q i j (0 : ℝ)).congr_deriv
      (by rw [zero_smul, exp_zero, one_mul])).hasDerivWithinAt
  have hconst : ∀ᶠ t in 𝓝[Set.Ici 0] (0 : ℝ),
      ∑ j, exp (t • Q) i j = ∑ j, exp ((0 : ℝ) • Q) i j :=
    eventually_mem_nhdsWithin.mono fun t (ht : 0 ≤ t) ↦ by
      rw [sum_row_of_mem_rowStochastic (h t ht), sum_row_of_mem_rowStochastic (h 0 le_rfl)]
  exact le_antisymm (IsLocalMaxOn.hasDerivWithinAt_Ici_nonpos (hconst.mono fun _ ht ↦ ht.le) hd)
    (IsLocalMinOn.hasDerivWithinAt_Ici_nonneg (hconst.mono fun _ ht ↦ ht.ge) hd)

section Examples

/-! ### Examples

For the Q-matrix `[[-1, 1], [0, 0]]`, whose second state is absorbing, the first state leads to the
second and not conversely, so at every time `t > 0` the transition probability from the first state
to the second is positive and the one from the second to the first vanishes. In the three-state
cycle with rates `1` from `0` to `1`, from `1` to `2` and from `2` to `0`, the rate from `0` to `2`
is zero, yet the transition probability from `0` to `2` is positive at every time `t > 0`. -/

example {t : ℝ} (ht : 0 < t) : 0 < exp (t • !![-1, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) 0 1 :=
  (IsMetzler.exp_smul_apply_pos_iff (isMetzler_iff.mpr (by simp [Fin.forall_fin_two])) ht 0 1).mpr
    (leadsTo_of_pos (by simp))

example {t : ℝ} (ht : 0 < t) : exp (t • !![-1, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by
  have hB : (!![-1, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).IsMetzler :=
    isMetzler_iff.mpr (by simp [Fin.forall_fin_two])
  refine le_antisymm (not_lt.mp fun hpos ↦ ?_) ((hB.smul ht.le).exp_apply_nonneg 1 0)
  have := ((hB.exp_smul_apply_pos_iff ht 1 0).mp hpos).mem_of_mem (s := {1})
    (fun a ha b hab hpos ↦ by
      obtain rfl := Set.mem_singleton_iff.mp ha
      fin_cases b <;> simp_all) rfl
  simp at this

example {t : ℝ} (ht : 0 < t) :
    0 < exp (t • !![-1, 1, 0; 0, -1, 1; 1, 0, -1] : Matrix (Fin 3) (Fin 3) ℝ) 0 2 := by
  refine (IsMetzler.exp_smul_apply_pos_iff (isMetzler_iff.mpr fun i j hij ↦ ?_) ht 0 2).mpr
    ((leadsTo_of_pos (j := 1) (by simp)).trans (leadsTo_of_pos (by simp)))
  fin_cases i <;> fin_cases j <;> simp_all

end Examples

end Matrix
