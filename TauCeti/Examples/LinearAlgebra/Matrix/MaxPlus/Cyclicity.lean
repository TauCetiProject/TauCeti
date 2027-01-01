/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.LinearAlgebra.Matrix.MaxPlus.KleenePlus
public import TauCeti.LinearAlgebra.Matrix.MaxPlus.Periodicity
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.LinearAlgebra.Matrix.Notation
import TauCeti.LinearAlgebra.Matrix.Irreducible.CyclicClasses
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Examples for the critical cyclicity and the cyclicity theorem

Max-plus matrices over `ℝ` with two or three indices test the critical cyclicity, the cyclicity
theorem `Matrix.eventually_mpPow_add_criticalCyclicity` and the divisibility of every eventual
period by the critical cyclicity, `Matrix.criticalCyclicity_dvd`.

* `vanDerWoudeOlsder = [[0, 1], [1, ε]]` is irreducible with maximum cycle mean `1`. Its pattern
  of finite entries `[[1, 1], [1, 0]]` is primitive, hence of period `1`, but its only critical
  cycle is the two-cycle, so its critical cyclicity is `2`. Its powers satisfy
  `A ^ (k + 2) = 2 + A ^ k` exactly from `k = 2` on, and `A ^ 3 ≠ 1 + A ^ 2`: the period of
  the pattern is not the period of the powers. No real `μ` makes `1` an eventual period,
  as `Matrix.criticalCyclicity_dvd` predicts.
* The swap `[[ε, 0], [0, ε]]` has maximum cycle mean `0` and critical cyclicity `2`, its powers
  repeat with period `2` from the start, and its square `mpOne` is not irreducible. So the
  cyclicity theorem applies although the graph of `A ^ σ` is not strongly connected. The patterns
  of its powers are the powers of its pattern, the permutation matrix `[[0, 1], [1, 0]]`.
* The diagonal matrices `diagTwo a b = [[a, ε], [ε, b]]` have the cycle means `a` and `b`, the
  identity matrix as pattern and critical cyclicity `1`, but for `a ≠ b` their powers
  `diag(k * a, k * b)` are not eventually periodic for any period and any shift. For
  `diag(-1, 0)`, Baccelli, Cohen, Olsder and Quadrat, Example 3.110, this shows that
  the irreducibility hypothesis of the cyclicity theorem cannot be dropped.
* `loopBesideSwap a = [[a, ε, ε], [ε, ε, 0], [ε, 0, ε]]` is a loop of weight `a` beside the swap.
  Its pattern is never irreducible. For `a ≤ 0` its maximum cycle mean is `0` and its critical
  cyclicity is `2`. For `a = -1`, Baccelli, Cohen, Olsder and Quadrat, Example 3.113, the entry
  `(0, 0)` of `A ^ k` is `-k`, and for every `a ≠ 0` the powers are not eventually periodic: a
  second witness that the cyclicity theorem needs irreducibility. For `a = 0`, the swap beside a
  loop of weight `0`, the powers satisfy `A ^ (k + 2) = A ^ k` for every `k` and
  `A ^ (k + 1) ≠ A ^ k`, and the eventual periods are exactly the even numbers: the divisibility
  theorem needs no irreducibility and is sharp here.
* `singleArc = [[ε, 0], [ε, ε]]` has no closed walk of finite weight, so it has no cycle mean and
  critical cyclicity `1`. Its powers vanish from the exponent `2` on, so every `p` is an eventual
  period with every shift.

## References

* J. van der Woude and G. J. Olsder, On a proof of the general version of the spectral theorem in
  max-plus algebra, *Proceedings of the 44th IEEE Conference on Decision and Control*, 2005,
  Example 4.1, p. 7805, [doi:10.1109/CDC.2005.1583423](https://doi.org/10.1109/CDC.2005.1583423).
* F. Baccelli, G. Cohen, G. J. Olsder and J.-P. Quadrat, *Synchronization and Linearity: An
  Algebra for Discrete Event Systems*, Wiley, 1992, Example 3.110, p. 150, and Theorem 3.112 with
  its proof and Example 3.113, pp. 150–151.
-/

public section

namespace TauCeti.MaxPlus.Examples

open Matrix Filter

/-- On two indices, if the critical arcs are exactly the arcs between distinct indices, every
index has period `2` in the critical pattern and the critical cyclicity is `2`. -/
private theorem criticalCyclicity_eq_two {M : Matrix (Fin 2) (Fin 2) (WithBot ℝ)}
    (hM : ∀ i j, M.IsCriticalArc i j ↔ i ≠ j) : M.criticalCyclicity = 2 := by
  have hperiod (i : Fin 2) : M.criticalPattern.period i = 2 := by
    refine Nat.dvd_antisymm (period_dvd_of_mem_returnLengths ?_)
      (dvd_period_of_forall_eq_add_one (criticalPattern_apply_nonneg M)
        (c := fun i : Fin 2 ↦ (i.val : ZMod 2)) (fun j k hjk ↦ ?_) i)
    · -- The closed walk `i → i + 1 → i` of critical arcs.
      exact succ_mem_returnLengths_criticalPattern_iff.mpr
        ⟨fun t ↦ t + i, zero_add i,
          fun t ↦ (hM _ _).mpr (by fin_cases i <;> fin_cases t <;> decide)⟩
    · -- The labelling by the index modulo `2` increases by one along every critical arc.
      have hjk := (hM j k).mp (criticalPattern_apply_pos_iff.mp hjk)
      fin_cases j <;> fin_cases k <;> first | exact absurd rfl hjk | decide
  refine Nat.dvd_antisymm (criticalCyclicity_dvd_iff.mpr fun i _ ↦ dvd_of_eq (hperiod i)) ?_
  exact (dvd_of_eq (hperiod 0).symm).trans <| period_criticalPattern_dvd_criticalCyclicity <|
    isCriticalNode_iff.mpr ⟨1, (hM 0 1).mpr (by decide)⟩

/-- On two indices, if the two-cycle `0 → 1 → 0` attains an upper bound `μ` of the cycle means,
both of its arcs are critical. -/
private theorem isCriticalArc_of_ne {M : Matrix (Fin 2) (Fin 2) (WithBot ℝ)} {μ : ℝ}
    (hμ : μ ∈ upperBounds M.cycleMeans) (hc : M 0 1 + M 1 0 = ↑(2 * μ)) {i j : Fin 2}
    (hij : i ≠ j) : M.IsCriticalArc i j := by
  have hcrit : M.IsCriticalCycle id := isCriticalCycle_of_cycleWeight_eq_nsmul (k := 1) hμ
    (by simpa [cycleWeight_def, Fin.sum_univ_succ, nsmul_eq_mul] using hc)
  refine isCriticalArc_iff.mpr ⟨1, id, hcrit, i, rfl, ?_⟩
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | rfl

/-! ### The matrix of van der Woude and Olsder -/

/-- The matrix `[[0, 1], [1, ε]]` of van der Woude and Olsder, Example 4.1: a loop of weight `0`
at the first index and a two-cycle with arcs of weight `1`. -/
def vanDerWoudeOlsder : Matrix (Fin 2) (Fin 2) (WithBot ℝ) :=
  !![0, 1; 1, ⊥]

/-- Unfolds `vanDerWoudeOlsder`. -/
theorem vanDerWoudeOlsder_def : vanDerWoudeOlsder = !![0, 1; 1, ⊥] :=
  (rfl)

/-- The second power of `vanDerWoudeOlsder`. -/
theorem mpPow_vanDerWoudeOlsder_two : mpPow vanDerWoudeOlsder 2 = !![2, 1; 1, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [mpPow_succ, mpMul_apply, vanDerWoudeOlsder_def, Finset.univ_fin2]

/-- The third power of `vanDerWoudeOlsder`. -/
theorem mpPow_vanDerWoudeOlsder_three : mpPow vanDerWoudeOlsder 3 = !![2, 3; 3, 2] := by
  rw [mpPow_succ, mpPow_vanDerWoudeOlsder_two]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [mpMul_apply, vanDerWoudeOlsder_def, Finset.univ_fin2]

/-- The fourth power of `vanDerWoudeOlsder` is its second power shifted by `2`. -/
theorem mpPow_vanDerWoudeOlsder_four :
    mpPow vanDerWoudeOlsder 4 = (mpPow vanDerWoudeOlsder 2).map (· + 2) := by
  rw [mpPow_succ, mpPow_vanDerWoudeOlsder_three, mpPow_vanDerWoudeOlsder_two]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [mpMul_apply, vanDerWoudeOlsder_def, Finset.univ_fin2]
  exact WithBot.coe_le_coe.mpr (by norm_num)

/-- **The cyclicity of `vanDerWoudeOlsder`.** Its powers satisfy `A ^ (k + 2) = 2 + A ^ k` for
every `k ≥ 2`. -/
theorem mpPow_vanDerWoudeOlsder_add_two {k : ℕ} (hk : 2 ≤ k) :
    mpPow vanDerWoudeOlsder (k + 2) = (mpPow vanDerWoudeOlsder k).map (· + 2) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hl : mpPow vanDerWoudeOlsder l = (mpPow vanDerWoudeOlsder l).map (· + 0) := by
    ext
    simp
  rw [Nat.add_right_comm, mpPow_add, mpPow_vanDerWoudeOlsder_four, hl, mpPow_add, mpMul_map_add,
    add_zero]

/-- The relation `A ^ (k + 2) = 2 + A ^ k` fails at `k = 1`: the entry `(1, 1)` is `ε` in `A` and
`2` in `A ^ 3`. -/
theorem mpPow_vanDerWoudeOlsder_three_ne_map_mpPow_one :
    mpPow vanDerWoudeOlsder 3 ≠ (mpPow vanDerWoudeOlsder 1).map (· + 2) := by
  rw [mpPow_vanDerWoudeOlsder_three, mpPow_one]
  intro h
  simpa [vanDerWoudeOlsder_def] using congrFun₂ h 1 1

/-- The relation `A ^ (k + 2) = 2 + A ^ k` fails at `k = 0`: the entry `(0, 1)` is `ε` in
`mpOne` and `1` in `A ^ 2`. -/
theorem mpPow_vanDerWoudeOlsder_two_ne_map_mpPow_zero :
    mpPow vanDerWoudeOlsder 2 ≠ (mpPow vanDerWoudeOlsder 0).map (· + 2) := by
  rw [mpPow_vanDerWoudeOlsder_two, mpPow_zero]
  intro h
  simpa [mpOne_apply] using congrFun₂ h 0 1

/-- The period `1` of the pattern is not a period of the powers: `A ^ 3 ≠ 1 + A ^ 2`. -/
theorem mpPow_vanDerWoudeOlsder_three_ne_map_mpPow_two :
    mpPow vanDerWoudeOlsder 3 ≠ (mpPow vanDerWoudeOlsder 2).map (· + 1) := by
  rw [mpPow_vanDerWoudeOlsder_three, mpPow_vanDerWoudeOlsder_two]
  intro h
  have h00 := congrFun₂ h 0 0
  norm_num at h00

/-- The pattern of finite entries of `vanDerWoudeOlsder` is irreducible: every entry of its
second power is finite. -/
theorem isIrreducible_mpPattern_vanDerWoudeOlsder : vanDerWoudeOlsder.mpPattern.IsIrreducible := by
  refine (isIrreducible_mpPattern_iff _).mpr fun i j ↦ ⟨2, two_pos, ?_⟩
  rw [mpPow_vanDerWoudeOlsder_two]
  fin_cases i <;> fin_cases j <;> simp

/-- Every index has period `1` in the pattern of finite entries of `vanDerWoudeOlsder`, by the
loop at the first index. -/
theorem period_mpPattern_vanDerWoudeOlsder (i : Fin 2) :
    vanDerWoudeOlsder.mpPattern.period i = 1 := by
  rw [period_eq_period_of_isIrreducible isIrreducible_mpPattern_vanDerWoudeOlsder i 0]
  exact period_eq_one_of_pos ((mpPattern_apply_pos_iff _ 0 0).mpr (by simp [vanDerWoudeOlsder_def]))

/-- The pattern of finite entries of `vanDerWoudeOlsder` is `[[1, 1], [1, 0]]`: the loop of weight
`0` is a finite entry, so its entry in the pattern is `1`. -/
theorem mpPattern_vanDerWoudeOlsder : vanDerWoudeOlsder.mpPattern = !![1, 1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [vanDerWoudeOlsder_def]

/-- The pattern of finite entries of `vanDerWoudeOlsder` is primitive. -/
theorem isPrimitive_mpPattern_vanDerWoudeOlsder : vanDerWoudeOlsder.mpPattern.IsPrimitive :=
  (isPrimitive_iff_period_eq_one 0).mpr
    ⟨isIrreducible_mpPattern_vanDerWoudeOlsder, period_mpPattern_vanDerWoudeOlsder 0⟩

/-- The vector `(0, 0)` is an eigenvector of `vanDerWoudeOlsder` for the eigenvalue `1`. -/
theorem isEigenpair_vanDerWoudeOlsder : vanDerWoudeOlsder.IsEigenpair 1 fun _ ↦ 0 := by
  refine ⟨⟨0, by simp⟩, fun i ↦ ?_⟩
  fin_cases i <;> norm_num [mpMulVec_apply, vanDerWoudeOlsder_def, Finset.univ_fin2]

/-- The maximum cycle mean of `vanDerWoudeOlsder` is `1`. -/
theorem isGreatest_cycleMeans_vanDerWoudeOlsder : IsGreatest vanDerWoudeOlsder.cycleMeans 1 :=
  isEigenpair_vanDerWoudeOlsder.isGreatest_cycleMeans fun _ ↦ WithBot.zero_ne_bot

/-- The critical arcs of `vanDerWoudeOlsder` are the two arcs of the two-cycle; the loop of weight
`0` at the first index is not critical. -/
theorem isCriticalArc_vanDerWoudeOlsder_iff {i j : Fin 2} :
    vanDerWoudeOlsder.IsCriticalArc i j ↔ i ≠ j := by
  constructor
  · rintro h rfl
    fin_cases i
    · -- After subtracting the maximum cycle mean, the loop has weight `-1`, not `0`.
      have h0 := cycleWeight_eq_zero_of_isCriticalArc
        (isGreatest_cycleMeans_map_add_neg isGreatest_cycleMeans_vanDerWoudeOlsder)
        (fun _ : Fin 1 ↦ 0) fun _ ↦ (isCriticalArc_map_add_iff _).mpr h
      norm_num [cycleWeight_fin_one, vanDerWoudeOlsder_def] at h0
    · exact h.apply_ne_bot (by simp [vanDerWoudeOlsder_def])
  · exact isCriticalArc_of_ne isGreatest_cycleMeans_vanDerWoudeOlsder.2
      (by norm_num [vanDerWoudeOlsder_def])

/-- The critical cyclicity of `vanDerWoudeOlsder` is `2`, although the pattern of its finite
entries has period `1` (`period_mpPattern_vanDerWoudeOlsder`). -/
theorem criticalCyclicity_vanDerWoudeOlsder : vanDerWoudeOlsder.criticalCyclicity = 2 :=
  criticalCyclicity_eq_two fun _ _ ↦ isCriticalArc_vanDerWoudeOlsder_iff

/-- The cyclicity theorem for `vanDerWoudeOlsder`, with `σ = 2` and `μ = 1`, agrees with the
explicit computation `mpPow_vanDerWoudeOlsder_add_two`. -/
example : ∀ᶠ k in atTop, mpPow vanDerWoudeOlsder (k + 2) =
    (mpPow vanDerWoudeOlsder k).map (· + 2) := by
  simpa [criticalCyclicity_vanDerWoudeOlsder] using
    eventually_mpPow_add_criticalCyclicity isIrreducible_mpPattern_vanDerWoudeOlsder
      isGreatest_cycleMeans_vanDerWoudeOlsder

/-- No shift makes `1` an eventual period of the powers of `vanDerWoudeOlsder`. -/
theorem not_eventually_mpPow_vanDerWoudeOlsder_succ (μ : ℝ) :
    ¬∀ᶠ k in atTop, mpPow vanDerWoudeOlsder (k + 1) =
      (mpPow vanDerWoudeOlsder k).map (· + (μ : WithBot ℝ)) := by
  intro h
  have := criticalCyclicity_dvd (p := 1) (μ := μ) (by simpa using h)
  rw [criticalCyclicity_vanDerWoudeOlsder] at this
  exact absurd this (by decide)

/-! ### The swap -/

/-- The vector `(0, 0)` is an eigenvector of the swap for the eigenvalue `0`. -/
theorem isEigenpair_swap : swap.IsEigenpair 0 fun _ ↦ 0 := by
  refine ⟨⟨0, by simp⟩, fun i ↦ ?_⟩
  fin_cases i <;> norm_num [mpMulVec_apply, Finset.univ_fin2]

/-- The maximum cycle mean of the swap is `0`. -/
theorem isGreatest_cycleMeans_swap : IsGreatest swap.cycleMeans 0 :=
  isEigenpair_swap.isGreatest_cycleMeans fun _ ↦ WithBot.zero_ne_bot

/-- Both arcs of the swap are critical. -/
theorem isCriticalArc_swap_iff {i j : Fin 2} : swap.IsCriticalArc i j ↔ i ≠ j := by
  refine ⟨fun h hij ↦ h.apply_ne_bot (by simp [hij]), ?_⟩
  exact isCriticalArc_of_ne isGreatest_cycleMeans_swap.2 (by norm_num)

/-- The critical cyclicity of the swap is `2`. -/
theorem criticalCyclicity_swap : swap.criticalCyclicity = 2 :=
  criticalCyclicity_eq_two fun _ _ ↦ isCriticalArc_swap_iff

/-- The pattern of finite entries of the swap is irreducible. -/
theorem isIrreducible_mpPattern_swap : swap.mpPattern.IsIrreducible := by
  refine (isIrreducible_mpPattern_iff _).mpr fun i j ↦ ?_
  by_cases hij : i = j
  · exact ⟨2, two_pos, by simp [mpPow_swap, hij]⟩
  · exact ⟨1, one_pos, by simp [hij]⟩

/-- The powers of the swap repeat with period `2` from the start. -/
theorem mpPow_swap_add_two (k : ℕ) : mpPow swap (k + 2) = mpPow swap k := by
  simp [mpPow_swap, Nat.even_add]

/-- The pattern of finite entries of the swap is the permutation matrix `[[0, 1], [1, 0]]`. -/
theorem mpPattern_swap : swap.mpPattern = !![0, 1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The ordinary powers of the pattern of the swap are the patterns of its max-plus powers. -/
theorem pow_mpPattern_swap (k : ℕ) : swap.mpPattern ^ k = (mpPow swap k).mpPattern := by
  have hone : (mpOne : Matrix (Fin 2) (Fin 2) (WithBot ℝ)).mpPattern = 1 := by
    ext i j
    simp [mpPattern_apply, mpOne_apply, Matrix.one_apply]
  have hsq : swap.mpPattern ^ 2 = 1 := by
    simp [mpPattern_swap, sq, one_fin_two]
  rw [mpPow_swap]
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · simp [pow_mul, hsq, hone]
  · simp [pow_succ, pow_mul, hsq]

/-- The square of the swap is `mpOne`, whose pattern of finite entries is not irreducible: the
cyclicity theorem does not need the graph of `A ^ σ` to be strongly connected. -/
theorem not_isIrreducible_mpPattern_mpPow_swap_two :
    ¬(mpPow swap 2).mpPattern.IsIrreducible := by
  rw [isIrreducible_mpPattern_iff]
  intro h
  obtain ⟨k, -, hk⟩ := h 0 1
  rw [← mpPow_mul, mpPow_swap] at hk
  simp at hk

/-! ### Two-index diagonal matrices -/

/-- The diagonal max-plus matrix `[[a, ε], [ε, b]]`. -/
def diagTwo (a b : ℝ) : Matrix (Fin 2) (Fin 2) (WithBot ℝ) :=
  !![(a : WithBot ℝ), ⊥; ⊥, (b : WithBot ℝ)]

/-- Unfolds `diagTwo`. -/
theorem diagTwo_def (a b : ℝ) : diagTwo a b = !![(a : WithBot ℝ), ⊥; ⊥, (b : WithBot ℝ)] :=
  (rfl)

/-- A closed walk of finite weight in `diagTwo a b` stays at its first index. -/
private theorem eq_of_cycleWeight_diagTwo_ne_bot {a b : ℝ} {k : ℕ} {c : Fin (k + 1) → Fin 2}
    (hc : (diagTwo a b).cycleWeight c ≠ ⊥) (t : Fin (k + 1)) : c t = c 0 := by
  have hstep (s : Fin (k + 1)) : c (s + 1) = c s := by
    have hs := (cycleWeight_ne_bot_iff _ c).mp hc s
    by_contra hne
    revert hs hne
    generalize c s = u
    generalize c (s + 1) = v
    fin_cases u <;> fin_cases v <;> simp [diagTwo_def]
  induction t using Fin.induction with
  | zero => rfl
  | succ s ih => rw [← Fin.coeSucc_eq_succ, hstep, ih]

/-- The cycle means of `diagTwo a b` are its two loop weights. -/
theorem cycleMeans_diagTwo (a b : ℝ) : (diagTwo a b).cycleMeans = {a, b} := by
  ext μ
  constructor
  · intro hμ
    obtain ⟨k, c, hc⟩ := (mem_cycleMeans_iff _ μ).mp hμ
    have hconst := eq_of_cycleWeight_diagTwo_ne_bot (hc ▸ WithBot.coe_ne_bot)
    have hweight : (diagTwo a b).cycleWeight c = (k + 1) • diagTwo a b (c 0) (c 0) := by
      simp [cycleWeight_def, hconst]
    have hdiag (i : Fin 2) : diagTwo a b i i = ↑(![a, b] i) := by
      fin_cases i <;> simp [diagTwo_def]
    rw [hweight, hdiag, ← WithBot.coe_nsmul, WithBot.coe_inj] at hc
    rw [← nsmul_right_injective k.succ_ne_zero hc]
    generalize c 0 = i
    fin_cases i <;> simp
  · rintro (rfl | rfl)
    · exact mem_cycleMeans_of_apply_self_eq (i := 0) (by simp [diagTwo_def])
    · exact mem_cycleMeans_of_apply_self_eq (i := 1) (by simp [diagTwo_def])

/-- If `a ≤ b`, the maximum cycle mean of `diagTwo a b` is `b`, the weight of the loop at the
second index. -/
theorem isGreatest_cycleMeans_diagTwo {a b : ℝ} (hab : a ≤ b) :
    IsGreatest (diagTwo a b).cycleMeans b := by
  rw [cycleMeans_diagTwo]
  exact ⟨by simp, by simp [upperBounds, hab]⟩

/-- The powers of `diagTwo a b` are `diag(k * a, k * b)`. -/
theorem mpPow_diagTwo (a b : ℝ) (k : ℕ) : mpPow (diagTwo a b) k = diagTwo (k * a) (k * b) := by
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagTwo_def]
  | succ k ih =>
    rw [mpPow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mpMul_apply, diagTwo_def, Finset.univ_fin2, add_one_mul, -WithBot.coe_mul,
        ← WithBot.coe_add]

/-- The pattern of finite entries of `diagTwo a b` is the identity matrix, even if `a` or `b` is
`0`. -/
theorem mpPattern_diagTwo (a b : ℝ) : (diagTwo a b).mpPattern = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagTwo_def]

/-- The pattern of finite entries of `diagTwo a b` is not irreducible: no power has a finite
entry off the diagonal. -/
theorem not_isIrreducible_mpPattern_diagTwo (a b : ℝ) :
    ¬(diagTwo a b).mpPattern.IsIrreducible := by
  rw [isIrreducible_mpPattern_iff]
  intro h
  obtain ⟨k, -, hk⟩ := h 0 1
  rw [mpPow_diagTwo] at hk
  simp [diagTwo_def] at hk

/-- The critical cyclicity of `diagTwo a b` is `1`: a critical arc is a finite entry, hence a
loop. -/
theorem criticalCyclicity_diagTwo (a b : ℝ) : (diagTwo a b).criticalCyclicity = 1 := by
  refine Nat.dvd_one.mp (criticalCyclicity_dvd_iff.mpr fun i hi ↦ ?_)
  obtain ⟨j, hij⟩ := isCriticalNode_iff.mp hi
  obtain rfl : i = j := by
    by_contra hne
    exact hij.apply_ne_bot (by fin_cases i <;> fin_cases j <;> simp_all [diagTwo_def])
  rw [period_eq_one_of_pos (criticalPattern_apply_pos_iff.mpr hij)]

/-- If `a ≠ b`, the powers of `diagTwo a b` are not eventually periodic: for no period `p ≠ 0`
and no shift `c` is `A ^ (k + p) = c + A ^ k` for all large `k`. -/
theorem not_eventually_mpPow_diagTwo_add {a b : ℝ} (hab : a ≠ b) {p : ℕ} (hp : p ≠ 0) (c : ℝ) :
    ¬∀ᶠ k in atTop, mpPow (diagTwo a b) (k + p) =
      (mpPow (diagTwo a b) k).map (· + (c : WithBot ℝ)) := by
  intro h
  obtain ⟨k, hk⟩ := h.exists
  rw [mpPow_diagTwo, mpPow_diagTwo] at hk
  have h00 := congrFun₂ hk 0 0
  have h11 := congrFun₂ hk 1 1
  -- The two diagonal entries force `p * a = c = p * b`, so `p = 0` or `a = b`.
  simp only [Nat.cast_add, diagTwo_def, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
    cons_val_one, map_apply, ← WithBot.coe_add, WithBot.coe_inj] at h00 h11
  have hpab : (p : ℝ) * (a - b) = 0 := by linarith
  rcases mul_eq_zero.mp hpab with h | h
  · exact hp (by exact_mod_cast h)
  · exact hab (sub_eq_zero.mp h)

/-- The conclusion of the cyclicity theorem fails for `diag(-1, 0)`, Baccelli, Cohen, Olsder and
Quadrat, Example 3.110, whose pattern is not irreducible: irreducibility cannot be dropped from
`Matrix.eventually_mpPow_add_criticalCyclicity`. -/
example : ¬∀ᶠ k in atTop, mpPow (diagTwo (-1) 0) (k + (diagTwo (-1) 0).criticalCyclicity) =
    (mpPow (diagTwo (-1) 0) k).map
      (· + (((diagTwo (-1) 0).criticalCyclicity • (0 : ℝ) : ℝ) : WithBot ℝ)) := by
  rw [criticalCyclicity_diagTwo]
  exact not_eventually_mpPow_diagTwo_add (by norm_num) one_ne_zero _

/-! ### A loop beside the swap -/

/-- The max-plus matrix `[[a, ε, ε], [ε, ε, 0], [ε, 0, ε]]`: a loop of weight `a` at the index
`0` beside the swap of the indices `1` and `2`. For `a = -1` it is the matrix of Baccelli, Cohen,
Olsder and Quadrat, Example 3.113; for `a = 0` it is the swap beside a loop of weight `0`. -/
def loopBesideSwap (a : ℝ) : Matrix (Fin 3) (Fin 3) (WithBot ℝ) :=
  !![(a : WithBot ℝ), ⊥, ⊥; ⊥, ⊥, 0; ⊥, 0, ⊥]

/-- Unfolds `loopBesideSwap`. -/
theorem loopBesideSwap_def (a : ℝ) :
    loopBesideSwap a = !![(a : WithBot ℝ), ⊥, ⊥; ⊥, ⊥, 0; ⊥, 0, ⊥] :=
  (rfl)

/-- The powers of `loopBesideSwap a`: the entry `(0, 0)` of `A ^ k` is `k * a`, and the block on
the indices `1` and `2` is that of `mpOne` for even `k` and the swap for odd `k`. -/
theorem mpPow_loopBesideSwap (a : ℝ) (k : ℕ) : mpPow (loopBesideSwap a) k =
    !![((k * a : ℝ) : WithBot ℝ), ⊥, ⊥;
      ⊥, if Even k then 0 else ⊥, if Even k then ⊥ else 0;
      ⊥, if Even k then ⊥ else 0, if Even k then 0 else ⊥] := by
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [mpPow_succ, ih]
    ext i j
    by_cases hk : Even k <;> fin_cases i <;> fin_cases j <;>
      simp [mpMul_apply, loopBesideSwap_def, Fin.univ_succ, hk, Nat.even_add_one, add_one_mul,
        -WithBot.coe_mul, ← WithBot.coe_add]

/-- The entry `(0, 0)` of the `k`-th power of `loopBesideSwap a` is `k * a`; for `a = -1` it is
`-k`. -/
theorem mpPow_loopBesideSwap_apply_zero_zero (a : ℝ) (k : ℕ) :
    mpPow (loopBesideSwap a) k 0 0 = ↑(k * a) := by
  simp [mpPow_loopBesideSwap]

/-- The entry `(1, 1)` of the `k`-th power of `loopBesideSwap a` is `0` for even `k` and `ε` for
odd `k`. -/
theorem mpPow_loopBesideSwap_apply_one_one (a : ℝ) (k : ℕ) :
    mpPow (loopBesideSwap a) k 1 1 = if Even k then 0 else ⊥ := by
  simp [mpPow_loopBesideSwap]

/-- The pattern of finite entries of `loopBesideSwap a` is not irreducible: no power has a finite
entry `(0, 1)`. -/
theorem not_isIrreducible_mpPattern_loopBesideSwap (a : ℝ) :
    ¬(loopBesideSwap a).mpPattern.IsIrreducible := by
  rw [isIrreducible_mpPattern_iff]
  intro h
  obtain ⟨k, -, hk⟩ := h 0 1
  simp [mpPow_loopBesideSwap] at hk

/-- The index `1` has period `2` in the pattern of finite entries of `loopBesideSwap a`: its
return lengths are the positive even numbers. -/
theorem period_mpPattern_loopBesideSwap_one (a : ℝ) :
    (loopBesideSwap a).mpPattern.period 1 = 2 := by
  refine Nat.dvd_antisymm (period_dvd_of_pow_apply_pos ?_)
    (dvd_period_iff_forall_mem_returnLengths.mpr fun k hk ↦ ?_)
  · rw [← mpPow_ne_bot_iff_pow_mpPattern_pos, mpPow_loopBesideSwap_apply_one_one]
    simp
  · rw [← even_iff_two_dvd]
    have hk := (mpPow_ne_bot_iff_pow_mpPattern_pos _ _ _ _).mpr (mem_returnLengths.mp hk).2
    rw [mpPow_loopBesideSwap_apply_one_one] at hk
    by_contra hodd
    simp [hodd] at hk

/-- If `a ≤ 0`, the maximum cycle mean of `loopBesideSwap a` is `0`, the mean of the two-cycle
`1 → 2 → 1`. -/
theorem isGreatest_cycleMeans_loopBesideSwap {a : ℝ} (ha : a ≤ 0) :
    IsGreatest (loopBesideSwap a).cycleMeans 0 := by
  refine ⟨(mem_cycleMeans_iff _ 0).mpr
    ⟨1, ![1, 2], by simp [cycleWeight_def, Fin.sum_univ_succ, loopBesideSwap_def]⟩, ?_⟩
  refine mem_upperBounds_cycleMeans_of_cycleWeight_le _ fun k c ↦ ?_
  rw [cycleWeight_def, smul_zero, WithBot.coe_zero]
  refine Finset.sum_nonpos fun t _ ↦ ?_
  generalize c t = i
  generalize c (t + 1) = j
  fin_cases i <;> fin_cases j <;> simp [loopBesideSwap_def, ha]

/-- If `a ≤ 0`, both arcs `1 → 2` and `2 → 1` of the swap in `loopBesideSwap a` are critical. -/
theorem isCriticalArc_loopBesideSwap {a : ℝ} (ha : a ≤ 0) {i j : Fin 3} (hi : i ≠ 0)
    (hj : j ≠ 0) (hij : i ≠ j) : (loopBesideSwap a).IsCriticalArc i j := by
  have hcrit : (loopBesideSwap a).IsCriticalCycle ![1, 2] :=
    isCriticalCycle_of_cycleWeight_eq_nsmul (k := 1) (isGreatest_cycleMeans_loopBesideSwap ha).2
      (by simp [cycleWeight_def, Fin.sum_univ_succ, loopBesideSwap_def])
  fin_cases i <;> fin_cases j <;> simp at hi hj hij
  · exact isCriticalArc_iff.mpr ⟨1, _, hcrit, 0, rfl, rfl⟩
  · exact isCriticalArc_iff.mpr ⟨1, _, hcrit, 1, rfl, rfl⟩

/-- If `a ≤ 0`, the critical cyclicity of `loopBesideSwap a` is `2`. The swap nodes `1` and `2`
are critical with period `2`; for `a = 0` the loop node `0` is critical as well, with period `1`,
and the lcm is still `2`. -/
theorem criticalCyclicity_loopBesideSwap {a : ℝ} (ha : a ≤ 0) :
    (loopBesideSwap a).criticalCyclicity = 2 := by
  have harc {i j : Fin 3} := @isCriticalArc_loopBesideSwap a ha i j
  refine Nat.dvd_antisymm (criticalCyclicity_dvd_iff.mpr fun i hi ↦ ?_) ?_
  · fin_cases i
    · -- A critical arc out of `0` has finite weight, so it is the loop at `0`.
      obtain ⟨j, hj⟩ := isCriticalNode_iff.mp hi
      obtain rfl : j = 0 := by
        by_contra hne
        exact hj.apply_ne_bot (by fin_cases j <;> simp_all [loopBesideSwap_def])
      rw [period_eq_one_of_pos (criticalPattern_apply_pos_iff.mpr hj)]
      exact one_dvd 2
    · exact period_dvd_of_mem_returnLengths <| succ_mem_returnLengths_criticalPattern_iff.mpr
        ⟨![1, 2], rfl, fun t ↦ harc (by fin_cases t <;> decide) (by fin_cases t <;> decide)
          (by fin_cases t <;> decide)⟩
    · exact period_dvd_of_mem_returnLengths <| succ_mem_returnLengths_criticalPattern_iff.mpr
        ⟨![2, 1], rfl, fun t ↦ harc (by fin_cases t <;> decide) (by fin_cases t <;> decide)
          (by fin_cases t <;> decide)⟩
  · rw [← period_mpPattern_loopBesideSwap_one a]
    exact period_mpPattern_dvd_criticalCyclicity_of_isCriticalNode
      (isCriticalNode_iff.mpr ⟨2, harc (by decide) (by decide) (by decide)⟩)

/-- If `a ≠ 0`, the powers of `loopBesideSwap a` are not eventually periodic: for no period
`p ≠ 0` and no shift `c` is `A ^ (k + p) = c + A ^ k` for all large `k`. -/
theorem not_eventually_mpPow_loopBesideSwap_add {a : ℝ} (ha : a ≠ 0) {p : ℕ} (hp : p ≠ 0)
    (c : ℝ) : ¬∀ᶠ k in atTop, mpPow (loopBesideSwap a) (k + p) =
      (mpPow (loopBesideSwap a) k).map (· + (c : WithBot ℝ)) := by
  intro h
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  have hk := hN (2 * N) (by omega)
  have h00 := congrFun₂ hk 0 0
  have h11 := congrFun₂ hk 1 1
  rw [map_apply, mpPow_loopBesideSwap_apply_zero_zero, mpPow_loopBesideSwap_apply_zero_zero] at h00
  rw [map_apply, mpPow_loopBesideSwap_apply_one_one, mpPow_loopBesideSwap_apply_one_one] at h11
  -- The entry `(1, 1)` forces `p` to be even and `c = 0`, and then the entry `(0, 0)` forces
  -- `p * a = 0`.
  by_cases hpe : Even p
  · have hc : c = 0 := by
      simpa [hpe, Nat.even_add, ← WithBot.coe_zero, ← WithBot.coe_add, eq_comm] using h11
    rw [hc, WithBot.coe_zero, add_zero, WithBot.coe_inj] at h00
    have hpa : (p : ℝ) * a = 0 := by push_cast at h00; linarith
    rcases mul_eq_zero.mp hpa with h | h
    · exact hp (by exact_mod_cast h)
    · exact ha h
  · simp [hpe, Nat.even_add] at h11

/-- The conclusion of the cyclicity theorem fails for Baccelli, Cohen, Olsder and Quadrat,
Example 3.113, `loopBesideSwap (-1)`, whose pattern is not irreducible although its maximum cycle
mean `0` is attained on the swap: irreducibility cannot be dropped from
`Matrix.eventually_mpPow_add_criticalCyclicity`. -/
example : IsGreatest (loopBesideSwap (-1)).cycleMeans 0 ∧
    ¬∀ᶠ k in atTop, mpPow (loopBesideSwap (-1)) (k + (loopBesideSwap (-1)).criticalCyclicity) =
      (mpPow (loopBesideSwap (-1)) k).map
        (· + (((loopBesideSwap (-1)).criticalCyclicity • (0 : ℝ) : ℝ) : WithBot ℝ)) := by
  refine ⟨isGreatest_cycleMeans_loopBesideSwap (by norm_num), ?_⟩
  rw [criticalCyclicity_loopBesideSwap (by norm_num)]
  exact not_eventually_mpPow_loopBesideSwap_add (by norm_num) two_ne_zero _

/-- The powers of the swap beside a loop of weight `0` repeat with period `2` from the start. -/
theorem mpPow_loopBesideSwap_zero_add_two (k : ℕ) :
    mpPow (loopBesideSwap 0) (k + 2) = mpPow (loopBesideSwap 0) k := by
  simp [mpPow_loopBesideSwap, Nat.even_add]

/-- The period `1` fails for the powers of the swap beside a loop of weight `0` at every
exponent: the entry `(1, 1)` alternates between `0` and `ε`. -/
theorem mpPow_loopBesideSwap_zero_succ_ne (k : ℕ) :
    mpPow (loopBesideSwap 0) (k + 1) ≠ mpPow (loopBesideSwap 0) k := by
  intro h
  have h11 := congrFun₂ h 1 1
  rw [mpPow_loopBesideSwap_apply_one_one, mpPow_loopBesideSwap_apply_one_one] at h11
  by_cases hk : Even k <;> simp [hk, Nat.even_add_one] at h11

/-- For the swap beside a loop of weight `0`, which is not irreducible, the eventual periods of
the powers are exactly the multiples of its critical cyclicity `2`: the divisibility
`Matrix.criticalCyclicity_dvd` needs no irreducibility, and it is sharp here. -/
theorem exists_eventually_mpPow_loopBesideSwap_zero_add_iff (p : ℕ) :
    (∃ μ : ℝ, ∀ᶠ k in atTop, mpPow (loopBesideSwap 0) (k + p) =
      (mpPow (loopBesideSwap 0) k).map (· + ((p • μ : ℝ) : WithBot ℝ))) ↔ 2 ∣ p := by
  refine ⟨fun ⟨μ, h⟩ ↦ criticalCyclicity_loopBesideSwap le_rfl ▸ criticalCyclicity_dvd h, ?_⟩
  rintro ⟨m, rfl⟩
  refine ⟨0, Eventually.of_forall fun k ↦ ?_⟩
  have h2 : Function.Periodic (mpPow (loopBesideSwap 0)) 2 := mpPow_loopBesideSwap_zero_add_two
  have hperiod : mpPow (loopBesideSwap 0) (k + 2 * m) = mpPow (loopBesideSwap 0) k := by
    simpa [mul_comm] using h2.nat_mul m k
  ext
  simp [hperiod]

/-! ### A single arc -/

/-- The max-plus matrix `[[ε, 0], [ε, ε]]`: a single arc `0 → 1` of weight `0`, and no closed walk
of finite weight. -/
def singleArc : Matrix (Fin 2) (Fin 2) (WithBot ℝ) :=
  !![⊥, 0; ⊥, ⊥]

/-- Unfolds `singleArc`. -/
theorem singleArc_def : singleArc = !![⊥, 0; ⊥, ⊥] :=
  (rfl)

/-- From the exponent `2` on, every entry of the powers of `singleArc` is `ε`: there is no walk of
length two. -/
theorem mpPow_singleArc_apply {k : ℕ} (hk : 2 ≤ k) (i j : Fin 2) : mpPow singleArc k i j = ⊥ := by
  induction k, hk using Nat.le_induction generalizing j with
  | base =>
    rw [mpPow_succ, mpPow_one]
    fin_cases i <;> fin_cases j <;> simp [mpMul_apply, singleArc_def, Finset.univ_fin2]
  | succ k _ ih => simp [mpPow_succ, mpMul_apply, ih]

/-- `singleArc` has no cycle means: it has no closed walk of finite weight. -/
theorem cycleMeans_singleArc : singleArc.cycleMeans = ∅ := by
  -- Every diagonal entry of every positive power of `singleArc` is `ε`.
  rw [← Set.not_nonempty_iff_eq_empty, cycleMeans_nonempty_iff]
  rintro ⟨_ | k, i, h⟩
  · exact h (by fin_cases i <;> simp [mpPow_one, singleArc_def])
  · exact h (mpPow_singleArc_apply (by omega) i i)

/-- `singleArc` has no critical node, so its critical cyclicity is `1`. -/
theorem criticalCyclicity_singleArc : singleArc.criticalCyclicity = 1 :=
  criticalCyclicity_eq_one_of_forall_not_isCriticalNode fun _ hi ↦ by
    obtain ⟨_, hij⟩ := isCriticalNode_iff.mp hi
    simpa [cycleMeans_singleArc] using hij.cycleMeans_nonempty

/-- Every `p` is an eventual period of the powers of `singleArc`, with every shift `μ`: its powers
vanish from the exponent `2` on. -/
theorem eventually_mpPow_singleArc_add (p : ℕ) (μ : WithBot ℝ) :
    ∀ᶠ k in atTop, mpPow singleArc (k + p) = (mpPow singleArc k).map (· + μ) := by
  filter_upwards [eventually_ge_atTop 2] with k hk
  ext i j
  simp [mpPow_singleArc_apply hk, mpPow_singleArc_apply (hk.trans (Nat.le_add_right k p))]

/-- `Matrix.criticalCyclicity_dvd` applied to `singleArc`: its critical cyclicity divides every
`p`. -/
example (p : ℕ) : singleArc.criticalCyclicity ∣ p :=
  criticalCyclicity_dvd (μ := 0) (eventually_mpPow_singleArc_add p _)

end TauCeti.MaxPlus.Examples
