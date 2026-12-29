/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.LinearAlgebra.Matrix.MaxPlus.KleenePlus
public import TauCeti.LinearAlgebra.Matrix.MaxPlus.Periodicity
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import TauCeti.LinearAlgebra.Matrix.Irreducible.CyclicClasses
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Examples for the critical cyclicity and the cyclicity theorem

Two-index max-plus matrices over `ℝ` test the critical cyclicity and the cyclicity theorem
`Matrix.eventually_mpPow_add_criticalCyclicity`.

* `vanDerWoudeOlsder = [[0, 1], [1, ε]]` is irreducible with maximum cycle mean `1`. Its pattern
  of finite entries has period `1`, but its only critical cycle is the two-cycle, so its critical
  cyclicity is `2`. Its powers satisfy `A ^ (k + 2) = 2 + A ^ k` exactly from `k = 2` on, and
  `A ^ 3 ≠ 1 + A ^ 2`: the period of the pattern is not the period of the powers. No real `μ`
  makes `1` an eventual period, as `Matrix.criticalCyclicity_dvd` predicts.
* The swap `[[ε, 0], [0, ε]]` has maximum cycle mean `0` and critical cyclicity `2`, its powers
  repeat with period `2` from the start, and its square `mpOne` is not irreducible. So the
  cyclicity theorem applies although the graph of `A ^ σ` is not strongly connected.
* The diagonal matrices `diagTwo a b = [[a, ε], [ε, b]]` have the cycle means `a` and `b` and
  critical cyclicity `1`, but for `a ≠ b` their powers `diag(k * a, k * b)` are not eventually
  periodic for any period and any shift. For `diag(-1, 0)`, Baccelli, Cohen, Olsder and Quadrat,
  Example 3.110, this shows that the irreducibility hypothesis of the cyclicity theorem cannot be
  dropped.

## References

* J. van der Woude and G. J. Olsder, On a proof of the general version of the spectral theorem in
  max-plus algebra, *Proceedings of the 44th IEEE Conference on Decision and Control*, 2005,
  Example 4.1, p. 7805, [doi:10.1109/CDC.2005.1583423](https://doi.org/10.1109/CDC.2005.1583423).
* F. Baccelli, G. Cohen, G. J. Olsder and J.-P. Quadrat, *Synchronization and Linearity: An
  Algebra for Discrete Event Systems*, Wiley, 1992, Theorem 3.112 and Example 3.110, p. 150.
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

end TauCeti.MaxPlus.Examples
