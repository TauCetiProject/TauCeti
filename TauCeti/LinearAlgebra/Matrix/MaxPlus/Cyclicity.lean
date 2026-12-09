/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Irreducible.Period
public import TauCeti.LinearAlgebra.Matrix.MaxPlus.Critical
import Mathlib.Algebra.Group.Fin.Basic

/-!
# The critical cyclicity of a max-plus matrix

The critical pattern `Matrix.criticalPattern A` of a square max-plus matrix `A` is the real `0/1`
matrix of its critical arcs. Its powers record the walks of the critical graph, so the period of a
critical node `i` in the critical pattern is the gcd of the lengths of the closed walks of critical
arcs through `i`. That period is positive, and it is the same for two nodes joined by a walk of
critical arcs: every critical arc lies on a critical closed walk, so such nodes are joined both
ways. The critical cyclicity `Matrix.criticalCyclicity A` is the lcm of these periods over the
critical nodes, which is `1` when there is no critical node.

The critical cyclicity divides every eventual period of the powers: if
`mpPow A (k + p) = p • μ + mpPow A k` entrywise for all large `k`, then `criticalCyclicity A ∣ p`.
No irreducibility is needed, since only the diagonal entries at the critical nodes are used.
After normalizing the maximum cycle mean to `0`, the powers at a critical node `i` vanish on the
diagonal along all large multiples of the period `ρ` of `i`, which forces `μ = 0`; then a closed
walk at `i` of length `ρ * m + p` and weight `0` exists, it is critical, its arcs are critical, and
so `ρ ∣ ρ * m + p`.

## Main definitions

* `Matrix.criticalPattern A`: the real matrix with `1` at the critical arcs of `A` and `0`
  elsewhere.
* `Matrix.criticalCyclicity A`: the lcm over the critical nodes `i` of
  `(criticalPattern A).period i`.

## Main statements

* `Matrix.succ_mem_returnLengths_criticalPattern_iff`: the return lengths of a node in the
  critical pattern are the lengths of the closed walks of critical arcs through it.
* `Matrix.period_criticalPattern_pos`: a critical node has positive period in the critical
  pattern.
* `Matrix.period_criticalPattern_eq_of_reflTransGen`: two nodes joined by a walk of critical arcs
  have the same period in the critical pattern.
* `Matrix.criticalCyclicity_pos`: the critical cyclicity is positive.
* `Matrix.eventually_mpPow_period_mul_apply_self_eq_zero`: if the maximum cycle mean is `0`, the
  diagonal entry of `mpPow A (ρ * m)` at a critical node of period `ρ` is `0` for all large `m`.
* `Matrix.criticalCyclicity_dvd`: every eventual period of the max-plus powers is a multiple of
  the critical cyclicity.

## References

* F. Baccelli, G. Cohen, G. J. Olsder and J.-P. Quadrat, *Synchronization and Linearity: An
  Algebra for Discrete Event Systems*, Wiley, 1992, Definition 3.94, p. 143, and the proof of
  Theorem 3.112, p. 151.
* J. van der Woude and G. J. Olsder, On a proof of the general version of the spectral theorem in
  max-plus algebra, *Proceedings of the 44th IEEE Conference on Decision and Control*, 2005,
  §IV.B, p. 7805.
-/

public section

open Filter Finset Relation

namespace Matrix

variable {n R : Type*}

section Pattern

variable [AddCommMonoid R] [LE R]

open Classical in
/-- The critical pattern of a max-plus matrix: the real `0/1` matrix with `1` at the critical arcs
and `0` elsewhere. Its powers record the walks of the critical graph
(`Matrix.pow_criticalPattern_apply_pos_iff`). -/
noncomputable def criticalPattern (A : Matrix n n (WithBot R)) : Matrix n n ℝ :=
  of fun i j ↦ if A.IsCriticalArc i j then 1 else 0

variable {A : Matrix n n (WithBot R)}

open Classical in
/-- Unfolds `Matrix.criticalPattern`. -/
theorem criticalPattern_apply (i j : n) :
    criticalPattern A i j = if A.IsCriticalArc i j then 1 else 0 :=
  (rfl)

/-- The critical pattern is entrywise nonnegative. -/
theorem criticalPattern_apply_nonneg (A : Matrix n n (WithBot R)) (i j : n) :
    0 ≤ criticalPattern A i j := by
  classical
  rw [criticalPattern_apply]
  split_ifs <;> norm_num

/-- An entry of the critical pattern is positive exactly at a critical arc. -/
theorem criticalPattern_apply_pos_iff {i j : n} :
    0 < criticalPattern A i j ↔ A.IsCriticalArc i j := by
  classical
  rw [criticalPattern_apply]
  split_ifs with h <;> simp [h]

/-- The critical arcs are traversed in both directions by walks of critical arcs: the rest of a
critical closed walk through `i → j` leads back from `j` to `i`. -/
private theorem IsCriticalArc.reflTransGen_rev {i j : n} (h : A.IsCriticalArc i j) :
    ReflTransGen A.IsCriticalArc j i := by
  obtain ⟨k, c, hc, t, rfl, rfl⟩ := isCriticalArc_iff.mp h
  -- The walk `c (t + 1) → c (t + 2) → ⋯ → c (t + 1 + k) = c t` follows `c`.
  have hwalk (s : Fin (k + 1)) : ReflTransGen A.IsCriticalArc (c (t + 1)) (c (t + 1 + s)) := by
    induction s using Fin.induction with
    | zero => simpa using ReflTransGen.refl
    | succ s ih =>
      exact ih.tail (isCriticalArc_iff.mpr
        ⟨k, c, hc, t + 1 + s.castSucc, rfl, by rw [add_assoc, Fin.coeSucc_eq_succ]⟩)
  simpa [add_assoc, add_comm (1 : Fin (k + 1)), Fin.last_add_one] using hwalk (Fin.last k)

/-- Two nodes are joined by a walk of critical arcs in one direction exactly when they are joined
in the other direction. -/
theorem reflTransGen_isCriticalArc_comm {i j : n} :
    ReflTransGen A.IsCriticalArc i j ↔ ReflTransGen A.IsCriticalArc j i := by
  suffices h : ∀ {i j : n}, ReflTransGen A.IsCriticalArc i j → ReflTransGen A.IsCriticalArc j i
    from ⟨h, h⟩
  intro i j hij
  induction hij with
  | refl => exact .refl
  | tail _ hmj ih => exact hmj.reflTransGen_rev.trans ih

variable [Fintype n] [DecidableEq n]

/-- The entry `(i, j)` of the `k`-th power of the critical pattern is positive if and only if some
walk of length `k` from `i` to `j` consists of critical arcs. -/
theorem pow_criticalPattern_apply_pos_iff {k : ℕ} {i j : n} :
    0 < (criticalPattern A ^ k) i j ↔ ∃ w : Fin (k + 1) → n, w 0 = i ∧ w (Fin.last k) = j ∧
      ∀ t : Fin k, A.IsCriticalArc (w t.castSucc) (w t.succ) := by
  simp only [pow_apply_pos_iff_exists_walk (criticalPattern_apply_nonneg A),
    criticalPattern_apply_pos_iff]

/-- The return lengths of a node `i` in the critical pattern are the lengths of the closed walks
of critical arcs through `i`; so `(criticalPattern A).period i` is the gcd of those lengths. -/
theorem succ_mem_returnLengths_criticalPattern_iff {k : ℕ} {i : n} :
    k + 1 ∈ (criticalPattern A).returnLengths i ↔
      ∃ c : Fin (k + 1) → n, c 0 = i ∧ ∀ t, A.IsCriticalArc (c t) (c (t + 1)) := by
  simp only [succ_mem_returnLengths_iff (criticalPattern_apply_nonneg A),
    criticalPattern_apply_pos_iff]

/-- A critical node has positive period in the critical pattern: a critical closed walk through it
consists of critical arcs. -/
theorem period_criticalPattern_pos {i : n} (hi : A.IsCriticalNode i) :
    0 < (criticalPattern A).period i := by
  obtain ⟨k, c, hc, t, rfl⟩ := isCriticalNode_iff_exists_isCriticalCycle.mp hi
  exact period_pos_iff.mpr ⟨k + 1, succ_mem_returnLengths_criticalPattern_iff.mpr
    ⟨fun s ↦ c (s + t), by simp,
      fun s ↦ isCriticalArc_iff.mpr ⟨k, c, hc, s + t, rfl, by rw [add_right_comm]⟩⟩⟩

/-- Two nodes joined by a walk of critical arcs have the same period in the critical pattern:
the period is constant on the strongly connected components of the critical graph. -/
theorem period_criticalPattern_eq_of_reflTransGen {i j : n}
    (h : ReflTransGen A.IsCriticalArc i j) :
    (criticalPattern A).period i = (criticalPattern A).period j := by
  have hpos {i j : n} (h : ReflTransGen A.IsCriticalArc i j) :
      ∃ k, 0 < (criticalPattern A ^ k) i j := by
    induction h with
    | refl => exact ⟨0, by simp⟩
    | tail _ hmj ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, pow_add_apply_pos (criticalPattern_apply_nonneg A) hk
        (by rwa [pow_one, criticalPattern_apply_pos_iff])⟩
  obtain ⟨a, ha⟩ := hpos h
  obtain ⟨b, hb⟩ := hpos (reflTransGen_isCriticalArc_comm.mp h)
  exact period_eq_period_of_pow_pos (criticalPattern_apply_nonneg A) ha hb

open Classical in
/-- The critical cyclicity of a max-plus matrix: the lcm over the critical nodes `i` of the period
of `i` in the critical pattern. It is `1` when there is no critical node. -/
noncomputable def criticalCyclicity (A : Matrix n n (WithBot R)) : ℕ :=
  (univ.filter A.IsCriticalNode).lcm fun i ↦ (criticalPattern A).period i

open Classical in
/-- Unfolds `Matrix.criticalCyclicity`. -/
theorem criticalCyclicity_def :
    criticalCyclicity A =
      (univ.filter A.IsCriticalNode).lcm fun i ↦ (criticalPattern A).period i :=
  (rfl)

/-- The critical cyclicity divides `p` exactly when the period in the critical pattern of every
critical node does. -/
theorem criticalCyclicity_dvd_iff {p : ℕ} :
    criticalCyclicity A ∣ p ↔ ∀ i, A.IsCriticalNode i → (criticalPattern A).period i ∣ p := by
  classical
  simp [criticalCyclicity_def, Finset.lcm_dvd_iff]

/-- The period in the critical pattern of a critical node divides the critical cyclicity. -/
theorem period_criticalPattern_dvd_criticalCyclicity {i : n} (hi : A.IsCriticalNode i) :
    (criticalPattern A).period i ∣ criticalCyclicity A :=
  criticalCyclicity_dvd_iff.mp dvd_rfl i hi

/-- The critical cyclicity is positive. -/
theorem criticalCyclicity_pos : 0 < criticalCyclicity A := by
  classical
  rw [Nat.pos_iff_ne_zero, criticalCyclicity_def, Ne, Finset.lcm_eq_zero_iff]
  rintro ⟨i, hi, h0⟩
  exact (period_criticalPattern_pos (mem_filter.mp hi).2).ne' h0

/-- Without critical nodes the critical cyclicity is `1`. -/
theorem criticalCyclicity_eq_one_of_forall_not_isCriticalNode (h : ∀ i, ¬A.IsCriticalNode i) :
    criticalCyclicity A = 1 := by
  classical
  simp [criticalCyclicity_def, h]

end Pattern

section Translate

variable [AddCommMonoid R] [PartialOrder R] [IsOrderedCancelAddMonoid R]
variable {A : Matrix n n (WithBot R)}

/-- Adding a finite constant to every entry keeps the critical pattern. -/
@[simp]
theorem criticalPattern_map_add (a : R) :
    criticalPattern (A.map (· + (a : WithBot R))) = criticalPattern A := by
  classical
  ext i j
  simp [criticalPattern_apply]

/-- Adding a finite constant to every entry keeps the critical cyclicity. -/
@[simp]
theorem criticalCyclicity_map_add [Fintype n] [DecidableEq n] (a : R) :
    criticalCyclicity (A.map (· + (a : WithBot R))) = criticalCyclicity A := by
  classical
  simp [criticalCyclicity_def]

end Translate

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Fintype n] [DecidableEq n]
variable {A : Matrix n n (WithBot R)}

/-- If the maximum cycle mean is `0` and `i` is a critical node of period `ρ` in the critical
pattern, the diagonal entry of `mpPow A (ρ * m)` at `i` is `0` for all large `m`: closed walks of
critical arcs at `i` of every large length divisible by `ρ` exist, and they have weight `0`. -/
theorem eventually_mpPow_period_mul_apply_self_eq_zero (h0 : IsGreatest A.cycleMeans 0) {i : n}
    (hi : A.IsCriticalNode i) :
    ∀ᶠ m in atTop, mpPow A ((criticalPattern A).period i * m) i i = 0 := by
  have hρ := period_criticalPattern_pos hi
  filter_upwards [eventually_pos_pow_period_mul_apply_self (criticalPattern_apply_nonneg A) i,
    eventually_ge_atTop 1] with m hm hm1
  obtain ⟨w, hw0, hwl, hw⟩ := pow_criticalPattern_apply_pos_iff.mp hm
  obtain ⟨K, hK⟩ := Nat.exists_eq_add_one.mpr (Nat.mul_pos hρ hm1)
  refine le_antisymm (hK ▸ mpPow_succ_apply_self_nonpos h0.2 K i) ?_
  -- The walk `w` of critical arcs has the weight `0` of the walk of length `0` at `i`.
  have hzero : A.walkWeight w = 0 := by
    simpa using walkWeight_eq_of_isCriticalArc h0 w (fun _ : Fin 1 ↦ i) hw0 hwl hw Fin.elim0
  rw [← hzero, mpPow_apply]
  exact Finset.le_sup (by simp [hw0, hwl])

/-- The normalized case of `Matrix.criticalCyclicity_dvd`, at one critical node. -/
private theorem period_criticalPattern_dvd_of_eventually (h0 : IsGreatest A.cycleMeans 0) {i : n}
    (hi : A.IsCriticalNode i) {p : ℕ} {μ : R}
    (h : ∀ᶠ k in atTop, mpPow A (k + p) i i = mpPow A k i i + ↑(p • μ)) :
    (criticalPattern A).period i ∣ p := by
  set ρ := (criticalPattern A).period i
  have hρ : 0 < ρ := period_criticalPattern_pos hi
  rcases p.eq_zero_or_pos with rfl | hp
  · exact dvd_zero ρ
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  -- Iterating the hypothesis `r` times.
  have hiter (k : ℕ) (hk : N ≤ k) (r : ℕ) :
      mpPow A (k + r * p) i i = mpPow A k i i + ↑((r * p) • μ) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.succ_mul, ← add_assoc, hN _ (by lia), ih, add_assoc, ← WithBot.coe_add, ← add_nsmul]
  obtain ⟨M, hM⟩ := eventually_atTop.mp (eventually_mpPow_period_mul_apply_self_eq_zero h0 hi)
  set m := max M N
  have hmN : N ≤ ρ * m := (le_max_right M N).trans (Nat.le_mul_of_pos_left m hρ)
  have hm0 : mpPow A (ρ * m) i i = 0 := hM m (le_max_left M N)
  -- Comparing the diagonal entries at the lengths `ρ * m` and `ρ * (m + p)` gives `μ = 0`.
  have hμ : μ = 0 := by
    have h1 := hiter (ρ * m) hmN ρ
    rw [show ρ * m + ρ * p = ρ * (m + p) by ring, hM (m + p) (by lia), hm0, zero_add,
      eq_comm, WithBot.coe_eq_zero, nsmul_eq_mul, mul_eq_zero] at h1
    exact h1.resolve_left (Nat.cast_ne_zero.mpr (Nat.mul_pos hρ hp).ne')
  -- A closed walk at `i` of length `ρ * m + p` and weight `0` is critical.
  obtain ⟨K, hK⟩ := Nat.exists_eq_add_one.mpr (Nat.add_pos_right (ρ * m) hp)
  have hw : mpPow A (K + 1) i i = 0 := by
    rw [← hK, hN _ hmN, hm0, hμ]
    simp
  obtain ⟨c, hc0, hcw⟩ := A.exists_cycleWeight_eq_mpPow_apply_self K i
  have hcrit : A.IsCriticalCycle c :=
    (isCriticalCycle_iff_cycleWeight_eq_zero h0 c).mpr (hcw.trans hw)
  have hdvd := period_dvd_of_mem_returnLengths
    (succ_mem_returnLengths_criticalPattern_iff.mpr
      ⟨c, hc0, fun t ↦ isCriticalArc_iff.mpr ⟨K, c, hcrit, t, rfl, rfl⟩⟩)
  rw [← hK] at hdvd
  exact (Nat.dvd_add_right (dvd_mul_right ρ m)).mp hdvd

/-- **Every eventual period is a multiple of the critical cyclicity.** If
`mpPow A (k + p) = p • μ + mpPow A k` entrywise for all large `k`, for some `μ`, then the critical
cyclicity of `A` divides `p`. The matrix need not be irreducible. -/
theorem criticalCyclicity_dvd {p : ℕ} {μ : R}
    (h : ∀ᶠ k in atTop, mpPow A (k + p) = (mpPow A k).map (· + ((p • μ : R) : WithBot R))) :
    criticalCyclicity A ∣ p := by
  refine criticalCyclicity_dvd_iff.mpr fun i hi ↦ ?_
  obtain ⟨k, c, hc, -⟩ := isCriticalNode_iff_exists_isCriticalCycle.mp hi
  obtain ⟨ν, hν, -⟩ := hc.exists_isGreatest_cycleMeans
  -- Normalize: subtracting `ν` keeps the critical pattern and turns `μ` into `μ - ν`.
  rw [← criticalPattern_map_add (-ν)]
  refine period_criticalPattern_dvd_of_eventually (isGreatest_cycleMeans_map_add_neg hν)
    ((isCriticalNode_map_add_iff _).mpr hi) (μ := μ - ν) ?_
  filter_upwards [h] with k hk
  rw [mpPow_map_add, mpPow_map_add, map_apply, map_apply, hk, map_apply]
  simp only [← WithBot.coe_nsmul, add_assoc, ← WithBot.coe_add]
  congr 2
  rw [add_nsmul, nsmul_sub, sub_eq_add_neg, ← smul_neg]
  exact add_left_comm _ _ _

end Matrix
