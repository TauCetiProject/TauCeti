/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import TauCeti.Data.Matrix.Mul
public import TauCeti.NumberTheory.FrobeniusNumber

import TauCeti.Combinatorics.Quiver.Path.LoopErasure

/-!
# The period of an index of a square matrix

For a square matrix `A` over an ordered semiring and an index `i`, the *return lengths* of `i` are
the `k ≥ 1` with `0 < (A ^ k) i i`, and the *period* `A.period i` is their gcd, computed with
Mathlib's `Nat.setGcd`; an index with no return length has period `0`. Neither definition
assumes anything about the signs of the entries. For an entrywise nonnegative `A`, the return
lengths of `i` are the lengths of the closed walks at `i` in the quiver `Matrix.toQuiver A` of
positive entries (`Matrix.pow_apply_pos_iff_nonempty_path`), so `A.period i` is the gcd of the
lengths of those closed walks.

For a nonnegative matrix positive entries of powers chain (`Matrix.pow_add_apply_pos`), so the
return lengths are closed under addition, every sufficiently large multiple of the period is a
return length, and two indices that reach each other have the same period. In particular all
indices of an irreducible matrix have the same period, which lies between `1` and the number of
indices. A nonnegative matrix is primitive, some positive power being entrywise positive, exactly
when it is irreducible of period one.

The period is the invariant behind the cyclic structure of irreducible nonnegative matrices, and,
through the `0/1` pattern of the finite entries, behind the cyclicity of max-plus matrices.

The development adapts the period of a Markov kernel in `TauCeti.Probability.MarkovChain.Period`:
the arguments here for `Matrix.period_eq_period_of_pow_pos` and `Matrix.modEq_period_of_pow_pos`
follow those of `ProbabilityTheory.Kernel.period_eq_period_of_pos` and
`ProbabilityTheory.Kernel.modEq_period_of_pos`, with powers of a nonnegative matrix in place of
powers of a kernel.

## Main definitions

* `Matrix.returnLengths A i`: the `k ≥ 1` with `0 < (A ^ k) i i`.
* `Matrix.period A i`: their gcd.

## Main statements

* `Matrix.pow_apply_pos_iff_exists_walk`, `Matrix.succ_mem_returnLengths_iff`: for a nonnegative
  matrix, positive entries of powers are walks along positive entries, and return lengths are
  lengths of closed walks along positive entries.
* `Matrix.period_eq_period_of_pow_pos`: for a nonnegative matrix, indices that reach each other
  have the same period.
* `Matrix.period_eq_period_of_isIrreducible`: all indices of an irreducible matrix have the same
  period.
* `Matrix.period_mem_Icc`: the period of an index of an irreducible matrix lies between `1` and
  the number of indices.
* `Matrix.modEq_period_of_pow_pos`: lengths of walks from `i` to an index that reaches back to `i`
  are congruent modulo the period of `i`.
* `Matrix.eventually_pos_pow_period_mul_apply_self`: for a nonnegative matrix, every sufficiently
  large multiple of the period of `i` is a return length of `i`.
* `Matrix.isPrimitive_iff_period_eq_one`: a matrix is primitive if and only if it is irreducible
  and some, equivalently every, index has period one.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer (2012), §2.2.
* M. Boyle, *Notes on the Perron–Frobenius theory of nonnegative matrices*, Definition 3.2 and
  Proposition 3.3.
* E. Seneta, *Non-negative Matrices and Markov Chains*, Springer (2006), Chapter 1.
-/

public section

open Filter

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n]

section Defs

variable [Semiring R] [LT R] {A : Matrix n n R} {i : n} {k : ℕ}

variable (A) in
/-- The return lengths of an index `i` of a square matrix `A`: the `k ≥ 1` with
`0 < (A ^ k) i i`. For an entrywise nonnegative `A` these are the lengths of the closed walks at `i`
in the quiver `Matrix.toQuiver A` of positive entries. -/
def returnLengths (i : n) : Set ℕ :=
  {k | 0 < k ∧ 0 < (A ^ k) i i}

@[simp]
theorem mem_returnLengths : k ∈ A.returnLengths i ↔ 0 < k ∧ 0 < (A ^ k) i i :=
  Iff.rfl

variable (A) in
/-- The period of an index `i` of a square matrix `A`: the gcd of the `k ≥ 1` with
`0 < (A ^ k) i i`, and `0` when there is no such `k`. For an entrywise nonnegative `A` this is the
gcd of the lengths of the closed walks at `i` in the quiver of positive entries. -/
noncomputable def period (i : n) : ℕ :=
  Nat.setGcd (A.returnLengths i)

/-- The defining equation of the period: the gcd of the return lengths. -/
theorem period_def : A.period i = Nat.setGcd (A.returnLengths i) :=
  (rfl)

/-- The period of an index divides each of its return lengths. -/
theorem period_dvd_of_mem_returnLengths (h : k ∈ A.returnLengths i) : A.period i ∣ k :=
  Nat.setGcd_dvd_of_mem h

/-- The period of an index divides every `k` with `0 < (A ^ k) i i`; for `k = 0` this is
trivial. -/
theorem period_dvd_of_pow_apply_pos (h : 0 < (A ^ k) i i) : A.period i ∣ k := by
  rcases k.eq_zero_or_pos with rfl | hk
  · exact dvd_zero _
  · exact period_dvd_of_mem_returnLengths ⟨hk, h⟩

/-- The characterizing property of the period: it is the greatest common divisor of the return
lengths. -/
theorem dvd_period_iff_forall_mem_returnLengths {d : ℕ} :
    d ∣ A.period i ↔ ∀ k ∈ A.returnLengths i, d ∣ k :=
  Nat.dvd_setGcd_iff

/-- An index has period zero exactly when it has no return length. -/
theorem period_eq_zero_iff : A.period i = 0 ↔ A.returnLengths i = ∅ := by
  rw [period_def, Nat.setGcd_eq_zero_iff, Set.eq_empty_iff_forall_notMem]
  exact ⟨fun h k hk ↦ hk.1.ne' (h hk), fun h k hk ↦ (h k hk).elim⟩

/-- An index has positive period exactly when it has a return length. -/
theorem period_pos_iff : 0 < A.period i ↔ (A.returnLengths i).Nonempty := by
  rw [Nat.pos_iff_ne_zero, ← Set.ne_empty_iff_nonempty, Ne, period_eq_zero_iff]

/-- An index with a positive diagonal entry has period one. -/
theorem period_eq_one_of_pos (h : 0 < A i i) : A.period i = 1 :=
  Nat.dvd_one.mp (period_dvd_of_mem_returnLengths ⟨Nat.one_pos, by rwa [pow_one]⟩)

variable {m : Type*} [Fintype m] [DecidableEq m] (A) (B : Matrix m m R)

/-- In a block diagonal matrix, an index in the left block has the same period as in that block. -/
@[simp]
theorem period_fromBlocks_zero_zero_inl (i : n) :
    (fromBlocks A 0 0 B).period (.inl i) = A.period i := by
  simp [period_def, returnLengths, fromBlocks_diagonal_pow]

/-- In a block diagonal matrix, an index in the right block has the same period as in that block. -/
@[simp]
theorem period_fromBlocks_zero_zero_inr (j : m) :
    (fromBlocks A 0 0 B).period (.inr j) = B.period j := by
  simp [period_def, returnLengths, fromBlocks_diagonal_pow]

end Defs

section Nonneg

variable [Semiring R] [PartialOrder R] [IsStrictOrderedRing R] {A : Matrix n n R} {i j : n}

/-- For an entrywise nonnegative matrix, the entry `(i, j)` of `A ^ k` is positive if and only if
some walk `w 0 → w 1 → ⋯ → w k` from `i` to `j` steps only along positive entries of `A`. This is
`Matrix.pow_apply_pos_iff_nonempty_path` with the path written as a word of vertices. -/
theorem pow_apply_pos_iff_exists_walk (hA : ∀ i j, 0 ≤ A i j) {k : ℕ} :
    0 < (A ^ k) i j ↔ ∃ w : Fin (k + 1) → n, w 0 = i ∧ w (Fin.last k) = j ∧
      ∀ t : Fin k, 0 < A (w t.castSucc) (w t.succ) := by
  induction k generalizing j with
  | zero =>
    refine ⟨fun h ↦ ⟨fun _ ↦ i, rfl, ?_, Fin.elim0⟩, ?_⟩
    · by_contra hij
      rw [pow_zero, one_apply_ne hij] at h
      exact h.false
    · rintro ⟨w, rfl, rfl, -⟩
      simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    constructor
    · intro h
      obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
      obtain ⟨w, hw0, hwl, hw⟩ :=
        ih.mp ((pow_apply_nonneg hA k i l).lt_of_ne' (left_ne_zero_of_mul hl))
      have hlj : 0 < A l j := (hA l j).lt_of_ne' (right_ne_zero_of_mul hl)
      refine ⟨Fin.snoc w j, ?_, by simp, fun t ↦ ?_⟩
      · exact (Fin.snoc_apply_zero (α := fun _ ↦ n) j w).trans hw0
      · cases t using Fin.lastCases with
        | last => simpa [hwl] using hlj
        | cast t => simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using hw t
    · rintro ⟨w, hw0, hwj, hw⟩
      cases w using Fin.snocCases with
      | snoc w j' =>
        simp only [Fin.snoc_last] at hwj
        subst hwj
        have hw' : ∀ t : Fin k, 0 < A (w t.castSucc) (w t.succ) := fun t ↦ by
          simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using hw t.castSucc
        have hlast : 0 < A (w (Fin.last k)) j' := by simpa using hw (Fin.last k)
        refine Finset.sum_pos' (fun l _ ↦ mul_nonneg (pow_apply_nonneg hA k i l) (hA l j'))
          ⟨w (Fin.last k), Finset.mem_univ _, mul_pos (ih.mpr ⟨w, ?_, rfl, hw'⟩) hlast⟩
        exact (Fin.snoc_apply_zero (α := fun _ ↦ n) j' w).symm.trans hw0

/-- For an entrywise nonnegative matrix, `k + 1` is a return length of `i` if and only if some
closed walk `c 0 → c 1 → ⋯ → c k → c 0` through `c 0 = i`, read cyclically, steps only along
positive entries of `A`. -/
theorem succ_mem_returnLengths_iff (hA : ∀ i j, 0 ≤ A i j) {k : ℕ} :
    k + 1 ∈ A.returnLengths i ↔
      ∃ c : Fin (k + 1) → n, c 0 = i ∧ ∀ t, 0 < A (c t) (c (t + 1)) := by
  rw [mem_returnLengths, pow_apply_pos_iff_exists_walk hA]
  constructor
  · rintro ⟨-, w, hw0, hwl, hw⟩
    refine ⟨Fin.init w, by simpa [Fin.init_def] using hw0, fun t ↦ ?_⟩
    cases t using Fin.lastCases with
    | last =>
      simpa [Fin.init_def, Fin.last_add_one, hw0, ← hwl] using hw (Fin.last k)
    | cast t =>
      simpa only [Fin.init_def, Fin.coeSucc_eq_succ, Fin.succ_castSucc] using hw t.castSucc
  · rintro ⟨c, hc0, hc⟩
    refine ⟨k.succ_pos, Fin.snoc c (c 0), (Fin.snoc_apply_zero (α := fun _ ↦ n) _ c).trans hc0,
      by simpa using hc0, fun t ↦ ?_⟩
    cases t using Fin.lastCases with
    | last => simpa [Fin.last_add_one] using hc (Fin.last k)
    | cast t =>
      simpa only [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.coeSucc_eq_succ] using hc t.castSucc

/-- For an entrywise nonnegative matrix, the return lengths of an index are closed under
addition. -/
theorem add_mem_returnLengths (hA : ∀ i j, 0 ≤ A i j) {a b : ℕ} (ha : a ∈ A.returnLengths i)
    (hb : b ∈ A.returnLengths i) : a + b ∈ A.returnLengths i :=
  ⟨Nat.add_pos_left ha.1 b, pow_add_apply_pos hA ha.2 hb.2⟩

/-- For an entrywise nonnegative matrix, if `i` reaches `j` and `j` reaches `i`, then the period of
`i` divides the period of `j`. -/
theorem period_dvd_period_of_pow_pos (hA : ∀ i j, 0 ≤ A i j) {a b : ℕ}
    (hij : 0 < (A ^ a) i j) (hji : 0 < (A ^ b) j i) : A.period i ∣ A.period j := by
  -- A round trip `i → j → i` has length `a + b`, and inserting a closed walk of length `m` at `j`
  -- gives one of length `a + m + b`; the period of `i` divides both.
  refine dvd_period_iff_forall_mem_returnLengths.mpr fun m hm ↦ ?_
  have hab := period_dvd_of_pow_apply_pos (pow_add_apply_pos hA hij hji)
  have hamb :=
    period_dvd_of_pow_apply_pos (pow_add_apply_pos hA (pow_add_apply_pos hA hij hm.2) hji)
  rw [show a + m + b = m + (a + b) by lia] at hamb
  exact (Nat.dvd_add_left hab).mp hamb

/-- **The period is a class property.** For an entrywise nonnegative matrix, indices that reach
each other have the same period. -/
theorem period_eq_period_of_pow_pos (hA : ∀ i j, 0 ≤ A i j) {a b : ℕ}
    (hij : 0 < (A ^ a) i j) (hji : 0 < (A ^ b) j i) : A.period i = A.period j :=
  Nat.dvd_antisymm (period_dvd_period_of_pow_pos hA hij hji)
    (period_dvd_period_of_pow_pos hA hji hij)

/-- For an entrywise nonnegative matrix, if `i` reaches `j` by walks of lengths `a` and `a'`, and
`j` reaches `i`, then `a` and `a'` are congruent modulo the period of `i`: both `a + b` and
`a' + b` are lengths of closed walks at `i`. -/
theorem modEq_period_of_pow_pos (hA : ∀ i j, 0 ≤ A i j) {a a' b : ℕ}
    (ha : 0 < (A ^ a) i j) (ha' : 0 < (A ^ a') i j) (hb : 0 < (A ^ b) j i) :
    a ≡ a' [MOD A.period i] := by
  exact Nat.ModEq.add_right_cancel' b <|
    (Nat.modEq_zero_iff_dvd.2 (period_dvd_of_pow_apply_pos (pow_add_apply_pos hA ha hb))).trans
      (Nat.modEq_zero_iff_dvd.2 (period_dvd_of_pow_apply_pos (pow_add_apply_pos hA ha' hb))).symm

/-- For an entrywise nonnegative matrix, every sufficiently large multiple of the period of `i` is
the length of a closed walk at `i`. For an index of period zero this only says
`0 < (A ^ 0) i i`. -/
theorem eventually_pos_pow_period_mul_apply_self (hA : ∀ i j, 0 ≤ A i j) (i : n) :
    ∀ᶠ m in atTop, 0 < (A ^ (A.period i * m)) i i := by
  rcases (A.period i).eq_zero_or_pos with h0 | hpos
  · simp [h0]
  have hmem := Nat.eventually_mem_of_setGcd_dvd (s := A.returnLengths i)
    fun a ha b hb ↦ add_mem_returnLengths hA ha hb
  rw [eventually_atTop] at hmem ⊢
  obtain ⟨N, hN⟩ := hmem
  exact ⟨N, fun m hm ↦ (hN _ (hm.trans (Nat.le_mul_of_pos_left m hpos))
    (dvd_mul_right _ _)).2⟩

/-- For an entrywise nonnegative matrix, an index of period one is the base of closed walks of
every sufficiently large length. -/
theorem eventually_pos_pow_apply_self_of_period_eq_one (hA : ∀ i j, 0 ≤ A i j)
    (h : A.period i = 1) : ∀ᶠ m in atTop, 0 < (A ^ m) i i := by
  simpa [h] using eventually_pos_pow_period_mul_apply_self hA i

/-- The period at `i` of the `k`-th power of a nonnegative matrix divides `p` exactly
when the original period divides `k * p`. This includes the zeroth power and period zero. -/
theorem period_pow_dvd_iff (hA : ∀ i j, 0 ≤ A i j) {k p : ℕ} :
    (A ^ k).period i ∣ p ↔ A.period i ∣ k * p := by
  let d := A.period i
  let e := (A ^ k).period i
  constructor
  · intro hp
    -- Two consecutive large multiples of e lift to returns differing by k * e.
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (eventually_pos_pow_period_mul_apply_self (pow_apply_nonneg hA k) i)
    have hd (m : ℕ) (hm : N ≤ m) : d ∣ k * (e * m) := by
      apply period_dvd_of_pow_apply_pos
      rw [pow_mul]
      exact hN m hm
    have h := hd (N + 1) N.le_succ
    rw [Nat.mul_succ, Nat.mul_add] at h
    exact ((Nat.dvd_add_right (hd N le_rfl)).mp h).trans (Nat.mul_dvd_mul_left k hp)
  · rintro ⟨q, hq⟩
    -- For positive k, d * N and d * N + p lift to sufficiently large multiples of d.
    obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_pos_pow_period_mul_apply_self hA i)
    have he (m t : ℕ) (ht : N ≤ t) (h : k * m = d * t) : e ∣ m := by
      apply period_dvd_of_pow_apply_pos
      rw [← pow_mul, h]
      exact hN t ht
    rcases k.eq_zero_or_pos with rfl | hk
    · apply period_dvd_of_pow_apply_pos
      simp
    have hN' := Nat.le_mul_of_pos_left N hk
    apply (Nat.dvd_add_right (he (d * N) (k * N) hN' (mul_left_comm ..))).mp
    apply he _ (k * N + q) (by omega)
    rw [Nat.mul_add, hq, Nat.mul_add, mul_left_comm k d]

/-- Transfer the period law for powers when positive diagonal entries of `B ^ m` correspond
to those of `A ^ (k * m)`. Only the matrix whose powers are sampled needs to be nonnegative. -/
theorem period_dvd_iff_of_pow_apply_pos_iff {S : Type*} [Semiring S] [LT S] {B : Matrix n n S}
    (hA : ∀ i j, 0 ≤ A i j) {k p : ℕ} (h : ∀ m, 0 < (B ^ m) i i ↔ 0 < (A ^ (k * m)) i i) :
    B.period i ∣ p ↔ A.period i ∣ k * p := by
  have heq : B.returnLengths i = (A ^ k).returnLengths i := by
    ext m
    simp only [mem_returnLengths, h, pow_mul]
  rw [← period_pow_dvd_iff hA, period_def, heq, period_def]

end Nonneg

section Irreducible

variable [Ring R] [LinearOrder R] [IsStrictOrderedRing R] {A : Matrix n n R}

/-- **The period of an irreducible matrix.** All indices of an irreducible matrix have the same
period. -/
theorem period_eq_period_of_isIrreducible (hA : A.IsIrreducible) (i j : n) :
    A.period i = A.period j := by
  obtain ⟨a, -, ha⟩ := (isIrreducible_iff_exists_pow_pos hA.nonneg).mp hA i j
  obtain ⟨b, -, hb⟩ := (isIrreducible_iff_exists_pow_pos hA.nonneg).mp hA j i
  exact period_eq_period_of_pow_pos hA.nonneg ha hb

/-- Every index of an irreducible matrix has a closed walk of positive length at most the number
of indices. -/
theorem IsIrreducible.exists_mem_returnLengths_le_card (hA : A.IsIrreducible) (i : n) :
    ∃ k ∈ A.returnLengths i, k ≤ Fintype.card n := by
  let := toQuiver A
  obtain ⟨p, hp⟩ := hA.connected i i
  obtain ⟨q, hq, hqn⟩ := p.exists_pos_length_le_card hp
  exact ⟨q.length, ⟨hq, (pow_apply_pos_iff_nonempty_path hA.nonneg _ i i).mpr ⟨⟨q, rfl⟩⟩⟩, hqn⟩

/-- The period of an index of an irreducible matrix lies between `1` and the number of
indices. -/
theorem period_mem_Icc (hA : A.IsIrreducible) (i : n) :
    A.period i ∈ Set.Icc 1 (Fintype.card n) := by
  obtain ⟨k, hk, hkn⟩ := hA.exists_mem_returnLengths_le_card i
  exact ⟨period_pos_iff.mpr ⟨k, hk⟩, (Nat.le_of_dvd hk.1 (period_dvd_of_mem_returnLengths hk)).trans
    hkn⟩

/-- **Primitivity is period one.** A matrix is primitive if and only if it is irreducible and an
index, equivalently every index, has period one. -/
theorem isPrimitive_iff_period_eq_one (i : n) :
    A.IsPrimitive ↔ A.IsIrreducible ∧ A.period i = 1 := by
  constructor
  · -- Both `A ^ k` and `A ^ (k + 1)` are entrywise positive, so `k` and `k + 1` are return
    -- lengths of `i`, and the period divides their difference `1`.
    intro hP
    obtain ⟨hnn, k, hk, hpos⟩ := id hP
    have h₁ := period_dvd_of_mem_returnLengths (A := A) (i := i) ⟨hk, hpos i i⟩
    have h₂ := period_dvd_of_mem_returnLengths (A := A) (i := i)
      ⟨k.succ_pos, pow_apply_pos_of_le hnn hk hpos k.le_succ i i⟩
    exact ⟨hP.isIrreducible, Nat.dvd_one.mp ((Nat.dvd_add_right h₁).mp h₂)⟩
  · -- Walks `j → i` of length `a j`, closed walks at `i` of every length `≥ M`, and walks
    -- `i → l` of length `b l` combine into walks `j → l` of every length `≥ sup a + M + sup b`.
    rintro ⟨hA, h1⟩
    obtain ⟨M, hM⟩ := eventually_atTop.mp (eventually_pos_pow_apply_self_of_period_eq_one
      hA.nonneg h1)
    have hirr := (isIrreducible_iff_exists_pow_pos hA.nonneg).mp hA
    choose a _ ha using fun j ↦ hirr j i
    choose b _ hb using fun l ↦ hirr i l
    refine ⟨hA.nonneg, Finset.univ.sup a + M + Finset.univ.sup b + 1, by lia, fun j l ↦ ?_⟩
    have hj := Finset.le_sup (f := a) (Finset.mem_univ j)
    have hl := Finset.le_sup (f := b) (Finset.mem_univ l)
    rw [show Finset.univ.sup a + M + Finset.univ.sup b + 1 =
      a j + (Finset.univ.sup a - a j + M + (Finset.univ.sup b - b l) + 1) + b l by lia]
    exact pow_add_apply_pos hA.nonneg (pow_add_apply_pos hA.nonneg (ha j) (hM _ (by lia))) (hb l)

end Irreducible

end Matrix
