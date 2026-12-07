/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.MaxPlus.CycleMean
public import TauCeti.LinearAlgebra.Matrix.MaxPlus.Walk
public import TauCeti.Combinatorics.Network.Cycle.Weights
public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Set.Finite.Range
import Mathlib.Basic.Finite.Sigma
import Mathlib.Tactic.Linarith

/-!
# The maximum cycle mean

Every finite-weight closed walk has mean at most that of a cycle without repeated vertices.
Thus, for a matrix on a finite index type, a nonempty set of cycle means has a greatest element,
attained on a cycle of length at most the number of indices. No irreducibility is needed.

The extraction argument subtracts the original mean from each arc, extracts a nonnegative
simple cycle, and translates back. Finiteness is required only when taking the maximum,
not when extracting the simple cycle.
-/

public section

namespace Matrix

variable {n R : Type*}

section Extraction

variable [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]

/-- If a closed walk has nonnegative weight, so does a cycle without repeated vertices.
The coefficient monoid may, in particular, have an absorbing bottom element. -/
theorem exists_injective_cycleWeight_nonneg (A : Matrix n n R) {k : ℕ}
    (c : Fin (k + 1) → n) (hc : 0 ≤ A.cycleWeight c) :
    ∃ (l : ℕ) (d : Fin (l + 1) → n), Function.Injective d ∧ 0 ≤ A.cycleWeight d := by
  -- This quiver is exactly the explicit arrow family used by `ArrowWalk` below.
  -- Thus its `Quiver.Path` and `addWeight` are `ArrowWalk` and `TauCeti.walkWeight`.
  let : Quiver n := ⟨fun _ _ ↦ Unit⟩
  obtain ⟨i, j, p, hfirst, hlast, hl, -, hw⟩ :=
    A.exists_path_length_eq_addWeight_eq_walkWeight (Fin.snoc c (c 0))
      (fun _ ↦ ⟨Unit.unit⟩)
  simp only [Fin.snoc_apply_zero (α := fun _ ↦ n), Fin.snoc_last] at hfirst hlast
  subst i j
  have hp : 0 < p.length := by rw [hl]; exact Nat.succ_pos _
  have hwp : 0 ≤ p.addWeight (fun {i j} _ ↦ A i j) := by
    rw [hw, ← cycleWeight_eq_walkWeight]
    exact hc
  obtain ⟨b, e, q, a, hq, hweight, -⟩ :=
    TauCeti.ArrowWalk.exists_isPath_cons_walkWeight_nonneg (Q := fun _ _ : n ↦ Unit)
      (R := R)
      (fun {i j} _ ↦ A i j) p hp hwp
  obtain ⟨d, hd0, hdlast, hdvertices, hdweight⟩ := A.exists_walkWeight_eq_addWeight q
  refine ⟨q.length, d, ?_, ?_⟩
  · apply List.nodup_ofFn.mp
    rw [hdvertices]
    exact (TauCeti.ArrowWalk.isPath_def q).mp hq
  · rw [TauCeti.walkWeight_cons, TauCeti.walkWeight] at hweight
    simpa only [cycleWeight_eq_walkWeight, walkWeight_snoc, hdweight, hd0, hdlast]
      using hweight

end Extraction

section Power

variable [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]

/-- If every closed walk weighs at most its length times `μ`, then `μ` bounds every cycle mean. -/
theorem mem_upperBounds_cycleMeans_of_cycleWeight_le (A : Matrix n n (WithBot R)) {μ : R}
    (h : ∀ (k : ℕ) (c : Fin (k + 1) → n), A.cycleWeight c ≤ ↑((k + 1) • μ)) :
    μ ∈ upperBounds A.cycleMeans := by
  intro ν hν
  obtain ⟨k, c, hc⟩ := (A.mem_cycleMeans_iff ν).mp hν
  have hle := h k c
  rw [hc, WithBot.coe_le_coe] at hle
  exact (nsmul_le_nsmul_iff_right (Nat.succ_ne_zero k)).mp hle

/-- If every diagonal entry of each positive max-plus power is at most the exponent times `μ`,
then `μ` bounds every cycle mean. -/
theorem mem_upperBounds_cycleMeans_of_mpPow_apply_self_le [Fintype n] [DecidableEq n]
    (A : Matrix n n (WithBot R)) {μ : R}
    (h : ∀ (k : ℕ) (i : n), A.mpPow (k + 1) i i ≤ ↑((k + 1) • μ)) :
    μ ∈ upperBounds A.cycleMeans :=
  A.mem_upperBounds_cycleMeans_of_cycleWeight_le fun k c ↦
    (A.cycleWeight_le_mpPow_apply_self c).trans (h k (c 0))

end Power

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- A closed walk of length `k + 1` and finite weight `v` has cycle mean `v / (k + 1)`. -/
theorem div_mem_cycleMeans_of_cycleWeight_eq [CharZero R] (A : Matrix n n (WithBot R)) {k : ℕ}
    {c : Fin (k + 1) → n} {v : R} (hc : A.cycleWeight c = ↑v) : v / (k + 1) ∈ A.cycleMeans := by
  refine (A.mem_cycleMeans_iff _).mpr ⟨k, c, ?_⟩
  rw [hc, nsmul_eq_mul, Nat.cast_succ, mul_div_cancel₀ _ (Nat.cast_add_one_ne_zero k)]

/-- Every cycle mean is at most the mean of a cycle without repeated vertices.
The index type need not be finite. -/
theorem exists_injective_cycleMean_ge (A : Matrix n n (WithBot R)) {μ : R}
    (hμ : μ ∈ A.cycleMeans) :
    ∃ (ν : R) (l : ℕ) (d : Fin (l + 1) → n),
      Function.Injective d ∧ A.cycleWeight d = ↑((l + 1) • ν) ∧ μ ≤ ν := by
  obtain ⟨k, c, hc⟩ := (A.mem_cycleMeans_iff μ).mp hμ
  let B := A.map (· + ((-μ : R) : WithBot R))
  have hzero : B.cycleWeight c = 0 := by
    rw [cycleWeight_map_add, hc, ← WithBot.coe_nsmul, ← WithBot.coe_add]
    simp
  obtain ⟨l, d, hinj, hd⟩ := B.exists_injective_cycleWeight_nonneg c (hzero ▸ le_rfl)
  have hfinite : A.cycleWeight d ≠ ⊥ := by
    intro he
    simp only [B, cycleWeight_map_add, he, WithBot.bot_add] at hd
    exact not_le_of_gt (WithBot.bot_lt_coe (0 : R)) hd
  obtain ⟨v, hv⟩ := WithBot.ne_bot_iff_exists.mp hfinite
  have hreal : 0 ≤ v + (l + 1) • (-μ) := by
    rw [cycleWeight_map_add, ← hv, ← WithBot.coe_nsmul, ← WithBot.coe_add] at hd
    exact WithBot.coe_le_coe.mp hd
  have hpos : (0 : R) < l + 1 := by exact_mod_cast Nat.succ_pos l
  refine ⟨v / (l + 1), l, d, hinj, ?_, ?_⟩
  · rw [← hv, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_div_cancel₀ _ hpos.ne']
  · apply (le_div_iff₀ hpos).mpr
    simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_neg] at hreal
    linarith

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- The means of closed walks with a fixed bound on their lengths form a finite set. -/
theorem finite_cycleMeans_bounded [CharZero R] [Finite n] (A : Matrix n n (WithBot R)) (N : ℕ) :
    {μ : R | ∃ k < N, ∃ c : Fin (k + 1) → n,
      A.cycleWeight c = ↑((k + 1) • μ)}.Finite := by
  let f (t : Σ k : Fin N, Fin (k.val + 1) → n) : R :=
    (A.cycleWeight t.2).unbotD 0 / (t.1.val + 1)
  refine (Set.finite_range f).subset ?_
  rintro μ ⟨k, hk, c, hc⟩
  refine ⟨⟨⟨k, hk⟩, c⟩, ?_⟩
  have hne : (k + 1 : R) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  dsimp only [f]
  rw [hc, WithBot.unbotD_coe, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  exact mul_div_cancel_left₀ μ hne

/-- A nonempty set of cycle means has a greatest element, attained on a cycle without
repeated vertices and of length at most the number of indices. -/
theorem exists_isGreatest_cycleMeans [Fintype n] (A : Matrix n n (WithBot R))
    (hA : A.cycleMeans.Nonempty) :
    ∃ μ : R, IsGreatest A.cycleMeans μ ∧
      ∃ (k : ℕ) (c : Fin (k + 1) → n), k + 1 ≤ Fintype.card n ∧
        Function.Injective c ∧ A.cycleWeight c = ↑((k + 1) • μ) := by
  let S : Set R := {μ | ∃ (k : ℕ) (c : Fin (k + 1) → n), k < Fintype.card n ∧
    Function.Injective c ∧ A.cycleWeight c = ↑((k + 1) • μ)}
  have hfinite : S.Finite := (A.finite_cycleMeans_bounded (Fintype.card n)).subset
    fun _ ⟨k, c, hk, _, hc⟩ ↦ ⟨k, hk, c, hc⟩
  have hdom (μ : R) (hμ : μ ∈ A.cycleMeans) : ∃ ν ∈ S, μ ≤ ν := by
    obtain ⟨ν, k, c, hinj, hc, hle⟩ := A.exists_injective_cycleMean_ge hμ
    have hcard : k + 1 ≤ Fintype.card n := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective c hinj
    exact ⟨ν, ⟨k, c, by omega, hinj, hc⟩, hle⟩
  obtain ⟨μ₀, hμ₀⟩ := hA
  obtain ⟨ν₀, hν₀, -⟩ := hdom μ₀ hμ₀
  obtain ⟨μ, hμ, hmax⟩ := S.exists_max_image id hfinite ⟨ν₀, hν₀⟩
  obtain ⟨k, c, hk, hinj, hc⟩ := hμ
  refine ⟨μ, ⟨(A.mem_cycleMeans_iff μ).mpr ⟨k, c, hc⟩, ?_⟩,
    k, c, by omega, hinj, hc⟩
  intro ν hν
  obtain ⟨ν', hν', hle⟩ := hdom ν hν
  exact hle.trans (hmax ν' hν')

/-- Upper bounds on cycle means are exactly the bounds on closed-walk weights obtained by
multiplying by the walk length. This formulation also handles walks of weight `⊥`. -/
theorem mem_upperBounds_cycleMeans_iff (A : Matrix n n (WithBot R)) (μ : R) :
    μ ∈ upperBounds A.cycleMeans ↔
      ∀ (k : ℕ) (c : Fin (k + 1) → n), A.cycleWeight c ≤ ↑((k + 1) • μ) := by
  constructor
  · intro h k c
    by_cases hbot : A.cycleWeight c = ⊥
    · simp [hbot]
    obtain ⟨v, hv⟩ := WithBot.ne_bot_iff_exists.mp hbot
    have hle := h (A.div_mem_cycleMeans_of_cycleWeight_eq hv.symm)
    rw [← hv, WithBot.coe_le_coe, nsmul_eq_mul, Nat.cast_succ]
    exact (div_le_iff₀' (Nat.cast_add_one_pos k)).mp hle
  · exact A.mem_upperBounds_cycleMeans_of_cycleWeight_le

/-- Every diagonal entry of a positive max-plus power is bounded by its length times any
upper bound on cycle means. -/
theorem mpPow_apply_self_le_nsmul [Fintype n] [DecidableEq n]
    (A : Matrix n n (WithBot R)) {μ : R} (hμ : μ ∈ upperBounds A.cycleMeans)
    (k : ℕ) (i : n) : A.mpPow (k + 1) i i ≤ ↑((k + 1) • μ) := by
  rw [mpPow_apply]
  apply Finset.sup_le
  intro w hw
  obtain ⟨-, hfirst, hlast⟩ := Finset.mem_filter.mp hw
  rw [← A.cycleWeight_init w (hlast.trans hfirst.symm)]
  exact (A.mem_upperBounds_cycleMeans_iff μ).mp hμ k _

/-- A max-plus matrix has a cycle mean exactly when some diagonal entry of a positive max-plus
power is finite. -/
theorem cycleMeans_nonempty_iff [Fintype n] [DecidableEq n] (A : Matrix n n (WithBot R)) :
    A.cycleMeans.Nonempty ↔ ∃ (k : ℕ) (i : n), A.mpPow (k + 1) i i ≠ ⊥ := by
  constructor
  · rintro ⟨μ, hμ⟩
    obtain ⟨k, c, hc⟩ := (A.mem_cycleMeans_iff μ).mp hμ
    exact ⟨k, c 0, ne_bot_of_le_ne_bot (hc ▸ WithBot.coe_ne_bot)
      (A.cycleWeight_le_mpPow_apply_self c)⟩
  · rintro ⟨k, i, h⟩
    obtain ⟨v, hv⟩ := WithBot.ne_bot_iff_exists.mp h
    obtain ⟨c, -, hc⟩ := A.exists_cycleWeight_eq_mpPow_apply_self k i
    exact ⟨_, A.div_mem_cycleMeans_of_cycleWeight_eq (hc.trans hv.symm)⟩

/-- A max-plus matrix whose pattern is irreducible, on a nonempty index type, has a cycle mean. -/
theorem cycleMeans_nonempty_of_isIrreducible [Finite n] [Nonempty n] {A : Matrix n n (WithBot R)}
    (hA : (mpPattern A).IsIrreducible) : A.cycleMeans.Nonempty := by
  classical
  have := Fintype.ofFinite n
  let i : n := Classical.arbitrary n
  obtain ⟨k, hk, hki⟩ := A.isIrreducible_mpPattern_iff.mp hA i i
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact A.cycleMeans_nonempty_iff.mpr ⟨k, i, hki⟩

/-- The maximum cycle mean is attained by a diagonal entry divided by the exponent of a
positive max-plus power, with exponent at most the number of indices. The equality is
expressed without division by multiplying the mean by that positive exponent. -/
theorem exists_mpPow_apply_self_eq_of_isGreatest_cycleMeans [Fintype n] [DecidableEq n]
    (A : Matrix n n (WithBot R)) {μ : R} (hμ : IsGreatest A.cycleMeans μ) :
    ∃ (k : ℕ) (i : n), k + 1 ≤ Fintype.card n ∧
      A.mpPow (k + 1) i i = ↑((k + 1) • μ) := by
  obtain ⟨ν, hν, k, c, hcard, -, hc⟩ := A.exists_isGreatest_cycleMeans ⟨μ, hμ.1⟩
  obtain rfl : ν = μ := le_antisymm (hμ.2 hν.1) (hν.2 hμ.1)
  exact ⟨k, c 0, hcard, le_antisymm (A.mpPow_apply_self_le_nsmul hμ.2 k (c 0))
    (hc ▸ A.cycleWeight_le_mpPow_apply_self c)⟩

/-- The maximum cycle mean is the greatest normalized diagonal entry among the positive
max-plus powers with exponent at most the number of indices. Normalization is expressed
without division: an entry represents `m` when it equals the exponent times `m`. -/
theorem isGreatest_normalized_mpPow_diagonal [Fintype n] [DecidableEq n]
    (A : Matrix n n (WithBot R)) {μ : R} (hμ : IsGreatest A.cycleMeans μ) :
    IsGreatest {m : R | ∃ (k : ℕ) (i : n), k + 1 ≤ Fintype.card n ∧
      A.mpPow (k + 1) i i = ↑((k + 1) • m)} μ := by
  refine ⟨A.exists_mpPow_apply_self_eq_of_isGreatest_cycleMeans hμ, ?_⟩
  rintro ν ⟨k, i, _, hi⟩
  have hle := A.mpPow_apply_self_le_nsmul hμ.2 k i
  rw [hi, WithBot.coe_le_coe] at hle
  exact (nsmul_le_nsmul_iff_right (Nat.succ_ne_zero k)).mp hle

end Matrix
