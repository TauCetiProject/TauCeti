/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.MaxPlus.Eigenvalue
import Mathlib.Algebra.Group.Fin.Basic
import TauCeti.Dynamics.PeriodicPts.Finite
import TauCeti.Dynamics.PeriodicPts.FinRotate

/-!
# The critical graph of a max-plus matrix

A closed walk of a square max-plus matrix `A` is critical when its weight is finite and its mean
is at least the mean of every closed walk. A critical arc is an arc of a critical closed walk, and
a critical node is the tail of a critical arc. The critical arcs form the critical graph.

When the maximum cycle mean of `A` is `0`, the critical closed walks are the closed walks of
weight `0`, the critical nodes are the indices `i` with `kleenePlus A i i = 0`, and the columns of
the Kleene plus at the critical nodes are eigenvectors for the eigenvalue `0`. Each such column
`l ↦ kleenePlus A l r` is a potential: `A u v + kleenePlus A v r ≤ kleenePlus A u r` for all `u`
and `v`, with equality along every critical arc `u → v` at which the column is finite. Summing
these equalities shows that every closed walk of critical arcs is critical, and that two walks of
critical arcs with the same ends have the same weight.

## Main definitions

* `Matrix.IsCriticalCycle A c`: the closed walk `c` has finite weight and maximum mean.
* `Matrix.IsCriticalArc A i j`: some critical closed walk traverses the arc `i → j`.
* `Matrix.IsCriticalNode A i`: `i` is the tail of a critical arc.
* `Matrix.spectralProjector A`: the matrix `Q j l = max_i (A⁺ j i + A⁺ i l)`, `i` over the
  critical nodes and `A⁺ = kleenePlus A`.

## Main statements

* `Matrix.isCriticalNode_iff_exists_isCriticalArc`: a node is critical if and only if it is the
  head of a critical arc.
* `Matrix.kleenePlus_apply_self_eq_zero_iff`: if the maximum cycle mean is `0`, then
  `kleenePlus A i i = 0` if and only if `i` is a critical node.
* `Matrix.isCriticalCycle_of_isCriticalArc`: a closed walk of critical arcs is critical.
* `Matrix.walkWeight_eq_of_isCriticalArc`: if the maximum cycle mean is `0`, two walks of
  critical arcs with the same first and the same last node have the same weight.
* `Matrix.isEigenpair_kleenePlus_col`: if the maximum cycle mean is `0`, the column of the
  Kleene plus at a critical node is an eigenvector for the eigenvalue `0`.
* `Matrix.kleenePlus_col_eq_of_reflTransGen`: if the maximum cycle mean is `0`, the columns of the
  Kleene plus at two nodes joined by a walk of critical arcs are proportional.

## References

* F. Baccelli, G. Cohen, G. J. Olsder and J.-P. Quadrat, *Synchronization and Linearity: An
  Algebra for Discrete Event Systems*, Wiley, 1992, Definition 3.94, Theorem 3.96,
  Corollary 3.97 and Theorem 3.101, pp. 143–146.
-/

public section

open Finset

namespace Matrix

variable {n R : Type*}

section Defs

variable [AddCommMonoid R] [LinearOrder R]

/-- A critical closed walk: its weight is finite and its mean is at least the mean of every
closed walk. The means of closed walks of lengths `k + 1` and `k' + 1` are compared through
`(k + 1) • w' ≤ (k' + 1) • w`. -/
def IsCriticalCycle (A : Matrix n n (WithBot R)) {k : ℕ} (c : Fin (k + 1) → n) : Prop :=
  A.cycleWeight c ≠ ⊥ ∧
    ∀ (k' : ℕ) (c' : Fin (k' + 1) → n), (k + 1) • A.cycleWeight c' ≤ (k' + 1) • A.cycleWeight c

/-- A critical arc: an arc `i → j` traversed by some critical closed walk. -/
def IsCriticalArc (A : Matrix n n (WithBot R)) (i j : n) : Prop :=
  ∃ (k : ℕ) (c : Fin (k + 1) → n), A.IsCriticalCycle c ∧ ∃ t, c t = i ∧ c (t + 1) = j

/-- A critical node: the tail of a critical arc. -/
def IsCriticalNode (A : Matrix n n (WithBot R)) (i : n) : Prop :=
  ∃ j, A.IsCriticalArc i j

variable {A : Matrix n n (WithBot R)}

/-- A critical arc has finite weight. -/
theorem IsCriticalArc.apply_ne_bot {i j : n} (h : A.IsCriticalArc i j) : A i j ≠ ⊥ := by
  obtain ⟨k, c, hc, t, rfl, rfl⟩ := h
  exact (A.cycleWeight_ne_bot_iff c).mp hc.1 t

/-- A node is critical if and only if it lies on a critical closed walk. -/
theorem isCriticalNode_iff_exists_isCriticalCycle {i : n} :
    A.IsCriticalNode i ↔
      ∃ (k : ℕ) (c : Fin (k + 1) → n), A.IsCriticalCycle c ∧ ∃ t, c t = i := by
  constructor
  · rintro ⟨j, k, c, hc, t, hi, -⟩
    exact ⟨k, c, hc, t, hi⟩
  · rintro ⟨k, c, hc, t, rfl⟩
    exact ⟨c (t + 1), k, c, hc, t, rfl, rfl⟩

/-- A node is critical if and only if it is the head of a critical arc. -/
theorem isCriticalNode_iff_exists_isCriticalArc {j : n} :
    A.IsCriticalNode j ↔ ∃ i, A.IsCriticalArc i j := by
  constructor
  · rintro ⟨-, k, c, hc, t, rfl, -⟩
    exact ⟨c (t - 1), k, c, hc, t - 1, rfl, by rw [sub_add_cancel]⟩
  · rintro ⟨-, k, c, hc, t, -, rfl⟩
    exact ⟨c (t + 1 + 1), k, c, hc, t + 1, rfl, rfl⟩

variable [Fintype n] [DecidableEq n]

open Classical in
/-- The spectral projector `Q j l = max_i (kleenePlus A j i + kleenePlus A i l)`, the maximum over
the critical nodes `i`. -/
noncomputable def spectralProjector (A : Matrix n n (WithBot R)) : Matrix n n (WithBot R) :=
  of fun j l ↦ (univ.filter A.IsCriticalNode).sup fun i ↦ kleenePlus A j i + kleenePlus A i l

open Classical in
theorem spectralProjector_apply (A : Matrix n n (WithBot R)) (j l : n) :
    spectralProjector A j l =
      (univ.filter A.IsCriticalNode).sup fun i ↦ kleenePlus A j i + kleenePlus A i l :=
  (rfl)

/-- If every closed walk has nonpositive weight, the spectral projector is bounded by the Kleene
plus. -/
theorem spectralProjector_le_kleenePlus [IsOrderedAddMonoid R]
    (hA : ∀ k i, mpPow A (k + 1) i i ≤ 0) (j l : n) :
    spectralProjector A j l ≤ kleenePlus A j l := by
  classical
  rw [spectralProjector_apply]
  exact Finset.sup_le fun i _ ↦ A.kleenePlus_add_kleenePlus_le hA j i l

end Defs

section Translate

variable [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
variable {A : Matrix n n (WithBot R)}

/-- Adding a finite constant to every entry keeps the critical closed walks. -/
theorem isCriticalCycle_map_add_iff (a : R) {k : ℕ} (c : Fin (k + 1) → n) :
    (A.map (· + (a : WithBot R))).IsCriticalCycle c ↔ A.IsCriticalCycle c := by
  have key (k' : ℕ) (c' : Fin (k' + 1) → n) :
      (k + 1) • (A.map (· + (a : WithBot R))).cycleWeight c' ≤
          (k' + 1) • (A.map (· + (a : WithBot R))).cycleWeight c ↔
        (k + 1) • A.cycleWeight c' ≤ (k' + 1) • A.cycleWeight c := by
    rw [cycleWeight_map_add, cycleWeight_map_add, nsmul_add, nsmul_add, smul_smul, smul_smul,
      mul_comm (k + 1), ← WithBot.coe_nsmul, WithBot.add_le_add_iff_right WithBot.coe_ne_bot]
  simp only [IsCriticalCycle, key]
  rw [cycleWeight_map_add, ← WithBot.coe_nsmul, ne_eq, WithBot.add_eq_bot, not_or,
    and_iff_left WithBot.coe_ne_bot]

/-- Adding a finite constant to every entry keeps the critical arcs. -/
theorem isCriticalArc_map_add_iff (a : R) {i j : n} :
    (A.map (· + (a : WithBot R))).IsCriticalArc i j ↔ A.IsCriticalArc i j := by
  simp only [IsCriticalArc, isCriticalCycle_map_add_iff]

end Translate

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {A : Matrix n n (WithBot R)}

/-- The mean of a critical closed walk is the maximum cycle mean. -/
theorem IsCriticalCycle.exists_isGreatest_cycleMeans {k : ℕ} {c : Fin (k + 1) → n}
    (hc : A.IsCriticalCycle c) :
    ∃ μ, IsGreatest A.cycleMeans μ ∧ A.cycleWeight c = ↑((k + 1) • μ) := by
  obtain ⟨v, hv⟩ := WithBot.ne_bot_iff_exists.mp hc.1
  have hk : (0 : R) < k + 1 := Nat.cast_add_one_pos k
  refine ⟨v / (k + 1), ⟨A.div_mem_cycleMeans_of_cycleWeight_eq hv.symm, ?_⟩, ?_⟩
  · intro ν hν
    obtain ⟨k', c', hc'⟩ := (A.mem_cycleMeans_iff ν).mp hν
    have hle := hc.2 k' c'
    rw [hc', ← hv, ← WithBot.coe_nsmul, ← WithBot.coe_nsmul, WithBot.coe_le_coe, smul_smul,
      mul_comm, ← smul_smul, nsmul_le_nsmul_iff_right (Nat.succ_ne_zero k'), nsmul_eq_mul,
      Nat.cast_succ] at hle
    rwa [le_div_iff₀ hk, mul_comm]
  · rw [← hv, nsmul_eq_mul, Nat.cast_succ, mul_div_cancel₀ _ hk.ne']

section Normalized

/-- If `0` bounds the cycle means, every closed walk has nonpositive weight. -/
private theorem mpPow_succ_apply_self_nonpos [Fintype n] [DecidableEq n]
    (h0 : 0 ∈ upperBounds A.cycleMeans) (k : ℕ) (i : n) : A.mpPow (k + 1) i i ≤ 0 := by
  simpa using A.mpPow_apply_self_le_nsmul h0 k i

/-- If the maximum cycle mean is `0`, a closed walk is critical if and only if its weight
is `0`. -/
theorem isCriticalCycle_iff_cycleWeight_eq_zero (h0 : IsGreatest A.cycleMeans 0) {k : ℕ}
    (c : Fin (k + 1) → n) : A.IsCriticalCycle c ↔ A.cycleWeight c = 0 := by
  have hle (k : ℕ) (c : Fin (k + 1) → n) : A.cycleWeight c ≤ 0 := by
    simpa using (A.mem_upperBounds_cycleMeans_iff 0).mp h0.2 k c
  constructor
  · rintro ⟨hne, hmax⟩
    obtain ⟨k₀, c₀, hc₀⟩ := (A.mem_cycleMeans_iff 0).mp h0.1
    obtain ⟨v, hv⟩ := WithBot.ne_bot_iff_exists.mp hne
    have h := hmax k₀ c₀
    rw [hc₀, ← hv, smul_zero, WithBot.coe_zero, smul_zero, ← WithBot.coe_nsmul,
      ← WithBot.coe_zero, WithBot.coe_le_coe, nsmul_nonneg_iff (Nat.succ_ne_zero k₀)] at h
    exact le_antisymm (hle k c) (hv ▸ WithBot.coe_nonneg.mpr h)
  · intro hw
    refine ⟨by simp [hw], fun k' c' ↦ ?_⟩
    rw [hw, smul_zero]
    exact nsmul_nonpos (hle k' c') _

variable [Fintype n] [DecidableEq n]

/-- If the maximum cycle mean is `0`, the diagonal entry of the Kleene plus at `i` is `0` if
and only if `i` is a critical node. -/
theorem kleenePlus_apply_self_eq_zero_iff (h0 : IsGreatest A.cycleMeans 0) (i : n) :
    kleenePlus A i i = 0 ↔ A.IsCriticalNode i := by
  have hA := mpPow_succ_apply_self_nonpos h0.2
  rw [isCriticalNode_iff_exists_isCriticalCycle]
  constructor
  · intro hi
    obtain ⟨k, hk, -, w, hw0, hwk, hw⟩ := A.exists_walkWeight_eq_kleenePlus i i
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    refine ⟨k, Fin.init w, ?_, 0, by simpa [Fin.init] using hw0⟩
    rw [isCriticalCycle_iff_cycleWeight_eq_zero h0, A.cycleWeight_init w (hwk.trans hw0.symm),
      hw, hi]
  · rintro ⟨k, c, hc, t, rfl⟩
    refine le_antisymm (A.kleenePlus_apply_self_nonpos hA _) ?_
    have hrot := A.cycleWeight_le_mpPow_apply_self fun s ↦ c (s + t)
    rw [A.cycleWeight_comp_add_right, (isCriticalCycle_iff_cycleWeight_eq_zero h0 c).mp hc]
      at hrot
    simp only [zero_add] at hrot
    exact hrot.trans (A.mpPow_le_kleenePlus hA (Nat.succ_pos k) _ _)

/-! ### Potentials

A function `x` with `A u v + x v ≤ x u` for all `u` and `v` is a potential: a column of the Kleene
plus is one when closed walks have nonpositive weight (`Matrix.apply_add_kleenePlus_le`). -/

variable {x : n → WithBot R}

omit [Fintype n] [DecidableEq n] [IsStrictOrderedRing R] in
/-- A potential that is finite at the head of a finite arc is finite at its tail. -/
private theorem apply_ne_bot_of_apply_ne_bot (hx : ∀ u v, A u v + x v ≤ x u) {u v : n}
    (huv : A u v ≠ ⊥) (hv : x v ≠ ⊥) : x u ≠ ⊥ :=
  ne_bot_of_le_ne_bot (WithBot.add_ne_bot.mpr ⟨huv, hv⟩) (hx u v)

omit [Fintype n] [DecidableEq n] [IsStrictOrderedRing R] in
/-- Along a closed walk of finite weight, a potential that is finite at one node is finite at
every node. -/
private theorem apply_ne_bot_of_cycleWeight_ne_bot (hx : ∀ u v, A u v + x v ≤ x u) {k : ℕ}
    {c : Fin (k + 1) → n} (hc : A.cycleWeight c ≠ ⊥) {s : Fin (k + 1)} (hs : x (c s) ≠ ⊥)
    (t : Fin (k + 1)) : x (c t) ≠ ⊥ := by
  have harc (u : Fin (k + 1)) := (A.cycleWeight_ne_bot_iff c).mp hc (u + s)
  -- Go backwards around the walk rotated to start at `s`.
  have key (u : Fin (k + 1)) : x (c (u + s)) ≠ ⊥ := by
    induction u using Fin.reverseInduction with
    | last =>
      exact apply_ne_bot_of_apply_ne_bot hx (harc _)
        (by rwa [add_right_comm, Fin.last_add_one, zero_add])
    | cast u ih =>
      exact apply_ne_bot_of_apply_ne_bot hx (harc _) (by rwa [add_right_comm, Fin.coeSucc_eq_succ])
  simpa using key (t - s)

omit [Fintype n] [DecidableEq n] in
/-- Along a closed walk of weight `0` on which a potential is finite, the potential inequality is
an equality at every arc. -/
private theorem apply_add_eq_of_cycleWeight_eq_zero (hx : ∀ u v, A u v + x v ≤ x u) {k : ℕ}
    {c : Fin (k + 1) → n} (hc : A.cycleWeight c = 0) (hfin : ∀ t, x (c t) ≠ ⊥)
    (t : Fin (k + 1)) : A (c t) (c (t + 1)) + x (c (t + 1)) = x (c t) := by
  choose a ha using fun s ↦ WithBot.ne_bot_iff_exists.mp
    ((A.cycleWeight_ne_bot_iff c).mp (by simp [hc]) s)
  choose y hy using fun s ↦ WithBot.ne_bot_iff_exists.mp (hfin s)
  have hle (s : Fin (k + 1)) : a s + y (s + 1) ≤ y s := by
    simpa only [← ha, ← hy, ← WithBot.coe_add, WithBot.coe_le_coe] using hx (c s) (c (s + 1))
  have ha0 : ∑ s, a s = 0 := by
    simpa only [cycleWeight_def, ← ha, ← WithBot.coe_sum, WithBot.coe_eq_zero] using hc
  have hsum : ∑ s, (a s + y (s + 1)) = ∑ s, y s := by
    rw [sum_add_distrib, ha0, zero_add]
    exact Equiv.sum_comp (Equiv.addRight 1) y
  have heq := (Finset.sum_eq_sum_iff_of_le fun s _ ↦ hle s).mp hsum t (mem_univ t)
  simp only [← ha, ← hy, ← WithBot.coe_add, heq]

omit [Fintype n] [DecidableEq n] in
/-- If the maximum cycle mean is `0`, a potential that is finite at the tail of a critical arc
is saturated along it. -/
private theorem apply_add_eq_of_isCriticalArc (h0 : IsGreatest A.cycleMeans 0)
    (hx : ∀ u v, A u v + x v ≤ x u) {u v : n} (huv : A.IsCriticalArc u v) (hu : x u ≠ ⊥) :
    A u v + x v = x u := by
  obtain ⟨k, c, hc, t, rfl, rfl⟩ := huv
  exact apply_add_eq_of_cycleWeight_eq_zero hx
    ((isCriticalCycle_iff_cycleWeight_eq_zero h0 c).mp hc)
    (apply_ne_bot_of_cycleWeight_ne_bot hx hc.1 hu) t

omit [Fintype n] [DecidableEq n] in
/-- If the maximum cycle mean is `0`, the weight of a walk of critical arcs is the change of a
potential between its ends, when the potential is finite at its last node. -/
private theorem walkWeight_add_eq_of_isCriticalArc (h0 : IsGreatest A.cycleMeans 0)
    (hx : ∀ u v, A u v + x v ≤ x u) {k : ℕ} (p : Fin (k + 1) → n)
    (hp : ∀ t : Fin k, A.IsCriticalArc (p t.castSucc) (p t.succ))
    (hlast : x (p (Fin.last k)) ≠ ⊥) : A.walkWeight p + x (p (Fin.last k)) = x (p 0) := by
  have hfin (t : Fin (k + 1)) : x (p t) ≠ ⊥ := by
    induction t using Fin.reverseInduction with
    | last => exact hlast
    | cast t ih => exact apply_ne_bot_of_apply_ne_bot hx (hp t).apply_ne_bot ih
  exact A.walkWeight_add_eq_of_forall_add_eq x p fun t ↦
    apply_add_eq_of_isCriticalArc h0 hx (hp t) (hfin _)

omit [Fintype n] [DecidableEq n] in
/-- If the maximum cycle mean is `0`, every closed walk of critical arcs has weight `0`. -/
theorem cycleWeight_eq_zero_of_isCriticalArc [Finite n] (h0 : IsGreatest A.cycleMeans 0) {k : ℕ}
    (c : Fin (k + 1) → n) (hc : ∀ t, A.IsCriticalArc (c t) (c (t + 1))) :
    A.cycleWeight c = 0 := by
  classical
  have := Fintype.ofFinite n
  have hx (u v : n) := A.apply_add_kleenePlus_le (mpPow_succ_apply_self_nonpos h0.2) u v (c 0)
  have hx0 : kleenePlus A (c 0) (c 0) = 0 :=
    (kleenePlus_apply_self_eq_zero_iff h0 _).mpr ⟨_, hc 0⟩
  -- The column at `c 0` is finite along `c`, by saturation of the critical arcs.
  have hfin' (t : Fin (k + 1)) : kleenePlus A (c t) (c 0) ≠ ⊥ := by
    induction t using Fin.induction with
    | zero => simp [hx0]
    | succ t ih =>
      rw [← apply_add_eq_of_isCriticalArc h0 hx (hc _) ih, Fin.coeSucc_eq_succ] at ih
      exact (WithBot.add_ne_bot.mp ih).2
  simpa using A.cycleWeight_eq_of_saturated (μ := 0) (x := fun l ↦ kleenePlus A l (c 0)) c hfin'
    fun t ↦ by
      rw [WithBot.coe_zero, zero_add]
      exact apply_add_eq_of_isCriticalArc h0 hx (hc t) (hfin' t)

end Normalized

/-- **Closed walks of the critical graph.** Every closed walk all of whose arcs are critical is
critical. -/
theorem isCriticalCycle_of_isCriticalArc [Finite n] {k : ℕ} (c : Fin (k + 1) → n)
    (hc : ∀ t, A.IsCriticalArc (c t) (c (t + 1))) : A.IsCriticalCycle c := by
  obtain ⟨K, c₀, hc₀, -⟩ := hc 0
  obtain ⟨μ, hμ, -⟩ := hc₀.exists_isGreatest_cycleMeans
  -- Normalize: `B` has maximum cycle mean `0` and the same critical arcs.
  set B := A.map (· + ((-μ : R) : WithBot R))
  have hB : IsGreatest B.cycleMeans 0 := by
    rw [cycleMeans_map_add, ← add_neg_cancel μ]
    exact Monotone.map_isGreatest (f := (· + -μ)) (fun _ _ h ↦ add_le_add_left h _) hμ
  rw [← isCriticalCycle_map_add_iff (-μ), isCriticalCycle_iff_cycleWeight_eq_zero hB]
  exact cycleWeight_eq_zero_of_isCriticalArc hB c fun t ↦ (isCriticalArc_map_add_iff _).mpr (hc t)

/-- **Walks of the critical graph.** If the maximum cycle mean is `0`, two walks all of whose arcs
are critical, with the same first and the same last node, have the same weight. -/
theorem walkWeight_eq_of_isCriticalArc [Finite n] (h0 : IsGreatest A.cycleMeans 0) {k k' : ℕ}
    (p : Fin (k + 1) → n) (q : Fin (k' + 1) → n) (h₀ : p 0 = q 0)
    (hlast : p (Fin.last k) = q (Fin.last k'))
    (hp : ∀ t : Fin k, A.IsCriticalArc (p t.castSucc) (p t.succ))
    (hq : ∀ t : Fin k', A.IsCriticalArc (q t.castSucc) (q t.succ)) :
    A.walkWeight p = A.walkWeight q := by
  classical
  have := Fintype.ofFinite n
  have hx (u v : n) :=
    A.apply_add_kleenePlus_le (mpPow_succ_apply_self_nonpos h0.2) u v (p (Fin.last k))
  by_cases hr : A.IsCriticalNode (p (Fin.last k))
  · -- Both weights are the value at the first node of the column at the last node.
    have hr0 := (kleenePlus_apply_self_eq_zero_iff h0 _).mpr hr
    have hpw := walkWeight_add_eq_of_isCriticalArc h0 hx p hp (by simp [hr0])
    have hqw := walkWeight_add_eq_of_isCriticalArc h0 hx q hq (by simp [← hlast, hr0])
    rw [hr0, add_zero] at hpw
    rw [← hlast, hr0, add_zero] at hqw
    rw [hpw, hqw, h₀]
  · -- Otherwise neither walk has an arc: its last arc would make the last node critical.
    have hlen {m : ℕ} (w : Fin (m + 1) → n) (hw : w (Fin.last m) = p (Fin.last k))
        (hwc : ∀ t : Fin m, A.IsCriticalArc (w t.castSucc) (w t.succ)) : m = 0 := by
      by_contra hm
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
      exact hr (isCriticalNode_iff_exists_isCriticalArc.mpr
        ⟨_, by simpa [hw] using hwc (Fin.last m)⟩)
    obtain rfl := hlen p rfl hp
    obtain rfl := hlen q hlast.symm hq
    simp

variable [Fintype n] [DecidableEq n]

/-- **Critical columns are eigenvectors.** If the maximum cycle mean is `0`, the column of the
Kleene plus at a critical node is an eigenvector for the eigenvalue `0`. -/
theorem isEigenpair_kleenePlus_col (h0 : IsGreatest A.cycleMeans 0) {i : n}
    (hi : A.IsCriticalNode i) : A.IsEigenpair 0 fun l ↦ kleenePlus A l i :=
  A.isEigenpair_kleenePlus_col_of_apply_self_eq_zero (mpPow_succ_apply_self_nonpos h0.2)
    ((kleenePlus_apply_self_eq_zero_iff h0 i).mpr hi)

/-- **Critical columns are proportional.** If the maximum cycle mean is `0` and the node `j` is
reached from the critical node `i` by a walk of critical arcs, the column of the Kleene plus at
`j` is the column at `i` plus the constant `kleenePlus A i j`. -/
theorem kleenePlus_col_eq_of_reflTransGen (h0 : IsGreatest A.cycleMeans 0) {i j : n}
    (hi : A.IsCriticalNode i) (hij : Relation.ReflTransGen A.IsCriticalArc i j) (l : n) :
    kleenePlus A l j = kleenePlus A l i + kleenePlus A i j := by
  have hA := mpPow_succ_apply_self_nonpos h0.2
  have hii := (kleenePlus_apply_self_eq_zero_iff h0 i).mpr hi
  have hx (u v : n) := A.apply_add_kleenePlus_le hA u v i
  -- Along the walk, the column at `i` stays finite and `A⁺ i j + A⁺ j i` stays nonnegative.
  have key : kleenePlus A j i ≠ ⊥ ∧ 0 ≤ kleenePlus A i j + kleenePlus A j i := by
    induction hij with
    | refl => simp [hii]
    | @tail j m _ hjm ih =>
      have hsat := apply_add_eq_of_isCriticalArc h0 hx hjm ih.1
      refine ⟨(WithBot.add_ne_bot.mp (hsat ▸ ih.1)).2, ih.2.trans ?_⟩
      rw [← hsat, ← add_assoc]
      gcongr
      exact le_trans (by gcongr; exact A.self_le_kleenePlus j m)
        (A.kleenePlus_add_kleenePlus_le hA i j m)
  have hzero : kleenePlus A i j + kleenePlus A j i = 0 :=
    le_antisymm ((A.kleenePlus_add_kleenePlus_le hA i j i).trans
      (A.kleenePlus_apply_self_nonpos hA i))
      key.2
  refine le_antisymm ?_ (A.kleenePlus_add_kleenePlus_le hA l i j)
  calc kleenePlus A l j = kleenePlus A l j + kleenePlus A j i + kleenePlus A i j := by
        rw [add_assoc, add_comm (kleenePlus A j i), hzero, add_zero]
    _ ≤ kleenePlus A l i + kleenePlus A i j := by
        gcongr
        exact A.kleenePlus_add_kleenePlus_le hA l j i

section Eigenvector

variable {x : n → WithBot R}

/-- Along an eigenvector for the eigenvalue `0`, every entry of the Kleene plus satisfies
`kleenePlus A l i + x i ≤ x l`. -/
theorem IsEigenpair.kleenePlus_apply_add_le (hx : A.IsEigenpair 0 x) (l i : n) :
    kleenePlus A l i + x i ≤ x l := by
  simp only [kleenePlus_apply, WithBot.finset_sup_add]
  exact Finset.sup_le fun k _ ↦ by simpa using hx.mpPow_apply_add_le k l i

omit [DecidableEq n] [IsStrictOrderedRing R] in
/-- Following maximizing arcs from a finite coordinate `l` of an eigenvector for `0` gives a walk
of positive length from `l` that saturates the eigenvector inequalities and ends on a closed walk
that saturates them too, the eigenvector being finite on that closed walk. -/
private theorem IsEigenpair.exists_saturated_walk (hx : A.IsEigenpair 0 x) {l : n}
    (hl : x l ≠ ⊥) :
    ∃ (N : ℕ) (w : Fin (N + 2) → n) (k : ℕ) (c : Fin (k + 1) → n),
      w 0 = l ∧ w (Fin.last (N + 1)) = c 0 ∧
      (∀ t : Fin (N + 1), A (w t.castSucc) (w t.succ) + x (w t.succ) = x (w t.castSucc)) ∧
      (∀ t, x (c t) ≠ ⊥) ∧ ∀ t, A (c t) (c (t + 1)) + x (c (t + 1)) = x (c t) := by
  classical
  let S := {i // x i ≠ ⊥}
  have hs (s : S) := hx.exists_saturating_entry s.property
  let f : S → S := fun s ↦ ⟨(hs s).choose, (hs s).choose_spec.1⟩
  have hf (s : S) : A s (f s) + x (f s) = x s := by
    have h : A s (f s) + x (f s) = (0 : R) + x s := (hs s).choose_spec.2.2
    rwa [WithBot.coe_zero, zero_add] at h
  let s₀ : S := ⟨l, hl⟩
  have : Nonempty S := ⟨s₀⟩
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.card_pos (α := S)).ne'
  let s : S := f^[N + 1] s₀
  have hp : s ∈ Function.periodicPts f :=
    Function.iterate_mem_periodicPts_of_card_le hN.le _
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero
    (Function.minimalPeriod_pos_of_mem_periodicPts hp).ne'
  refine ⟨N, fun t ↦ (f^[t.val] s₀).val, k, fun t ↦ (f^[t.val] s).val, rfl, rfl, fun t ↦ ?_,
    fun t ↦ (f^[t.val] s).property, fun t ↦ ?_⟩
  · simpa only [Fin.val_castSucc, Fin.val_succ, Function.iterate_succ_apply'] using hf _
  · have hstep : f^[(t + 1).val] s = f (f^[t.val] s) := by
      simpa only [finRotate_apply] using (Function.iterate_finRotate f s hk t).symm
    simpa only [hstep] using hf (f^[t.val] s)

open Classical in
/-- **Eigenvectors are combinations of critical columns.** If the maximum cycle mean is `0`,
every eigenvector `x` for the eigenvalue `0` is the max-plus combination
`x l = max_i (kleenePlus A l i + x i)` of the columns of the Kleene plus at the critical
nodes `i`. -/
theorem eq_sup_kleenePlus_of_isEigenpair (h0 : IsGreatest A.cycleMeans 0)
    (hx : A.IsEigenpair 0 x) :
    x = fun l ↦ (univ.filter A.IsCriticalNode).sup fun i ↦ kleenePlus A l i + x i := by
  funext l
  refine le_antisymm ?_ (Finset.sup_le fun i _ ↦ hx.kleenePlus_apply_add_le l i)
  by_cases hl : x l = ⊥
  · simp [hl]
  obtain ⟨N, w, k, c, hw0, hwc, hw, hcx, hc⟩ := hx.exists_saturated_walk hl
  -- The closed walk `c` saturates the eigenvector inequalities, so it has weight `0`.
  have hcrit : A.IsCriticalNode (c 0) := by
    refine isCriticalNode_iff_exists_isCriticalCycle.mpr ⟨k, c, ?_, 0, rfl⟩
    rw [isCriticalCycle_iff_cycleWeight_eq_zero h0]
    simpa using A.cycleWeight_eq_of_saturated (μ := 0) c hcx fun t ↦ by
      rw [WithBot.coe_zero, zero_add]
      exact hc t
  have hle := A.walkWeight_le_kleenePlus (mpPow_succ_apply_self_nonpos h0.2) (Nat.succ_pos N) w
  refine le_sup_of_le (b := c 0) (by simpa using hcrit) ?_
  rw [← hw0, ← A.walkWeight_add_eq_of_forall_add_eq x w hw, hwc]
  rw [hwc] at hle
  gcongr

end Eigenvector

end Matrix
