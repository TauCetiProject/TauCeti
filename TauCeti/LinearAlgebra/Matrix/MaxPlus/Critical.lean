/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.MaxPlus.Eigenvalue
import Mathlib.Algebra.Group.Fin.Basic

/-!
# The critical graph of a max-plus matrix

A closed walk of a square max-plus matrix `A` is critical when its weight is finite and its mean
is at least the mean of every closed walk. A critical arc is an arc of a critical closed walk, and
a critical node is the tail of a critical arc. The critical arcs form the critical graph.

When the maximum cycle mean of `A` is `0`, the critical closed walks are the closed walks of
weight `0`, the critical nodes are the indices `i` with `kleenePlus A i i = 0`, and the columns of
the Kleene plus at the critical nodes are eigenvectors for the eigenvalue `0`. Each such column
`l ↦ kleenePlus A l r` is a potential: `A u v + kleenePlus A v r ≤ kleenePlus A u r` for all `u`
and `v`, with equality along every critical arc `u → v`. Summing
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
* `Matrix.reflTransGen_isCriticalArc_comm`: two nodes are joined by a walk of critical arcs in one
  direction exactly when they are joined in the other.
* `Matrix.kleenePlus_apply_self_eq_zero_iff`: if the maximum cycle mean is `0`, then
  `kleenePlus A i i = 0` if and only if `i` is a critical node.
* `Matrix.isCriticalCycle_of_isCriticalArc`: a closed walk of critical arcs is critical.
* `Matrix.walkWeight_eq_of_isCriticalArc`: if the maximum cycle mean is `0`, two walks of
  critical arcs with the same first and the same last node have the same weight.
* `Matrix.eq_sup_kleenePlus_of_isEigenpair`: if the maximum cycle mean is `0`, every eigenvector
  `x` for the eigenvalue `0` satisfies `x l = max_i (kleenePlus A l i + x i)`, `i` over the
  critical nodes.
* `Matrix.isEigenpair_kleenePlus_col`: if the maximum cycle mean is `0`, the column of the
  Kleene plus at a critical node is an eigenvector for the eigenvalue `0`.
* `Matrix.mpMul_spectralProjector`: if the maximum cycle mean is `0`, left multiplication by the
  matrix fixes its spectral projector.
* `Matrix.kleenePlus_col_eq_of_reflTransGen`: if the maximum cycle mean is `0`, the columns of the
  Kleene plus at two nodes joined by a walk of critical arcs are proportional.

## References

* F. Baccelli, G. Cohen, G. J. Olsder and J.-P. Quadrat, *Synchronization and Linearity: An
  Algebra for Discrete Event Systems*, Wiley, 1992, Definition 3.94, Theorem 3.96,
  Corollary 3.97, Theorem 3.100 and Theorem 3.101, pp. 143–146.
-/

public section

open Finset

namespace Matrix

variable {n R : Type*}

section Defs

variable [AddCommMonoid R] [LE R]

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

/-- Unfolds `Matrix.IsCriticalCycle`. -/
theorem isCriticalCycle_iff {k : ℕ} {c : Fin (k + 1) → n} :
    A.IsCriticalCycle c ↔ A.cycleWeight c ≠ ⊥ ∧
      ∀ (k' : ℕ) (c' : Fin (k' + 1) → n), (k + 1) • A.cycleWeight c' ≤ (k' + 1) • A.cycleWeight c :=
  (Iff.rfl)

/-- Unfolds `Matrix.IsCriticalArc`. -/
theorem isCriticalArc_iff {i j : n} :
    A.IsCriticalArc i j ↔
      ∃ (k : ℕ) (c : Fin (k + 1) → n), A.IsCriticalCycle c ∧ ∃ t, c t = i ∧ c (t + 1) = j :=
  (Iff.rfl)

/-- Unfolds `Matrix.IsCriticalNode`. -/
theorem isCriticalNode_iff {i : n} : A.IsCriticalNode i ↔ ∃ j, A.IsCriticalArc i j :=
  (Iff.rfl)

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

/-- The critical arcs are traversed in both directions by walks of critical arcs: the rest of a
critical closed walk through `i → j` leads back from `j` to `i`. -/
theorem IsCriticalArc.reflTransGen_rev {i j : n} (h : A.IsCriticalArc i j) :
    Relation.ReflTransGen A.IsCriticalArc j i := by
  obtain ⟨k, c, hc, t, rfl, rfl⟩ := isCriticalArc_iff.mp h
  -- The walk `c (t + 1) → c (t + 2) → ⋯ → c (t + 1 + k) = c t` follows `c`.
  have hwalk (s : Fin (k + 1)) :
      Relation.ReflTransGen A.IsCriticalArc (c (t + 1)) (c (t + 1 + s)) := by
    induction s using Fin.induction with
    | zero => simpa using Relation.ReflTransGen.refl
    | succ s ih =>
      exact ih.tail (isCriticalArc_iff.mpr
        ⟨k, c, hc, t + 1 + s.castSucc, rfl, by rw [add_assoc, Fin.coeSucc_eq_succ]⟩)
  simpa [add_assoc, add_comm (1 : Fin (k + 1)), Fin.last_add_one] using hwalk (Fin.last k)

/-- Two nodes are joined by a walk of critical arcs in one direction exactly when they are joined
in the other direction. -/
theorem reflTransGen_isCriticalArc_comm {i j : n} :
    Relation.ReflTransGen A.IsCriticalArc i j ↔ Relation.ReflTransGen A.IsCriticalArc j i := by
  suffices h : ∀ {i j : n}, Relation.ReflTransGen A.IsCriticalArc i j →
      Relation.ReflTransGen A.IsCriticalArc j i from ⟨h, h⟩
  intro i j hij
  induction hij with
  | refl => exact .refl
  | tail _ hmj ih => exact hmj.reflTransGen_rev.trans ih

end Defs

section One

variable [AddCommMonoid R] [Preorder R] [DecidableEq n]

/-- The critical arcs of the max-plus identity are exactly its diagonal loops. -/
@[simp]
theorem isCriticalArc_mpOne_iff {i j : n} :
    (mpOne : Matrix n n (WithBot R)).IsCriticalArc i j ↔ i = j := by
  constructor
  · intro h
    by_contra hij
    exact h.apply_ne_bot (mpOne_apply_of_ne hij)
  · rintro rfl
    refine isCriticalArc_iff.mpr ⟨0, fun _ ↦ i, ?_, 0, rfl, rfl⟩
    rw [isCriticalCycle_iff, cycleWeight_fin_one, mpOne_apply_self]
    refine ⟨by simp, fun k c ↦ ?_⟩
    rw [zero_add, one_smul, smul_zero]
    by_cases hc : (mpOne : Matrix n n (WithBot R)).cycleWeight c = ⊥
    · exact hc.le.trans bot_le
    have hd (t : Fin (k + 1)) : c t = c (t + 1) := by
      by_contra h
      exact (cycleWeight_ne_bot_iff _ _).mp hc t (mpOne_apply_of_ne h)
    rw [cycleWeight_def, sum_eq_zero fun t _ ↦ by rw [← hd t, mpOne_apply_self]]

/-- Every index of the max-plus identity is critical. -/
@[simp]
theorem isCriticalNode_mpOne (i : n) : (mpOne : Matrix n n (WithBot R)).IsCriticalNode i :=
  isCriticalNode_iff.mpr ⟨i, isCriticalArc_mpOne_iff.mpr rfl⟩

end One

section Projector

variable [AddCommMonoid R] [LinearOrder R] [Fintype n] [DecidableEq n]
variable {A : Matrix n n (WithBot R)}

open Classical in
/-- The spectral projector `Q j l = max_i (kleenePlus A j i + kleenePlus A i l)`, the maximum over
the critical nodes `i`. When there is no critical node, every entry is `⊥`. -/
noncomputable def spectralProjector (A : Matrix n n (WithBot R)) : Matrix n n (WithBot R) :=
  of fun j l ↦ (univ.filter A.IsCriticalNode).sup fun i ↦ kleenePlus A j i + kleenePlus A i l

open Classical in
/-- The entry `(j, l)` of the spectral projector. -/
theorem spectralProjector_apply (A : Matrix n n (WithBot R)) (j l : n) :
    spectralProjector A j l =
      (univ.filter A.IsCriticalNode).sup fun i ↦ kleenePlus A j i + kleenePlus A i l :=
  (rfl)

/-- The sum of the two Kleene-plus entries through a critical node is bounded by the
corresponding spectral-projector entry. -/
theorem kleenePlus_add_kleenePlus_le_spectralProjector {s : n}
    (hs : A.IsCriticalNode s) (i j : n) :
    A.kleenePlus i s + A.kleenePlus s j ≤ A.spectralProjector i j := by
  classical
  rw [spectralProjector_apply]
  exact le_sup (f := fun s ↦ A.kleenePlus i s + A.kleenePlus s j)
    (mem_filter.mpr ⟨mem_univ _, hs⟩)

/-- If `s` is the only critical node, the spectral projector is the sum of the column and the
row of the Kleene plus at `s`. -/
theorem spectralProjector_apply_of_isCriticalNode_iff {s : n}
    (h : ∀ i, A.IsCriticalNode i ↔ i = s) (j l : n) :
    A.spectralProjector j l = A.kleenePlus j s + A.kleenePlus s l := by
  classical
  have hfilter : univ.filter A.IsCriticalNode = {s} := by
    ext i
    simp [h]
  rw [spectralProjector_apply, hfilter, sup_singleton]

/-- A value bounds a spectral-projector entry if and only if it bounds the sum of the two
Kleene-plus entries through each critical node. -/
@[simp]
theorem spectralProjector_apply_le_iff (A : Matrix n n (WithBot R)) (i j : n) (b : WithBot R) :
    A.spectralProjector i j ≤ b ↔
      ∀ s, A.IsCriticalNode s → A.kleenePlus i s + A.kleenePlus s j ≤ b := by
  classical
  simp only [spectralProjector_apply, Finset.sup_le_iff, mem_filter, mem_univ, true_and]

/-- If every closed walk has nonpositive weight, the spectral projector is bounded by the Kleene
plus. -/
theorem spectralProjector_le_kleenePlus [IsOrderedAddMonoid R]
    (hA : ∀ k i, mpPow A (k + 1) i i ≤ 0) (j l : n) :
    spectralProjector A j l ≤ kleenePlus A j l :=
  (A.spectralProjector_apply_le_iff j l _).mpr fun i _ ↦ A.kleenePlus_add_kleenePlus_le hA j i l

end Projector

section Translate

variable [AddCommMonoid R] [PartialOrder R] [IsOrderedCancelAddMonoid R]
variable {A : Matrix n n (WithBot R)}

/-- Adding a finite constant to every entry keeps the critical closed walks. -/
@[simp]
theorem isCriticalCycle_map_add_iff (a : R) {k : ℕ} (c : Fin (k + 1) → n) :
    (A.map (· + (a : WithBot R))).IsCriticalCycle c ↔ A.IsCriticalCycle c := by
  have key (k' : ℕ) (c' : Fin (k' + 1) → n) :
      (k + 1) • (A.map (· + (a : WithBot R))).cycleWeight c' ≤
          (k' + 1) • (A.map (· + (a : WithBot R))).cycleWeight c ↔
        (k + 1) • A.cycleWeight c' ≤ (k' + 1) • A.cycleWeight c := by
    simp only [cycleWeight_map_add, nsmul_add, smul_comm (k + 1) (k' + 1), ← WithBot.coe_nsmul]
    exact WithBot.add_le_add_iff_right WithBot.coe_ne_bot
  simp only [IsCriticalCycle, key]
  simp [cycleWeight_map_add, ← WithBot.coe_nsmul]

/-- Adding a finite constant to every entry keeps the critical arcs. -/
@[simp]
theorem isCriticalArc_map_add_iff (a : R) {i j : n} :
    (A.map (· + (a : WithBot R))).IsCriticalArc i j ↔ A.IsCriticalArc i j := by
  simp only [IsCriticalArc, isCriticalCycle_map_add_iff]

/-- Adding a finite constant to every entry keeps the critical nodes. -/
@[simp]
theorem isCriticalNode_map_add_iff (a : R) {i : n} :
    (A.map (· + (a : WithBot R))).IsCriticalNode i ↔ A.IsCriticalNode i := by
  simp only [IsCriticalNode, isCriticalArc_map_add_iff]

end Translate

/-- A critical arc lies on a finite-weight closed walk, so the matrix has a cycle mean. -/
theorem IsCriticalArc.cycleMeans_nonempty [Field R] [CharZero R] [LE R]
    {A : Matrix n n (WithBot R)} {i j : n} (h : A.IsCriticalArc i j) : A.cycleMeans.Nonempty := by
  obtain ⟨_, _, hc, -⟩ := isCriticalArc_iff.mp h
  obtain ⟨v, hv⟩ := WithBot.ne_bot_iff_exists.mp hc.1
  exact ⟨_, A.div_mem_cycleMeans_of_cycleWeight_eq hv.symm⟩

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
    simp only [hc', ← hv, ← WithBot.coe_nsmul, WithBot.coe_le_coe, smul_comm (k + 1) (k' + 1)]
      at hle
    rw [le_div_iff₀' hk]
    simpa [nsmul_eq_mul] using (nsmul_le_nsmul_iff_right (Nat.succ_ne_zero k')).mp hle
  · rw [← hv, nsmul_eq_mul, Nat.cast_succ, mul_div_cancel₀ _ hk.ne']

/-- A closed walk whose mean equals an upper bound on the cycle means is critical. -/
theorem isCriticalCycle_of_cycleWeight_eq_nsmul {μ : R} {k : ℕ} {c : Fin (k + 1) → n}
    (hμ : μ ∈ upperBounds A.cycleMeans) (hc : A.cycleWeight c = ↑((k + 1) • μ)) :
    A.IsCriticalCycle c := by
  refine ⟨hc.trans_ne WithBot.coe_ne_bot, fun l d ↦ ?_⟩
  rw [hc, WithBot.coe_nsmul, smul_comm (l + 1) (k + 1)]
  exact nsmul_le_nsmul_right ((A.mem_upperBounds_cycleMeans_iff μ).mp hμ l d) _

/-- A max-plus matrix has a critical node exactly when it has a cycle mean. -/
theorem exists_isCriticalNode_iff_cycleMeans_nonempty [Finite n] :
    (∃ i, A.IsCriticalNode i) ↔ A.cycleMeans.Nonempty := by
  have := Fintype.ofFinite n
  refine ⟨fun ⟨_, _, h⟩ ↦ h.cycleMeans_nonempty, fun h ↦ ?_⟩
  obtain ⟨μ, hμ, k, c, -, -, hc⟩ := A.exists_isGreatest_cycleMeans h
  exact ⟨c 0, isCriticalNode_iff_exists_isCriticalCycle.mpr
    ⟨k, c, isCriticalCycle_of_cycleWeight_eq_nsmul hμ.2 hc, 0, rfl⟩⟩

/-- Every spectral-projector entry of a matrix with irreducible finite-entry pattern is finite. -/
@[simp]
theorem spectralProjector_apply_ne_bot_of_isIrreducible [Fintype n] [DecidableEq n]
    (A : Matrix n n (WithBot R)) (hA : A.mpPattern.IsIrreducible) (i j : n) :
    A.spectralProjector i j ≠ ⊥ := by
  classical
  have : Nonempty n := ⟨i⟩
  obtain ⟨s, hs⟩ :=
    exists_isCriticalNode_iff_cycleMeans_nonempty.mpr (cycleMeans_nonempty_of_isIrreducible hA)
  exact ne_bot_of_le_ne_bot (WithBot.add_ne_bot.mpr
    ⟨A.kleenePlus_apply_ne_bot_of_isIrreducible hA i s,
      A.kleenePlus_apply_ne_bot_of_isIrreducible hA s j⟩)
    (kleenePlus_add_kleenePlus_le_spectralProjector hs i j)

section Normalized

/-- If the maximum cycle mean is `0`, a closed walk is critical if and only if its weight
is `0`. -/
theorem isCriticalCycle_iff_cycleWeight_eq_zero (h0 : IsGreatest A.cycleMeans 0) {k : ℕ}
    (c : Fin (k + 1) → n) : A.IsCriticalCycle c ↔ A.cycleWeight c = 0 := by
  constructor
  · intro hc
    obtain ⟨μ, hμ, hw⟩ := hc.exists_isGreatest_cycleMeans
    simpa only [hμ.unique h0, nsmul_zero, WithBot.coe_zero] using hw
  · intro hw
    exact isCriticalCycle_of_cycleWeight_eq_nsmul h0.2 (by simpa using hw)

variable [Fintype n] [DecidableEq n]

/-- When all cycle means are nonpositive, an arc is critical if some return walk makes
the total weight nonnegative. The return may have length zero. -/
theorem isCriticalArc_of_apply_add_mpPow_nonneg (h0 : 0 ∈ upperBounds A.cycleMeans)
    {i j : n} {l : ℕ} (h : 0 ≤ A i j + A.mpPow l j i) : A.IsCriticalArc i j := by
  rw [mpPow_apply, WithBot.add_finset_sup,
    Finset.le_sup_iff (by simp : (⊥ : WithBot R) < 0)] at h
  obtain ⟨w, hw, hw'⟩ := h
  obtain ⟨-, rfl, rfl⟩ := mem_filter.mp hw
  refine isCriticalArc_iff.mpr ⟨l, w, ?_, Fin.last l, rfl, by rw [Fin.last_add_one]⟩
  have hw0 : A.cycleWeight w = 0 := by
    refine le_antisymm (by simpa using (A.mem_upperBounds_cycleMeans_iff 0).mp h0 l w) ?_
    rwa [cycleWeight_eq_walkWeight, walkWeight_snoc, add_comm]
  have hmax : IsGreatest A.cycleMeans 0 :=
    ⟨(A.mem_cycleMeans_iff _).mpr ⟨l, w, by simpa using hw0⟩, h0⟩
  exact (isCriticalCycle_iff_cycleWeight_eq_zero hmax w).mpr hw0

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

/-- When the maximum cycle mean is zero, the weight of a path with a critical endpoint is
bounded by the corresponding Kleene-plus entry, including for a path of length zero. -/
theorem addWeight_le_kleenePlus_of_isCriticalNode_or_isCriticalNode [Quiver n]
    (h0 : IsGreatest A.cycleMeans 0) {i j : n} (p : Quiver.Path i j)
    (hp : A.IsCriticalNode i ∨ A.IsCriticalNode j) :
    p.addWeight (fun {i j} _ ↦ A i j) ≤ A.kleenePlus i j := by
  cases p with
  | nil =>
    have hi := (kleenePlus_apply_self_eq_zero_iff h0 i).mpr (hp.elim id id)
    simp [hi]
  | cons p e =>
    exact (A.addWeight_le_mpPow (p.cons e)).trans
      (A.mpPow_le_kleenePlus (mpPow_succ_apply_self_nonpos h0.2) (by simp) _ _)

/-! ### Potentials

A function `x` with `A u v + x v ≤ x u` for all `u` and `v` is a potential: a column of the Kleene
plus is one when closed walks have nonpositive weight (`Matrix.apply_add_kleenePlus_le`). -/

/-- If the maximum cycle mean is `0`, every column of the Kleene plus is saturated along every
critical arc: `A u v + kleenePlus A v r = kleenePlus A u r`. -/
private theorem apply_add_kleenePlus_eq_of_isCriticalArc (h0 : IsGreatest A.cycleMeans 0) (r : n)
    {u v : n} (huv : A.IsCriticalArc u v) : A u v + kleenePlus A v r = kleenePlus A u r := by
  obtain ⟨k, c, hc, t, rfl, rfl⟩ := huv
  exact A.apply_add_eq_of_cycleWeight_eq_zero (x := fun l ↦ kleenePlus A l r)
    ((isCriticalCycle_iff_cycleWeight_eq_zero h0 c).mp hc)
    (fun _ ↦ A.apply_add_kleenePlus_le (mpPow_succ_apply_self_nonpos h0.2) _ _ r) t

/-- If the maximum cycle mean is `0`, the weight of a walk of critical arcs is the change of a
column of the Kleene plus between its ends. -/
theorem walkWeight_add_kleenePlus_eq_of_isCriticalArc (h0 : IsGreatest A.cycleMeans 0)
    (r : n) {k : ℕ} (p : Fin (k + 1) → n)
    (hp : ∀ t : Fin k, A.IsCriticalArc (p t.castSucc) (p t.succ)) :
    A.walkWeight p + kleenePlus A (p (Fin.last k)) r = kleenePlus A (p 0) r :=
  A.walkWeight_add_eq_of_forall_add_eq (fun l ↦ kleenePlus A l r) p
    fun t ↦ apply_add_kleenePlus_eq_of_isCriticalArc h0 r (hp t)

omit [Fintype n] [DecidableEq n] in
/-- If the maximum cycle mean is `0`, every closed walk of critical arcs has weight `0`. -/
theorem cycleWeight_eq_zero_of_isCriticalArc [Finite n] (h0 : IsGreatest A.cycleMeans 0) {k : ℕ}
    (c : Fin (k + 1) → n) (hc : ∀ t, A.IsCriticalArc (c t) (c (t + 1))) :
    A.cycleWeight c = 0 := by
  classical
  have := Fintype.ofFinite n
  have hx0 : kleenePlus A (c 0) (c 0) = 0 :=
    (kleenePlus_apply_self_eq_zero_iff h0 _).mpr ⟨_, hc 0⟩
  -- The column at `c 0` is finite along `c`, by saturation of the critical arcs.
  have hfin (t : Fin (k + 1)) : kleenePlus A (c t) (c 0) ≠ ⊥ := by
    induction t using Fin.induction with
    | zero => simp [hx0]
    | succ t ih =>
      rw [← apply_add_kleenePlus_eq_of_isCriticalArc h0 (c 0) (hc _), Fin.coeSucc_eq_succ] at ih
      exact (WithBot.add_ne_bot.mp ih).2
  simpa using A.cycleWeight_eq_of_saturated (μ := 0) (x := fun l ↦ kleenePlus A l (c 0)) c hfin
    fun t ↦ by
      rw [WithBot.coe_zero, zero_add]
      exact apply_add_kleenePlus_eq_of_isCriticalArc h0 (c 0) (hc t)

end Normalized

/-- **Closed walks of the critical graph.** Every closed walk all of whose arcs are critical is
critical. -/
theorem isCriticalCycle_of_isCriticalArc [Finite n] {k : ℕ} (c : Fin (k + 1) → n)
    (hc : ∀ t, A.IsCriticalArc (c t) (c (t + 1))) : A.IsCriticalCycle c := by
  obtain ⟨K, c₀, hc₀, -⟩ := hc 0
  obtain ⟨μ, hμ, -⟩ := hc₀.exists_isGreatest_cycleMeans
  -- Normalize: `B` has maximum cycle mean `0` and the same critical arcs.
  have hB := isGreatest_cycleMeans_map_add_neg hμ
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
  by_cases hr : A.IsCriticalNode (p (Fin.last k))
  · -- Both weights are the value at the first node of the column at the last node.
    have hr0 := (kleenePlus_apply_self_eq_zero_iff h0 _).mpr hr
    have hpw := walkWeight_add_kleenePlus_eq_of_isCriticalArc h0 (p (Fin.last k)) p hp
    have hqw := walkWeight_add_kleenePlus_eq_of_isCriticalArc h0 (p (Fin.last k)) q hq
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

/-- If the maximum cycle mean is `0`, left multiplication by `A` fixes the spectral projector: its
columns are max-plus combinations of the critical columns of the Kleene plus, which are
eigenvectors for the eigenvalue `0`. -/
theorem mpMul_spectralProjector (h0 : IsGreatest A.cycleMeans 0) :
    mpMul A A.spectralProjector = A.spectralProjector := by
  classical
  ext i l
  simp only [mpMul_apply, spectralProjector_apply, WithBot.add_finset_sup]
  rw [Finset.sup_comm]
  refine Finset.sup_congr rfl fun s hs ↦ ?_
  have h := (isEigenpair_kleenePlus_col h0 (mem_filter.mp hs).2).apply_eq i
  rw [mpMulVec_apply, WithBot.coe_zero, zero_add] at h
  simp only [← add_assoc, ← WithBot.finset_sup_add, h]

/-- **Critical columns are proportional.** If the maximum cycle mean is `0` and the node `j` is
reached from the critical node `i` by a walk of critical arcs, the column of the Kleene plus at
`j` is the column at `i` plus the constant `kleenePlus A i j`. -/
theorem kleenePlus_col_eq_of_reflTransGen (h0 : IsGreatest A.cycleMeans 0) {i j : n}
    (hi : A.IsCriticalNode i) (hij : Relation.ReflTransGen A.IsCriticalArc i j) (l : n) :
    kleenePlus A l j = kleenePlus A l i + kleenePlus A i j := by
  have hA := mpPow_succ_apply_self_nonpos h0.2
  have hii := (kleenePlus_apply_self_eq_zero_iff h0 i).mpr hi
  -- Along the walk of critical arcs, `A⁺ i j + A⁺ j i` stays nonnegative.
  have key : 0 ≤ kleenePlus A i j + kleenePlus A j i := by
    induction hij with
    | refl => simp [hii]
    | @tail j m _ hjm ih =>
      refine ih.trans ?_
      rw [← apply_add_kleenePlus_eq_of_isCriticalArc h0 i hjm, ← add_assoc]
      gcongr
      exact le_trans (by gcongr; exact A.self_le_kleenePlus j m)
        (A.kleenePlus_add_kleenePlus_le hA i j m)
  have hzero : kleenePlus A i j + kleenePlus A j i = 0 :=
    le_antisymm ((A.kleenePlus_add_kleenePlus_le hA i j i).trans
      (A.kleenePlus_apply_self_nonpos hA i)) key
  refine le_antisymm ?_ (A.kleenePlus_add_kleenePlus_le hA l i j)
  calc kleenePlus A l j = kleenePlus A l j + kleenePlus A j i + kleenePlus A i j := by
        rw [add_assoc, add_comm (kleenePlus A j i), hzero, add_zero]
    _ ≤ kleenePlus A l i + kleenePlus A i j := by
        gcongr
        exact A.kleenePlus_add_kleenePlus_le hA l j i

section Eigenvector

variable {x : n → WithBot R}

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
  obtain ⟨N, w, k, c, hw0, hwc, hw, hcx, hc⟩ := hx.exists_saturated_walk l
  simp only [WithBot.coe_zero, zero_add] at hw hc
  -- The closed walk `c` saturates the eigenvector inequalities, so it has weight `0`.
  have hcrit : A.IsCriticalNode (c 0) := by
    refine isCriticalNode_iff_exists_isCriticalCycle.mpr ⟨k, c, ?_, 0, rfl⟩
    rw [isCriticalCycle_iff_cycleWeight_eq_zero h0]
    simpa using A.cycleWeight_eq_of_saturated (μ := 0) c hcx fun t ↦ by simpa using hc t
  have hle := A.walkWeight_le_kleenePlus (mpPow_succ_apply_self_nonpos h0.2) (Nat.succ_pos N) w
  refine le_sup_of_le (b := c 0) (by simpa using hcrit) ?_
  rw [← hw0, ← A.walkWeight_add_eq_of_forall_add_eq x w hw, hwc]
  rw [hwc] at hle
  gcongr

end Eigenvector

end Matrix
