/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.Group.Action.Basic
public import Mathlib.Algebra.Group.Action.TypeTags
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import Mathlib.GroupTheory.GroupAction.IterateAct

import Mathlib.Data.Nat.Periodic

/-!
# Iterates of the shift

A complement to Mathlib's `SymbolicDynamics.FullShift.mulShift`: iterating the shift by `g`
`k` times is the shift by `g ^ k` (in additive notation, by `k • g`). On a group, a set invariant
under the shift by `g` is invariant under the shift by every power `g ^ k`, `k ∈ ℤ`; on `ℤ → A`,
a set invariant under the two-sided shift `shift 1` is invariant under every shift `shift k`.
The Bernoulli action `(g • x) h = x (g⁻¹ * h)` of a group on `G → A` (Mathlib's `arrowAction`) is
the shift by `g⁻¹`.

## Main results

* `SymbolicDynamics.FullShift.mulShift_iterate`, `SymbolicDynamics.FullShift.shift_iterate`:
  `(mulShift g)^[k] = mulShift (g ^ k)` and `(shift g)^[k] = shift (k • g)`.
* `SymbolicDynamics.FullShift.preimage_mulShift_zpow_eq_of_preimage_mulShift_eq`,
  `SymbolicDynamics.FullShift.preimage_shift_zsmul_eq_of_preimage_shift_eq`: a set invariant
  under `mulShift g` is invariant under every `mulShift (g ^ k)` (additively, `shift (k • g)`).
* `SymbolicDynamics.FullShift.iterateMulAct_shift_smul_eq_comp`: under the action of the iterates
  of `shift g`, `n • x = x ∘ (n • g + ·)`.
* `SymbolicDynamics.FullShift.isPeriodicPt_shift_iff`: on a commutative additive monoid, the
  periodic points of period `n` of `shift g` are the configurations periodic with period `n • g`.
* `SymbolicDynamics.FullShift.wordEquivPeriodicPair`: the words of positive length correspond to
  the pairs of a positive period `n` and a periodic point of period `n` of the one-sided shift
  `shift 1` on `ℕ → A`.
* `SymbolicDynamics.FullShift.finite_setOf_periodicPair_fst_lt`: on a finite alphabet, only
  finitely many such pairs have period below a given bound.
* `SymbolicDynamics.FullShift.mulShift_inv_eq`, `SymbolicDynamics.FullShift.shift_neg_eq`: on a
  commutative group, `mulShift g⁻¹ x = (h ↦ x (h / g))` and `shift (-g) x = (h ↦ x (h - g))`.
* `SymbolicDynamics.FullShift.arrowAction_smul_eq_mulShift`: under `arrowAction`,
  `g • x = mulShift g⁻¹ x`.
* `SymbolicDynamics.FullShift.arrowAction_multiplicative_smul_eq_shift`: under `arrowAction` of
  `Multiplicative Λ` on `Λ → A`, `g • x = shift (-toAdd g) x`.
-/

public section

namespace SymbolicDynamics.FullShift

variable {A G : Type*}

section Monoid

variable [Monoid G]

/-- Iterating the shift by `g` `k` times is the shift by `g ^ k`. -/
@[to_additive (attr := simp) /-- Iterating the shift by `g` `k` times is the shift by `k • g`. -/]
theorem mulShift_iterate (g : G) (k : ℕ) : (mulShift (A := A) g)^[k] = mulShift (g ^ k) := by
  induction k with
  | zero => funext x; simp
  | succ k ih => rw [Function.iterate_succ', ih, pow_succ]; funext x; simp [mulShift_mul]

end Monoid

/-- Under the action of the iterates of the shift by `g`, `n` reindexes coordinates by
`k ↦ n • g + k`. -/
theorem iterateMulAct_shift_smul_eq_comp [AddMonoid G] {g : G}
    (n : IterateMulAct (shift (A := A) g)) (x : G → A) :
    n • x = x ∘ (n.val • g + ·) := by
  obtain ⟨n⟩ := n
  ext k
  simp only [IterateMulAct.mk_smul, shift_iterate, shift_apply, Function.comp_apply]

/-- On a commutative additive monoid, `x` is a periodic point of period `n` of the shift by `g`
exactly when it is periodic with period `n • g`. For the one-sided shift `shift 1` on `ℕ → A`,
the periodic points of period `n` are the `n`-periodic sequences. -/
theorem isPeriodicPt_shift_iff [AddCommMonoid G] {g : G} {n : ℕ} {x : G → A} :
    Function.IsPeriodicPt (shift g) n x ↔ Function.Periodic x (n • g) := by
  rw [Function.IsPeriodicPt, Function.IsFixedPt, shift_iterate, funext_iff]
  simp only [shift_apply, Function.Periodic, add_comm (n • g)]

/-- **The periodic points of the one-sided shift are the words.** A word `w` of length `n + 1`
gives the period `n + 1` and the sequence `m ↦ w (m % (n + 1))` repeating `w`, a periodic point of
that period of `shift 1` on `ℕ → A`. This is an equivalence onto the pairs `(n, y)` with `n > 0` and
`y` a periodic point of period `n`. -/
noncomputable def wordEquivPeriodicPair :
    ((n : ℕ) × (Fin (n + 1) → A)) ≃
      {q : ℕ × (ℕ → A) // 0 < q.1 ∧ Function.IsPeriodicPt (shift (1 : ℕ)) q.1 q.2} :=
  Equiv.ofBijective (fun s ↦ ⟨(s.1 + 1, fun m ↦ s.2 ⟨m % (s.1 + 1), Nat.mod_lt _ s.1.succ_pos⟩),
      s.1.succ_pos, isPeriodicPt_shift_iff.2 fun m ↦ by simp⟩) <| by
    refine ⟨fun ⟨n, w⟩ ⟨n', w'⟩ h ↦ ?_, fun ⟨⟨m, y⟩, hm, hy⟩ ↦ ?_⟩
    · simp only [Subtype.mk.injEq, Prod.mk.injEq, add_left_inj] at h
      obtain ⟨rfl, hw⟩ := h
      refine Sigma.ext rfl (heq_of_eq (funext fun i ↦ ?_))
      simpa [Nat.mod_eq_of_lt i.isLt] using congrFun hw i
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      have hper : Function.Periodic y (n + 1) := by simpa using isPeriodicPt_shift_iff.1 hy
      exact ⟨⟨n, fun i ↦ y i⟩, Subtype.ext (Prod.ext rfl (funext fun m ↦ hper.map_mod_nat m))⟩

/-- The pair that `SymbolicDynamics.FullShift.wordEquivPeriodicPair` assigns to a word `w` of
length `n + 1` is `(n + 1, m ↦ w (m % (n + 1)))`. -/
@[simp]
theorem coe_wordEquivPeriodicPair_apply (s : (n : ℕ) × (Fin (n + 1) → A)) :
    (wordEquivPeriodicPair s : ℕ × (ℕ → A)) =
      (s.1 + 1, fun m ↦ s.2 ⟨m % (s.1 + 1), Nat.mod_lt _ s.1.succ_pos⟩) :=
  (rfl)

/-- The periodic sequence that `SymbolicDynamics.FullShift.wordEquivPeriodicPair` assigns to a
word `w` reads `w i` at each index `i` of the word. -/
theorem wordEquivPeriodicPair_apply_snd_coe {n : ℕ} (w : Fin (n + 1) → A) (i : Fin (n + 1)) :
    (wordEquivPeriodicPair ⟨n, w⟩ : ℕ × (ℕ → A)).2 i = w i := by
  simp [Nat.mod_eq_of_lt i.isLt]

/-- The word that `SymbolicDynamics.FullShift.wordEquivPeriodicPair` assigns to a pair `(n, y)`
consists of the first `n` letters of `y`. -/
@[simp]
theorem wordEquivPeriodicPair_symm_apply
    (q : {q : ℕ × (ℕ → A) // 0 < q.1 ∧ Function.IsPeriodicPt (shift (1 : ℕ)) q.1 q.2}) :
    wordEquivPeriodicPair.symm q = ⟨q.val.1 - 1, fun i ↦ q.val.2 i⟩ := by
  obtain ⟨⟨m, y⟩, hm, hy⟩ := q
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hper : Function.Periodic y (n + 1) := by simpa using isPeriodicPt_shift_iff.1 hy
  rw [Equiv.symm_apply_eq]
  exact Subtype.ext (Prod.ext rfl (funext fun m ↦ (hper.map_mod_nat m).symm))

/-- On a finite alphabet, only finitely many pairs `(n, y)` of a period `n > 0` and a periodic
point `y` of period `n` of the one-sided shift have `n < M`. -/
theorem finite_setOf_periodicPair_fst_lt [Finite A] (M : ℕ) :
    {q : {q : ℕ × (ℕ → A) // 0 < q.1 ∧ Function.IsPeriodicPt (shift (1 : ℕ)) q.1 q.2} |
      q.val.1 < M}.Finite := by
  have := Fintype.ofFinite A
  refine (((Finset.range M).sigma fun _ ↦ Finset.univ).finite_toSet.image
    wordEquivPeriodicPair).subset fun q hq ↦ ?_
  obtain ⟨s, rfl⟩ := wordEquivPeriodicPair.surjective q
  have hq' : s.fst + 1 < M := by simpa using hq
  exact ⟨s, by simpa using (Nat.lt_succ_self s.fst).trans hq', rfl⟩

section Group

variable [Group G]

/-- A set invariant under the shift by an element `g` of a group is invariant under the shift by
every power `g ^ k`, `k ∈ ℤ`. -/
@[to_additive /-- A set invariant under the shift by an element `g` of an additive group is
invariant under the shift by every multiple `k • g`, `k ∈ ℤ`. -/]
theorem preimage_mulShift_zpow_eq_of_preimage_mulShift_eq {g : G} {s : Set (G → A)}
    (hs : mulShift g ⁻¹' s = s) (k : ℤ) : mulShift (g ^ k) ⁻¹' s = s := by
  have hstep (k : ℤ) : mulShift (g ^ (k + 1)) = mulShift g ∘ mulShift (A := A) (g ^ k) :=
    funext fun x ↦ by rw [zpow_add_one, mulShift_mul, Function.comp_apply]
  induction k using Int.induction_on with
  | zero => rw [zpow_zero, show mulShift (1 : G) = (id : (G → A) → G → A) from funext mulShift_one,
      Set.preimage_id]
  | succ k ih => rw [hstep, Set.preimage_comp, hs, ih]
  | pred k ih =>
    have h := hstep (-k - 1)
    rw [sub_add_cancel] at h
    rwa [h, Set.preimage_comp, hs] at ih

/-- The Bernoulli action `(g • x) h = x (g⁻¹ * h)` of a group on `G → A` (Mathlib's
`arrowAction`) is the shift by `g⁻¹`. -/
theorem arrowAction_smul_eq_mulShift (g : G) (x : G → A) :
    letI := arrowAction (G := G) (A := G) (B := A)
    g • x = mulShift g⁻¹ x :=
  (rfl)

end Group

section CommGroup

variable [CommGroup G]

/-- On a commutative group, the shift by `g⁻¹` reads `x` at `h / g`. -/
@[to_additive /-- On a commutative additive group, the shift by `-g` reads `x` at `h - g`. -/]
theorem mulShift_inv_eq (g : G) (x : G → A) : mulShift g⁻¹ x = fun h ↦ x (h / g) := by
  funext h
  rw [mulShift_apply, div_eq_mul_inv, mul_comm]

end CommGroup

/-- The Bernoulli action of `Multiplicative Λ` on `Λ → A` (Mathlib's `arrowAction`, with `Λ` acting
on itself by translation) is the shift by `-toAdd g`: `(g • x) n = x (-toAdd g + n)`. -/
theorem arrowAction_multiplicative_smul_eq_shift {Λ : Type*} [AddGroup Λ] (g : Multiplicative Λ)
    (x : Λ → A) :
    letI := arrowAction (G := Multiplicative Λ) (A := Λ) (B := A)
    g • x = shift (-Multiplicative.toAdd g) x :=
  (rfl)

end SymbolicDynamics.FullShift
