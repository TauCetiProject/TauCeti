/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Primitive
public import TauCeti.GroupTheory.Perm.Table
import TauCeti.Data.Set.Card
import TauCeti.GroupTheory.GroupAction.Orbit.Closure
import TauCeti.GroupTheory.GroupAction.Primitive.Basic

/-!
# Primitivity from a descent in a point stabilizer

Let a group act transitively, and let the points other than a base point `a` be divided into
finitely many sets, each with a representative. A block containing `a` is a union of `{a}` and
orbits of the stabilizer of `a`. So the action is primitive if each of the sets lies in one of
these orbits, and if no union of `{a}` and some of the sets, other than `{a}` and the whole space,
has a size that divides the degree (`MulAction.IsPreprimitive.of_forall_mem_orbit_stabilizer`).

This file proves the first condition by a descent
(`MulAction.mem_orbit_stabilizer_of_forall_exists_smul_lt`): each point is given a depth in a
well-founded order, and each point that is not a representative is moved by some element of the
stabilizer to a point of the same set and of smaller depth. For a group of permutations of `Fin n`,
two elements of the stabilizer often suffice for all points. Then the condition is one check on the
tables of these two elements (`Equiv.Perm.descentCheck`), which reads two images for each point,
instead of evaluating a word in the generators for each point.

The descent inside the sets of points, by a few elements of the stabilizer and a table of depths, is
the argument of the proofs of primitivity of the models of the Tits group and of `Fi₂₃` in the
modules `TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.Tits.Primitive` and
`TauCeti.GroupTheory.SpecificGroups.Sporadic.Fischer.TwentyThree.Primitive`, stated here for any
transitive action. The check on the packed tables of two permutations is new here: those modules
evaluate their elements as words in the generators.

## Main declarations

* `MulAction.IsPreprimitive.of_forall_exists_smul_lt`: primitivity from a descent in the stabilizer
  of a point.
* `Equiv.Perm.descentCheck`: the check of a descent by two permutations, given by their tables.
* `Equiv.Perm.descentCheck_eq_true_iff`: what the check says about the two permutations.
* `Equiv.Perm.isPreprimitive_of_descentCheck`: primitivity from this check.
* `Equiv.Perm.isPreprimitive_of_descentCheck_of_ncard_eq`: the same with the number of points given
  for each label.
-/

public section

namespace MulAction

variable {G X : Type*} [Group G] [MulAction G X] {ι β : Type*} [LT β] [WellFoundedLT β]

/-- A transitive action is primitive if the points `x` other than a base point `a` carry labels
`f x` with representatives `r (f x)` and there is a function `d` on the points, with values in a
well-founded order, such that

* each point other than `a` and the representative of its label is moved by some element of the
  stabilizer of `a` to a point with the same label at which `d` is smaller, and
* for every finite set `s` of labels, one more than the number of points other than `a` with a label
  in `s` divides the degree only when no point other than `a`, or every point other than `a`, has
  its label in `s`. -/
theorem IsPreprimitive.of_forall_exists_smul_lt [IsPretransitive G X]
    (a : X) (f : X → ι) (r : ι → X) (d : X → β)
    (hd : ∀ x, x ≠ a → x ≠ r (f x) → ∃ g ∈ stabilizer G a, f (g • x) = f x ∧ d (g • x) < d x)
    (hdvd : ∀ s : Finset ι, (1 + {x | x ≠ a ∧ f x ∈ s}.ncard) ∣ Nat.card X →
      (∀ x, x ≠ a → f x ∉ s) ∨ ∀ x, x ≠ a → f x ∈ s) :
    IsPreprimitive G X := by
  refine .of_forall_mem_orbit_stabilizer a f (fun x y hx hy h ↦ ?_) hdvd
  rw [orbit_eq_iff.mpr (mem_orbit_stabilizer_of_forall_exists_smul_lt d hd hx), h]
  exact mem_orbit_stabilizer_of_forall_exists_smul_lt d hd hy

end MulAction

namespace Equiv.Perm

open MulAction

variable {n : ℕ} {ι : Type*} [DecidableEq ι]

/-- The check that the permutations of `Fin n` with tables `T` and `U`, with fields of width `w`,
fix the point `a`, and that one of the two moves each point other than `a` and the representative
`rep (f x)` of its label `f x` to a point with the same label at which `d` is smaller. -/
@[expose] def descentCheck (w T U : ℕ) (a : Fin n) (f : Fin n → ι) (rep : ι → Fin n)
    (d : Fin n → ℕ) : Bool :=
  have : NeZero n := ⟨a.pos.ne'⟩
  Nat.force T fun T ↦ Nat.force U fun U ↦
    let lower (x y : Fin n) : Bool := decide (f y = f x) && Nat.blt (d y) (d x)
    Nat.beq (Nat.readField w T a) a && Nat.beq (Nat.readField w U a) a &&
      (List.range n).all fun i ↦
        let x := Fin.ofNat n i
        decide (x = a) || decide (x = rep (f x)) ||
          lower x (Fin.ofNat n (Nat.readField w T i)) ||
          lower x (Fin.ofNat n (Nat.readField w U i))

/-- The check `Equiv.Perm.descentCheck` on the tables of `σ` and `τ` succeeds exactly when both fix
`a` and one of them moves each point other than `a` and the representative of its label to a point
with the same label at which `d` is smaller. -/
@[simp]
theorem descentCheck_eq_true_iff {w r m r' m' : ℕ} (σ τ : Perm (Fin n)) [HasTable w r m σ]
    [HasTable w r' m' τ] (a : Fin n) (f : Fin n → ι) (rep : ι → Fin n) (d : Fin n → ℕ) :
    descentCheck w (HasTable.table σ) (HasTable.table τ) a f rep d = true ↔
      (σ a = a ∧ τ a = a) ∧ ∀ x, x ≠ a → x ≠ rep (f x) →
        (f (σ x) = f x ∧ d (σ x) < d x) ∨ (f (τ x) = f x ∧ d (τ x) < d x) := by
  have : NeZero n := ⟨a.pos.ne'⟩
  simp only [descentCheck, Nat.force_eq, Nat.readField_eq_bitField, HasTable.bitField_table,
    Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, Fin.val_inj]
  refine and_congr_right fun _ ↦ .trans (forall₂_congr fun i hi ↦ ?_) Fin.forall_iff.symm
  obtain ⟨x, rfl⟩ : ∃ x : Fin n, x = i := ⟨⟨i, hi⟩, rfl⟩
  simp only [Fin.ofNat_eq_cast, Fin.cast_val_eq_self, HasTable.bitField_table, Fin.eta]
  tauto

/-- A transitive group `H` of permutations of `Fin n` is primitive if two elements `s` and `t` of
`H` pass `Equiv.Perm.descentCheck` for a base point `a`, labels `f`, representatives `rep` and
depths `d`, and if for every finite set `u` of labels, one more than the number of points other than
`a` with a label in `u` divides `n` only when no point other than `a`, or every point other than
`a`, has its label in `u`. -/
theorem isPreprimitive_of_descentCheck {w r m r' m' : ℕ} {H : Subgroup (Perm (Fin n))}
    [IsPretransitive H (Fin n)] (s t : H)
    [HasTable w r m (s : Perm (Fin n))] [HasTable w r' m' (t : Perm (Fin n))]
    (a : Fin n) (f : Fin n → ι) (rep : ι → Fin n) (d : Fin n → ℕ)
    (h : descentCheck w (HasTable.table (s : Perm (Fin n))) (HasTable.table (t : Perm (Fin n)))
      a f rep d = true)
    (hdvd : ∀ u : Finset ι, (1 + {x | x ≠ a ∧ f x ∈ u}.ncard) ∣ n →
      (∀ x, x ≠ a → f x ∉ u) ∨ ∀ x, x ≠ a → f x ∈ u) :
    IsPreprimitive H (Fin n) := by
  obtain ⟨⟨hs, ht⟩, h⟩ := (descentCheck_eq_true_iff _ _ a f rep d).mp h
  refine .of_forall_exists_smul_lt a f rep d (fun x hx hxr ↦ ?_)
    (by simpa only [Nat.card_fin] using hdvd)
  simp only [mem_stabilizer_iff, Subgroup.smul_def, Equiv.Perm.smul_def]
  exact (h x hx hxr).elim (fun h ↦ ⟨s, hs, h⟩) fun h ↦ ⟨t, ht, h⟩

/-- The criterion `Equiv.Perm.isPreprimitive_of_descentCheck` with the points counted label by
label: there are `c i` points other than `a` with the label `i`, and for every finite set `u` of
labels, one more than the sum of the `c i` over `u` divides `n` only when no point other than `a`,
or every point other than `a`, has its label in `u`. The counting label by label follows
`MulAction.IsPreprimitive.of_forall_mem_orbit_stabilizer_of_ncard_eq`. -/
theorem isPreprimitive_of_descentCheck_of_ncard_eq {w r m r' m' : ℕ} {H : Subgroup (Perm (Fin n))}
    [IsPretransitive H (Fin n)] (s t : H)
    [HasTable w r m (s : Perm (Fin n))] [HasTable w r' m' (t : Perm (Fin n))]
    (a : Fin n) (f : Fin n → ι) (rep : ι → Fin n) (d : Fin n → ℕ) (c : ι → ℕ)
    (h : descentCheck w (HasTable.table (s : Perm (Fin n))) (HasTable.table (t : Perm (Fin n)))
      a f rep d = true)
    (hc : ∀ i, {x | x ≠ a ∧ f x = i}.ncard = c i)
    (hdvd : ∀ u : Finset ι, (1 + ∑ i ∈ u, c i) ∣ n →
      (∀ x, x ≠ a → f x ∉ u) ∨ ∀ x, x ≠ a → f x ∈ u) :
    IsPreprimitive H (Fin n) := by
  refine isPreprimitive_of_descentCheck s t a f rep d h fun u hu ↦ hdvd u ?_
  -- The points other than `a` with a label in `u` are counted label by label.
  have hsum : {x | x ≠ a ∧ f x ∈ u}.ncard = ∑ i ∈ u, c i := by
    have hfib := Set.ncard_inter_preimage_eq_sum_ncard_inter_preimage_singleton f {x | x ≠ a}
      u.finite_toSet fun _ _ ↦ Set.toFinite _
    rw [Finset.finite_toSet_toFinset] at hfib
    exact hfib.trans (Finset.sum_congr rfl fun i _ ↦ hc i)
  rwa [← hsum]

end Equiv.Perm
