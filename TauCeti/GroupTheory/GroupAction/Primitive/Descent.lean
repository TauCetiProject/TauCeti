/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Primitive
public import TauCeti.GroupTheory.Perm.Table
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
(`MulAction.subset_orbit_closure_of_forall_exists_lt`): a depth is given for each point, and each
point that is not a representative is moved by some element of the stabilizer to a point of the
same set and of smaller depth. For a group of permutations of `Fin n`, two elements of the
stabilizer often suffice for all points. Then the condition is one check on the tables of these two
elements (`Equiv.Perm.descentCheck`), which reads two images for each point, instead of evaluating
a word in the generators for each point.

## Main declarations

* `MulAction.mem_orbit_stabilizer_of_forall_exists_smul_lt`: the inclusions in orbits of a point
  stabilizer from a descent.
* `MulAction.IsPreprimitive.of_forall_exists_smul_lt`: primitivity from a descent in the stabilizer
  of a point.
* `Equiv.Perm.descentCheck`: the check of a descent by two permutations, given by their tables.
* `Equiv.Perm.isPreprimitive_of_descentCheck`: primitivity from this check.
-/

public section

namespace MulAction

variable {G X : Type*} [Group G] [MulAction G X] {ι β : Type*} [LT β] [WellFoundedLT β]

/-- Let the points `x` other than `a` carry labels `f x` with representatives `r (f x)`. If each of
them that is not the representative of its label is moved by some element of the stabilizer of `a`
to a point with the same label at which `d` is smaller, then each of them lies in the orbit of the
representative of its label under the stabilizer of `a`. -/
theorem mem_orbit_stabilizer_of_forall_exists_smul_lt {a : X} {f : X → ι} {r : ι → X} (d : X → β)
    (hd : ∀ x, x ≠ a → x ≠ r (f x) → ∃ g ∈ stabilizer G a, f (g • x) = f x ∧ d (g • x) < d x)
    {x : X} (hx : x ≠ a) : x ∈ orbit (stabilizer G a) (r (f x)) := by
  have h := subset_orbit_closure_of_forall_exists_lt (S := (stabilizer G a : Set G))
    (T := {y | y ≠ a ∧ f y = f x}) (b := r (f x)) d (fun y ⟨hy, hyx⟩ hyr ↦ ?_) ⟨hx, rfl⟩
  · rwa [Subgroup.closure_eq] at h
  obtain ⟨g, hg, hf, hlt⟩ := hd y hy (hyx ▸ hyr)
  exact ⟨g, hg, ⟨fun h ↦ hy (smul_left_cancel g (h.trans hg.symm)), hf.trans hyx⟩, hlt⟩

/-- A transitive action is primitive if the points `x` other than a base point `a` carry labels
`f x` with representatives `r (f x)` such that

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

/-- A transitive group `H` of permutations of `Fin n` is primitive if two elements `s` and `t` of
`H` pass `Equiv.Perm.descentCheck` for a base point `a`, labels `f`, representatives `rep` and
depths `d`, and if for every finite set `u` of labels, one more than the number of points other than
`a` with a label in `u` divides `n` only when no point other than `a`, or every point other than
`a`, has its label in `u`. -/
theorem isPreprimitive_of_descentCheck {w r m : ℕ} {H : Subgroup (Perm (Fin n))}
    [IsPretransitive H (Fin n)] (s t : H)
    [HasTable w r m (s : Perm (Fin n))] [HasTable w r m (t : Perm (Fin n))]
    (a : Fin n) (f : Fin n → ι) (rep : ι → Fin n) (d : Fin n → ℕ)
    (h : descentCheck w (HasTable.table (s : Perm (Fin n))) (HasTable.table (t : Perm (Fin n)))
      a f rep d = true)
    (hdvd : ∀ u : Finset ι, (1 + {x | x ≠ a ∧ f x ∈ u}.ncard) ∣ n →
      (∀ x, x ≠ a → f x ∉ u) ∨ ∀ x, x ≠ a → f x ∈ u) :
    IsPreprimitive H (Fin n) := by
  have : NeZero n := ⟨a.pos.ne'⟩
  simp only [descentCheck, Nat.force_eq, Nat.readField_eq_bitField, HasTable.bitField_table,
    Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq, decide_eq_true_eq,
    List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hs, ht⟩, h⟩ := h
  refine .of_forall_exists_smul_lt a f rep d (fun x hx hxr ↦ ?_)
    (by simpa only [Nat.card_fin] using hdvd)
  have hx' := h x x.isLt
  simp only [Fin.ofNat_eq_cast, Fin.cast_val_eq_self, HasTable.bitField_table, hx, hxr,
    false_or] at hx'
  exact hx'.elim (fun h ↦ ⟨s, Fin.ext hs, h⟩) fun h ↦ ⟨t, Fin.ext ht, h⟩

end Equiv.Perm
