/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.AlgebraicCircuit.Basic

/-!
# Extending arithmetic circuits with shared inputs

A circuit can supply the same value to arbitrarily many later gates. To count gates in iterative
computations such as repeated matrix-vector products, we keep track of the old values by inclusion
of ranges. This leaves the positions of the new outputs unspecified and allows repeated outputs.

`TauCeti.Circuit.exists_extend_family` combines constructions that each need access to the old
values. `TauCeti.Circuit.exists_extend_sum_mul` and `TauCeti.Circuit.exists_extend_sub` give the
cost of a sum of products and a difference when the operands are already available.
-/

public section

open MvPolynomial

namespace TauCeti

variable {V R ι : Type*} {s : ℕ}

section CommSemiring

variable [CommSemiring R]

/-- A family of variables and constants can be computed with one input gate per index. -/
theorem computesAll_of_isProjEntry [Fintype ι] {f : ι → MvPolynomial V R}
    (hf : ∀ i, IsProjEntry (f i)) : ComputesAll f (Fintype.card ι) := by
  let e := Fintype.equivFin ι
  have h (k : Fin (Fintype.card ι)) :
      ∃ g : Gate V R k, ∀ l, g.eval l = f (e.symm k) := by
    rcases isProjEntry_iff.mp (hf (e.symm k)) with ⟨v, hv⟩ | ⟨a, ha⟩
    · exact ⟨.var v, fun l ↦ (Gate.eval_var v l).trans hv.symm⟩
    · exact ⟨.const a, fun l ↦ (Gate.eval_const a l).trans ha.symm⟩
  choose c hc using h
  refine computesAll_iff.mpr ⟨c, fun i ↦ ⟨e i, ?_⟩⟩
  rw [Circuit.val_apply, hc, e.symm_apply_apply]

namespace Circuit

/-- If each output can be added with `t` gates to any circuit retaining the values of `c`,
all outputs together cost `t` gates per index. -/
theorem exists_extend_family [Fintype ι] (c : Circuit V R s) (f : ι → MvPolynomial V R) (t : ℕ)
    (hf : ∀ i, ∀ {r} (d : Circuit V R r), Set.range c.val ⊆ Set.range d.val →
      ∃ e : Circuit V R (r + t), Set.range d.val ⊆ Set.range e.val ∧ f i ∈ Set.range e.val) :
    ∃ e : Circuit V R (s + Fintype.card ι * t), Set.range c.val ⊆ Set.range e.val ∧
      ∀ i, f i ∈ Set.range e.val := by
  classical
  suffices ∀ S : Finset ι, ∃ e : Circuit V R (s + S.card * t),
      Set.range c.val ⊆ Set.range e.val ∧ ∀ i ∈ S, f i ∈ Set.range e.val by
    simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty, Nat.zero_mul, Nat.add_zero]
    exact ⟨c, subset_rfl, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨d, hd, hS⟩ := ih
    obtain ⟨e, he, hei⟩ := hf i d hd
    rw [Finset.card_insert_of_notMem hi, Nat.succ_mul, ← add_assoc]
    refine ⟨e, hd.trans he, fun j hj ↦ ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hei
    · exact he (hS j hj)

/-- Accumulate products of available values into an available zero, using one multiplication
and one addition per term. The factors can share gates. -/
theorem exists_extend_sum_mul (c : Circuit V R s) (S : Finset ι) (u v : ι → MvPolynomial V R)
    (hz : 0 ∈ Set.range c.val) (hu : ∀ i ∈ S, u i ∈ Set.range c.val)
    (hv : ∀ i ∈ S, v i ∈ Set.range c.val) :
    ∃ d : Circuit V R (s + S.card * 2), Set.range c.val ⊆ Set.range d.val ∧
      (∑ i ∈ S, u i * v i) ∈ Set.range d.val := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty, Nat.zero_mul, Nat.add_zero, Finset.sum_empty]
    exact ⟨c, subset_rfl, hz⟩
  | @insert i S hi ih =>
    obtain ⟨d, hd, a, ha⟩ := ih (fun j hj ↦ hu j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hv j (Finset.mem_insert_of_mem hj))
    obtain ⟨b, hb⟩ := hd (hu i (Finset.mem_insert_self ..))
    obtain ⟨k, hk⟩ := hd (hv i (Finset.mem_insert_self ..))
    let p := d.snoc (.mul b k)
    rw [Finset.card_insert_of_notMem hi, Nat.succ_mul, ← add_assoc, Finset.sum_insert hi]
    refine ⟨p.snoc (.add (Fin.last _) a.castSucc),
      (hd.trans (d.range_val_subset_range_val_snoc _)).trans
        (p.range_val_subset_range_val_snoc _), Fin.last _, ?_⟩
    simp [p, ha, hb, hk]

end Circuit

end CommSemiring

/-- With both operands available, subtraction costs three gates for `-1`, the product and
the sum. -/
theorem Circuit.exists_extend_sub [CommRing R] (c : Circuit V R s) {x y : MvPolynomial V R}
    (hx : x ∈ Set.range c.val) (hy : y ∈ Set.range c.val) :
    ∃ d : Circuit V R (s + 3), Set.range c.val ⊆ Set.range d.val ∧ x - y ∈ Set.range d.val := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  let a := c.snoc (.const (-1))
  let b := a.snoc (.mul (Fin.last _) j.castSucc)
  refine ⟨b.snoc (.add i.castSucc.castSucc (Fin.last _)),
    ((c.range_val_subset_range_val_snoc _).trans (a.range_val_subset_range_val_snoc _)).trans
      (b.range_val_subset_range_val_snoc _), Fin.last _, ?_⟩
  simp [a, b, sub_eq_add_neg]

end TauCeti
