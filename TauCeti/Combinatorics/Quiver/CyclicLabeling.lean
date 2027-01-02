/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Quiver.ConnectedComponent
public import Mathlib.Data.ZMod.Basic

/-!
# Cyclic labelling of a quiver

A labelling by `ZMod m` is cyclic if it increases by one along every arrow.
`Quiver.Path.eq_add_length_of_forall_arrow` propagates this rule along a `Quiver.Path`, and
`Quiver.Path.le_add_length_of_forall_arrow` does the same for a labelling that decreases by at
most one along every arrow.
`Quiver.IsStronglyConnected.existsUnique_cyclicLabeling_iff_dvd_length` characterizes,
for a strongly connected quiver, the moduli `m` admitting a unique cyclic `ZMod m` labelling
vanishing at a base vertex: those dividing every closed path length at that vertex.

The path-length construction is the one used for cyclic classes of irreducible nonnegative
matrices in Brouwer–Haemers, *Spectra of Graphs*, proof of Theorem 2.2.1 (iii).
-/

public section

namespace Quiver

variable {V : Type*} [Quiver V]

/-- If `c` increases by one along each arrow, its value at the end of `p` is its initial
value plus the length of `p`. -/
theorem Path.eq_add_length_of_forall_arrow {R : Type*} [AddMonoidWithOne R]
    {a b : V} (p : Path a b) {c : V → R}
    (hc : ∀ ⦃i j : V⦄, (i ⟶ j) → c j = c i + 1) :
    c b = c a + (p.length : R) := by
  induction p with
  | nil => simp only [Path.length_nil, Nat.cast_zero, add_zero]
  | cons p e ih => rw [hc e, ih, Path.length_cons, Nat.cast_succ, add_assoc]

/-- If `c` decreases by at most one along each arrow, it decreases along `p` by at most the
length of `p`. -/
theorem Path.le_add_length_of_forall_arrow {R : Type*} [AddMonoidWithOne R] [Preorder R]
    [AddRightMono R] {a b : V} (p : Path a b) {c : V → R}
    (hc : ∀ ⦃i j : V⦄, (i ⟶ j) → c i ≤ c j + 1) :
    c a ≤ c b + (p.length : R) := by
  induction p with
  | nil => simp only [Path.length_nil, Nat.cast_zero, add_zero, le_refl]
  | cons p e ih =>
    refine ih.trans ((add_le_add_left (hc e) _).trans_eq ?_)
    rw [add_assoc, Path.length_cons, Nat.add_comm, Nat.cast_add, Nat.cast_one]

/-- In a strongly connected quiver, there is a unique labelling by `ZMod m` that is zero at
`a` and increases by one along each arrow if and only if `m` divides the length of every
closed path at `a`. -/
theorem IsStronglyConnected.existsUnique_cyclicLabeling_iff_dvd_length
    (h : IsStronglyConnected V) (a : V) (m : ℕ) :
    (∃! c : V → ZMod m, c a = 0 ∧ ∀ ⦃i j : V⦄, (i ⟶ j) → c j = c i + 1) ↔
      ∀ p : Path a a, m ∣ p.length := by
  constructor
  · rintro ⟨c, ⟨hzero, harrow⟩, _⟩ p
    have hlength : (p.length : ZMod m) = 0 := by
      simpa only [hzero, zero_add] using (p.eq_add_length_of_forall_arrow harrow).symm
    exact (ZMod.natCast_eq_zero_iff _ _).mp hlength
  · intro hm
    let path (b : V) : Path a b :=
      Classical.choice (IsStronglyConnected.nonempty_path V h a b)
    have hlength {b : V} (p q : Path a b) :
        (p.length : ZMod m) = (q.length : ZMod m) := by
      obtain ⟨r⟩ := IsStronglyConnected.nonempty_path V h b a
      have hclosed (s : Path a b) : (s.length : ZMod m) + (r.length : ZMod m) = 0 := by
        rw [← Nat.cast_add, ← Path.length_comp]
        exact (ZMod.natCast_eq_zero_iff _ _).mpr (hm (s.comp r))
      exact add_right_cancel ((hclosed p).trans (hclosed q).symm)
    let c (b : V) : ZMod m := (path b).length
    refine ⟨c, ⟨?_, ?_⟩, ?_⟩
    · simpa only [Path.length_nil, Nat.cast_zero] using hlength (path a) Path.nil
    · intro i j e
      simpa only [Path.length_cons, Nat.cast_succ] using
        hlength (path j) ((path i).cons e)
    · rintro f ⟨hzero, harrow⟩
      funext b
      simpa only [hzero, zero_add] using (path b).eq_add_length_of_forall_arrow harrow

end Quiver
