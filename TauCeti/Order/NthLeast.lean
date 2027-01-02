/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Defs
import TauCeti.Data.Set.Card
import TauCeti.Order.Northcott.Enumeration

/-!
# The elements of a set in increasing order

For a set `S` in a linear order with an infimum operation, `Set.nthLeast S n` is the `n`-th smallest
element of `S`, counted from `0`. It is defined by `Set.nthLeast S 0 = sInf S` and
`Set.nthLeast S (n + 1) = sInf (S ∩ Ioi (Set.nthLeast S n))`. The definition is meaningful for sets
that are infinite and have finitely many elements below each member, such as the
squares of natural numbers in ℝ.
For such sets, `Set.nthLeast S` is the strictly increasing sequence with range `S`.

## Main definitions

* `Set.nthLeast S n`: the `n`-th smallest element of `S`, counted from `0`.

## Main results

* `Set.nthLeast_zero`, `Set.nthLeast_succ`: the recursion.
* `StrictMono.nthLeast_range`: if `f : ℕ → α` is strictly increasing, then `f n` is the `n`-th
  smallest element of its range.
* `Set.Infinite.nthLeast_mem`, `Set.Infinite.strictMono_nthLeast`, `Set.Infinite.range_nthLeast`:
  for an infinite set `S` with finitely many predecessors per member, the sequence is strictly
  increasing with range `S`.
* `Set.Infinite.ncard_inter_Iio_nthLeast`: exactly `n` elements precede term `n`.
* `Set.Infinite.nthLeast_eq_iff`: membership and rank determine the term.
* `Set.Infinite.tendsto_nthLeast_atTop`: finite ambient lower sections imply convergence to `atTop`.

## References

* The counterpart in B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file
  `DLMFMathlib/Order/Set/NthLeast.lean`, selects the element with `n` smaller elements.
  The two descriptions agree by `Set.Infinite.nthLeast_eq_iff` under the hypotheses above.
-/

public section

open Set Filter

variable {α : Type*}

namespace Set

variable [Preorder α] [InfSet α]

/-- The `n`-th smallest element of a set, counted from `0`: the infimum of the set for `n = 0`, and
then the infimum of the elements larger than the previous one. For a set with at most `n` elements,
or one with infinitely many elements below some member, the value need not lie in the set. -/
noncomputable def nthLeast (S : Set α) : ℕ → α
  | 0 => sInf S
  | n + 1 => sInf (S ∩ Ioi (nthLeast S n))

/-- The initial term is the infimum of the set. -/
theorem nthLeast_zero (S : Set α) : nthLeast S 0 = sInf S := by
  rw [nthLeast]

/-- The next term is the infimum of the elements above the current term. -/
theorem nthLeast_succ (S : Set α) (n : ℕ) :
    nthLeast S (n + 1) = sInf (S ∩ Ioi (nthLeast S n)) := by
  rw [nthLeast]

end Set

/-- The `n`-th smallest element of the range of a strictly increasing sequence `f` is `f n`. -/
theorem StrictMono.nthLeast_range [PartialOrder α] [OrderInfSet α]
    {f : ℕ → α} (hf : StrictMono f) (n : ℕ) :
    nthLeast (range f) n = f n := by
  induction n with
  | zero =>
    rw [nthLeast_zero]
    exact IsGLB.sInf_eq (IsLeast.isGLB
      ⟨mem_range_self 0, forall_mem_range.2 fun k ↦ hf.monotone k.zero_le⟩)
  | succ n ih =>
    rw [nthLeast_succ, ih]
    refine IsGLB.sInf_eq (IsLeast.isGLB ⟨⟨mem_range_self _, hf n.lt_succ_self⟩, ?_⟩)
    rintro _ ⟨⟨k, rfl⟩, hk⟩
    exact hf.monotone (hf.lt_iff_lt.1 hk)

namespace Set.Infinite

variable [LinearOrder α] [OrderInfSet α] {S : Set α} (hinf : S.Infinite)
include hinf

section
variable (hfin : ∀ x ∈ S, (S ∩ Iio x).Finite)
include hfin

/-- Enumerate in the order on the subtype so that only lower sections at members are needed. -/
private theorem strictMono_and_range_nthLeast :
    StrictMono (nthLeast S) ∧ range (nthLeast S) = S := by
  have := hinf.to_subtype
  obtain ⟨u, hu, hm, hr⟩ :=
    (infinite_univ (α := S)).exists_injective_monotone_comp_range_eq_of_finite_sep_le id (by
      intro x
      refine (((hfin x x.property).insert x.val).preimage Subtype.val_injective.injOn).subset
        fun y hy ↦ ?_
      have hle : y.val ≤ x.val := hy.2
      rcases hle.eq_or_lt with h | h
      · exact Or.inl h
      · exact Or.inr ⟨y.property, h⟩)
  let e : ℕ → α := Subtype.val ∘ u
  have he : Function.Injective e := Subtype.val_injective.comp hu
  have hmono : Monotone e := fun _ _ h ↦ hm h
  have hr : range e = S := by
    unfold e
    rw [range_comp, hr, image_univ, Subtype.range_coe]
  have hs := hmono.strictMono_of_injective he
  rw [← hr, show nthLeast (range e) = e from funext hs.nthLeast_range]
  exact ⟨hs, rfl⟩

/-- For an infinite set with finitely many elements below each member,
the enumeration is strictly increasing. -/
theorem strictMono_nthLeast : StrictMono (nthLeast S) :=
  (hinf.strictMono_and_range_nthLeast hfin).1

/-- For an infinite set with finitely many elements below each member,
the enumeration exhausts the set. -/
theorem range_nthLeast : range (nthLeast S) = S :=
  (hinf.strictMono_and_range_nthLeast hfin).2

/-- For an infinite set with finitely many elements below each member,
every term belongs to the set. -/
theorem nthLeast_mem (n : ℕ) : nthLeast S n ∈ S :=
  (hinf.range_nthLeast hfin).subset (mem_range_self n)

/-- For an infinite set with finitely many elements below each member,
exactly `n` members precede the term of index `n`. -/
theorem ncard_inter_Iio_nthLeast (n : ℕ) : (S ∩ Iio (nthLeast S n)).ncard = n := by
  simpa only [inter_def, mem_Iio, id_eq, ncard_empty, zero_add] using
    ncard_sep_lt_eq_ncard_add (f := id)
      finite_empty (empty_subset _) (hinf.nthLeast_mem hfin) (hinf.strictMono_nthLeast hfin)
      (by simp) (fun x hx ↦ Or.inr (by
        obtain ⟨k, rfl⟩ := (hinf.range_nthLeast hfin).symm.subset hx
        exact ⟨k, rfl⟩)) n

/-- For an infinite set with finitely many elements below each member,
membership and the number of smaller elements characterize each term. -/
theorem nthLeast_eq_iff {n : ℕ} {x : α} :
    nthLeast S n = x ↔ x ∈ S ∧ (S ∩ Iio x).ncard = n := by
  constructor
  · rintro rfl
    exact ⟨hinf.nthLeast_mem hfin n, hinf.ncard_inter_Iio_nthLeast hfin n⟩
  · rintro ⟨hx, hn⟩
    obtain ⟨k, rfl⟩ := (hinf.range_nthLeast hfin).symm.subset hx
    rwa [hinf.ncard_inter_Iio_nthLeast hfin, eq_comm,
      ← (hinf.strictMono_nthLeast hfin).injective.eq_iff] at hn

end

/-- For an infinite set with finite lower sections at every ambient point,
the enumeration tends to infinity. -/
theorem tendsto_nthLeast_atTop (hfin : ∀ x, (S ∩ Iio x).Finite) :
    Tendsto (nthLeast S) atTop atTop := by
  have hf := fun x (_ : x ∈ S) ↦ hfin x
  refine TauCeti.tendsto_comp_atTop_of_finite_setOf_le (f := nthLeast S) ?_ Function.injective_id
  intro a
  exact (((hfin a).insert a).preimage (hinf.strictMono_nthLeast hf).injective.injOn).subset
    fun n hn ↦ (le_iff_eq_or_lt.1 hn).imp id fun h ↦ ⟨hinf.nthLeast_mem hf n, h⟩

end Set.Infinite
