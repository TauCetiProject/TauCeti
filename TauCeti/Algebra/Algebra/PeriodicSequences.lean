/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Ring.Periodic

import TauCeti.Algebra.BigOperators.Finset.Periodic

/-!
# The algebra of periodic sequences and its shift

For a commutative semiring `R`, the sequences `ℕ → R` with a positive period form an `R`-subalgebra
`TauCeti.periodicSequences R` of `ℕ → R`, stable under the shift `(σ f) k = f (k + 1)`
(`TauCeti.periodicSequences.shift`). The constant sequences are exactly the fixed points of the
shift (`TauCeti.periodicSequences.shift_eq_self_iff`). If `p` is a positive integer with
`p = 0` in `R`, the map `σ - 1` is onto (`TauCeti.periodicSequences.exists_shift_sub_eq`): a
preimage of `f` is the sequence of partial sums of `f`, which is periodic because over a period
`n` of `f` the partial sums increase by the constant `∑_{i < n} f i`, and over `p n` by
`p ∑_{i < n} f i = 0`.

## Main definitions

* `TauCeti.periodicSequences R`: the `R`-subalgebra of `ℕ → R` of sequences with a positive period.
* `TauCeti.periodicSequences.shift R`: the shift `f ↦ (k ↦ f (k + 1))` as an `R`-algebra
  endomorphism.

## Main results

* `TauCeti.periodicSequences.shift_eq_self_iff`: the shift fixes exactly the constant sequences.
* `TauCeti.periodicSequences.mem_periodicSequences_iff`,
  `TauCeti.periodicSequences.shift_apply_val`: membership in the subalgebra and the values of the
  shift.
* `TauCeti.periodicSequences.exists_shift_sub_eq`: if `p = 0` in `R` for a positive integer `p`,
  every periodic sequence is `σ g - g` for a periodic sequence `g`.

## References

* Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `src/Lib/PadicComparison/ToricTower.lean` (`New.Variety.periodicSeq`,
  `New.Variety.periodicSeq.shift`, `New.Variety.periodicSeq.koszulExact_shift`).
-/

public section

open Finset

namespace TauCeti

variable (R : Type*) [CommSemiring R]

/-- The `R`-algebra of periodic sequences `ℕ → R`: those with a positive period. -/
@[expose] def periodicSequences : Subalgebra R (ℕ → R) where
  carrier := {f | ∃ n, 0 < n ∧ Function.Periodic f n}
  mul_mem' := fun ⟨n, hn, hf⟩ ⟨m, hm, hg⟩ ↦
    ⟨m * n, Nat.mul_pos hm hn, (hf.nat_mul m).mul (mul_comm n m ▸ hg.nat_mul n)⟩
  add_mem' := fun ⟨n, hn, hf⟩ ⟨m, hm, hg⟩ ↦
    ⟨m * n, Nat.mul_pos hm hn, (hf.nat_mul m).add (mul_comm n m ▸ hg.nat_mul n)⟩
  algebraMap_mem' _ := ⟨1, one_pos, fun _ ↦ rfl⟩

namespace periodicSequences

variable {R}

@[simp]
theorem mem_periodicSequences_iff {f : ℕ → R} :
    f ∈ periodicSequences R ↔ ∃ n, 0 < n ∧ Function.Periodic f n := Iff.rfl

variable (R) in
/-- The shift `f ↦ (k ↦ f (k + 1))` of periodic sequences, as an `R`-algebra endomorphism. -/
@[expose] def shift : periodicSequences R →ₐ[R] periodicSequences R :=
  ((AlgHom.pi fun k ↦ Pi.evalAlgHom R (fun _ : ℕ ↦ R) (k + 1)).comp
    (periodicSequences R).val).codRestrict _ fun f ↦ by
      obtain ⟨n, hn, hf⟩ := mem_periodicSequences_iff.mp f.property
      exact mem_periodicSequences_iff.mpr
        ⟨n, hn, fun k ↦ by simpa [add_right_comm] using hf (k + 1)⟩

@[simp]
theorem shift_apply_val (f : periodicSequences R) (k : ℕ) :
    (shift R f).val k = f.val (k + 1) := rfl

/-- The shift fixes exactly the constant sequences. -/
theorem shift_eq_self_iff {f : periodicSequences R} :
    shift R f = f ↔ ∃ c : R, algebraMap R (periodicSequences R) c = f := by
  refine ⟨fun h ↦ ⟨f.val 0, Subtype.ext (funext fun k ↦ ?_)⟩, ?_⟩
  · induction k with
    | zero => rfl
    | succ k ih => exact ih.trans (congr_arg (fun g : periodicSequences R ↦ g.val k) h).symm
  · rintro ⟨c, rfl⟩
    exact Subtype.ext rfl

/-- If `p = 0` in `S` for a positive integer `p`, every periodic sequence is `σ g - g` for a
periodic sequence `g`, namely its sequence of partial sums. -/
theorem exists_shift_sub_eq {S : Type*} [CommRing S] {p : ℕ} [NeZero p] (hp : (p : S) = 0)
    (f : periodicSequences S) : ∃ g : periodicSequences S, shift S g - g = f := by
  obtain ⟨n, hn, hf⟩ := mem_periodicSequences_iff.mp f.property
  let s (k : ℕ) : S := ∑ i ∈ range k, f.val i
  refine ⟨⟨s, mem_periodicSequences_iff.mpr ⟨p * n, Nat.mul_pos (NeZero.pos p) hn, fun k ↦ ?_⟩⟩,
    Subtype.ext (funext fun k ↦ ?_)⟩
  · simp [s, add_comm k, sum_range_mul_add_of_periodic hf p k, hp]
  · simp [s, sum_range_succ]

end periodicSequences

end TauCeti
