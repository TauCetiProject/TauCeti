/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Ring.Periodic

import Mathlib.Data.Nat.Periodic
import TauCeti.Algebra.BigOperators.Finset.Periodic

/-!
# Periodic sequences and their shift

For an additive group `M`, the sequences `ℕ → M` with a positive period form an additive subgroup
`TauCeti.periodicSequencesAddSubgroup M` of `ℕ → M`, stable under the shift `(σ f) k = f (k + 1)`
(`TauCeti.periodicSequencesAddSubgroup.shift`), whose fixed points are the constant sequences
(`TauCeti.periodicSequencesAddSubgroup.shift_eq_self_iff`). When `M` is an additive commutative
group killed by a positive integer `p` (`∀ x : M, p • x = 0`), `σ - 1` is surjective
(`TauCeti.periodicSequencesAddSubgroup.exists_shift_sub_eq`), giving the exact sequence
`0 → M → periodicSequencesAddSubgroup M →^{σ - 1} periodicSequencesAddSubgroup M → 0` for any
`p`-torsion additive group (and in particular any module killed by `p`).

For a commutative semiring `R`, the same carrier forms an `R`-subalgebra
`TauCeti.periodicSequences R` of `ℕ → R` with shift endomorphism `TauCeti.periodicSequences.shift`;
over a commutative ring `S` with `(p : S) = 0`, surjectivity of `σ - 1`
(`TauCeti.periodicSequences.exists_shift_sub_eq`) follows from the additive-group statement.

## Main definitions

* `TauCeti.periodicSequencesAddSubgroup M`, `TauCeti.periodicSequencesAddSubgroup.shift M`: the
  additive subgroup of periodic sequences `ℕ → M` and its additive shift endomorphism.
* `TauCeti.periodicSequences R`, `TauCeti.periodicSequences.shift R`: the `R`-subalgebra of
  periodic sequences `ℕ → R` and its `R`-algebra shift endomorphism.

## Main results

* `TauCeti.mem_periodicSequencesAddSubgroup_iff`,
  `TauCeti.periodicSequencesAddSubgroup.shift_apply_val`,
  `TauCeti.periodicSequencesAddSubgroup.shift_eq_self_iff`: membership, shift evaluation, and
  fixed-point characterization for `periodicSequencesAddSubgroup M`.
* `TauCeti.periodicSequencesAddSubgroup.exists_shift_sub_eq`: surjectivity of `σ - 1` on
  `periodicSequencesAddSubgroup M` when `[AddCommGroup M]` and `∀ x : M, p • x = 0` (`p > 0`).
* `TauCeti.mem_periodicSequences_iff`, `TauCeti.periodicSequences.shift_apply_val`,
  `TauCeti.periodicSequences.shift_eq_self_iff`, `TauCeti.periodicSequences.exists_shift_sub_eq`:
  the corresponding statements for `periodicSequences R`.

## References

* Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `src/Lib/PadicComparison/ToricTower.lean` (`New.Variety.periodicSeq`,
  `New.Variety.periodicSeq.shift`, `New.Variety.periodicSeq.koszulExact_shift`).
-/

public section

open Finset

namespace TauCeti

section AddSubgroup

variable (M : Type*) [AddGroup M]

/-- The additive subgroup of periodic sequences `ℕ → M`: those with a positive period. -/
def periodicSequencesAddSubgroup : AddSubgroup (ℕ → M) where
  carrier := {f | ∃ n, 0 < n ∧ Function.Periodic f n}
  add_mem' := fun ⟨n, hn, hf⟩ ⟨m, hm, hg⟩ ↦
    ⟨m * n, Nat.mul_pos hm hn, (hf.nat_mul m).add (mul_comm n m ▸ hg.nat_mul n)⟩
  zero_mem' := ⟨1, one_pos, fun _ ↦ rfl⟩
  neg_mem' := fun ⟨n, hn, hf⟩ ↦ ⟨n, hn, hf.comp (- ·)⟩

@[simp]
theorem mem_periodicSequencesAddSubgroup_iff {M : Type*} [AddGroup M] {f : ℕ → M} :
    f ∈ periodicSequencesAddSubgroup M ↔ ∃ n, 0 < n ∧ Function.Periodic f n := Iff.rfl

namespace periodicSequencesAddSubgroup

variable {M}

variable (M) in
/-- The shift `f ↦ (k ↦ f (k + 1))` of periodic sequences, as an additive endomorphism. -/
def shift : periodicSequencesAddSubgroup M →+ periodicSequencesAddSubgroup M :=
  ((AddMonoidHom.pi fun k ↦ Pi.evalAddMonoidHom (fun _ : ℕ ↦ M) (k + 1)).comp
    (periodicSequencesAddSubgroup M).subtype).codRestrict _ fun f ↦ by
      obtain ⟨n, hn, hf⟩ := mem_periodicSequencesAddSubgroup_iff.mp f.property
      exact mem_periodicSequencesAddSubgroup_iff.mpr
        ⟨n, hn, fun k ↦ by simpa [add_right_comm] using hf (k + 1)⟩

@[simp]
theorem shift_apply_val (f : periodicSequencesAddSubgroup M) (k : ℕ) :
    (shift M f).val k = f.val (k + 1) := (rfl)

/-- The shift fixes exactly the constant sequences. -/
theorem shift_eq_self_iff {f : periodicSequencesAddSubgroup M} :
    shift M f = f ↔ ∃ c : M, f.val = Function.const ℕ c := by
  refine ⟨fun h ↦ ⟨f.val 0, funext fun k ↦ ?_⟩, fun ⟨c, hc⟩ ↦ by ext k; simp [hc]⟩
  have h1 : Function.Periodic f.val 1 := fun i ↦ by
    simpa [shift_apply_val] using
      congr_arg (fun g : periodicSequencesAddSubgroup M ↦ g.val i) h
  simpa [Nat.mod_one] using (h1.map_mod_nat k).symm

/-- If `p • x = 0` for every `x : M` for a positive integer `p`, every periodic sequence in
`ℕ → M` is `σ g - g` for a periodic sequence `g`. -/
theorem exists_shift_sub_eq {M : Type*} [AddCommGroup M] {p : ℕ} [NeZero p]
    (hp : ∀ x : M, p • x = 0) (f : periodicSequencesAddSubgroup M) :
    ∃ g : periodicSequencesAddSubgroup M, shift M g - g = f := by
  obtain ⟨n, hn, hf⟩ := mem_periodicSequencesAddSubgroup_iff.mp f.property
  let s (k : ℕ) : M := ∑ i ∈ range k, f.val i
  refine ⟨⟨s, mem_periodicSequencesAddSubgroup_iff.mpr
    ⟨p * n, Nat.mul_pos (NeZero.pos p) hn, fun k ↦ ?_⟩⟩, Subtype.ext (funext fun k ↦ ?_)⟩
  · simp [s, add_comm k, sum_range_mul_add_of_periodic hf p k, hp]
  · simp [s, sum_range_succ]

end periodicSequencesAddSubgroup

end AddSubgroup

section Subalgebra

variable (R : Type*) [CommSemiring R]

/-- The `R`-algebra of periodic sequences `ℕ → R`: those with a positive period. -/
def periodicSequences : Subalgebra R (ℕ → R) where
  carrier := {f | ∃ n, 0 < n ∧ Function.Periodic f n}
  mul_mem' := fun ⟨n, hn, hf⟩ ⟨m, hm, hg⟩ ↦
    ⟨m * n, Nat.mul_pos hm hn, (hf.nat_mul m).mul (mul_comm n m ▸ hg.nat_mul n)⟩
  add_mem' := fun ⟨n, hn, hf⟩ ⟨m, hm, hg⟩ ↦
    ⟨m * n, Nat.mul_pos hm hn, (hf.nat_mul m).add (mul_comm n m ▸ hg.nat_mul n)⟩
  algebraMap_mem' _ := ⟨1, one_pos, fun _ ↦ rfl⟩

@[simp]
theorem mem_periodicSequences_iff {R : Type*} [CommSemiring R] {f : ℕ → R} :
    f ∈ periodicSequences R ↔ ∃ n, 0 < n ∧ Function.Periodic f n := Iff.rfl

namespace periodicSequences

variable {R}

variable (R) in
/-- The shift `f ↦ (k ↦ f (k + 1))` of periodic sequences, as an `R`-algebra endomorphism. -/
def shift : periodicSequences R →ₐ[R] periodicSequences R :=
  ((AlgHom.pi fun k ↦ Pi.evalAlgHom R (fun _ : ℕ ↦ R) (k + 1)).comp
    (periodicSequences R).val).codRestrict _ fun f ↦ by
      obtain ⟨n, hn, hf⟩ := mem_periodicSequences_iff.mp f.property
      exact mem_periodicSequences_iff.mpr
        ⟨n, hn, fun k ↦ by simpa [add_right_comm] using hf (k + 1)⟩

@[simp]
theorem shift_apply_val (f : periodicSequences R) (k : ℕ) :
    (shift R f).val k = f.val (k + 1) := (rfl)

/-- The shift fixes exactly the constant sequences. -/
theorem shift_eq_self_iff {f : periodicSequences R} :
    shift R f = f ↔ ∃ c : R, algebraMap R (periodicSequences R) c = f := by
  refine ⟨fun h ↦ ⟨f.val 0, Subtype.ext (funext fun k ↦ ?_)⟩, fun ⟨c, hc⟩ ↦ by ext k; simp [← hc]⟩
  have h1 : Function.Periodic f.val 1 := fun i ↦ by
    simpa [shift_apply_val] using congr_arg (fun g : periodicSequences R ↦ g.val i) h
  simpa [Nat.mod_one] using h1.map_mod_nat k

/-- If `p = 0` in `S` for a positive integer `p`, every periodic sequence is `σ g - g` for a
periodic sequence `g`. -/
theorem exists_shift_sub_eq {S : Type*} [CommRing S] {p : ℕ} [NeZero p] (hp : (p : S) = 0)
    (f : periodicSequences S) : ∃ g : periodicSequences S, shift S g - g = f := by
  obtain ⟨g, hg⟩ := periodicSequencesAddSubgroup.exists_shift_sub_eq (M := S) (p := p)
    (fun x ↦ by rw [nsmul_eq_mul, hp, zero_mul]) ⟨f.val, f.property⟩
  exact ⟨⟨g.val, g.property⟩, Subtype.ext (congr_arg Subtype.val hg)⟩

end periodicSequences

end Subalgebra

end TauCeti
