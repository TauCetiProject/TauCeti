/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.Torsion

import Mathlib.Data.Nat.Periodic
import TauCeti.Algebra.BigOperators.Finset.Periodic

/-!
# Periodic sequences and their shift

For an additive monoid `M`, the sequences `ℕ → M` with a positive period form an additive
submonoid `TauCeti.periodicSequencesAddSubmonoid M` of `ℕ → M`, stable under the shift
`(σ f) k = f (k + 1)` (`TauCeti.periodicSequencesAddSubmonoid.shift`), whose fixed points are the
constant sequences (`TauCeti.periodicSequencesAddSubmonoid.shift_eq_self_iff`). When `M` is a
torsion additive commutative monoid (`IsAddTorsion M`), partial sums of periodic sequences remain
periodic (`TauCeti.periodicSequencesAddSubmonoid.partialSum_mem`).

For an additive group `M`, the same carrier is an additive subgroup
`TauCeti.periodicSequencesAddSubgroup M` with shift endomorphism
`TauCeti.periodicSequencesAddSubgroup.shift M`. When `M` is a torsion additive commutative group
(`IsAddTorsion M`), `σ - 1` is surjective
(`TauCeti.periodicSequencesAddSubgroup.exists_shift_sub_eq`), giving the exact sequence
`0 → M → periodicSequencesAddSubgroup M →^{σ - 1} periodicSequencesAddSubgroup M → 0`.

For a commutative semiring `R` and an `R`-algebra `S`, the same carrier forms an `R`-subalgebra
`TauCeti.periodicSequences R S` of `ℕ → S` with `R`-algebra shift endomorphism
`TauCeti.periodicSequences.shift R S`; when `S` is a ring with torsion underlying additive group
(`IsAddTorsion S`), surjectivity of `σ - 1` (`TauCeti.periodicSequences.exists_shift_sub_eq`)
follows from the additive-group statement.

## Main definitions

* `TauCeti.periodicSequencesAddSubmonoid M`, `TauCeti.periodicSequencesAddSubmonoid.const M`,
  `TauCeti.periodicSequencesAddSubmonoid.shift M`: the additive submonoid of periodic sequences
  `ℕ → M`, its inclusion of constant sequences, and its additive shift endomorphism.
* `TauCeti.periodicSequencesAddSubgroup M`, `TauCeti.periodicSequencesAddSubgroup.const M`,
  `TauCeti.periodicSequencesAddSubgroup.shift M`: the additive subgroup of periodic sequences
  `ℕ → M`, its inclusion of constant sequences, and its additive shift endomorphism.
* `TauCeti.periodicSequences R S`, `TauCeti.periodicSequences.const R S`,
  `TauCeti.periodicSequences.ofFin R S`, `TauCeti.periodicSequences.shift R S`: the
  `R`-subalgebra of periodic sequences `ℕ → S`, its `R`-algebra inclusion of constant sequences,
  the periodic-extension homomorphism from `Fin N → S`, and its `R`-algebra shift endomorphism.

## Main results

* `TauCeti.mem_periodicSequencesAddSubmonoid_iff`,
  `TauCeti.periodicSequencesAddSubmonoid.const_mem`,
  `TauCeti.periodicSequencesAddSubmonoid.const_apply_val`,
  `TauCeti.periodicSequencesAddSubmonoid.const_injective`,
  `TauCeti.periodicSequencesAddSubmonoid.shift_mem`,
  `TauCeti.periodicSequencesAddSubmonoid.shift_apply_val`,
  `TauCeti.periodicSequencesAddSubmonoid.shift_const`,
  `TauCeti.periodicSequencesAddSubmonoid.shift_comp_const`,
  `TauCeti.periodicSequencesAddSubmonoid.shift_eq_self_iff`,
  `TauCeti.periodicSequencesAddSubmonoid.partialSum_mem`: membership, constant-sequence inclusion,
  shift closure, shift evaluation, fixed-point characterization, and periodicity of partial sums
  in a torsion `AddCommMonoid` for `periodicSequencesAddSubmonoid M`.
* `TauCeti.mem_periodicSequencesAddSubgroup_iff`,
  `TauCeti.periodicSequencesAddSubgroup_toAddSubmonoid`,
  `TauCeti.periodicSequencesAddSubgroup.const_mem`,
  `TauCeti.periodicSequencesAddSubgroup.const_apply_val`,
  `TauCeti.periodicSequencesAddSubgroup.const_injective`,
  `TauCeti.periodicSequencesAddSubgroup.shift_apply_val`,
  `TauCeti.periodicSequencesAddSubgroup.shift_val`,
  `TauCeti.periodicSequencesAddSubgroup.shift_const`,
  `TauCeti.periodicSequencesAddSubgroup.shift_comp_const`,
  `TauCeti.periodicSequencesAddSubgroup.shift_eq_self_iff`: the corresponding statements and
  underlying-submonoid bridge for `periodicSequencesAddSubgroup M`.
* `TauCeti.periodicSequencesAddSubgroup.exists_shift_sub_eq`: surjectivity of `σ - 1` on
  `periodicSequencesAddSubgroup M` when `[AddCommGroup M]` and `IsAddTorsion M`.
* `TauCeti.mem_periodicSequences_iff`, `TauCeti.periodicSequences_toAddSubmonoid`,
  `TauCeti.periodicSequences_toSubring_toAddSubgroup`,
  `TauCeti.periodicSequences.const_mem`, `TauCeti.periodicSequences.const_apply_val`,
  `TauCeti.periodicSequences.const_injective`, `TauCeti.periodicSequences.shift_apply_val`,
  `TauCeti.periodicSequences.shift_val`, `TauCeti.periodicSequences.shift_val_eq_addSubgroup`,
  `TauCeti.periodicSequences.shift_const`, `TauCeti.periodicSequences.shift_comp_const`,
  `TauCeti.periodicSequences.shift_eq_self_iff`, `TauCeti.periodicSequences.exists_shift_sub_eq`:
  the corresponding statements and underlying-submonoid / additive-subgroup bridges for
  `periodicSequences R S`.
* `TauCeti.periodicSequences.exists_periodic_factorial`: every element of `periodicSequences R S`
  has a factorial period `n !`.
* `TauCeti.periodicSequences.exists_periodic_of_finite`: every finite family of elements of
  `periodicSequences R S` admits a common positive period.

## References

* Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `src/Lib/PadicComparison/ToricTower.lean` (`New.Variety.periodicSeq`,
  `New.Variety.periodicSeq.shift`, `New.Variety.periodicSeq.koszulExact_shift`).
-/

public section

open Finset

namespace TauCeti

section AddSubmonoid

variable (M : Type*) [AddMonoid M]

/-- The additive submonoid of periodic sequences `ℕ → M`: those with a positive period. -/
def periodicSequencesAddSubmonoid : AddSubmonoid (ℕ → M) where
  carrier := {f | ∃ n, 0 < n ∧ Function.Periodic f n}
  add_mem' := fun ⟨n, hn, hf⟩ ⟨m, hm, hg⟩ ↦
    ⟨m * n, Nat.mul_pos hm hn, (hf.nat_mul m).add (mul_comm n m ▸ hg.nat_mul n)⟩
  zero_mem' := ⟨1, one_pos, fun _ ↦ rfl⟩

@[simp]
theorem mem_periodicSequencesAddSubmonoid_iff {M : Type*} [AddMonoid M] {f : ℕ → M} :
    f ∈ periodicSequencesAddSubmonoid M ↔ ∃ n, 0 < n ∧ Function.Periodic f n := (Iff.rfl)

namespace periodicSequencesAddSubmonoid

variable {M}

/-- Every constant sequence is periodic. -/
theorem const_mem (c : M) : Function.const ℕ c ∈ periodicSequencesAddSubmonoid M :=
  mem_periodicSequencesAddSubmonoid_iff.mpr ⟨1, one_pos, fun _ ↦ rfl⟩

variable (M) in
/-- The inclusion `c ↦ Function.const ℕ c` of constant sequences into
`periodicSequencesAddSubmonoid M`, as an additive monoid homomorphism. -/
def const : M →+ periodicSequencesAddSubmonoid M where
  toFun c := ⟨Function.const ℕ c, const_mem c⟩
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp]
theorem const_apply_val (c : M) : (const M c).val = Function.const ℕ c := (rfl)

/-- The inclusion of constant sequences into `periodicSequencesAddSubmonoid M` is injective. -/
theorem const_injective : Function.Injective (const M) :=
  fun _ _ h ↦ congr_fun (congr_arg Subtype.val h) 0

/-- Shifting a periodic sequence preserves membership in `periodicSequencesAddSubmonoid M`. -/
theorem shift_mem {f : ℕ → M} (hf : f ∈ periodicSequencesAddSubmonoid M) :
    (fun k ↦ f (k + 1)) ∈ periodicSequencesAddSubmonoid M := by
  obtain ⟨n, hn, hf⟩ := mem_periodicSequencesAddSubmonoid_iff.mp hf
  exact mem_periodicSequencesAddSubmonoid_iff.mpr
    ⟨n, hn, fun k ↦ by simpa [add_right_comm] using hf (k + 1)⟩

variable (M) in
/-- The shift `f ↦ (k ↦ f (k + 1))` of periodic sequences, as an additive endomorphism. -/
def shift : periodicSequencesAddSubmonoid M →+ periodicSequencesAddSubmonoid M where
  toFun f := ⟨fun k ↦ f.val (k + 1), shift_mem f.property⟩
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp]
theorem shift_apply_val (f : periodicSequencesAddSubmonoid M) (k : ℕ) :
    (shift M f).val k = f.val (k + 1) := (rfl)

@[simp]
theorem shift_const (c : M) : shift M (const M c) = const M c :=
  Subtype.ext rfl

@[simp]
theorem shift_comp_const : (shift M).comp (const M) = const M :=
  AddMonoidHom.ext shift_const

/-- The shift fixes exactly the constant sequences. -/
theorem shift_eq_self_iff {f : periodicSequencesAddSubmonoid M} :
    shift M f = f ↔ ∃ c : M, f.val = Function.const ℕ c := by
  refine ⟨fun h ↦ ⟨f.val 0, funext fun k ↦ ?_⟩,
    fun ⟨c, hc⟩ ↦ Subtype.ext (funext fun k ↦ by simp [hc])⟩
  have h1 : Function.Periodic f.val 1 := fun i ↦ by
    simpa only [shift_apply_val] using congr_fun (congr_arg Subtype.val h) i
  simpa [Nat.mod_one] using (h1.map_mod_nat k).symm

/-- If `M` is a torsion additive commutative monoid, the partial sums of a periodic sequence
`ℕ → M` form a periodic sequence. -/
theorem partialSum_mem {M : Type*} [AddCommMonoid M] (hM : IsAddTorsion M) {f : ℕ → M}
    (hf : f ∈ periodicSequencesAddSubmonoid M) :
    (fun k ↦ ∑ i ∈ range k, f i) ∈ periodicSequencesAddSubmonoid M := by
  obtain ⟨n, hn, hf⟩ := mem_periodicSequencesAddSubmonoid_iff.mp hf
  let d := addOrderOf (∑ i ∈ range n, f i)
  refine mem_periodicSequencesAddSubmonoid_iff.mpr
    ⟨d * n, Nat.mul_pos (hM _).addOrderOf_pos hn, fun k ↦ ?_⟩
  simp [d, add_comm k, sum_range_mul_add_of_periodic hf d k]

end periodicSequencesAddSubmonoid

end AddSubmonoid

section AddSubgroup

variable (M : Type*) [AddGroup M]

/-- The additive subgroup of periodic sequences `ℕ → M`: those with a positive period. -/
def periodicSequencesAddSubgroup : AddSubgroup (ℕ → M) where
  toAddSubmonoid := periodicSequencesAddSubmonoid M
  neg_mem' := fun ⟨n, hn, hf⟩ ↦ ⟨n, hn, hf.comp (- ·)⟩

@[simp]
theorem mem_periodicSequencesAddSubgroup_iff {M : Type*} [AddGroup M] {f : ℕ → M} :
    f ∈ periodicSequencesAddSubgroup M ↔ ∃ n, 0 < n ∧ Function.Periodic f n := (Iff.rfl)

@[simp]
theorem periodicSequencesAddSubgroup_toAddSubmonoid :
    (periodicSequencesAddSubgroup M).toAddSubmonoid = periodicSequencesAddSubmonoid M := (rfl)

namespace periodicSequencesAddSubgroup

variable {M}

/-- Every constant sequence is periodic. -/
theorem const_mem (c : M) : Function.const ℕ c ∈ periodicSequencesAddSubgroup M :=
  periodicSequencesAddSubmonoid.const_mem c

variable (M) in
/-- The inclusion `c ↦ Function.const ℕ c` of constant sequences into
`periodicSequencesAddSubgroup M`, as an additive group homomorphism. -/
def const : M →+ periodicSequencesAddSubgroup M where
  toFun c := ⟨Function.const ℕ c, const_mem c⟩
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp]
theorem const_apply_val (c : M) : (const M c).val = Function.const ℕ c := (rfl)

/-- The inclusion of constant sequences into `periodicSequencesAddSubgroup M` is injective. -/
theorem const_injective : Function.Injective (const M) :=
  fun _ _ h ↦ congr_fun (congr_arg Subtype.val h) 0

variable (M) in
/-- The shift `f ↦ (k ↦ f (k + 1))` of periodic sequences, as an additive endomorphism. -/
def shift : periodicSequencesAddSubgroup M →+ periodicSequencesAddSubgroup M where
  toFun f := ⟨fun k ↦ f.val (k + 1), periodicSequencesAddSubmonoid.shift_mem f.property⟩
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp]
theorem shift_apply_val (f : periodicSequencesAddSubgroup M) (k : ℕ) :
    (shift M f).val k = f.val (k + 1) := (rfl)

/-- `periodicSequencesAddSubgroup.shift` agrees with `periodicSequencesAddSubmonoid.shift`
on underlying sequences. -/
theorem shift_val (f : periodicSequencesAddSubgroup M) :
    (shift M f).val = (periodicSequencesAddSubmonoid.shift M
      ⟨f.val, mem_periodicSequencesAddSubmonoid_iff.mpr
        (mem_periodicSequencesAddSubgroup_iff.mp f.property)⟩).val := (rfl)

@[simp]
theorem shift_const (c : M) : shift M (const M c) = const M c :=
  Subtype.ext rfl

@[simp]
theorem shift_comp_const : (shift M).comp (const M) = const M :=
  AddMonoidHom.ext shift_const

/-- The shift fixes exactly the constant sequences. -/
theorem shift_eq_self_iff {f : periodicSequencesAddSubgroup M} :
    shift M f = f ↔ ∃ c : M, f.val = Function.const ℕ c := by
  rw [Subtype.ext_iff, shift_val]
  simpa only [Subtype.ext_iff] using
    periodicSequencesAddSubmonoid.shift_eq_self_iff (f := ⟨f.val, f.property⟩)

/-- If `M` is a torsion additive commutative group, every periodic sequence in `ℕ → M` is
`σ g - g` for a periodic sequence `g`. -/
theorem exists_shift_sub_eq {M : Type*} [AddCommGroup M] (hM : IsAddTorsion M)
    (f : periodicSequencesAddSubgroup M) :
    ∃ g : periodicSequencesAddSubgroup M, shift M g - g = f := by
  refine ⟨⟨fun k ↦ ∑ i ∈ range k, f.val i,
    periodicSequencesAddSubmonoid.partialSum_mem hM f.property⟩,
    Subtype.ext (funext fun k ↦ ?_)⟩
  simp [sum_range_succ]

end periodicSequencesAddSubgroup

end AddSubgroup

section Subalgebra

variable (R S : Type*) [CommSemiring R] [Semiring S] [Algebra R S]

/-- The `R`-subalgebra of periodic sequences `ℕ → S`: those with a positive period. -/
def periodicSequences : Subalgebra R (ℕ → S) where
  toAddSubmonoid := periodicSequencesAddSubmonoid S
  mul_mem' := fun ⟨n, hn, hf⟩ ⟨m, hm, hg⟩ ↦
    ⟨m * n, Nat.mul_pos hm hn, (hf.nat_mul m).mul (mul_comm n m ▸ hg.nat_mul n)⟩
  algebraMap_mem' _ := ⟨1, one_pos, fun _ ↦ rfl⟩

@[simp]
theorem mem_periodicSequences_iff {R S : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
    {f : ℕ → S} :
    f ∈ periodicSequences R S ↔ ∃ n, 0 < n ∧ Function.Periodic f n := (Iff.rfl)

@[simp]
theorem periodicSequences_toAddSubmonoid :
    (periodicSequences R S).toAddSubmonoid = periodicSequencesAddSubmonoid S := (rfl)

@[simp]
theorem periodicSequences_toSubring_toAddSubgroup (R S : Type*) [CommRing R] [Ring S]
    [Algebra R S] :
    (periodicSequences R S).toSubring.toAddSubgroup = periodicSequencesAddSubgroup S := (rfl)

namespace periodicSequences

variable {R S}

/-- Every constant sequence is periodic. -/
theorem const_mem (c : S) : Function.const ℕ c ∈ periodicSequences R S :=
  periodicSequencesAddSubmonoid.const_mem c

variable (R S) in
/-- The inclusion `c ↦ Function.const ℕ c` of constant sequences into `periodicSequences R S`,
as an `R`-algebra homomorphism. -/
def const : S →ₐ[R] periodicSequences R S :=
  (Pi.constAlgHom R ℕ S).codRestrict (periodicSequences R S) const_mem

@[simp]
theorem const_apply_val (c : S) : (const R S c).val = Function.const ℕ c := (rfl)

/-- The inclusion of constant sequences into `periodicSequences R S` is injective. -/
theorem const_injective : Function.Injective (const R S) :=
  fun _ _ h ↦ congr_fun (congr_arg Subtype.val h) 0

variable (R S) in
/-- For `N > 0`, the `R`-algebra homomorphism sending a finite tuple `g : Fin N → S` to the
`N`-periodic sequence `k ↦ g (k % N)`. -/
def ofFin (N : ℕ) (hN : 0 < N) : (Fin N → S) →ₐ[R] periodicSequences R S where
  toFun g := ⟨fun k ↦ g ⟨k % N, Nat.mod_lt k hN⟩,
    mem_periodicSequences_iff.mpr ⟨N, hN, fun k ↦ by simp [Nat.add_mod_right]⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp]
theorem ofFin_apply_val (N : ℕ) (hN : 0 < N) (g : Fin N → S) (k : ℕ) :
    (ofFin R S N hN g).val k = g ⟨k % N, Nat.mod_lt k hN⟩ := (rfl)

@[simp]
theorem ofFin_const (N : ℕ) (hN : 0 < N) (c : S) :
    ofFin R S N hN (Function.const (Fin N) c) = const R S c :=
  Subtype.ext (funext fun _ ↦ rfl)

variable (R S) in
/-- The shift `f ↦ (k ↦ f (k + 1))` of periodic sequences, as an `R`-algebra endomorphism. -/
def shift : periodicSequences R S →ₐ[R] periodicSequences R S where
  toFun f := ⟨fun k ↦ f.val (k + 1), periodicSequencesAddSubmonoid.shift_mem f.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp]
theorem shift_apply_val (f : periodicSequences R S) (k : ℕ) :
    (shift R S f).val k = f.val (k + 1) := (rfl)

/-- `periodicSequences.shift` agrees with `periodicSequencesAddSubmonoid.shift`
on underlying sequences. -/
theorem shift_val (f : periodicSequences R S) :
    (shift R S f).val = (periodicSequencesAddSubmonoid.shift S
      ⟨f.val, mem_periodicSequencesAddSubmonoid_iff.mpr
        (mem_periodicSequences_iff.mp f.property)⟩).val := (rfl)

/-- `periodicSequences.shift` agrees with `periodicSequencesAddSubgroup.shift`
on underlying sequences. -/
theorem shift_val_eq_addSubgroup {R S : Type*} [CommSemiring R] [Ring S] [Algebra R S]
    (f : periodicSequences R S) :
    (shift R S f).val = (periodicSequencesAddSubgroup.shift S
      ⟨f.val, mem_periodicSequencesAddSubgroup_iff.mpr
        (mem_periodicSequences_iff.mp f.property)⟩).val := (rfl)

@[simp]
theorem shift_const (c : S) : shift R S (const R S c) = const R S c :=
  Subtype.ext rfl

@[simp]
theorem shift_comp_const : (shift R S).comp (const R S) = const R S :=
  AlgHom.ext shift_const

/-- The shift fixes exactly the constant sequences. -/
theorem shift_eq_self_iff {f : periodicSequences R S} :
    shift R S f = f ↔ ∃ c : S, f.val = Function.const ℕ c := by
  rw [Subtype.ext_iff, shift_val]
  simpa only [Subtype.ext_iff] using
    periodicSequencesAddSubmonoid.shift_eq_self_iff (f := ⟨f.val, f.property⟩)

/-- If `S` has torsion underlying additive group, every periodic sequence is `σ g - g` for a
periodic sequence `g`. -/
theorem exists_shift_sub_eq {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    (hS : IsAddTorsion S) (f : periodicSequences R S) :
    ∃ g : periodicSequences R S, shift R S g - g = f := by
  obtain ⟨g, hg⟩ := periodicSequencesAddSubgroup.exists_shift_sub_eq hS ⟨f.val, f.property⟩
  refine ⟨⟨g.val, g.property⟩, Subtype.ext ?_⟩
  simpa only [Subalgebra.coe_sub, AddSubgroup.coe_sub, shift_val_eq_addSubgroup] using
    congr_arg Subtype.val hg

open scoped Nat in
/-- Every element of `periodicSequences R S` has a factorial period `n !`. -/
theorem exists_periodic_factorial (y : periodicSequences R S) :
    ∃ n : ℕ, Function.Periodic y.val n ! := by
  obtain ⟨n, hn, hper⟩ := mem_periodicSequences_iff.mp y.property
  obtain ⟨c, hc⟩ := Nat.dvd_factorial hn le_rfl
  exact ⟨n, by rw [hc, mul_comm]; exact hper.nat_mul c⟩

/-- Every finite family of elements of `periodicSequences R S` admits a common positive period. -/
theorem exists_periodic_of_finite {ι : Sort*} [Finite ι] (w : ι → periodicSequences R S) :
    ∃ N : ℕ, 0 < N ∧ ∀ i : ι, Function.Periodic (w i).val N := by
  classical
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  choose n hn_pos hper using fun i ↦ mem_periodicSequences_iff.mp (w i).property
  refine ⟨∏ j : Fin m, n (e.symm j), Finset.prod_pos fun j _ ↦ hn_pos (e.symm j), fun i ↦ ?_⟩
  obtain ⟨c, hc⟩ :=
    Finset.dvd_prod_of_mem (fun j : Fin m ↦ n (e.symm j)) (Finset.mem_univ (e i))
  rw [hc, e.symm_apply_apply, mul_comm]
  exact (hper i).nat_mul c

end periodicSequences

end Subalgebra

end TauCeti
