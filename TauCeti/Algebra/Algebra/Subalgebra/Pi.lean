/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.RingTheory.Finiteness.Basic
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Subalgebras of product algebras

This file collects structural results about subalgebras of product algebras `∀ i, B i` and `ι → K`.

## Units in subalgebras of finite products

Using `Subalgebra.isUnit_iff_isUnit_val_of_isIntegral` (from
`TauCeti/RingTheory/IntegralClosure/IsIntegral/Basic.lean`), for a family `B : ι → Type*` of
commutative `O`-algebras with `∀ i, B i` integral over `O` and `A : Subalgebra O (∀ i, B i)`,
`y ∈ A` is a unit in `A` if and only if every coordinate `y i` is a unit in `B i`
(`Subalgebra.isUnit_iff_forall_isUnit_apply_of_isIntegral`). When `ι` is finite and each `B i` is
a finite `O`-module, the product `∀ i, B i` is finite and hence integral over `O`, yielding the
finite-product criterion `Subalgebra.isUnit_iff_forall_isUnit_apply` and the homogeneous
finite-product criterion `Subalgebra.isUnit_iff_isUnit_prod`.

## Point-separating subalgebras of a finite product of rings

For a field `K` and a finite type `ι`, a subalgebra of `ι → K` that separates the points of `ι`
(Mathlib's `Set.SeparatesPoints`) is everything (`Subalgebra.eq_top_of_separatesPoints`). This
is the finite, purely algebraic form of the Stone–Weierstrass theorem. Over an integral domain
`R`, the product over `j ≠ i` of differences of elements separating `i` from `j` vanishes off `i`
and is nonzero at `i` (`Subalgebra.exists_support_eq_singleton_of_separates_point`); this only
needs `i` to be separated from the other points. Multiplying by an element vanishing off `i` acts
as the scalar given by evaluation at `i` (`Subalgebra.mul_eq_smul_of_support_subset_singleton`).
Over a
field, normalizing it gives the indicator `Pi.single i 1`
(`Subalgebra.single_one_mem_of_separates_point`).

## Main results

* `Subalgebra.isUnit_iff_forall_isUnit_apply_of_isIntegral`: an element of a subalgebra of an
  integral product algebra `∀ i, B i` is a unit if and only if all of its coordinates are units.
* `Subalgebra.isUnit_iff_forall_isUnit_apply`: an element of a subalgebra of a finite product
  `∀ i, B i` of finite `O`-algebras is a unit if and only if all of its coordinates are units.
* `Subalgebra.isUnit_iff_isUnit_prod`: product criterion for units in a subalgebra of `ι → B` for
  a finite `O`-algebra `B` (in particular `ι → O`).
* `Subalgebra.supportIdeal`: the ideal of elements of a subalgebra of `ι → R` vanishing off a
  set `s`, with `Subalgebra.mem_supportIdeal`, `Subalgebra.supportIdeal_mono`,
  `Subalgebra.supportIdeal_empty`, and `Subalgebra.supportIdeal_univ`.
* `Subalgebra.exists_support_eq_singleton_of_separates_point`: a subalgebra of `ι → R` over an
  integral domain separating `i` from the other points contains an element vanishing off `i` and
  nonzero at `i`.
* `Subalgebra.mul_eq_smul_of_support_subset_singleton`: multiplication by an element vanishing off
  `i` is the scalar action of evaluation at `i`.
* `Subalgebra.single_one_mem_of_separates_point`: a point-separating subalgebra of `ι → K`
  contains every indicator `Pi.single i 1`.
* `Subalgebra.eq_top_of_separatesPoints`: finite Stone–Weierstrass theorem.
-/

public section

namespace Subalgebra

section IsUnit

variable {O : Type*} [CommRing O]

/-- **Units in a subalgebra of an integral product algebra**: if `∀ i, B i` is integral over `O`
and `A : Subalgebra O (∀ i, B i)`, an element `y ∈ A` is a unit in `A` if and only if every
coordinate `y i` is a unit in `B i`. -/
theorem isUnit_iff_forall_isUnit_apply_of_isIntegral {ι : Type*} {B : ι → Type*}
    [∀ i, CommRing (B i)] [∀ i, Algebra O (B i)] [Algebra.IsIntegral O (∀ i, B i)]
    {A : Subalgebra O (∀ i, B i)} {y : A} :
    IsUnit y ↔ ∀ i : ι, IsUnit ((y : ∀ i, B i) i) :=
  isUnit_iff_isUnit_val_of_isIntegral.trans Pi.isUnit_iff

/-- **Units in a subalgebra of a finite product**: for a finite index type `ι`, finite
`O`-algebras `B i`, and a subalgebra `A : Subalgebra O (∀ i, B i)`, an element `y ∈ A` is a unit in
`A` if and only if every coordinate `y i` is a unit in `B i`. -/
theorem isUnit_iff_forall_isUnit_apply [Finite ι] {B : ι → Type*} [∀ i, CommRing (B i)]
    [∀ i, Algebra O (B i)] [∀ i, Module.Finite O (B i)] {A : Subalgebra O (∀ i, B i)} {y : A} :
    IsUnit y ↔ ∀ i : ι, IsUnit ((y : ∀ i, B i) i) := by
  have : Algebra.IsIntegral O (∀ i, B i) := Algebra.IsIntegral.of_finite O (∀ i, B i)
  exact isUnit_iff_forall_isUnit_apply_of_isIntegral

/-- **Product criterion for units in a subalgebra of a finite product**: for a finite index type
`ι`, a finite `O`-algebra `B`, and `A : Subalgebra O (ι → B)`, `y ∈ A` is a unit in `A` if and only
if the product `∏ i, y i` is a unit in `B`. -/
theorem isUnit_iff_isUnit_prod [Fintype ι] {B : Type*} [CommRing B] [Algebra O B]
    [Module.Finite O B] {A : Subalgebra O (ι → B)} {y : A} :
    IsUnit y ↔ IsUnit (∏ i : ι, (y : ι → B) i) := by
  rw [isUnit_iff_forall_isUnit_apply, IsUnit.prod_univ_iff]

end IsUnit

section SupportIdeal

variable {R ι : Type*} [CommSemiring R]

/-- The ideal of elements of a subalgebra `A` of `ι → R` that vanish off the set `s`. -/
def supportIdeal (A : Subalgebra R (ι → R)) (s : Set ι) : Ideal A where
  carrier := {f | ∀ i ∉ s, (f : ι → R) i = 0}
  add_mem' {f g} hf hg i hi := by
    rw [Subalgebra.coe_add, Pi.add_apply, hf i hi, hg i hi, add_zero]
  zero_mem' i _ := by
    rw [Subalgebra.coe_zero, Pi.zero_apply]
  smul_mem' c f hf i hi := by
    rw [smul_eq_mul, Subalgebra.coe_mul, Pi.mul_apply, hf i hi, mul_zero]

variable {A : Subalgebra R (ι → R)}

@[simp]
theorem mem_supportIdeal {s : Set ι} {f : A} :
    f ∈ A.supportIdeal s ↔ ∀ i ∉ s, (f : ι → R) i = 0 :=
  Iff.rfl

theorem coe_supportIdeal (s : Set ι) :
    (A.supportIdeal s : Set A) = {f : A | ∀ i ∉ s, (f : ι → R) i = 0} :=
  Set.ext fun _ ↦ mem_supportIdeal

theorem supportIdeal_mono {s t : Set ι} (h : s ⊆ t) : A.supportIdeal s ≤ A.supportIdeal t :=
  fun _ hf ↦ mem_supportIdeal.mpr fun i hi ↦ mem_supportIdeal.mp hf i fun hs ↦ hi (h hs)

/-- Inserting a point leaves the support ideal unchanged if every element supported on the
enlarged set already vanishes at that point. -/
theorem supportIdeal_insert_eq_of_forall_eval_eq_zero {s : Set ι} {i : ι}
    (h : ∀ f ∈ A.supportIdeal (insert i s), (f : ι → R) i = 0) :
    A.supportIdeal (insert i s) = A.supportIdeal s := by
  refine le_antisymm (fun f hf ↦ mem_supportIdeal.mpr fun j hj ↦ ?_)
    (supportIdeal_mono (Set.subset_insert i s))
  rcases eq_or_ne j i with rfl | hji
  · exact h f hf
  · exact mem_supportIdeal.mp hf j (by simp [hji, hj])

@[simp]
theorem supportIdeal_empty : A.supportIdeal ∅ = ⊥ := by
  ext f
  rw [mem_supportIdeal, Submodule.mem_bot]
  refine ⟨fun hf ↦ Subtype.ext (funext fun i ↦ ?_), ?_⟩
  · rw [Subalgebra.coe_zero, Pi.zero_apply]
    exact hf i (Set.notMem_empty i)
  · rintro rfl i _
    rw [Subalgebra.coe_zero, Pi.zero_apply]

@[simp]
theorem supportIdeal_univ : A.supportIdeal Set.univ = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ mem_supportIdeal.mpr fun i hi ↦ absurd (Set.mem_univ i) hi

end SupportIdeal

section SeparatesPoints

/-- A subalgebra of `ι → R` over an integral domain `R` with `ι` finite that separates `i` from
every other point contains an element vanishing off `i` and nonzero at `i`. This is the singleton
case of `GlobalTheory.CutFam.exists_ne_zero` from Levent Alpöge's Riemann hypothesis
formalization. -/
theorem exists_support_eq_singleton_of_separates_point {R ι : Type*} [CommRing R] [IsDomain R]
    [Finite ι] (S : Subalgebra R (ι → R)) (i : ι) (h : ∀ j ≠ i, ∃ f ∈ S, f i ≠ f j) :
    ∃ b ∈ S, (∀ j ≠ i, b j = 0) ∧ b i ≠ 0 := by
  classical
  have := Fintype.ofFinite ι
  have hfactor : ∀ j : {j : ι // j ≠ i}, ∃ g ∈ S, g j.val = 0 ∧ g i ≠ 0 := by
    intro j
    obtain ⟨f, hf, hji⟩ := h j.val j.property
    refine ⟨f - algebraMap R _ (f j.val), S.sub_mem hf (S.algebraMap_mem _), ?_, ?_⟩
    · simp
    · simpa [sub_ne_zero] using hji
  choose g hgS hgj hgi using hfactor
  refine ⟨∏ j, g j, S.prod_mem fun j _ ↦ hgS j, fun j hj ↦ ?_, ?_⟩
  · rw [Finset.prod_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨j, hj⟩) (hgj ⟨j, hj⟩)
  · rw [Finset.prod_apply]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hgi j

/-- Multiplication by an element of a subalgebra of `ι → R` vanishing off `i` is scalar
multiplication by evaluation at `i`. -/
theorem mul_eq_smul_of_support_subset_singleton {R ι : Type*} [CommSemiring R]
    (S : Subalgebra R (ι → R)) {i : ι} {b : S} (hb : ∀ j ≠ i, (b : ι → R) j = 0) (g : S) :
    b * g = (g : ι → R) i • b := by
  apply Subtype.ext
  funext j
  by_cases hj : j = i
  · subst hj
    simp [mul_comm]
  · simp [hb j hj]

variable {K ι : Type*} [Field K] [Finite ι] {S : Subalgebra K (ι → K)}

/-- A subalgebra of `ι → K`, for a finite type `ι`, that separates `i` from every other point
contains the indicator function of `i`. -/
theorem single_one_mem_of_separates_point [DecidableEq ι] (i : ι)
    (h : ∀ j ≠ i, ∃ f ∈ S, f i ≠ f j) : Pi.single i (1 : K) ∈ S := by
  obtain ⟨b, hb, hzero, hne⟩ := S.exists_support_eq_singleton_of_separates_point i h
  suffices Pi.single i (1 : K) = (b i)⁻¹ • b from this ▸ S.smul_mem hb _
  funext j
  by_cases hj : j = i
  · subst j
    simp [hne]
  · simp [Pi.single_eq_of_ne hj, hzero j hj]

/-- **Finite Stone–Weierstrass theorem.** A subalgebra of `ι → K` that separates the points of
the finite type `ι` is `⊤`. -/
theorem eq_top_of_separatesPoints (h : (S : Set (ι → K)).SeparatesPoints) : S = ⊤ := by
  classical
  have := Fintype.ofFinite ι
  refine eq_top_iff.mpr fun f _ => ?_
  rw [← Finset.univ_sum_single f]
  refine S.sum_mem fun i _ => ?_
  rw [← mul_one (f i), ← smul_eq_mul, Pi.single_smul']
  exact S.smul_mem (single_one_mem_of_separates_point i fun j hj ↦ h (Ne.symm hj)) _

end SeparatesPoints

end Subalgebra
