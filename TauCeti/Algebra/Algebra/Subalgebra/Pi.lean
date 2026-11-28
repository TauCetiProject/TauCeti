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
is the finite, purely algebraic form of the Stone–Weierstrass theorem. The proof is Lagrange
interpolation: for each `j ≠ i` some affine function of an element of the subalgebra is `1` at
`i` and `0` at `j`, and the product of these is the indicator `Pi.single i 1` of `i`
(`Subalgebra.single_one_mem_of_separatesPoints`). Over an integral domain `R`, the same product
without division produces an element vanishing off `i` and nonzero at `i`
(`Subalgebra.exists_supported_single`); multiplying by such an element acts as the scalar given by
evaluation at `i` (`Subalgebra.mul_eq_smul_of_supported_single`).

## Main results

* `Subalgebra.isUnit_iff_forall_isUnit_apply_of_isIntegral`: an element of a subalgebra of an
  integral product algebra `∀ i, B i` is a unit if and only if all of its coordinates are units.
* `Subalgebra.isUnit_iff_forall_isUnit_apply`: an element of a subalgebra of a finite product
  `∀ i, B i` of finite `O`-algebras is a unit if and only if all of its coordinates are units.
* `Subalgebra.isUnit_iff_isUnit_prod`: product criterion for units in a subalgebra of `ι → B` for
  a finite `O`-algebra `B` (in particular `ι → O`).
* `Subalgebra.exists_supported_single`: a point-separating subalgebra of `ι → R` over an integral
  domain contains, for each `i`, an element vanishing off `i` and nonzero at `i`.
* `Subalgebra.mul_eq_smul_of_supported_single`: multiplication by an element supported at `i`
  is the scalar action of evaluation at `i`.
* `Subalgebra.single_one_mem_of_separatesPoints`: a point-separating subalgebra of `ι → K`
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

section SeparatesPoints

/-- A point-separating subalgebra of `ι → R` over an integral domain `R` with `ι` finite contains,
for each point `i : ι`, an element vanishing off `i` and nonzero at `i`. -/
theorem exists_supported_single {R ι : Type*} [CommRing R] [IsDomain R] [Finite ι]
    {S : Subalgebra R (ι → R)} (h : (S : Set (ι → R)).SeparatesPoints) (i : ι) :
    ∃ b ∈ S, (∀ j ≠ i, b j = 0) ∧ b i ≠ 0 := by
  classical
  have := Fintype.ofFinite ι
  have hfactor : ∀ j : {j : ι // j ≠ i}, ∃ g ∈ S, g j.val = 0 ∧ g i ≠ 0 := by
    intro j
    obtain ⟨f, hf, hji⟩ := h (Ne.symm j.property)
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
theorem mul_eq_smul_of_supported_single {R ι : Type*} [CommSemiring R]
    {S : Subalgebra R (ι → R)} {i : ι} {b : S} (hb : ∀ j ≠ i, (b : ι → R) j = 0) (g : S) :
    b * g = (g : ι → R) i • b := by
  apply Subtype.ext
  funext j
  by_cases hj : j = i
  · subst hj
    simp [mul_comm]
  · simp [hb j hj]

variable {K ι : Type*} [Field K] [Finite ι] {S : Subalgebra K (ι → K)}

/-- A subalgebra of `ι → K` that separates the points of the finite type `ι` contains the
indicator function of each point. -/
theorem single_one_mem_of_separatesPoints [DecidableEq ι]
    (h : (S : Set (ι → K)).SeparatesPoints) (i : ι) : Pi.single i (1 : K) ∈ S := by
  have := Fintype.ofFinite ι
  -- for each `j ≠ i`, a function in `S` that is `1` at `i` and `0` at `j`
  have hfactor : ∀ j, ∃ g ∈ S, g i = 1 ∧ (i ≠ j → g j = 0) := by
    intro j
    by_cases hij : i = j
    · exact ⟨1, S.one_mem, rfl, fun h => absurd hij h⟩
    obtain ⟨f, hf, hfij⟩ := h hij
    refine ⟨(f i - f j)⁻¹ • (f - algebraMap K _ (f j)),
      S.smul_mem (S.sub_mem hf (S.algebraMap_mem _)) _, ?_, fun _ => ?_⟩ <;>
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, smul_eq_mul, sub_self, mul_zero, inv_mul_cancel₀ (sub_ne_zero.mpr hfij)]
  choose g hgS hgi hgj using hfactor
  -- Lagrange interpolation: the indicator of `i` is the product of these functions
  have hprod : Pi.single i 1 = ∏ j, g j := by
    funext k
    rw [Finset.prod_apply]
    by_cases hk : k = i
    · subst hk
      rw [Pi.single_eq_same, eq_comm]
      exact Finset.prod_eq_one fun j _ => hgi j
    · rw [Pi.single_eq_of_ne hk, eq_comm]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (hgj k (Ne.symm hk))
  exact hprod ▸ S.prod_mem fun j _ => hgS j

/-- **Finite Stone–Weierstrass theorem.** A subalgebra of `ι → K` that separates the points of
the finite type `ι` is `⊤`. -/
theorem eq_top_of_separatesPoints (h : (S : Set (ι → K)).SeparatesPoints) : S = ⊤ := by
  classical
  have := Fintype.ofFinite ι
  refine eq_top_iff.mpr fun f _ => ?_
  rw [← Finset.univ_sum_single f]
  refine S.sum_mem fun i _ => ?_
  rw [← mul_one (f i), ← smul_eq_mul, Pi.single_smul']
  exact S.smul_mem (single_one_mem_of_separatesPoints h i) _

end SeparatesPoints

end Subalgebra
