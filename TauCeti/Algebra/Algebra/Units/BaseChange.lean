/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
public import TauCeti.GroupTheory.Subgroup.NormalizedJoin
import TauCeti.Algebra.Algebra.Units.Hom
import TauCeti.RingTheory.TensorProduct.IsBaseChange
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Units of a base change modulo scalars

Let `D` be an algebra over a field `K`, let `R` be a commutative `K`-algebra, and let `f : D → A`
make the `R`-algebra `A` the base change of `D`. This file describes the subgroup `Dˣ Rˣ` of `Aˣ`,
of the products of a unit of `D` and a scalar unit over `R`, by equations: a unit `g` of `A` lies in
it exactly when all products of a coordinate of `g` and a coordinate of `g⁻¹`, for a basis of `D`,
lie in `K`. In particular `Dˣ Rˣ` is closed in `Aˣ` whenever `K` is closed in `R`, in any topology
for which the coordinates are continuous. For matrix algebras the description is
`Matrix.GeneralLinearGroup.mem_centerMulRange_iff`.

A homomorphism `ω` on `Rˣ` that is trivial on `Kˣ` defines the homomorphism `d z ↦ ω z` on `Dˣ Rˣ`.
For `K` a number field and `R` its adele ring this is the character under which automorphic forms on
`Dˣ` with central character `ω` transform.

## Main definitions

* `IsBaseChange.unitsMulScalarsCharacter`: the homomorphism `d z ↦ ω z` on `Dˣ Rˣ`.

## Main results

* `IsBaseChange.mem_range_iff_forall_basis_repr`: the elements of `D` are the elements of `A` with
  coordinates in `K`.
* `IsBaseChange.mem_range_unitsMap_sup_range_algebraMap_iff`: the equations of `Dˣ Rˣ`.
* `IsBaseChange.exists_unitsMap_algebraMap_eq`: a scalar unit over `R` that comes from `Dˣ` comes
  from `Kˣ`.
* `IsBaseChange.eq_unitsMulScalarsCharacter`: the characterization of `d z ↦ ω z` by its values on
  `Dˣ` and on `Rˣ`.
-/

public section

open Module

namespace IsBaseChange

variable {K R D A : Type*} [Field K] [CommRing R] [Algebra K R] [Ring D] [Algebra K D] [Ring A]
  [Algebra R A] [Algebra K A] [IsScalarTower K R A] {f : D →ₐ[K] A}

/-- An element of the base change of `D` comes from `D` exactly when its coordinates lie in `K`. -/
theorem mem_range_iff_forall_basis_repr {ι : Type*} (hf : IsBaseChange R f.toLinearMap)
    (b : Basis ι K D) {x : A} :
    x ∈ f.range ↔ ∀ i, (hf.basis b).repr x i ∈ (algebraMap K R).range := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨d, rfl⟩ i
    exact ⟨_, (hf.basis_repr_comp_apply b d i).symm⟩
  · rw [← (hf.basis b).linearCombination_repr x, Finsupp.linearCombination_apply]
    refine sum_mem fun i _ ↦ ?_
    obtain ⟨k, hk⟩ := h i
    simp only [← hk, algebraMap_smul, hf.basis_apply]
    exact f.range.smul_mem ⟨b i, rfl⟩ k

/-- For a unit `g` of a nontrivial algebra, some product of a coordinate of `g` and a coordinate of
`g⁻¹` is nonzero. -/
private theorem exists_repr_mul_repr_inv_ne_zero [Nontrivial A] {ι : Type*} (b : Basis ι R A)
    (g : Aˣ) : ∃ i j, b.repr g i * b.repr ↑g⁻¹ j ≠ 0 := by
  by_contra! h0
  have h1 (i) : b.repr g i • ((g⁻¹ : Aˣ) : A) = 0 :=
    b.repr.map_eq_zero_iff.1 <| Finsupp.ext fun j ↦ by simpa using h0 i j
  refine one_ne_zero (α := A) ?_
  rw [← g.mul_inv]
  nth_rw 1 [← b.linearCombination_repr (g : A)]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [smul_mul_assoc, ← mul_smul_comm, h1, mul_zero]

/-- **Units of a base change modulo scalars.** Let `A` be the base change of `D` to `R`. A unit `g`
of `A` is the product of a unit of `D` and a scalar unit exactly when all products of a coordinate
of `g` and a coordinate of `g⁻¹` lie in `K`. -/
theorem mem_range_unitsMap_sup_range_algebraMap_iff {ι : Type*}
    (hf : IsBaseChange R f.toLinearMap) (b : Basis ι K D) {g : Aˣ} :
    g ∈ (Units.map (f : D →* A)).range ⊔ (Units.map (algebraMap R A : R →* A)).range ↔
      ∀ i j, (hf.basis b).repr g i * (hf.basis b).repr ↑g⁻¹ j ∈ (algebraMap K R).range := by
  have hcomm (z : Rˣ) (x : Aˣ) : Commute x (Units.map (algebraMap R A : R →* A) z) :=
    Units.ext (Algebra.commutes (z : R) (x : A)).symm
  refine ⟨fun h i j ↦ ?_, fun h ↦ ?_⟩
  · have : (Units.map (algebraMap R A : R →* A)).range.Normal :=
      Subgroup.normal_of_le_center (Subgroup.range_unitsMap_algebraMap_le_center R A)
    obtain ⟨_, ⟨u, rfl⟩, _, ⟨z, rfl⟩, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 h
    have h₁ : ((Units.map (f : D →* A) u * Units.map (algebraMap R A : R →* A) z : Aˣ) : A) =
        (z : R) • f u := by
      rw [(hcomm z _).eq, Algebra.smul_def]; rfl
    have h₂ : (((Units.map (f : D →* A) u * Units.map (algebraMap R A : R →* A) z)⁻¹ : Aˣ) : A) =
        ((z⁻¹ : Rˣ) : R) • f (u⁻¹ : Dˣ) := by
      rw [mul_inv_rev, ← map_inv, ← map_inv, Algebra.smul_def]; rfl
    refine ⟨b.repr u i * b.repr ↑u⁻¹ j, ?_⟩
    have h₃ (d : D) (k : ι) : (hf.basis b).repr (f d) k = algebraMap K R (b.repr d k) :=
      hf.basis_repr_comp_apply b d k
    rw [h₁, h₂, map_smul, map_smul, smul_apply, smul_apply, h₃, h₃, smul_eq_mul,
      smul_eq_mul, mul_mul_mul_comm, Units.mul_inv, one_mul, map_mul]
  · cases subsingleton_or_nontrivial A
    · exact Subsingleton.elim 1 g ▸ one_mem _
    have : Nontrivial R := (algebraMap R A).domain_nontrivial
    -- Some product `w` of a coordinate of `g` and a coordinate `t` of `g⁻¹` is a unit.
    obtain ⟨i, j, hij⟩ := exists_repr_mul_repr_inv_ne_zero (hf.basis b) g
    obtain ⟨w, hw⟩ := h i j
    have hw0 : w ≠ 0 := fun h0 ↦ hij (by rw [← hw, h0, map_zero])
    obtain ⟨t, ht⟩ : IsUnit ((hf.basis b).repr ↑g⁻¹ j) :=
      isUnit_of_mul_isUnit_right (hw ▸ (IsUnit.mk0 w hw0).map (algebraMap K R))
    -- The elements `t g` and `(t g)⁻¹` have coordinates in `K`.
    obtain ⟨d, hd⟩ : ∃ d, f d = (t : R) • (g : A) :=
      (hf.mem_range_iff_forall_basis_repr b).2 fun k ↦ by simpa [ht, mul_comm] using h k j
    obtain ⟨d', hd'⟩ : ∃ d', f d' = ((t⁻¹ : Rˣ) : R) • ((g⁻¹ : Aˣ) : A) :=
      (hf.mem_range_iff_forall_basis_repr b).2 fun k ↦ by
        obtain ⟨v, hv⟩ := h i k
        refine ⟨w⁻¹ * v, ?_⟩
        have hw' : algebraMap K R w⁻¹ * algebraMap K R w = 1 := by simp [← map_mul, hw0]
        rw [← ht] at hw
        rw [map_smul, smul_apply, smul_eq_mul, map_mul, hv, Units.eq_inv_mul_iff_mul_eq]
        linear_combination (hf.basis b).repr ↑g⁻¹ k * (hw' - algebraMap K R w⁻¹ * hw)
    have hinj : Function.Injective f := (LinearMap.injective_iff_tensorProduct_mk_injective
      hf.liftBaseChange_injective).2 (Module.Flat.tensorProduct_mk_injective (R := K) (S := R) D)
    have hdd : d * d' = 1 := hinj <| by simp [hd, hd', smul_smul]
    have hdd' : d' * d = 1 := hinj <| by simp [hd, hd', smul_smul]
    have hg : g = Units.map (f : D →* A) ⟨d, d', hdd, hdd'⟩ *
        (Units.map (algebraMap R A : R →* A) t)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, (hcomm t g).eq]
      exact Units.ext (hd.trans (Algebra.smul_def _ _)).symm
    rw [hg]
    exact mul_mem (Subgroup.mem_sup_left ⟨_, rfl⟩) (Subgroup.mem_sup_right (inv_mem ⟨t, rfl⟩))

/-- A scalar unit over `R` that is the image of a unit of `D` is the image of a unit of `K`. -/
theorem exists_unitsMap_algebraMap_eq [Nontrivial D] (hf : IsBaseChange R f.toLinearMap) {z : Rˣ}
    (hz : Units.map (algebraMap R A : R →* A) z ∈ (Units.map (f : D →* A)).range) :
    ∃ x : Kˣ, Units.map (algebraMap K R : K →* R) x = z := by
  cases subsingleton_or_nontrivial R
  · exact ⟨1, Subsingleton.elim _ _⟩
  obtain ⟨d, hd⟩ := hz
  -- Compare the values of the base change of a linear form `φ` with `φ 1 = 1`.
  obtain ⟨φ, hφ⟩ := Projective.exists_dual_eq_one K (one_ne_zero (α := D))
  have h (y : D) : hf.lift ((Algebra.linearMap K R).comp φ) (f y) = algebraMap K R (φ y) :=
    hf.lift_eq _ y
  have hφd : algebraMap K R (φ d) = z := by
    have hd' : f d = (z : R) • f 1 := by
      rw [map_one, ← Algebra.algebraMap_eq_smul_one]
      exact congr(($hd : A))
    rw [← h, hd', map_smul, h, hφ, map_one, smul_eq_mul, mul_one]
  exact ⟨Units.mk0 (φ d) fun h0 ↦ z.ne_zero (by rw [← hφd, h0, map_zero]), Units.ext hφd⟩

section Character

variable [Nontrivial D] {M : Type*} [Group M] (hf : IsBaseChange R f.toLinearMap) (ω : Rˣ →* M)
  (hω : ∀ x : Kˣ, ω (Units.map (algebraMap K R : K →* R) x) = 1)

/-- Let `A` be the base change of `D` to `R`, and let `ω` be a homomorphism on `Rˣ` that is trivial
on `Kˣ`. This is the homomorphism `d z ↦ ω z` on the group `Dˣ Rˣ` of the products of a unit of `D`
and a scalar unit over `R`. -/
noncomputable def unitsMulScalarsCharacter :
    ↥((Units.map (f : D →* A)).range ⊔ (Units.map (algebraMap R A : R →* A)).range) →* M :=
  Subgroup.liftSupRangeOfLeCenter _ (Units.map (algebraMap R A : R →* A))
    (Subgroup.range_unitsMap_algebraMap_le_center R A) ω fun _ hz ↦ by
      obtain ⟨x, rfl⟩ := hf.exists_unitsMap_algebraMap_eq hz
      exact hω x

/-- The value of the character `d z ↦ ω z`. -/
@[simp]
theorem unitsMulScalarsCharacter_mul (d : Dˣ) (z : Rˣ)
    (h : Units.map (f : D →* A) d * Units.map (algebraMap R A : R →* A) z ∈
      (Units.map (f : D →* A)).range ⊔ (Units.map (algebraMap R A : R →* A)).range) :
    hf.unitsMulScalarsCharacter ω hω ⟨_, h⟩ = ω z :=
  Subgroup.liftSupRangeOfLeCenter_mul _ _ _ _ _ (MonoidHom.mem_range.2 ⟨d, rfl⟩) z h

/-- The character `d z ↦ ω z` is trivial on `Dˣ`. -/
@[simp]
theorem unitsMulScalarsCharacter_map (d : Dˣ)
    (h : Units.map (f : D →* A) d ∈
      (Units.map (f : D →* A)).range ⊔ (Units.map (algebraMap R A : R →* A)).range) :
    hf.unitsMulScalarsCharacter ω hω ⟨_, h⟩ = 1 :=
  Subgroup.liftSupRangeOfLeCenter_of_mem _ _ _ _ _ (MonoidHom.mem_range.2 ⟨d, rfl⟩) h

/-- The character `d z ↦ ω z` restricts to `ω` on scalars. -/
@[simp]
theorem unitsMulScalarsCharacter_algebraMap (z : Rˣ)
    (h : Units.map (algebraMap R A : R →* A) z ∈
      (Units.map (f : D →* A)).range ⊔ (Units.map (algebraMap R A : R →* A)).range) :
    hf.unitsMulScalarsCharacter ω hω ⟨_, h⟩ = ω z :=
  Subgroup.liftSupRangeOfLeCenter_apply _ _ _ _ _ z h

/-- **Uniqueness of the character `d z ↦ ω z`**: it is the only homomorphism on `Dˣ Rˣ` that is
trivial on `Dˣ` and restricts to `ω` on scalars. -/
theorem eq_unitsMulScalarsCharacter
    {φ : ↥((Units.map (f : D →* A)).range ⊔ (Units.map (algebraMap R A : R →* A)).range) →* M}
    (hD : ∀ d, φ ⟨Units.map (f : D →* A) d, Subgroup.mem_sup_left ⟨d, rfl⟩⟩ = 1)
    (hR : ∀ z, φ ⟨Units.map (algebraMap R A : R →* A) z, Subgroup.mem_sup_right ⟨z, rfl⟩⟩ = ω z) :
    φ = hf.unitsMulScalarsCharacter ω hω :=
  Subgroup.eq_liftSupRangeOfLeCenter _ _ _ _ _ (by rintro _ ⟨d, rfl⟩; exact hD d) hR

end Character

end IsBaseChange
