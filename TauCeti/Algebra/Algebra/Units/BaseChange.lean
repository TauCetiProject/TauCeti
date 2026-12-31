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
import TauCeti.LinearAlgebra.Basis.Mul
import TauCeti.RingTheory.Flat.IsBaseChange
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# Units of a base change modulo scalars

Let `D` be an algebra over a field `K`, let `R` be a commutative `K`-algebra, and let `f : D → A`
make the `R`-algebra `A` the base change of `D`. This file describes the subgroup `Dˣ Rˣ` of `Aˣ`,
of the products of a unit of `D` and a scalar unit over `R`, by equations: a unit `g` of `A` lies in
it exactly when all products of a coordinate of `g` and a coordinate of `g⁻¹`, for a basis of `D`,
lie in `K`. For matrix algebras the description is
`Matrix.GeneralLinearGroup.mem_centerMulRange_iff`. If `D` is finite-dimensional, `R` is a
topological ring in which `K` is closed, and `A` has the `R`-module topology, it follows that
`Dˣ Rˣ` is closed in `Aˣ`: this is `IsBaseChange.isClosed_range_unitsMap_sup_range_algebraMap`, in
`TauCeti/Topology/Algebra/Algebra/Units.lean`.

A homomorphism `ω` on `Rˣ` that is trivial on `Kˣ` defines the homomorphism `d z ↦ ω z` on `Dˣ Rˣ`.
For `K` a number field and `R` its adele ring this is the character under which automorphic forms on
`Dˣ` with central character `ω` transform.

## Main definitions

* `IsBaseChange.unitsMulScalarsCharacter`: the homomorphism `d z ↦ ω z` on `Dˣ Rˣ`.

## Main results

* `IsBaseChange.mem_range_iff_forall_basis_repr`: the elements of a module that come from `V`, in a
  base change of `V` from `K` to `R`, are those with coordinates in `K`.
* `IsBaseChange.mem_range_unitsMap_sup_range_algebraMap_iff`: the equations of `Dˣ Rˣ`.
* `IsBaseChange.exists_unitsMap_algebraMap_eq`: a scalar unit over `R` that comes from `Dˣ` comes
  from `Kˣ`.
* `IsBaseChange.eq_unitsMulScalarsCharacter`: the characterization of `d z ↦ ω z` by its values on
  `Dˣ` and on `Rˣ`.
-/

public section

open Module

namespace IsBaseChange

/-- Let `W` be the base change to `R` of a module `V` over `K`. An element of `W` comes from `V`
exactly when its coordinates, for a basis of `V`, come from `K`. -/
theorem mem_range_iff_forall_basis_repr {K R V W ι : Type*} [CommSemiring K] [CommSemiring R]
    [Algebra K R] [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module K W] [Module R W]
    [IsScalarTower K R W] {ε : V →ₗ[K] W} (hε : IsBaseChange R ε) (b : Basis ι K V) {x : W} :
    x ∈ LinearMap.range ε ↔ ∀ i, (hε.basis b).repr x i ∈ (algebraMap K R).rangeS := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨v, rfl⟩ i
    exact ⟨_, (hε.basis_repr_comp_apply b v i).symm⟩
  · rw [← (hε.basis b).linearCombination_repr x, Finsupp.linearCombination_apply]
    refine sum_mem fun i _ ↦ ?_
    obtain ⟨k, hk⟩ := h i
    simp only [← hk, algebraMap_smul, hε.basis_apply]
    exact (LinearMap.range ε).smul_mem k ⟨b i, rfl⟩

variable {K R D A : Type*} [Field K] [CommRing R] [Algebra K R] [Ring D] [Algebra K D] [Ring A]
  [Algebra R A] [Algebra K A] [IsScalarTower K R A] {f : D →ₐ[K] A}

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
      simp [(hcomm z _).eq, Algebra.smul_def]
    have h₂ : (((Units.map (f : D →* A) u * Units.map (algebraMap R A : R →* A) z)⁻¹ : Aˣ) : A) =
        ((z⁻¹ : Rˣ) : R) • f (u⁻¹ : Dˣ) := by
      simp [← map_inv, Algebra.smul_def]
    refine ⟨b.repr u i * b.repr ↑u⁻¹ j, ?_⟩
    have h₃ (d : D) (k : ι) : (hf.basis b).repr (f d) k = algebraMap K R (b.repr d k) :=
      hf.basis_repr_comp_apply b d k
    simp only [h₁, h₂, map_smul, smul_apply, h₃, smul_eq_mul, map_mul]
    rw [mul_mul_mul_comm, Units.mul_inv, one_mul]
  · cases subsingleton_or_nontrivial A
    · exact Subsingleton.elim 1 g ▸ one_mem _
    have : Nontrivial R := (algebraMap R A).domain_nontrivial
    -- Some product `w` of a coordinate of `g` and a coordinate `t` of `g⁻¹` is a unit.
    obtain ⟨i, j, hij⟩ := (hf.basis b).exists_repr_mul_repr_ne_zero (x := g) (y := ↑g⁻¹) (by simp)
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
    have hinj : Function.Injective f := hf.injective_of_flat
    have hdd : d * d' = 1 := hinj <| by simp [hd, hd', smul_smul]
    have hdd' : d' * d = 1 := hinj <| by simp [hd, hd', smul_smul]
    have hg : g = Units.map (f : D →* A) ⟨d, d', hdd, hdd'⟩ *
        (Units.map (algebraMap R A : R →* A) t)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, (hcomm t g).eq]
      exact Units.ext (by simp [hd, Algebra.smul_def])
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
      simpa using congr(($hd : A))
    rw [← h, hd', map_smul, h, hφ, map_one, smul_eq_mul, mul_one]
  exact ⟨Units.mk0 (φ d) fun h0 ↦ z.ne_zero (by rw [← hφd, h0, map_zero]),
    Units.ext (by simpa using hφd)⟩

section Character

variable [Nontrivial D] {M : Type*} [Group M] (hf : IsBaseChange R f.toLinearMap) (ω : Rˣ →* M)
  (hω : ∀ x : Kˣ, ω (Units.map (algebraMap K R : K →* R) x) = 1)

/-- Let `A` be the base change of `D` to `R`, and let `ω` be a homomorphism on `Rˣ` that is trivial
on `Kˣ`. This is the homomorphism `d z ↦ ω z` on the group `Dˣ Rˣ` of the products of a unit of `D`
and a scalar unit over `R`. -/
noncomputable def unitsMulScalarsCharacter :
    ↥((Units.map (f : D →* A)).range ⊔ (Units.map (algebraMap R A : R →* A)).range) →* M :=
  Subgroup.liftSupRangeOfLeNormalizer _ (Units.map (algebraMap R A : R →* A))
    ((Subgroup.range_unitsMap_algebraMap_le_center R A).trans (Subgroup.center_le_normalizer _)) ω
    fun _ hz ↦ by
      obtain ⟨x, rfl⟩ := hf.exists_unitsMap_algebraMap_eq hz
      exact hω x

/-- The value of the character `d z ↦ ω z`. -/
@[simp]
theorem unitsMulScalarsCharacter_mul (d : Dˣ) (z : Rˣ)
    (h : Units.map (f : D →* A) d * Units.map (algebraMap R A : R →* A) z ∈
      (Units.map (f : D →* A)).range ⊔ (Units.map (algebraMap R A : R →* A)).range) :
    hf.unitsMulScalarsCharacter ω hω ⟨_, h⟩ = ω z :=
  Subgroup.liftSupRangeOfLeNormalizer_mul _ _ _ _ _ (MonoidHom.mem_range.2 ⟨d, rfl⟩) z h

/-- The character `d z ↦ ω z` is trivial on `Dˣ`. -/
@[simp]
theorem unitsMulScalarsCharacter_map (d : Dˣ)
    (h : Units.map (f : D →* A) d ∈
      (Units.map (f : D →* A)).range ⊔ (Units.map (algebraMap R A : R →* A)).range) :
    hf.unitsMulScalarsCharacter ω hω ⟨_, h⟩ = 1 :=
  Subgroup.liftSupRangeOfLeNormalizer_of_mem _ _ _ _ _ (MonoidHom.mem_range.2 ⟨d, rfl⟩) h

/-- The character `d z ↦ ω z` restricts to `ω` on scalars. -/
@[simp]
theorem unitsMulScalarsCharacter_algebraMap (z : Rˣ)
    (h : Units.map (algebraMap R A : R →* A) z ∈
      (Units.map (f : D →* A)).range ⊔ (Units.map (algebraMap R A : R →* A)).range) :
    hf.unitsMulScalarsCharacter ω hω ⟨_, h⟩ = ω z :=
  Subgroup.liftSupRangeOfLeNormalizer_apply _ _ _ _ _ z h

/-- **Uniqueness of the character `d z ↦ ω z`**: it is the only homomorphism on `Dˣ Rˣ` that is
trivial on `Dˣ` and restricts to `ω` on scalars. -/
theorem eq_unitsMulScalarsCharacter
    {φ : ↥((Units.map (f : D →* A)).range ⊔ (Units.map (algebraMap R A : R →* A)).range) →* M}
    (hD : ∀ d, φ ⟨Units.map (f : D →* A) d, Subgroup.mem_sup_left ⟨d, rfl⟩⟩ = 1)
    (hR : ∀ z, φ ⟨Units.map (algebraMap R A : R →* A) z, Subgroup.mem_sup_right ⟨z, rfl⟩⟩ = ω z) :
    φ = hf.unitsMulScalarsCharacter ω hω :=
  Subgroup.eq_liftSupRangeOfLeNormalizer _ _ _ _ _ (by rintro _ ⟨d, rfl⟩; exact hD d) hR

end Character

end IsBaseChange
