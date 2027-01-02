/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.RingTheory.LocalRing.Defs
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
public import TauCeti.GroupTheory.Subgroup.NormalizedJoin
import TauCeti.Algebra.Algebra.Units.Hom
import TauCeti.LinearAlgebra.Basis.BaseChange.Basic
import TauCeti.RingTheory.Flat.IsBaseChange
import Mathlib.LinearAlgebra.Basis.Bilinear
import Mathlib.LinearAlgebra.Unimodular
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Units of a base change modulo scalars

Let `D` be an algebra over a commutative ring `K`, free as a module, let `R` be a commutative
`K`-algebra with `K → R` injective, and let `f : D → A` make the `R`-algebra `A` the base change of
`D`. For `K` a field, every `D` is free and every nonzero `R` is allowed. If `K` is a local ring,
this file describes the subgroup `Dˣ Rˣ` of `Aˣ`, of the products of a unit of `D` and a scalar unit
over `R`, by equations: a unit `g` of `A` lies in it exactly when all products of a coordinate of
`g` and a coordinate of `g⁻¹`, for a basis of `D`, lie in `K`. For matrix algebras the description
is `Matrix.GeneralLinearGroup.mem_centerMulRange_iff`. If moreover `R` is a topological ring in
which `K` is closed, and `A` has the `R`-module topology, it follows that `Dˣ Rˣ` is closed in `Aˣ`:
this is `IsBaseChange.isClosed_range_unitsMap_sup_range_algebraMap`, in
`TauCeti/Topology/Algebra/Algebra/Units.lean`.

A homomorphism `ω` on `Rˣ` that is trivial on `Kˣ` defines the homomorphism `d z ↦ ω z` on `Dˣ Rˣ`.
For `K` a number field and `R` its adele ring this is the character under which automorphic forms on
`Dˣ` with central character `ω` transform.

## Main definitions

* `IsBaseChange.unitsMulScalarsCharacter`: the homomorphism `d z ↦ ω z` on `Dˣ Rˣ`.

## Main results

* `IsBaseChange.mem_range_unitsMap_sup_range_algebraMap_iff`: the equations of `Dˣ Rˣ`.
* `IsBaseChange.exists_unitsMap_algebraMap_eq`: a scalar unit over `R` that comes from `Dˣ` comes
  from `Kˣ`.
* `IsBaseChange.eq_unitsMulScalarsCharacter`: the characterization of `d z ↦ ω z` by its values on
  `Dˣ` and on `Rˣ`.
-/

public section

open Module

namespace IsBaseChange

variable {K R D A : Type*} [CommRing K] [CommRing R] [Algebra K R] [FaithfulSMul K R] [Ring D]
  [Algebra K D] [Ring A] [Algebra R A] [Algebra K A] [IsScalarTower K R A] {f : D →ₐ[K] A}

omit [FaithfulSMul K R] in
/-- For `A` the base change to `R` of a nonzero free algebra `D` over `K`, some linear form `Φ` on
`A` extends a linear form `φ` on `D` with `φ 1 = 1`. -/
private theorem exists_linearMap_apply_eq_algebraMap [Module.Free K D] [Nontrivial D]
    (hf : IsBaseChange R f.toLinearMap) :
    ∃ (φ : D →ₗ[K] K) (Φ : A →ₗ[R] R), φ 1 = 1 ∧ ∀ y, Φ (f y) = algebraMap K R (φ y) := by
  obtain ⟨φ, hφ⟩ := Module.isUnimodular_iff.1 (Module.Free.isUnimodular_one (R := K) (A := D))
  exact ⟨φ, hf.lift ((Algebra.linearMap K R).comp φ), hφ, hf.lift_eq _⟩

section Equations

variable [IsLocalRing K]

/-- Let `A` be the base change of a free algebra `D` over a local ring `K`. If all products of a
coordinate of a unit `g` of `A` and a coordinate of `g⁻¹` come from `K`, then one of them comes from
a unit of `K`. -/
private theorem exists_isUnit_of_repr_mul_repr_eq [Nontrivial D] {ι : Type*}
    (hf : IsBaseChange R f.toLinearMap) (b : Basis ι K D) {g : Aˣ} {w : ι → ι → K}
    (hw : ∀ i j, algebraMap K R (w i j) = (hf.basis b).repr g i * (hf.basis b).repr ↑g⁻¹ j) :
    ∃ i j, IsUnit (w i j) := by
  have : Module.Free K D := .of_basis b
  -- Expand `Φ (g * g⁻¹) = 1` in coordinates, for a linear form `Φ` with `Φ 1 = 1`.
  obtain ⟨φ, Φ, hφ, hΦ⟩ := hf.exists_linearMap_apply_eq_algebraMap
  have hsum := LinearMap.sum_repr_mul_repr_mul (hf.basis b) (hf.basis b)
    (B := (LinearMap.mul R A).compr₂ Φ) (g : A) ↑g⁻¹
  have hΦb (i j : ι) : Φ (hf.basis b i * hf.basis b j) = algebraMap K R (φ (b i * b j)) := by
    rw [← hΦ, map_mul f, hf.basis_apply, hf.basis_apply, AlgHom.toLinearMap_apply,
      AlgHom.toLinearMap_apply]
  simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', Units.mul_inv, hΦb, Finsupp.sum,
    smul_eq_mul, ← mul_assoc, ← hw] at hsum
  rw [← map_one f, hΦ, hφ] at hsum
  simp only [← map_mul, ← map_sum] at hsum
  have h1 := FaithfulSMul.algebraMap_injective K R hsum
  obtain ⟨i, -, hi⟩ := IsLocalRing.exists_of_isUnit_sum (h1 ▸ isUnit_one)
  obtain ⟨j, -, hj⟩ := IsLocalRing.exists_of_isUnit_sum hi
  exact ⟨i, j, isUnit_of_mul_isUnit_left hj⟩

/-- **Units of a base change modulo scalars.** Let `D` be a free algebra over a local ring `K`, for
instance any algebra over a field, let `K → R` be injective, and let `A` be the base change of `D`
to `R`. A unit `g` of `A` is the product of a unit of `D` and a scalar unit exactly when all
products of a coordinate of `g` and a coordinate of `g⁻¹` lie in `K`. -/
theorem mem_range_unitsMap_sup_range_algebraMap_iff {ι : Type*}
    (hf : IsBaseChange R f.toLinearMap) (b : Basis ι K D) {g : Aˣ} :
    g ∈ (Units.map (f : D →* A)).range ⊔ (Units.map (algebraMap R A : R →* A)).range ↔
      ∀ i j, (hf.basis b).repr g i * (hf.basis b).repr ↑g⁻¹ j ∈ (algebraMap K R).range := by
  have hcomm (z : Rˣ) (x : Aˣ) : Commute x (Units.map (algebraMap R A : R →* A) z) :=
    Units.ext (Algebra.commutes (z : R) (x : A)).symm
  refine ⟨fun h i j ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨_, ⟨u, rfl⟩, z, rfl⟩ := Subgroup.mem_sup_range_unitsMap_algebraMap_iff.1 h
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
    have : Nontrivial D := (f : D →+* A).domain_nontrivial
    have : Module.Free K D := .of_basis b
    -- Some product `w` of a coordinate of `g` and a coordinate `t` of `g⁻¹` is a unit of `K`.
    choose w hw using h
    obtain ⟨i, j, hij⟩ := hf.exists_isUnit_of_repr_mul_repr_eq b hw
    obtain ⟨t, ht⟩ : IsUnit ((hf.basis b).repr ↑g⁻¹ j) :=
      isUnit_of_mul_isUnit_right (hw i j ▸ hij.map (algebraMap K R))
    obtain ⟨v, hv⟩ := hij
    -- The elements `t g` and `(t g)⁻¹` have coordinates in `K`.
    obtain ⟨d, hd⟩ : ∃ d, f d = (t : R) • (g : A) :=
      (hf.mem_range_iff_forall_basis_repr b).2 fun k ↦ ⟨w k j, by simp [hw, ht, mul_comm]⟩
    obtain ⟨d', hd'⟩ : ∃ d', f d' = ((t⁻¹ : Rˣ) : R) • ((g⁻¹ : Aˣ) : A) :=
      (hf.mem_range_iff_forall_basis_repr b).2 fun k ↦ by
        refine ⟨↑v⁻¹ * w i k, ?_⟩
        have hv' : algebraMap K R ↑v⁻¹ * algebraMap K R (w i j) = 1 := by
          rw [← hv, ← map_mul, Units.inv_mul, map_one]
        have hwt := hw i j
        rw [← ht] at hwt
        rw [map_smul, smul_apply, smul_eq_mul, map_mul, hw, Units.eq_inv_mul_iff_mul_eq]
        linear_combination (hf.basis b).repr ↑g⁻¹ k * (hv' - algebraMap K R ↑v⁻¹ * hwt)
    have hinj : Function.Injective f := hf.injective_of_flat
    have hdd : d * d' = 1 := hinj <| by simp [hd, hd', smul_smul]
    have hdd' : d' * d = 1 := hinj <| by simp [hd, hd', smul_smul]
    have hg : g = Units.map (f : D →* A) ⟨d, d', hdd, hdd'⟩ *
        (Units.map (algebraMap R A : R →* A) t)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, (hcomm t g).eq]
      exact Units.ext (by simp [hd, Algebra.smul_def])
    rw [hg]
    exact mul_mem (Subgroup.mem_sup_left ⟨_, rfl⟩) (Subgroup.mem_sup_right (inv_mem ⟨t, rfl⟩))

end Equations

section Scalars

variable [Module.Free K D] [Nontrivial D]

/-- Let `D` be a nonzero free algebra over `K`, and let `K → R` be injective. A scalar unit over `R`
that is the image of a unit of `D` is the image of a unit of `K`. -/
theorem exists_unitsMap_algebraMap_eq (hf : IsBaseChange R f.toLinearMap) {z : Rˣ}
    (hz : Units.map (algebraMap R A : R →* A) z ∈ (Units.map (f : D →* A)).range) :
    ∃ x : Kˣ, Units.map (algebraMap K R : K →* R) x = z := by
  obtain ⟨d, hd⟩ := hz
  -- Compare the values of a linear form `Φ` with `Φ 1 = 1`.
  obtain ⟨φ, Φ, hφ, hΦ⟩ := hf.exists_linearMap_apply_eq_algebraMap
  have hφd {y : D} {r : R} (hy : f y = algebraMap R A r) : algebraMap K R (φ y) = r := by
    rw [← hΦ, hy, Algebra.algebraMap_eq_smul_one, ← map_one f, map_smul, hΦ, hφ, map_one,
      smul_eq_mul, mul_one]
  have hd₁ : algebraMap K R (φ d) = z := hφd congr(($hd : A))
  have hd₂ : algebraMap K R (φ ↑d⁻¹) = ↑z⁻¹ := hφd (by simpa using congr((($hd)⁻¹ : Aˣ).val))
  have hdd : φ d * φ ↑d⁻¹ = 1 := FaithfulSMul.algebraMap_injective K R (by simp [hd₁, hd₂])
  exact ⟨Units.mkOfMulEqOne _ _ hdd, Units.ext hd₁⟩

variable {M : Type*} [Group M] (hf : IsBaseChange R f.toLinearMap) (ω : Rˣ →* M)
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
  Subgroup.liftSupRangeOfLeNormalizer_right _ _ _ _ _ z h

/-- **Uniqueness of the character `d z ↦ ω z`**: it is the only homomorphism on `Dˣ Rˣ` that is
trivial on `Dˣ` and restricts to `ω` on scalars. -/
theorem eq_unitsMulScalarsCharacter
    {φ : ↥((Units.map (f : D →* A)).range ⊔ (Units.map (algebraMap R A : R →* A)).range) →* M}
    (hD : ∀ d, φ ⟨Units.map (f : D →* A) d, Subgroup.mem_sup_left ⟨d, rfl⟩⟩ = 1)
    (hR : ∀ z, φ ⟨Units.map (algebraMap R A : R →* A) z, Subgroup.mem_sup_right ⟨z, rfl⟩⟩ = ω z) :
    φ = hf.unitsMulScalarsCharacter ω hω :=
  Subgroup.eq_liftSupRangeOfLeNormalizer _ _ _ _ _ (by rintro _ ⟨d, rfl⟩; exact hD d) hR

end Scalars

end IsBaseChange
