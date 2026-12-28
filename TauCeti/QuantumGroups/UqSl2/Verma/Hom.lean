/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.Verma.Submodule

import Mathlib.Tactic
import TauCeti.Algebra.Module.LinearMap.UnitSMul
import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis

/-!
# Homomorphisms between generic Verma modules of `U_q(sl₂)`

At generic `q` and nonzero target weight `μ`, a nonzero map `M(ν) → M(μ)` exists
precisely when `ν = μ`, or `μ = ε q^n` and `ν = ε q^(-n-2)` for a sign `ε` and `n ≥ 0`.
In the latter case every nonzero map embeds the source onto the unique proper nonzero submodule.
The scalar coordinate is the coefficient of the singular vector in the highest-vector image.
The inverse scales the existing `singularMap` by the input coordinate, with the normalized
embedding at coordinate `1`.

## Main definitions and results

* `homCoordinateEquiv`, `signedHomCoordinateEquiv` and `endomorphismCoordinateEquiv`
  give the canonical scalar coordinates in the singular, signed and equal-weight cases.
* `exists_nonzero_hom_iff_and_disjoint` gives the nonzero-map criterion and disjointness.
* `hom_injective_and_exists_range`, `range_hom_of_source_eq` and `range_signed_hom`
  give injectivity, the exact image and the maximal proper image in the signed case.
* `existsUnique_hom_eq_smul_singularMap`, `existsUnique_signed_hom_eq_smul` and
  `existsUnique_endomorphism_eq_smul_id` give the unique scalar representations.
* `isomorphism_iff_and_finrank_hom` gives the isomorphism criterion, dimension one in
  the linked cases, and both the zero-map and dimension-zero conclusions otherwise.

## References

* J. C. Jantzen, *Lectures on Quantum Groups*, GSM 6, AMS, 1996, Section 2.4 and
  Proposition 2.5, printed pages 19–20.
-/

public noncomputable section

namespace TauCeti.UqSl2.VermaModule

open Submodule

variable {q ν μ : ℂ}

private theorem target_weight_ne_zero_of_hom_ne_zero
    {φ : VermaModule q ν →ₗ[UqSl2 q] VermaModule q μ} (hφ : φ ≠ 0) : μ ≠ 0 := by
  intro h
  subst μ
  exact φ.verma_vec_zero_ne_zero hφ (zero_weight_eq_zero _)

private theorem existsUnique_eq_smul_symm_one {V : Type*} [AddCommGroup V] [Module ℂ V]
    (g : V ≃ₗ[ℂ] ℂ) (x : V) : ∃! c : ℂ, x = c • g.symm 1 := by
  have normalize (c : ℂ) : c • g.symm 1 = g.symm c := by
    rw [← g.symm.map_smul, smul_eq_mul, mul_one]
  simpa only [normalize, eq_comm] using g.symm.bijective.existsUnique x

/-- At a generic parameter, every nonzero highest-vector image lies on a single basis line. -/
theorem exists_hom_vec_zero_eq_smul (hq : IsGenericQuantumParameter q)
    {φ : VermaModule q ν →ₗ[UqSl2 q] VermaModule q μ} (hφ : φ ≠ 0) :
    ∃ n : ℕ, ∃ c : ℂ, c ≠ 0 ∧ (q⁻¹ ^ 2) ^ n * μ = ν ∧
      φ (vec q ν 0) = c • vec q μ n ∧ e q • vec q μ n = 0 := by
  have hμ := target_weight_ne_zero_of_hom_ne_zero hφ
  obtain ⟨n, hn, hmem⟩ := (basis hq.ne_zero hμ).exists_apply_eq_and_mem_span_singleton
    (f := Algebra.lsmul ℂ ℂ (VermaModule q μ) (k q))
    (a := fun n => (q⁻¹ ^ 2) ^ n * μ) (fun n => by simp)
    ((hq.inv.pow two_pos).pow_mul_injective hμ) (φ.verma_vec_zero_ne_zero hφ)
    (by simpa using mem_weightSpace_iff.mp φ.verma_vec_zero_mem_weightSpace)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hc0 : c ≠ 0 := by
    intro h
    exact φ.verma_vec_zero_ne_zero hφ (by simpa [h] using hc.symm)
  refine ⟨n, c, hc0, hn, ?_, ?_⟩
  · simpa using hc.symm
  · have he := φ.e_smul_verma_vec_zero
    rw [hc.symm, smul_comm, smul_eq_zero] at he
    simpa using he.resolve_left hc0

/-- The image of the highest vector has its unique scalar coordinate at its source weight. -/
theorem hom_vec_zero_eq_coordinate_smul (hq : IsGenericQuantumParameter q) (hμ : μ ≠ 0)
    {n : ℕ} (hν : ν = (q⁻¹ ^ 2) ^ n * μ)
    (φ : VermaModule q ν →ₗ[UqSl2 q] VermaModule q μ) :
    φ (vec q ν 0) = (basis hq.ne_zero hμ).repr (φ (vec q ν 0)) n • vec q μ n := by
  subst ν
  classical
  rw [← coe_basis hq.ne_zero hμ]
  apply (basis hq.ne_zero hμ).eq_smul_of_repr_support_subset_singleton
  intro i hi
  apply Finset.mem_singleton.mpr
  by_contra hin
  have hw := φ.verma_vec_zero_mem_weightSpace
  rw [weightSpace_def] at hw
  have hz := ((basis hq.ne_zero hμ).mem_eigenspace_iff_of_apply_eq_smul
    (f := Algebra.lsmul ℂ ℂ (VermaModule q μ) (k q))
    (a := fun i => (q⁻¹ ^ 2) ^ i * μ) (fun i => by simp)).mp hw i
    (((hq.inv.pow two_pos).pow_mul_injective hμ).ne hin)
  exact Finsupp.mem_support_iff.mp hi hz

/-- Every map with a singular source weight is its canonical coordinate times `singularMap`. -/
theorem hom_eq_coordinate_smul_singularMap (hq : IsGenericQuantumParameter q) (hμ : μ ≠ 0)
    {n : ℕ} (he : e q • vec q μ n = 0)
    (φ : VermaModule q ((q⁻¹ ^ 2) ^ n * μ) →ₗ[UqSl2 q] VermaModule q μ) :
    φ = (basis hq.ne_zero hμ).repr (φ (vec q _ 0)) n • singularMap he := by
  apply hom_ext
  simpa using hom_vec_zero_eq_coordinate_smul hq hμ rfl φ

/-- Canonical scalar coordinates for homomorphisms at a singular source weight. -/
def homCoordinateEquiv (hq : IsGenericQuantumParameter q) (hμ : μ ≠ 0)
    {n : ℕ} (he : e q • vec q μ n = 0) :
    (VermaModule q ((q⁻¹ ^ 2) ^ n * μ) →ₗ[UqSl2 q] VermaModule q μ) ≃ₗ[ℂ] ℂ where
  toFun φ := (basis hq.ne_zero hμ).repr (φ (vec q _ 0)) n
  invFun c := c • singularMap he
  left_inv φ := (hom_eq_coordinate_smul_singularMap hq hμ he φ).symm
  right_inv c := by
    simp only [LinearMap.smul_apply, singularMap_vec, zero_add]
    rw [← coe_basis hq.ne_zero hμ, map_smul, smul_apply, Module.Basis.repr_self]
    simp
  map_add' φ ψ := by simp
  map_smul' c φ := by
    simp only [LinearMap.smul_apply, map_smul, smul_apply, smul_eq_mul, RingHom.id_apply]

/-- The coordinate is the singular-vector coefficient in the image of the highest vector. -/
@[simp]
theorem homCoordinateEquiv_apply (hq : IsGenericQuantumParameter q) (hμ : μ ≠ 0)
    {n : ℕ} (he : e q • vec q μ n = 0)
    (φ : VermaModule q ((q⁻¹ ^ 2) ^ n * μ) →ₗ[UqSl2 q] VermaModule q μ) :
    homCoordinateEquiv hq hμ he φ = (basis hq.ne_zero hμ).repr (φ (vec q _ 0)) n := by rfl

/-- The inverse scales the singular map by the input coordinate, recovering it at `1`. -/
@[simp]
theorem homCoordinateEquiv_symm_apply (hq : IsGenericQuantumParameter q) (hμ : μ ≠ 0)
    {n : ℕ} (he : e q • vec q μ n = 0) (c : ℂ) :
    (homCoordinateEquiv hq hμ he).symm c = c • singularMap he := by rfl

/-- At a singular source weight, every map has a unique coefficient of `singularMap`. -/
theorem existsUnique_hom_eq_smul_singularMap (hq : IsGenericQuantumParameter q) (hμ : μ ≠ 0)
    {n : ℕ} (he : e q • vec q μ n = 0)
    (φ : VermaModule q ((q⁻¹ ^ 2) ^ n * μ) →ₗ[UqSl2 q] VermaModule q μ) :
    ∃! c : ℂ, φ = c • singularMap he := by
  simpa only [homCoordinateEquiv_symm_apply, one_smul] using
    existsUnique_eq_smul_symm_one (homCoordinateEquiv hq hμ he) φ

/-- Every nonzero homomorphism is injective with a singular-vector submodule as its exact image. -/
theorem hom_injective_and_exists_range (hq : IsGenericQuantumParameter q)
    {φ : VermaModule q ν →ₗ[UqSl2 q] VermaModule q μ} (hφ : φ ≠ 0) :
    Function.Injective φ ∧ ∃ n : ℕ, ν = (q⁻¹ ^ 2) ^ n * μ ∧ e q • vec q μ n = 0 ∧
      LinearMap.range φ = span (UqSl2 q) {vec q μ n} := by
  have hμ := target_weight_ne_zero_of_hom_ne_zero hφ
  obtain ⟨n, c, hc, hn, hx, he⟩ := exists_hom_vec_zero_eq_smul hq hφ
  subst ν
  have h : φ = c • singularMap he := hom_ext (by simpa using hx)
  refine ⟨?_, n, rfl, he, ?_⟩
  · rw [h]
    exact (smul_right_injective (VermaModule q μ) hc).comp
      (singularMap_injective he hq.ne_zero hμ)
  · rw [h, LinearMap.range_smul_of_isUnit _ hc.isUnit, range_singularMap]

/-- **The Verma Hom classification**: the equal and negative linked cases are disjoint. -/
theorem exists_nonzero_hom_iff_and_disjoint (hq : IsGenericQuantumParameter q) (hμ : μ ≠ 0) :
    ((∃ φ : VermaModule q ν →ₗ[UqSl2 q] VermaModule q μ, φ ≠ 0) ↔
      ν = μ ∨ ∃ ε : ℤˣ, ∃ n : ℕ, μ = ε * q ^ n ∧ ν = ε * (q⁻¹) ^ (n + 2)) ∧
      (∀ ε : ℤˣ, ∀ n : ℕ, μ = ε * q ^ n → ν = ε * (q⁻¹) ^ (n + 2) → ν ≠ μ) := by
  constructor
  · constructor
    · rintro ⟨φ, hφ⟩
      obtain ⟨n, _, _, hn, _, he⟩ := exists_hom_vec_zero_eq_smul hq hφ
      subst ν
      rcases n with _ | n
      · exact .inl (by simp)
      · have hs := (e_smul_vec_succ_eq_zero_iff hq.ne_zero hμ n
          (hq.pow_ne_one (by omega))).mp he
        rw [Nat.mul_comm 2 n, pow_mul] at hs
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
        · refine .inr ⟨1, n, ?_, ?_⟩
          · simpa using h
          · simpa [h] using Complex.inv_sq_pow_succ_mul_signed_pow q 1 n
        · refine .inr ⟨-1, n, ?_, ?_⟩
          · simpa using h
          · simpa [h] using Complex.inv_sq_pow_succ_mul_signed_pow q (-1) n
    · rintro (rfl | ⟨ε, n, rfl, rfl⟩)
      · refine ⟨LinearMap.id, ?_⟩
        intro h
        exact vec_ne_zero hq.ne_zero hμ 0
          (by simpa using congrArg (fun f => f (vec q ν 0)) h)
      · have hν := Complex.inv_sq_pow_succ_mul_signed_pow q ε n
        generalize hv : (ε * (q⁻¹) ^ (n + 2) : ℂ) = ν
        have hw : ν = (q⁻¹ ^ 2) ^ (n + 1) * (ε * q ^ n) := hv.symm.trans hν.symm
        clear hv
        subst ν
        refine ⟨singularMap e_smul_vec_succ_eq_zero, ?_⟩
        intro h
        exact vec_ne_zero hq.ne_zero hμ (n + 1)
          (by simpa using congrArg (fun f => f (vec q _ 0)) h)
  · rintro ε n rfl rfl
    exact signed_linked_weights_ne hq ε n

/-- A singular-weight Hom space has complex dimension one. -/
theorem finrank_hom_singular_weight (hq : IsGenericQuantumParameter q) (hμ : μ ≠ 0)
    {n : ℕ} (he : e q • vec q μ n = 0) :
    Module.finrank ℂ (VermaModule q ((q⁻¹ ^ 2) ^ n * μ) →ₗ[UqSl2 q] VermaModule q μ) = 1 := by
  simpa using (homCoordinateEquiv hq hμ he).finrank_eq

/-- Canonical scalar coordinates for a source weight identified with a singular-vector weight. -/
def homCoordinateEquivOfEq (hq : IsGenericQuantumParameter q) (hμ : μ ≠ 0)
    {n : ℕ} (hν : ν = (q⁻¹ ^ 2) ^ n * μ) (he : e q • vec q μ n = 0) :
    (VermaModule q ν →ₗ[UqSl2 q] VermaModule q μ) ≃ₗ[ℂ] ℂ := by
  subst ν
  exact homCoordinateEquiv hq hμ he

/-- The coefficient formula remains valid for an explicitly identified source weight. -/
@[simp]
theorem homCoordinateEquivOfEq_apply (hq : IsGenericQuantumParameter q) (hμ : μ ≠ 0)
    {n : ℕ} (hν : ν = (q⁻¹ ^ 2) ^ n * μ) (he : e q • vec q μ n = 0)
    (φ : VermaModule q ν →ₗ[UqSl2 q] VermaModule q μ) :
    homCoordinateEquivOfEq hq hμ hν he φ = (basis hq.ne_zero hμ).repr (φ (vec q ν 0)) n := by
  subst ν
  simp [homCoordinateEquivOfEq]

/-- The inverse sends the source highest vector to `c` times the target singular vector. -/
@[simp]
theorem homCoordinateEquivOfEq_symm_vec_zero (hq : IsGenericQuantumParameter q) (hμ : μ ≠ 0)
    {n : ℕ} (hν : ν = (q⁻¹ ^ 2) ^ n * μ) (he : e q • vec q μ n = 0) (c : ℂ) :
    (homCoordinateEquivOfEq hq hμ hν he).symm c (vec q ν 0) = c • vec q μ n := by
  subst ν
  simp [homCoordinateEquivOfEq]

/-- Canonical coordinates in the negative linked case, with the source and target explicit. -/
def signedHomCoordinateEquiv (hq : IsGenericQuantumParameter q) (ε : ℤˣ) (n : ℕ) :
    (VermaModule q (ε * (q⁻¹) ^ (n + 2)) →ₗ[UqSl2 q]
      VermaModule q (ε * q ^ n)) ≃ₗ[ℂ] ℂ :=
  homCoordinateEquivOfEq hq (by simp [hq.ne_zero])
    (Complex.inv_sq_pow_succ_mul_signed_pow q ε n).symm e_smul_vec_succ_eq_zero

/-- The signed coordinate is the coefficient at index `n + 1` in the highest-vector image. -/
@[simp]
theorem signedHomCoordinateEquiv_apply (hq : IsGenericQuantumParameter q) (ε : ℤˣ) (n : ℕ)
    (φ : VermaModule q (ε * (q⁻¹) ^ (n + 2)) →ₗ[UqSl2 q] VermaModule q (ε * q ^ n)) :
    signedHomCoordinateEquiv hq ε n φ =
      (basis hq.ne_zero (by simp [hq.ne_zero])).repr (φ (vec q _ 0)) (n + 1) := by
  simp only [signedHomCoordinateEquiv, homCoordinateEquivOfEq_apply]

/-- The signed inverse sends the highest vector to `c • vₙ₊₁`. At `c = 1` this is the
normalized singular embedding. -/
@[simp]
theorem signedHomCoordinateEquiv_symm_vec_zero (hq : IsGenericQuantumParameter q)
    (ε : ℤˣ) (n : ℕ) (c : ℂ) :
    (signedHomCoordinateEquiv hq ε n).symm c (vec q _ 0) =
      c • vec q (ε * q ^ n) (n + 1) := by
  exact homCoordinateEquivOfEq_symm_vec_zero _ _ _ _ _

/-- Every map in the negative linked case is a unique scalar multiple of the normalized map. -/
theorem existsUnique_signed_hom_eq_smul (hq : IsGenericQuantumParameter q) (ε : ℤˣ) (n : ℕ)
    (φ : VermaModule q (ε * (q⁻¹) ^ (n + 2)) →ₗ[UqSl2 q] VermaModule q (ε * q ^ n)) :
    ∃! c : ℂ, φ = c • (signedHomCoordinateEquiv hq ε n).symm 1 := by
  exact existsUnique_eq_smul_symm_one (signedHomCoordinateEquiv hq ε n) φ

/-- A nonzero map at a specified singular source weight has precisely the singular-map image. -/
theorem range_hom_of_source_eq (hq : IsGenericQuantumParameter q) {n : ℕ}
    (hν : ν = (q⁻¹ ^ 2) ^ n * μ)
    {φ : VermaModule q ν →ₗ[UqSl2 q] VermaModule q μ} (hφ : φ ≠ 0) :
    LinearMap.range φ = span (UqSl2 q) {vec q μ n} := by
  have hμ := target_weight_ne_zero_of_hom_ne_zero hφ
  obtain ⟨m, hm, _, hr⟩ := (hom_injective_and_exists_range hq hφ).2
  have hmn := ((hq.inv.pow two_pos).pow_mul_injective hμ) (hm.symm.trans hν)
  simpa [hmn] using hr

/-- The image in the negative linked case is the maximal proper submodule spanned by
the singular vector. For uniqueness see `eq_bot_or_eq_span_singleton_vec_succ_or_eq_top`. -/
theorem range_signed_hom (hq : IsGenericQuantumParameter q) (ε : ℤˣ) (n : ℕ)
    {φ : VermaModule q (ε * (q⁻¹) ^ (n + 2)) →ₗ[UqSl2 q]
      VermaModule q (ε * q ^ n)} (hφ : φ ≠ 0) :
    LinearMap.range φ = span (UqSl2 q) {vec q (ε * q ^ n) (n + 1)} ∧
      IsCoatom (LinearMap.range φ) := by
  rw [range_hom_of_source_eq hq (Complex.inv_sq_pow_succ_mul_signed_pow q ε n).symm hφ]
  exact ⟨rfl, isCoatom_span_singleton_vec_succ hq⟩

/-- Canonical scalar coordinates for Verma endomorphisms, at singular index zero. -/
def endomorphismCoordinateEquiv (hq : IsGenericQuantumParameter q) (hμ : μ ≠ 0) :
    (VermaModule q μ →ₗ[UqSl2 q] VermaModule q μ) ≃ₗ[ℂ] ℂ :=
  homCoordinateEquivOfEq hq hμ (n := 0) (by simp) e_smul_vec_zero

/-- The endomorphism coordinate is the highest-vector coefficient. -/
@[simp]
theorem endomorphismCoordinateEquiv_apply (hq : IsGenericQuantumParameter q) (hμ : μ ≠ 0)
    (φ : VermaModule q μ →ₗ[UqSl2 q] VermaModule q μ) :
    endomorphismCoordinateEquiv hq hμ φ = (basis hq.ne_zero hμ).repr (φ (vec q μ 0)) 0 := by
  simp only [endomorphismCoordinateEquiv, homCoordinateEquivOfEq_apply]

/-- The inverse endomorphism coordinate scales the identity by the input scalar. -/
@[simp]
theorem endomorphismCoordinateEquiv_symm_apply (hq : IsGenericQuantumParameter q) (hμ : μ ≠ 0)
    (c : ℂ) : (endomorphismCoordinateEquiv hq hμ).symm c = c • LinearMap.id := by
  apply hom_ext
  simp [endomorphismCoordinateEquiv]

/-- Every Verma endomorphism is its highest-vector coordinate times the identity. -/
theorem endomorphism_eq_coordinate_smul_id (hq : IsGenericQuantumParameter q) (hμ : μ ≠ 0)
    (φ : VermaModule q μ →ₗ[UqSl2 q] VermaModule q μ) :
    φ = (basis hq.ne_zero hμ).repr (φ (vec q μ 0)) 0 • LinearMap.id := by
  simpa only [endomorphismCoordinateEquiv_apply, endomorphismCoordinateEquiv_symm_apply] using
    ((endomorphismCoordinateEquiv hq hμ).symm_apply_apply φ).symm

/-- Verma endomorphisms have unique scalar coefficients. -/
theorem existsUnique_endomorphism_eq_smul_id (hq : IsGenericQuantumParameter q) (hμ : μ ≠ 0)
    (φ : VermaModule q μ →ₗ[UqSl2 q] VermaModule q μ) : ∃! c : ℂ, φ = c • LinearMap.id := by
  simpa only [endomorphismCoordinateEquiv_symm_apply, one_smul] using
    existsUnique_eq_smul_symm_one (endomorphismCoordinateEquiv hq hμ) φ

/-- The Hom space has dimension one in either of the two linked cases. -/
theorem finrank_hom_eq_one (hq : IsGenericQuantumParameter q) (hμ : μ ≠ 0)
    (h : ν = μ ∨ ∃ ε : ℤˣ, ∃ n : ℕ, μ = ε * q ^ n ∧ ν = ε * (q⁻¹) ^ (n + 2)) :
    Module.finrank ℂ (VermaModule q ν →ₗ[UqSl2 q] VermaModule q μ) = 1 := by
  obtain ⟨φ, hφ⟩ := (exists_nonzero_hom_iff_and_disjoint hq hμ).1.mpr h
  obtain ⟨n, _, _, hn, _, he⟩ := exists_hom_vec_zero_eq_smul hq hφ
  subst ν
  exact finrank_hom_singular_weight hq hμ he

/-- Isomorphisms have equal highest weights, and the Hom space has the linked-case dimension. -/
theorem isomorphism_iff_and_finrank_hom (hq : IsGenericQuantumParameter q) (hμ : μ ≠ 0) :
    (Nonempty (VermaModule q ν ≃ₗ[UqSl2 q] VermaModule q μ) ↔ ν = μ) ∧
      ((ν = μ ∨ ∃ ε : ℤˣ, ∃ n : ℕ, μ = ε * q ^ n ∧ ν = ε * (q⁻¹) ^ (n + 2)) →
        Module.finrank ℂ (VermaModule q ν →ₗ[UqSl2 q] VermaModule q μ) = 1) ∧
      ((¬ (ν = μ ∨ ∃ ε : ℤˣ, ∃ n : ℕ, μ = ε * q ^ n ∧ ν = ε * (q⁻¹) ^ (n + 2))) →
        (∀ φ : VermaModule q ν →ₗ[UqSl2 q] VermaModule q μ, φ = 0) ∧
          Module.finrank ℂ (VermaModule q ν →ₗ[UqSl2 q] VermaModule q μ) = 0) := by
  classical
  constructor
  · constructor
    · rintro ⟨φ⟩
      have hφ : φ.toLinearMap ≠ 0 := by
        intro h
        obtain ⟨x, hx⟩ := φ.surjective (vec q μ 0)
        have hz := congrArg (fun f : VermaModule q ν →ₗ[UqSl2 q] VermaModule q μ => f x) h
        exact vec_ne_zero hq.ne_zero hμ 0 (hx.symm.trans (by simpa using hz))
      obtain ⟨n, hn, he, hr⟩ := (hom_injective_and_exists_range hq hφ).2
      have ht : LinearMap.range φ.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr φ.surjective
      have hv : vec q μ 0 ∈ span (UqSl2 q) {vec q μ n} := by rw [← hr, ht]; trivial
      have hn0 := (vec_mem_span_singleton_vec_iff he hq.ne_zero hμ).mp hv
      have : n = 0 := by omega
      simpa [this] using hn
    · rintro rfl
      exact ⟨LinearEquiv.refl _ _⟩
  · constructor
    · exact finrank_hom_eq_one hq hμ
    · intro h
      have hz (φ : VermaModule q ν →ₗ[UqSl2 q] VermaModule q μ) : φ = 0 := by
        by_contra hφ
        exact h ((exists_nonzero_hom_iff_and_disjoint hq hμ).1.mp ⟨φ, hφ⟩)
      refine ⟨hz, ?_⟩
      have : Subsingleton (VermaModule q ν →ₗ[UqSl2 q] VermaModule q μ) :=
        ⟨fun φ ψ => (hz φ).trans (hz ψ).symm⟩
      exact Module.finrank_eq_zero_of_subsingleton _ _

end TauCeti.UqSl2.VermaModule
