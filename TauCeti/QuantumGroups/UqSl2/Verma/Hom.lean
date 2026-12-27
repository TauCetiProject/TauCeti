/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.Verma.Submodule

import Mathlib.Tactic
import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis

/-!
# Homomorphisms between generic Verma modules of `U_q(sl₂)`

The source of a homomorphism is `M(ν)` and its target is `M(μ)`. A nonzero map exists
precisely when `ν = μ`, or `μ = ε q^n` and `ν = ε q^(-n-2)` for a sign `ε` and `n ≥ 0`.
The latter map embeds the source onto the unique proper nonzero submodule of the target.
Scalar coordinates use the coefficient of the corresponding singular vector in the image
of the highest vector, with the existing `singularMap` as normalized inverse.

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

private theorem zero_weight_eq_zero (x : VermaModule q 0) : x = 0 := by
  have hv : vec q 0 0 = 0 := by
    have h := vec_mem_weightSpace (q := q) (μ := 0) 0
    simpa [weightSpace_zero] using h
  obtain ⟨a, rfl⟩ := mk_surjective x
  rw [mk_eq_smul_vec_zero, hv, smul_zero]

/-- A homomorphism carries the highest vector to a vector of the source weight. -/
theorem hom_vec_zero_mem_weightSpace
    (φ : VermaModule q ν →ₗ[UqSl2 q] VermaModule q μ) :
    φ (vec q ν 0) ∈ weightSpace q (VermaModule q μ) ν := by
  rw [mem_weightSpace_iff, ← map_smul, k_smul_vec_zero, LinearMap.map_smul_of_tower]

/-- A homomorphism carries the highest vector to a vector killed by `E`. -/
theorem e_smul_hom_vec_zero
    (φ : VermaModule q ν →ₗ[UqSl2 q] VermaModule q μ) :
    e q • φ (vec q ν 0) = 0 := by
  rw [← map_smul, e_smul_vec_zero, map_zero]

/-- A nonzero homomorphism has a nonzero highest-vector image. -/
theorem hom_vec_zero_ne_zero
    {φ : VermaModule q ν →ₗ[UqSl2 q] VermaModule q μ} (hφ : φ ≠ 0) :
    φ (vec q ν 0) ≠ 0 := by
  intro h
  exact hφ (hom_ext (by simpa using h))

/-- At a generic parameter, every nonzero highest-vector image lies on a single basis line. -/
theorem exists_hom_vec_zero_eq_smul (hq : IsGenericQuantumParameter q)
    {φ : VermaModule q ν →ₗ[UqSl2 q] VermaModule q μ} (hφ : φ ≠ 0) :
    ∃ n : ℕ, ∃ c : ℂ, c ≠ 0 ∧ (q⁻¹ ^ 2) ^ n * μ = ν ∧
      φ (vec q ν 0) = c • vec q μ n ∧ e q • vec q μ n = 0 := by
  have hμ : μ ≠ 0 := by
    intro h
    subst μ
    exact hom_vec_zero_ne_zero hφ (zero_weight_eq_zero _)
  obtain ⟨n, hn, hmem⟩ := (basis hq.ne_zero hμ).exists_apply_eq_and_mem_span_singleton
    (f := Algebra.lsmul ℂ ℂ (VermaModule q μ) (k q))
    (a := fun n => (q⁻¹ ^ 2) ^ n * μ) (fun n => by simp)
    ((hq.inv.pow two_pos).pow_mul_injective hμ) (hom_vec_zero_ne_zero hφ)
    (by simpa using mem_weightSpace_iff.mp (hom_vec_zero_mem_weightSpace φ))
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hc0 : c ≠ 0 := by
    intro h
    exact hom_vec_zero_ne_zero hφ (by simpa [h] using hc.symm)
  refine ⟨n, c, hc0, hn, ?_, ?_⟩
  · simpa using hc.symm
  · have he := e_smul_hom_vec_zero φ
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
  have hw := hom_vec_zero_mem_weightSpace φ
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

/-- The inverse scalar coordinate is the normalized existing singular map. -/
@[simp]
theorem homCoordinateEquiv_symm_apply (hq : IsGenericQuantumParameter q) (hμ : μ ≠ 0)
    {n : ℕ} (he : e q • vec q μ n = 0) (c : ℂ) :
    (homCoordinateEquiv hq hμ he).symm c = c • singularMap he := by rfl

/-- At a singular source weight, every map has a unique coefficient of `singularMap`. -/
theorem existsUnique_hom_eq_smul_singularMap (hq : IsGenericQuantumParameter q) (hμ : μ ≠ 0)
    {n : ℕ} (he : e q • vec q μ n = 0)
    (φ : VermaModule q ((q⁻¹ ^ 2) ^ n * μ) →ₗ[UqSl2 q] VermaModule q μ) :
    ∃! c : ℂ, φ = c • singularMap he := by
  refine ⟨homCoordinateEquiv hq hμ he φ, hom_eq_coordinate_smul_singularMap hq hμ he φ, ?_⟩
  intro c hc
  symm
  rw [hc]
  exact (homCoordinateEquiv hq hμ he).apply_symm_apply c

/-- A nonzero scalar multiple of the existing singular map has its exact original image. -/
theorem range_smul_singularMap
    {n : ℕ} (he : e q • vec q μ n = 0) {c : ℂ} (hc : c ≠ 0) :
    LinearMap.range (c • singularMap he) = span (UqSl2 q) {vec q μ n} := by
  have h := LinearMap.range_smul ((singularMap he).restrictScalars ℂ) c hc
  change LinearMap.range ((c • singularMap he).restrictScalars ℂ) =
    LinearMap.range ((singularMap he).restrictScalars ℂ) at h
  rw [LinearMap.range_restrictScalars, LinearMap.range_restrictScalars] at h
  rw [(Submodule.restrictScalars_injective ℂ (UqSl2 q) (VermaModule q μ)) h,
    range_singularMap]

/-- Every nonzero homomorphism is injective with a singular-vector submodule as its exact image. -/
theorem hom_injective_and_exists_range (hq : IsGenericQuantumParameter q)
    {φ : VermaModule q ν →ₗ[UqSl2 q] VermaModule q μ} (hφ : φ ≠ 0) :
    Function.Injective φ ∧ ∃ n : ℕ, ν = (q⁻¹ ^ 2) ^ n * μ ∧ e q • vec q μ n = 0 ∧
      LinearMap.range φ = span (UqSl2 q) {vec q μ n} := by
  have hμ : μ ≠ 0 := by
    intro h
    subst μ
    exact hom_vec_zero_ne_zero hφ (zero_weight_eq_zero _)
  obtain ⟨n, c, hc, hn, hx, he⟩ := exists_hom_vec_zero_eq_smul hq hφ
  subst ν
  have h : φ = c • singularMap he := hom_ext (by simpa using hx)
  refine ⟨?_, n, rfl, he, ?_⟩
  · rw [h]
    exact (smul_right_injective (VermaModule q μ) hc).comp
      (singularMap_injective he hq.ne_zero hμ)
  · rw [h, range_smul_singularMap he hc]

/-- The singular vector of index `n + 1` has the negative linked highest weight. -/
theorem singular_weight_signed (q : ℂ) (ε : ℤˣ) (n : ℕ) :
    (q⁻¹ ^ 2) ^ (n + 1) * (ε * q ^ n) = ε * (q⁻¹) ^ (n + 2) := by
  by_cases hq : q = 0
  · subst q
    simp
  · have hn : 2 * (n + 1) = (n + 2) + n := by omega
    calc
      (q⁻¹ ^ 2) ^ (n + 1) * (ε * q ^ n) =
          ε * ((q⁻¹) ^ (2 * (n + 1)) * q ^ n) := by rw [pow_mul]; ring
      _ = ε * ((q⁻¹) ^ (n + 2) * ((q⁻¹) ^ n * q ^ n)) := by rw [hn, pow_add]; ring
      _ = ε * (q⁻¹) ^ (n + 2) := by rw [← mul_pow, inv_mul_cancel₀ hq, one_pow, mul_one]

/-- The equal-weight and negative linked-weight cases are disjoint at a generic parameter. -/
theorem signed_linked_weights_ne (hq : IsGenericQuantumParameter q) (ε : ℤˣ) (n : ℕ) :
    ε * (q⁻¹) ^ (n + 2) ≠ ε * q ^ n := by
  rw [← singular_weight_signed]
  have hμ : (ε * q ^ n : ℂ) ≠ 0 := by simp [hq.ne_zero]
  intro h
  have h' : (q⁻¹ ^ 2) ^ (n + 1) * (ε * q ^ n) =
      (q⁻¹ ^ 2) ^ 0 * (ε * q ^ n) := by simpa using h
  have := ((hq.inv.pow two_pos).pow_mul_injective hμ) h'
  omega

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
          · simpa [h] using singular_weight_signed q 1 n
        · refine .inr ⟨-1, n, ?_, ?_⟩
          · simpa using h
          · simpa [h] using singular_weight_signed q (-1) n
    · rintro (rfl | ⟨ε, n, rfl, rfl⟩)
      · refine ⟨LinearMap.id, ?_⟩
        intro h
        exact vec_ne_zero hq.ne_zero hμ 0
          (by simpa using congrArg (fun f => f (vec q ν 0)) h)
      · have hν := singular_weight_signed q ε n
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

/-- The normalized inverse sends the source highest vector to the target singular vector. -/
@[simp]
theorem homCoordinateEquivOfEq_symm_vec_zero (hq : IsGenericQuantumParameter q) (hμ : μ ≠ 0)
    {n : ℕ} (hν : ν = (q⁻¹ ^ 2) ^ n * μ) (he : e q • vec q μ n = 0) (c : ℂ) :
    (homCoordinateEquivOfEq hq hμ hν he).symm c (vec q ν 0) = c • vec q μ n := by
  subst ν
  change (c • singularMap he) (vec q _ 0) = _
  simp

/-- Canonical coordinates in the negative linked case, with the source and target explicit. -/
def signedHomCoordinateEquiv (hq : IsGenericQuantumParameter q) (ε : ℤˣ) (n : ℕ) :
    (VermaModule q (ε * (q⁻¹) ^ (n + 2)) →ₗ[UqSl2 q]
      VermaModule q (ε * q ^ n)) ≃ₗ[ℂ] ℂ :=
  homCoordinateEquivOfEq hq (by simp [hq.ne_zero])
    (singular_weight_signed q ε n).symm e_smul_vec_succ_eq_zero

/-- The signed inverse is the existing singular embedding, normalized on the highest vector. -/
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
  let g := signedHomCoordinateEquiv hq ε n
  have hg (c : ℂ) : c • g.symm 1 = g.symm c := by simpa using (g.symm.map_smul c 1).symm
  refine ⟨g φ, ?_, ?_⟩
  · change φ = g φ • g.symm 1
    rw [hg]
    exact (g.symm_apply_apply φ).symm
  · intro c hc
    rw [hg] at hc
    have h := congrArg g hc
    simpa using h.symm

/-- A nonzero map at a specified singular source weight has precisely the singular-map image. -/
theorem range_hom_of_source_eq (hq : IsGenericQuantumParameter q) {n : ℕ}
    (hν : ν = (q⁻¹ ^ 2) ^ n * μ)
    {φ : VermaModule q ν →ₗ[UqSl2 q] VermaModule q μ} (hφ : φ ≠ 0) :
    LinearMap.range φ = span (UqSl2 q) {vec q μ n} := by
  have hμ : μ ≠ 0 := by
    intro h
    subst μ
    exact hom_vec_zero_ne_zero hφ (zero_weight_eq_zero _)
  obtain ⟨m, hm, _, hr⟩ := (hom_injective_and_exists_range hq hφ).2
  have hmn := ((hq.inv.pow two_pos).pow_mul_injective hμ) (hm.symm.trans hν)
  simpa [hmn] using hr

/-- The image in the negative linked case is the unique maximal proper Verma submodule. -/
theorem range_signed_hom (hq : IsGenericQuantumParameter q) (ε : ℤˣ) (n : ℕ)
    {φ : VermaModule q (ε * (q⁻¹) ^ (n + 2)) →ₗ[UqSl2 q]
      VermaModule q (ε * q ^ n)} (hφ : φ ≠ 0) :
    LinearMap.range φ = span (UqSl2 q) {vec q (ε * q ^ n) (n + 1)} ∧
      IsCoatom (LinearMap.range φ) := by
  rw [range_hom_of_source_eq hq (singular_weight_signed q ε n).symm hφ]
  exact ⟨rfl, isCoatom_span_singleton_vec_succ hq⟩

/-- Every Verma endomorphism is its highest-vector coordinate times the identity. -/
theorem endomorphism_eq_coordinate_smul_id (hq : IsGenericQuantumParameter q) (hμ : μ ≠ 0)
    (φ : VermaModule q μ →ₗ[UqSl2 q] VermaModule q μ) :
    φ = (basis hq.ne_zero hμ).repr (φ (vec q μ 0)) 0 • LinearMap.id := by
  apply hom_ext
  simpa using hom_vec_zero_eq_coordinate_smul hq hμ (n := 0) (by simp) φ

/-- Canonical scalar coordinates for Verma endomorphisms. -/
def endomorphismCoordinateEquiv (hq : IsGenericQuantumParameter q) (hμ : μ ≠ 0) :
    (VermaModule q μ →ₗ[UqSl2 q] VermaModule q μ) ≃ₗ[ℂ] ℂ where
  toFun φ := (basis hq.ne_zero hμ).repr (φ (vec q μ 0)) 0
  invFun c := c • LinearMap.id
  left_inv φ := (endomorphism_eq_coordinate_smul_id hq hμ φ).symm
  right_inv c := by
    simp only [LinearMap.smul_apply, LinearMap.id_apply]
    rw [← coe_basis hq.ne_zero hμ, map_smul, smul_apply, Module.Basis.repr_self]
    simp
  map_add' φ ψ := by simp
  map_smul' c φ := by
    simp only [LinearMap.smul_apply, map_smul, smul_apply, smul_eq_mul, RingHom.id_apply]

/-- Verma endomorphisms have unique scalar coefficients. -/
theorem existsUnique_endomorphism_eq_smul_id (hq : IsGenericQuantumParameter q) (hμ : μ ≠ 0)
    (φ : VermaModule q μ →ₗ[UqSl2 q] VermaModule q μ) :
    ∃! c : ℂ, φ = c • LinearMap.id := by
  refine ⟨endomorphismCoordinateEquiv hq hμ φ, endomorphism_eq_coordinate_smul_id hq hμ φ, ?_⟩
  intro c hc
  symm
  rw [hc]
  exact (endomorphismCoordinateEquiv hq hμ).apply_symm_apply c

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
