/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.End.Basic
public import TauCeti.LinearAlgebra.Eigenspace.CyclicRoots
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Continuous cyclic eigenspace projections

The finite Fourier sum `ContinuousLinearMap.cyclicEigenProj` projects vectors fixed by
`A ^ m` onto the specified cyclic eigenspace.
-/

public section

open scoped BigOperators
open Filter Topology

namespace ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The subspace `ker (A ^ m - 1)` of vectors fixed by the `m`th power of `A`. -/
def kerPowSubOne (A : V →L[ℂ] V) (m : ℕ) : Submodule ℂ V :=
  Module.End.eigenspace (A.toLinearMap ^ m) 1

/-- Membership in `kerPowSubOne` is the pointwise equation `(A ^ m) v = v`. -/
@[simp]
theorem mem_kerPowSubOne_iff {A : V →L[ℂ] V} {m : ℕ} {v : V} :
    v ∈ A.kerPowSubOne m ↔ (A ^ m) v = v := by
  simp only [kerPowSubOne, Module.End.mem_eigenspace_iff, one_smul, ← toLinearMap_pow, coe_coe]

/-- The subspace fixed by the power is invariant under the original operator. -/
theorem apply_mem_kerPowSubOne {A : V →L[ℂ] V} {m : ℕ} {v : V}
    (hv : v ∈ A.kerPowSubOne m) : A v ∈ A.kerPowSubOne m :=
  Module.End.mapsTo_genEigenspace_of_comm (Commute.refl A.toLinearMap |>.pow_left m)
    (1 : ℂ) 1 hv

/-- An actually occurring `ξ ^ n` eigenvector lies in the compatible subspace. -/
theorem mem_kerPowSubOne_of_apply_eq_smul {A : V →L[ℂ] V} {ξ : ℂ}
    {m n : ℕ} {v : V} (hξ : ξ ^ m = 1) (hv : A v = ξ ^ n • v) :
    v ∈ kerPowSubOne A m := by
  rw [mem_kerPowSubOne_iff]
  have hp := Module.End.pow_apply_of_eq_smul (S := A.toLinearMap) hv m
  simp only [← ContinuousLinearMap.toLinearMap_pow, ContinuousLinearMap.coe_coe] at hp
  rw [hp]
  rw [← pow_mul, mul_comm n m, pow_mul, hξ, one_pow, one_smul]
/-- The finite Fourier projector associated to the residue class `a`.
The formula is defined on the whole ambient space, but its eigenspace properties are asserted only
on `kerPowSubOne A m`.
-/
noncomputable def cyclicEigenProj (A : V →L[ℂ] V) (ξ : ℂ) (m a : ℕ) : V →L[ℂ] V :=
  (m : ℂ)⁻¹ • ∑ j ∈ Finset.range m,
    (ξ⁻¹ ^ (a * j)) • A ^ j
/-- The continuous cyclic projector evaluates by a finite Fourier sum. -/
theorem cyclicEigenProj_apply (A : V →L[ℂ] V) (ξ : ℂ) (m a : ℕ) (v : V) :
    cyclicEigenProj A ξ m a v =
      (m : ℂ)⁻¹ • ∑ j ∈ Finset.range m, ξ⁻¹ ^ (a * j) • ((A ^ j) v) := by
  simp [cyclicEigenProj, sum_apply]

/-- The continuous Fourier sum agrees with `Module.End.cyclicEigenProj` pointwise. -/
theorem cyclicEigenProj_apply_eq_cyclicEigenProj {A : V →L[ℂ] V} {ξ : ℂ} {m a : ℕ}
    [Invertible (m : ℂ)] (hξ : ξ ≠ 0) (v : V) :
    cyclicEigenProj A ξ m a v =
      Module.End.cyclicEigenProj A.toLinearMap m (Units.mk0 ξ hξ ^ a) v := by
  simp only [cyclicEigenProj, smul_apply, FunLike.coe_sum, Finset.sum_apply,
    Module.End.cyclicEigenProj_def, LinearMap.smul_apply, LinearMap.sum_apply,
    smul_pow, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Units.val_mk0,
    invOf_eq_inv, inv_pow, ← pow_mul, ← ContinuousLinearMap.toLinearMap_pow,
    ContinuousLinearMap.coe_coe]
/-- The Fourier projector is the identity on its matching eigenspace. -/
theorem cyclicEigenProj_apply_of_apply_eq_smul {A : V →L[ℂ] V} {ξ : ℂ} {m a : ℕ} {v : V}
    (hm : 0 < m) (hξ : ξ ≠ 0) (hv : A v = ξ ^ a • v) :
    cyclicEigenProj A ξ m a v = v := by
  let := invertibleOfNonzero (Nat.cast_ne_zero.mpr hm.ne' : (m : ℂ) ≠ 0)
  rw [cyclicEigenProj_apply_eq_cyclicEigenProj hξ]
  apply Module.End.cyclicEigenProj_apply_of_mem_eigenspace
  simpa only [Module.End.mem_eigenspace_iff, ContinuousLinearMap.coe_coe, Units.val_pow_eq_pow_val,
    Units.val_mk0] using hv
/-- Distinct residue projectors kill an eigenvector in the other residue class. -/
theorem cyclicEigenProj_apply_eq_zero_of_apply_eq_smul_of_ne {A : V →L[ℂ] V} {ξ : ℂ}
    {m a b : ℕ} {v : V} (hξ : IsPrimitiveRoot ξ m) (ha : a < m) (hb : b < m)
    (hab : a ≠ b) (hv : A v = ξ ^ b • v) :
    cyclicEigenProj A ξ m a v = 0 := by
  have hm : 0 < m := Nat.zero_lt_of_lt ha
  have hξ0 := hξ.ne_zero hm.ne'
  let := invertibleOfNonzero (Nat.cast_ne_zero.mpr hm.ne' : (m : ℂ) ≠ 0)
  rw [cyclicEigenProj_apply_eq_cyclicEigenProj hξ0]
  apply Module.End.cyclicEigenProj_apply_of_mem_eigenspace_ne
    (μ := Units.mk0 ξ hξ0 ^ b)
  · apply Units.ext
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
    rw [← pow_mul, mul_comm a m, pow_mul, hξ.pow_eq_one, one_pow]
  · apply Units.ext
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
    rw [← pow_mul, mul_comm b m, pow_mul, hξ.pow_eq_one, one_pow]
  · intro h
    apply hab
    apply hξ.pow_inj ha hb
    simpa only [Units.val_pow_eq_pow_val, Units.val_mk0] using congrArg Units.val h
  · simpa only [Module.End.mem_eigenspace_iff, ContinuousLinearMap.coe_coe,
      Units.val_pow_eq_pow_val,
      Units.val_mk0] using hv
/-- The cyclic projectors sum to the identity on all vectors. -/
theorem sum_cyclicEigenProj_apply {A : V →L[ℂ] V} {ξ : ℂ} {m : ℕ}
    (hξ : IsPrimitiveRoot ξ m) (hm : 0 < m) (v : V) :
    ∑ a ∈ Finset.range m, cyclicEigenProj A ξ m a v = v := by
  let := invertibleOfNonzero (Nat.cast_ne_zero.mpr hm.ne' : (m : ℂ) ≠ 0)
  simp_rw [cyclicEigenProj_apply_eq_cyclicEigenProj (hξ.ne_zero hm.ne')]
  simpa only [LinearMap.sum_apply, one_apply_eq_self] using
    LinearMap.congr_fun (Module.End.sum_cyclicEigenProj A.toLinearMap
      (ζ := Units.mk0 ξ (hξ.ne_zero hm.ne')) (by simpa using hξ)) v
/-- On `ker (A ^ m - 1)`, the `a`th projector lands in the `ξ ^ a` eigenspace. -/
theorem apply_cyclicEigenProj_eq_smul_of_mem_kerPowSubOne
    {A : V →L[ℂ] V} {ξ : ℂ} {m a : ℕ} (hξ : ξ ^ m = 1) (hm : 0 < m) {v : V}
    (hv : v ∈ A.kerPowSubOne m) :
    A (A.cyclicEigenProj ξ m a v) = ξ ^ a • A.cyclicEigenProj ξ m a v := by
  have hξ0 : ξ ≠ 0 := by
    intro h
    simp [h, hm.ne'] at hξ
  let := invertibleOfNonzero (Nat.cast_ne_zero.mpr hm.ne' : (m : ℂ) ≠ 0)
  rw [cyclicEigenProj_apply_eq_cyclicEigenProj hξ0]
  let ζ : ℂˣ := Units.mk0 ξ hξ0 ^ a
  have hζ : ζ ^ m = 1 := by
    apply Units.ext
    simp only [ζ, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
    rw [← pow_mul, mul_comm a m, pow_mul, hξ, one_pow]
  have hx : (A.toLinearMap ^ m) v = v := by
    simpa only [← toLinearMap_pow, coe_coe] using mem_kerPowSubOne_iff.mp hv
  simpa only [Module.End.mem_eigenspace_iff, ζ, coe_coe, Units.val_pow_eq_pow_val,
    Units.val_mk0] using Module.End.cyclicEigenProj_apply_mem_eigenspace_of_pow_apply_eq_self hx hζ

/-- A vector fixed by `A ^ m` is fixed by the projector precisely in the matching eigenspace. -/
theorem cyclicEigenProj_apply_eq_self_iff {A : V →L[ℂ] V} {ξ : ℂ} {m a : ℕ} {v : V}
    (hξ : ξ ^ m = 1) (hm : 0 < m) (hv : v ∈ A.kerPowSubOne m) :
    A.cyclicEigenProj ξ m a v = v ↔ A v = ξ ^ a • v := by
  constructor
  · intro h
    simpa only [h] using apply_cyclicEigenProj_eq_smul_of_mem_kerPowSubOne (a := a) hξ hm hv
  · intro h
    apply cyclicEigenProj_apply_of_apply_eq_smul hm _ h
    intro hzero
    simp [hzero, hm.ne'] at hξ

/-- The cyclic projector is idempotent on the subspace fixed by `A ^ m`. -/
theorem cyclicEigenProj_apply_idem {A : V →L[ℂ] V} {ξ : ℂ} {m a : ℕ} {v : V}
    (hξ : ξ ^ m = 1) (hm : 0 < m) (hv : v ∈ A.kerPowSubOne m) :
    A.cyclicEigenProj ξ m a (A.cyclicEigenProj ξ m a v) = A.cyclicEigenProj ξ m a v := by
  apply cyclicEigenProj_apply_of_apply_eq_smul hm _
    (apply_cyclicEigenProj_eq_smul_of_mem_kerPowSubOne hξ hm hv)
  intro h
  simp [h, hm.ne'] at hξ

end ContinuousLinearMap
