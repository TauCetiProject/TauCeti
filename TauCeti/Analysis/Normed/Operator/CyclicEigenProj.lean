/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.End.Basic
public import TauCeti.LinearAlgebra.Eigenspace.CyclicRoots
public import TauCeti.RingTheory.RootsOfUnity.Orthogonality
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Basic

/-! # Continuous cyclic eigenspace projections -/

public section

open scoped BigOperators
open Filter Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The linear subspace on which the `m`th power of an elliptic action is the identity. -/
def compatibleSubspace (A : V →L[ℂ] V) (m : ℕ) : Submodule ℂ V :=
  (A ^ m - ContinuousLinearMap.id ℂ V).ker
@[simp]
theorem mem_compatibleSubspace_iff {A : V →L[ℂ] V} {m : ℕ} {v : V} :
    v ∈ compatibleSubspace A m ↔ (A ^ m) v = v := by
  simp only [compatibleSubspace, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero]
/-- An actually occurring `ξ ^ n` eigenvector lies in the compatible subspace. -/
theorem mem_compatibleSubspace_of_apply_eq_smul {A : V →L[ℂ] V} {ξ : ℂ}
    {m n : ℕ} {v : V} (hξ : ξ ^ m = 1) (hv : A v = ξ ^ n • v) :
    v ∈ compatibleSubspace A m := by
  rw [mem_compatibleSubspace_iff]
  have hp := Module.End.pow_apply_of_eq_smul (S := A.toLinearMap) hv m
  simp only [← ContinuousLinearMap.toLinearMap_pow, ContinuousLinearMap.coe_coe] at hp
  rw [hp]
  rw [← pow_mul, mul_comm n m, pow_mul, hξ, one_pow, one_smul]
/-- The finite Fourier projector associated to the residue class `a`.
The formula is defined on the whole ambient space, but its eigenspace properties are asserted only
on `compatibleSubspace A m`.
-/
noncomputable def cyclicEigenProjCLM (A : V →L[ℂ] V) (ξ : ℂ) (m a : ℕ) : V →L[ℂ] V :=
  (m : ℂ)⁻¹ • ∑ j ∈ Finset.range m,
    (ξ⁻¹ ^ (a * j)) • A ^ j
/-- The continuous cyclic projector evaluates by a finite Fourier sum. -/
theorem cyclicEigenProjCLM_apply (A : V →L[ℂ] V) (ξ : ℂ) (m a : ℕ) (v : V) :
    cyclicEigenProjCLM A ξ m a v =
      (m : ℂ)⁻¹ • ∑ j ∈ Finset.range m, ξ⁻¹ ^ (a * j) • ((A ^ j) v) := by
  simp [cyclicEigenProjCLM, sum_apply]

/-- The continuous Fourier sum is the existing cyclic eigenprojector after forgetting continuity.
This adapter keeps the continuous-map API used by the analytic coefficient statements. -/
theorem cyclicEigenProjCLM_apply_eq_cyclicEigenProj {A : V →L[ℂ] V} {ξ : ℂ} {m a : ℕ}
    [Invertible (m : ℂ)] (hξ : ξ ≠ 0) (v : V) :
    cyclicEigenProjCLM A ξ m a v =
      Module.End.cyclicEigenProj A.toLinearMap m (Units.mk0 ξ hξ ^ a) v := by
  simp only [cyclicEigenProjCLM, smul_apply, FunLike.coe_sum, Finset.sum_apply,
    Module.End.cyclicEigenProj_def, LinearMap.smul_apply, LinearMap.sum_apply,
    smul_pow, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Units.val_mk0,
    invOf_eq_inv, inv_pow, ← pow_mul, ← ContinuousLinearMap.toLinearMap_pow,
    ContinuousLinearMap.coe_coe]
/-- The Fourier projector is the identity on its matching eigenspace. -/
theorem cyclicEigenProjCLM_apply_of_apply_eq_smul {A : V →L[ℂ] V} {ξ : ℂ} {m a : ℕ} {v : V}
    (hm : 0 < m) (hξ : ξ ≠ 0) (hv : A v = ξ ^ a • v) :
    cyclicEigenProjCLM A ξ m a v = v := by
  let := invertibleOfNonzero (Nat.cast_ne_zero.mpr hm.ne' : (m : ℂ) ≠ 0)
  rw [cyclicEigenProjCLM_apply_eq_cyclicEigenProj hξ]
  apply Module.End.cyclicEigenProj_apply_of_mem_eigenspace
  simpa only [Module.End.mem_eigenspace_iff, ContinuousLinearMap.coe_coe, Units.val_pow_eq_pow_val,
    Units.val_mk0] using hv
/-- Distinct residue projectors kill an eigenvector in the other residue class. -/
theorem cyclicEigenProjCLM_apply_eq_zero_of_apply_eq_smul_of_ne {A : V →L[ℂ] V} {ξ : ℂ}
    {m a b : ℕ} {v : V} (hξ : IsPrimitiveRoot ξ m) (ha : a < m) (hb : b < m)
    (hab : a ≠ b) (hv : A v = ξ ^ b • v) :
    cyclicEigenProjCLM A ξ m a v = 0 := by
  have hm : 0 < m := Nat.zero_lt_of_lt ha
  have hξ0 := hξ.ne_zero hm.ne'
  let := invertibleOfNonzero (Nat.cast_ne_zero.mpr hm.ne' : (m : ℂ) ≠ 0)
  rw [cyclicEigenProjCLM_apply_eq_cyclicEigenProj hξ0]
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
theorem sum_cyclicEigenProjCLM_apply {A : V →L[ℂ] V} {ξ : ℂ} {m : ℕ}
    (hξ : IsPrimitiveRoot ξ m) (hm : 0 < m) (v : V) :
    ∑ a ∈ Finset.range m, cyclicEigenProjCLM A ξ m a v = v := by
  let := invertibleOfNonzero (Nat.cast_ne_zero.mpr hm.ne' : (m : ℂ) ≠ 0)
  simp_rw [cyclicEigenProjCLM_apply_eq_cyclicEigenProj (hξ.ne_zero hm.ne')]
  simpa only [LinearMap.sum_apply, one_apply_eq_self] using
    LinearMap.congr_fun (Module.End.sum_cyclicEigenProj A.toLinearMap
      (ζ := Units.mk0 ξ (hξ.ne_zero hm.ne')) (by simpa using hξ)) v
/-- On `ker (A ^ m - 1)`, the range of the `a`th Fourier projector is contained in the
`ξ ^ a` eigenspace. -/
theorem cyclicEigenProjCLM_mem_eigenspace_of_mem_compatibleSubspace
    {A : V →L[ℂ] V} {ξ : ℂ} {m a : ℕ} (hξ : IsPrimitiveRoot ξ m) (hm : 0 < m) {v : V}
    (hv : v ∈ compatibleSubspace A m) :
    A (cyclicEigenProjCLM A ξ m a v) = ξ ^ a • cyclicEigenProjCLM A ξ m a v := by
  let := invertibleOfNonzero (Nat.cast_ne_zero.mpr hm.ne' : (m : ℂ) ≠ 0)
  let W := compatibleSubspace A m
  have hstable : ∀ x ∈ W, A.toLinearMap x ∈ W := by
    intro x hx
    rw [mem_compatibleSubspace_iff] at hx ⊢
    rw [ContinuousLinearMap.coe_coe, ← mul_apply_eq_comp,
      ← pow_succ, pow_succ', mul_apply_eq_comp, hx]
  let B := A.toLinearMap.restrict hstable
  have hB : B ^ m = 1 := by
    ext x
    -- Compare the two restricted operators after coercing out of the invariant subspace.
    change ↑((A.toLinearMap.restrict hstable ^ m) x) = (x : V)
    rw [Module.End.pow_restrict, LinearMap.coe_restrict_apply]
    simpa only [← ContinuousLinearMap.toLinearMap_pow, ContinuousLinearMap.coe_coe,
      one_apply_eq_self] using
      (mem_compatibleSubspace_iff.mp x.property)
  let ζ : ℂˣ := Units.mk0 ξ (hξ.ne_zero hm.ne') ^ a
  have hζ : ζ ^ m = 1 := by
    apply Units.ext
    simp only [ζ, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
    rw [← pow_mul, mul_comm a m, pow_mul, hξ.pow_eq_one, one_pow]
  have hcomm (x : W) : W.subtype (B x) = A.toLinearMap (W.subtype x) := by
    simp only [Submodule.subtype_apply, B, LinearMap.coe_restrict_apply]
  have hmap := Module.End.map_cyclicEigenProj W.subtype
    (T := B) (T' := A.toLinearMap) (n := m) (ζ := ζ) (ζ' := ζ)
    hcomm (by rfl) (⟨v, hv⟩ : W)
  have heigen := Module.End.cyclicEigenProj_apply_mem_eigenspace hB hζ (⟨v, hv⟩ : W)
  rw [Module.End.mem_eigenspace_iff] at heigen
  have hval := congrArg W.subtype heigen
  rw [map_smul, hmap] at hval
  rw [hcomm, hmap] at hval
  simp only [ContinuousLinearMap.coe_coe] at hval
  simp only [Submodule.subtype_apply] at hval
  simpa only [cyclicEigenProjCLM_apply_eq_cyclicEigenProj (hξ.ne_zero hm.ne'),
    ζ, Units.val_pow_eq_pow_val, Units.val_mk0] using hval
/-- Distinct Fourier projectors are orthogonal on the compatible subspace. -/
theorem cyclicEigenProjCLM_apply_apply_eq_zero_of_mem_compatibleSubspace {A : V →L[ℂ] V} {ξ : ℂ}
    {m a b : ℕ} (hξ : IsPrimitiveRoot ξ m)
    (ha : a < m) (hb : b < m) (hab : a ≠ b) {v : V}
    (hv : v ∈ compatibleSubspace A m) :
    cyclicEigenProjCLM A ξ m a (cyclicEigenProjCLM A ξ m b v) = 0 := by
  apply cyclicEigenProjCLM_apply_eq_zero_of_apply_eq_smul_of_ne hξ ha hb hab
  exact cyclicEigenProjCLM_mem_eigenspace_of_mem_compatibleSubspace hξ (Nat.zero_lt_of_lt ha) hv
/-- A Fourier projector extracts one term from a finite sum of vectors in the prescribed distinct
eigenspaces. -/
theorem cyclicEigenProjCLM_sum_of_apply_eq_smul {A : V →L[ℂ] V} {ξ : ℂ} {m : ℕ} [NeZero m]
    (hξ : IsPrimitiveRoot ξ m) (x : ZMod m → V)
    (hx : ∀ b, A (x b) = ξ ^ b.val • x b) (a : ZMod m) :
    cyclicEigenProjCLM A ξ m a.val (∑ b, x b) = x a := by
  rw [map_sum, Finset.sum_eq_single a]
  · exact cyclicEigenProjCLM_apply_of_apply_eq_smul (NeZero.pos m) (hξ.ne_zero (NeZero.ne m)) (hx a)
  · intro b _ hba
    apply cyclicEigenProjCLM_apply_eq_zero_of_apply_eq_smul_of_ne hξ a.val_lt b.val_lt
    · intro hab
      exact hba (ZMod.val_injective m hab.symm)
    · exact hx b
  · simp
end TauCeti
