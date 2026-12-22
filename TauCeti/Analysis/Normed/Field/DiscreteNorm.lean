/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.Valued.NormedValued
public import TauCeti.RingTheory.Valuation.Discrete.AddVal
import TauCeti.Analysis.Normed.Unbundled.SpectralNorm.Basic
import Mathlib.RingTheory.Norm.Basic

/-!
# Discrete norms and distinct norms of expansion terms

The norm of a nonzero element of a discretely normed field is an integer power of the
norm of a uniformizer. In a finite extension of a complete base, the degree-th power of the
norm of a nonzero element has the same property by the spectral norm and field norm identity.
These discrete-order identities give pairwise distinct norms for the nonzero terms of an expansion
in powers of an element whose norm satisfies the corresponding degree relation, when the exponents
are strictly below the relative degree.
-/

public section

namespace Valuation.IsUniformizer

open scoped NNReal

variable {K : Type*} [NormedField K] [IsUltrametricDist K]
    [(NormedField.valuation (K := K)).IsRankOneDiscrete]
    {ϖ : K} (hϖ : (NormedField.valuation (K := K)).IsUniformizer ϖ)
include hϖ

/-- A uniformizer of the valuation induced by the norm has norm strictly less than one. -/
theorem norm_lt_one : ‖ϖ‖ < 1 := by
  have h := hϖ.val_lt_one
  rwa [NormedField.valuation_apply, ← NNReal.coe_lt_one, coe_nnNorm] at h

/-- The inverse of the norm of a uniformizer exceeds one. -/
theorem one_lt_inv_norm : 1 < ‖ϖ‖⁻¹ :=
  (one_lt_inv₀ (norm_pos_iff.mpr hϖ.ne_zero)).mpr hϖ.norm_lt_one

/-- Every nonzero element has norm equal to the norm of the uniformizer raised to its
normalized discrete order. -/
theorem norm_eq_zpow_ord {x : K} (hx : x ≠ 0) :
    ‖x‖ =
      ‖ϖ‖ ^ Valuation.ord (NormedField.valuation (K := K)).discreteNormalization x := by
  let v := NormedField.valuation (K := K)
  have hv := (v.ord_discreteNormalization_eq_iff (v.ne_zero_iff.mpr hx)).mp rfl
  rw [← hϖ.val] at hv
  have hreal := congrArg (fun r : ℝ≥0 ↦ (r : ℝ)) hv
  simpa only [v, NormedField.valuation_apply, NNReal.coe_zpow, coe_nnNorm] using hreal

/-- The degree-th power of the norm of a nonzero element in a finite extension of a complete
discretely normed field is an integral power of the norm of its uniformizer. -/
theorem exists_norm_pow_finrank_eq_zpow (L : Type*) [NormedField L]
    [NormedAlgebra K L] [CompleteSpace K] [FiniteDimensional K L] {x : L} (hx : x ≠ 0) :
    ∃ k : ℤ, ‖x‖ ^ Module.finrank K L = ‖ϖ‖ ^ k := by
  rw [TauCeti.norm_eq_spectralNorm K (IsIntegral.of_finite K x).isAlgebraic,
    TauCeti.spectralNorm_pow_finrank_eq_norm_norm]
  exact ⟨_, norm_eq_zpow_ord hϖ (Algebra.norm_ne_zero_iff.mpr hx)⟩

end Valuation.IsUniformizer

namespace TauCeti

/-- **Distinct norms of the terms of a relative `π`-adic expansion.** In a normed field, let
`c > 1` and `‖π‖ ^ (d * e) = c⁻¹`. If the coefficients `bᵢ`, `i < e`, satisfy
`‖bᵢ‖ ^ d ∈ c ^ ℤ`, then the terms `bᵢ πⁱ` have pairwise distinct norms: the `d e`-th
power of the norm of `bᵢ πⁱ` is `c⁻¹ ^ (e (-kᵢ) + i)` when `‖bᵢ‖ ^ d = c ^ kᵢ`.
These exponents differ
modulo `e`. -/
theorem pairwise_norm_mul_pow_ne {L : Type*} [NormedField L] {c : ℝ} (hc : 1 < c) {π : L}
    {d e : ℕ} (hπ : ‖π‖ ^ (d * e) = c⁻¹) {b : ℕ → L} {s : Finset ℕ}
    (hs : ∀ i ∈ s, i < e ∧ ∃ k : ℤ, ‖b i‖ ^ d = c ^ k) :
    (s : Set ℕ).Pairwise fun i j ↦ ‖b i * π ^ i‖ ≠ ‖b j * π ^ j‖ := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  have key (i : ℕ) (k : ℤ) (hk : ‖b i‖ ^ d = c ^ k) :
      ‖b i * π ^ i‖ ^ (d * e) = c⁻¹ ^ ((e : ℤ) * (-k) + i) := by
    have hπi : (‖π‖ ^ i) ^ (d * e) = c⁻¹ ^ i := by rw [pow_right_comm, hπ]
    rw [norm_mul, norm_pow, mul_pow, hπi, pow_mul, hk, ← zpow_natCast (c ^ k), ← zpow_mul,
      zpow_add₀ (inv_ne_zero hc0.ne'), zpow_natCast, inv_zpow',
      show -((e : ℤ) * -k) = k * e by ring]
  intro i hi j hj hij h
  obtain ⟨hie, ki, hki⟩ := hs i hi
  obtain ⟨hje, kj, hkj⟩ := hs j hj
  have h' := congrArg (· ^ (d * e)) h
  simp only [key i ki hki, key j kj hkj] at h'
  have h_mod := congrArg (· % (e : ℤ)) (zpow_right_injective₀ (inv_pos.mpr hc0)
    (inv_ne_one.mpr hc.ne') h')
  simp only [Int.mul_add_emod_self_left] at h_mod
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hie),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hje)] at h_mod
  exact hij (by exact_mod_cast h_mod)

/-- The relative distinct-norm criterion for coefficients in an isometrically embedded field. -/
theorem pairwise_norm_smul_pow_ne_of_norm_pow_eq_zpow {E L : Type*} [NormedField E]
    [NormedField L] [Algebra E L] (hmap : ∀ b : E, ‖algebraMap E L b‖ = ‖b‖)
    {c : ℝ} (hc : 1 < c) {π : L}
    {d e : ℕ} (hπ : ‖π‖ ^ (d * e) = c⁻¹) {b : ℕ → E} {s : Finset ℕ}
    (hs : ∀ i ∈ s, i < e ∧ ∃ k : ℤ, ‖b i‖ ^ d = c ^ k) :
    (s : Set ℕ).Pairwise fun i j ↦ ‖b i • π ^ i‖ ≠ ‖b j • π ^ j‖ := by
  simp only [Algebra.smul_def]
  refine pairwise_norm_mul_pow_ne hc hπ fun i hi ↦ ?_
  simpa only [hmap] using hs i hi

/-- For a base with a discrete norm, the nonzero terms `a i • π ^ i` with `i < e`
have pairwise distinct norms if `‖π‖ ^ e` is the norm of a uniformizer of the base. -/
theorem _root_.Valuation.IsUniformizer.pairwise_norm_smul_pow_ne {K L : Type*} [NormedField K]
    [IsUltrametricDist K] [(NormedField.valuation (K := K)).IsRankOneDiscrete]
    [NormedField L] [NormedAlgebra K L] {ϖ : K}
    (hϖ : (NormedField.valuation (K := K)).IsUniformizer ϖ)
    {π : L} {e : ℕ} {a : ℕ → K} {s : Finset ℕ}
    (hπe : ‖π‖ ^ e = ‖ϖ‖) (hs : ∀ i ∈ s, i < e ∧ a i ≠ 0) :
    (s : Set ℕ).Pairwise fun i j ↦ ‖a i • π ^ i‖ ≠ ‖a j • π ^ j‖ := by
  refine pairwise_norm_smul_pow_ne_of_norm_pow_eq_zpow (fun _ ↦ norm_algebraMap' _ _)
    (c := ‖ϖ‖⁻¹) (d := 1)
    hϖ.one_lt_inv_norm
    (by rwa [one_mul, inv_inv]) fun j hj ↦ ?_
  refine ⟨(hs j hj).1, -Valuation.ord (NormedField.valuation (K := K)).discreteNormalization
    (a j), ?_⟩
  rw [pow_one, hϖ.norm_eq_zpow_ord (hs j hj).2, inv_zpow', neg_neg]

end TauCeti
