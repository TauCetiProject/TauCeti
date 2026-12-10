/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

import TauCeti.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Hölder duality for extended nonnegative series

Bounds on pairings against families with finite `ℓ^q` norm control the `ℓ^p` norm for
conjugate exponents. This transfers bilinear inequalities for nonnegative kernels to
operator bounds, including when the input sequences or the pairing bound take infinite values.
-/

public section

open scoped ENNReal

namespace ENNReal

/-- A bound on the pairing against every family of finite `ℓ^q` norm bounds the `ℓ^p` norm
of an extended nonnegative family, for conjugate exponents `p` and `q`. In particular, the
conclusion gives finiteness of the `ℓ^p` norm whenever the pairing bound is finite. -/
theorem rpow_tsum_le_of_forall_tsum_mul_le {ι : Type*} {f : ι → ℝ≥0∞} {C : ℝ≥0∞}
    {p q : ℝ} (hpq : p.HolderConjugate q)
    (h : ∀ g : ι → ℝ≥0∞, (∑' i, g i ^ q) ≠ ∞ →
      ∑' i, f i * g i ≤ C * (∑' i, g i ^ q) ^ q⁻¹) :
    (∑' i, f i ^ p) ^ p⁻¹ ≤ C := by
  classical
  rcases eq_or_ne C ∞ with rfl | hC
  · exact le_top
  -- Testing a single coordinate gives finiteness before testing with powers of `f`.
  have hf (i : ι) : f i ≤ C := by
    let g : ι → ℝ≥0∞ := Pi.single i 1
    have hg : (∑' j, g j ^ q) = 1 := by
      rw [tsum_eq_single i (fun j hj ↦ by simp [g, Pi.single_eq_of_ne hj, hpq.symm.pos])]
      simp [g]
    have hfg : (∑' j, f j * g j) = f i := by
      rw [tsum_eq_single i (fun j hj ↦ by simp [g, Pi.single_eq_of_ne hj])]
      simp [g]
    simpa only [hfg, hg, one_rpow, mul_one] using h g (hg.trans_ne one_ne_top)
  rw [rpow_inv_le_iff hpq.pos, _root_.tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  set S := ∑ i ∈ s, f i ^ p
  have hS : S ≠ ∞ := ENNReal.sum_ne_top.2 fun i _ ↦
    rpow_ne_top_of_nonneg hpq.nonneg (ne_top_of_le_ne_top hC (hf i))
  let g : ι → ℝ≥0∞ := (↑s : Set ι).indicator (fun i ↦ f i ^ (p - 1))
  have hg : (∑' i, g i ^ q) = S := by
    rw [tsum_eq_sum (s := s) (fun i hi ↦ by simp [g, hi, hpq.symm.pos])]
    exact Finset.sum_congr rfl fun i hi ↦ by
      simp [g, hi, ← rpow_mul, hpq.sub_one_mul_conj]
  have hfg : (∑' i, f i * g i) = S := by
    rw [tsum_eq_sum (s := s) (fun i hi ↦ by simp [g, hi])]
    exact Finset.sum_congr rfl fun i hi ↦ by
      dsimp only [g]
      rw [Set.indicator_of_mem hi]
      nth_rw 1 [← rpow_one (f i)]
      rw [← rpow_add_of_nonneg _ _ zero_le_one hpq.sub_one_pos.le, add_comm (1 : ℝ),
        sub_add_cancel]
  have hS' : S ≤ C * S ^ q⁻¹ := by simpa only [hg, hfg] using h g (hg.trans_ne hS)
  rw [← rpow_inv_le_iff hpq.pos, ← hpq.symm.one_sub_inv]
  exact rpow_one_sub_le_of_le_mul_rpow (inv_lt_one_of_one_lt₀ hpq.symm.lt) hS hS'

/-- An `ℓ^p` bound for the image of a family under a nonnegative matrix follows from the
corresponding bilinear bound tested against families of finite `ℓ^q` norm. -/
theorem tsum_rpow_tsum_mul_le_of_forall_tsum_tsum_mul_le {ι κ : Type*} {k : ι → κ → ℝ≥0∞}
    {a : ι → ℝ≥0∞} {C : ℝ≥0∞} {p q : ℝ} (hpq : p.HolderConjugate q)
    (h : ∀ b : κ → ℝ≥0∞, (∑' j, b j ^ q) ≠ ∞ →
      ∑' i, ∑' j, k i j * a i * b j ≤ C * (∑' i, a i ^ p) ^ p⁻¹ * (∑' j, b j ^ q) ^ q⁻¹) :
    ∑' j, (∑' i, k i j * a i) ^ p ≤ C ^ p * ∑' i, a i ^ p := by
  have h' := rpow_tsum_le_of_forall_tsum_mul_le (f := fun j ↦ ∑' i, k i j * a i) hpq
    (C := C * (∑' i, a i ^ p) ^ p⁻¹) (fun b hb ↦ by
      simp_rw [← ENNReal.tsum_mul_right]
      rw [tsum_comm]
      exact h b hb)
  rwa [rpow_inv_le_iff hpq.pos, mul_rpow_of_nonneg _ _ hpq.nonneg,
    rpow_inv_rpow hpq.ne_zero] at h'

end ENNReal
