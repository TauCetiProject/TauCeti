/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.TraceInequalities.Lieb
import Mathlib.Analysis.MeanInequalities

/-!
# Wigner–Yanase–Dyson skew information

For `0 < p < 1`, skew information measures the failure of a state `ρ` to commute with
a Hermitian observable `K`. We work on the whole positive semidefinite cone.
The power at exponent zero is the identity even for singular matrices.

* `Matrix.PosSemidef.wignerYanaseDyson_nonneg` follows by weighted AM–GM in an eigenbasis.
* `Matrix.IsHermitian.convexOn_wignerYanaseDyson` restricts
  `TauCeti.re_trace_lieb_jointly_concave` to equal arguments.

See R. Bhatia, *Matrix Analysis*, (IX.45)–(IX.46), p. 274 (with the opposite sign),
and B. Simon, *Loewner's Theorem on Monotone Matrix Functions*, Notes, p. 391.
-/

public section

open Set
open scoped MatrixOrder ComplexOrder

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ K : Matrix ι ι ℂ} {p : ℝ}

/-- The Wigner–Yanase–Dyson skew information of a Hermitian observable is nonnegative. -/
theorem PosSemidef.wignerYanaseDyson_nonneg (hρ : ρ.PosSemidef) (hK : K.IsHermitian)
    (hp : p ∈ Icc (0 : ℝ) 1) :
    0 ≤ (ρ * K * K).trace.re -
      (cfc (fun x : ℝ ↦ x ^ p) ρ * K * cfc (fun x : ℝ ↦ x ^ (1 - p)) ρ * K).trace.re := by
  -- Adapt the diagonalization in Matrix.IsHermitian.trace_cfc_mul_cfc, inserting K
  -- between the two functions of the same matrix. See FunctionalCalculus.lean at
  -- TauCeti commit 59c6e4584d9d4582b7963d3556b436844110024f.
  let U : Matrix ι ι ℂ := ↑hρ.isHermitian.eigenvectorUnitary
  let W := star U * K * U
  let a := hρ.isHermitian.eigenvalues
  have hW : star W = W := by simp [W, hK.isSelfAdjoint.star_eq, mul_assoc]
  have expand (f g : ℝ → ℝ) :
      (cfc f ρ * K * cfc g ρ * K).trace.re =
        ∑ i, ∑ j, f (a i) * g (a j) * ‖W i j‖ ^ 2 := by
    let D (f : ℝ → ℝ) := diagonal (RCLike.ofReal ∘ f ∘ a : ι → ℂ)
    have hd (f : ℝ → ℝ) : cfc f ρ = U * D f * star U := by
      rw [hρ.isHermitian.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    have ht : (cfc f ρ * K * cfc g ρ * K).trace = (D f * W * D g * star W).trace := by
      rw [hd, hd, hW]
      simp only [W, mul_assoc]
      rw [trace_mul_comm U]
      simp only [mul_assoc]
    rw [ht, trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [D, mul_diagonal, diagonal_mul, star_apply, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal, Complex.star_def]
    rw [mul_right_comm _ (W i j), mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
      zero_mul, mul_zero, sub_zero, add_zero]
  -- Both arithmetic terms have the same trace by cyclicity, so we need no reindexing.
  have hleft := expand (fun x ↦ x) (fun _ ↦ 1)
  have hright := expand (fun _ ↦ 1) (fun x ↦ x)
  simp only [cfc_const_one ℝ ρ hρ.isHermitian.isSelfAdjoint,
    cfc_id' ℝ ρ hρ.isHermitian.isSelfAdjoint, one_mul, mul_one] at hleft hright
  rw [sub_nonneg, expand]
  calc
    _ ≤ p * (ρ * K * K).trace.re + (1 - p) * (K * ρ * K).trace.re := by
      rw [hleft, hright]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      rw [← mul_assoc, ← mul_assoc (1 - p), ← add_mul]
      exact mul_le_mul_of_nonneg_right (Real.geom_mean_le_arith_mean2_weighted hp.1
        (sub_nonneg.mpr hp.2) (hρ.eigenvalues_nonneg i) (hρ.eigenvalues_nonneg j)
        (by ring)) (sq_nonneg _)
    _ = _ := by rw [← trace_mul_cycle ρ K K]; ring

/-- The Wigner–Yanase–Dyson skew information is convex in the positive semidefinite state. -/
theorem IsHermitian.convexOn_wignerYanaseDyson (hK : K.IsHermitian) (hp : p ∈ Icc (0 : ℝ) 1) :
    ConvexOn ℝ {ρ : Matrix ι ι ℂ | ρ.PosSemidef} (fun ρ ↦ (ρ * K * K).trace.re -
      (cfc (fun x : ℝ ↦ x ^ p) ρ * K * cfc (fun x : ℝ ↦ x ^ (1 - p)) ρ * K).trace.re) := by
  refine ⟨fun A hA B hB a b ha hb _ ↦ (PosSemidef.smul hA ha).add (PosSemidef.smul hB hb), ?_⟩
  intro A hA B hB a b ha hb hab
  have h := TauCeti.re_trace_lieb_jointly_concave hp.1 (sub_nonneg.mpr hp.2)
    (by linarith) K hA hB hA hB (t := b) ⟨hb, by linarith⟩
  rw [hK.eq, show 1 - b = a by linarith] at h
  have cyc (X Y : Matrix ι ι ℂ) : (X * K * Y * K).trace = (K * X * K * Y).trace := by
    rw [trace_mul_cycle, ← mul_assoc]
  simp only [cyc, add_mul, smul_mul_assoc, trace_add, trace_smul, Complex.add_re,
    Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, smul_eq_mul]
  linarith

end Matrix
