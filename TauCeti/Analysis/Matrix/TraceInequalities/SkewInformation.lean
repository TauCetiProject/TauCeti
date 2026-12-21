/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.TraceInequalities.Lieb
import Mathlib.Analysis.MeanInequalities

/-!
# Wigner–Yanase–Dyson skew information

For a positive semidefinite matrix `ρ`, a Hermitian observable `K` and `p ∈ [0, 1]`, we use
`Iₚ(ρ, K) = re Tr (ρ K²) - re Tr (ρ^p K ρ^(1 - p) K)`, where `ρ^p = cfc (fun x : ℝ ↦ x ^ p) ρ`.
Since `ρ^0 = 1` even for singular matrices, the skew information vanishes at both endpoints.

* `Matrix.PosSemidef.wignerYanaseDyson_nonneg` states that `Iₚ(ρ, K) ≥ 0` over any `RCLike` field.
* `Matrix.IsHermitian.convexOn_wignerYanaseDyson` states that for complex matrices,
  `Iₚ(ρ, K)` is convex in `ρ` on the entire positive semidefinite cone.

See R. Bhatia, *Matrix Analysis*, (IX.45)–(IX.46), p. 274 (with the opposite sign),
and B. Simon, *Loewner's Theorem on Monotone Matrix Functions*, Notes, p. 391.
-/

public section

open Set
open scoped MatrixOrder ComplexOrder

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}

/-- The Wigner–Yanase–Dyson skew information of a Hermitian observable is nonnegative. -/
theorem PosSemidef.wignerYanaseDyson_nonneg {𝕜 : Type*} [RCLike 𝕜] {ρ K : Matrix ι ι 𝕜}
    (hρ : ρ.PosSemidef) (hK : K.IsHermitian)
    (hp : p ∈ Icc (0 : ℝ) 1) :
    0 ≤ RCLike.re (ρ * K * K).trace -
      RCLike.re (cfc (fun x : ℝ ↦ x ^ p) ρ * K * cfc (fun x : ℝ ↦ x ^ (1 - p)) ρ * K).trace := by
  have expand (f g : ℝ → ℝ) :=
    hρ.isHermitian.re_trace_cfc_mul_mul_cfc_mul_conjTranspose hρ.isHermitian K f g
  simp only [hK.eq] at expand
  -- Both arithmetic terms have the same trace by cyclicity, so we need no reindexing.
  have hleft := expand (fun x ↦ x) (fun _ ↦ 1)
  have hright := expand (fun _ ↦ 1) (fun x ↦ x)
  simp only [cfc_const_one ℝ ρ hρ.isHermitian.isSelfAdjoint,
    cfc_id' ℝ ρ hρ.isHermitian.isSelfAdjoint, one_mul, mul_one] at hleft hright
  rw [sub_nonneg, expand]
  calc
    _ ≤ p * RCLike.re (ρ * K * K).trace + (1 - p) * RCLike.re (K * ρ * K).trace := by
      rw [hleft, hright]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      rw [← mul_assoc, ← mul_assoc (1 - p), ← add_mul]
      exact mul_le_mul_of_nonneg_right (Real.geom_mean_le_arith_mean2_weighted hp.1
        (sub_nonneg.mpr hp.2) (hρ.eigenvalues_nonneg i) (hρ.eigenvalues_nonneg j)
        (by ring)) (sq_nonneg _)
    _ = _ := by rw [← trace_mul_cycle ρ K K]; ring

variable {K : Matrix ι ι ℂ}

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
