/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Inequalities.HomogeneousKernel.Basic

import TauCeti.Analysis.MeanInequalities.Holder

/-!
# Operator bounds for series with a homogeneous kernel

When the weighted sections of a nonnegative kernel homogeneous of degree `-1` decrease, the
kernel sampled at positive integers acts on sequences with operator bound `kernelConstant K p`.
The same constant bounds the transposed operator at the conjugate exponent. These are the
operator forms of Hardy–Littlewood–Pólya, *Inequalities*, Theorem 318 (b) and (c), p. 228.
The bounds apply to arbitrary extended nonnegative sequences.
-/

public section

open Set
open scoped ENNReal

namespace TauCeti

variable {K : ℝ → ℝ → ℝ≥0∞}

/-- **The series operator bound for a kernel homogeneous of degree `-1`.** If the two weighted
sections decrease on `(0, ∞)`, then the sequence `n ↦ ∑' m, K (m + 1) (n + 1) * a m` has
its sum of `p`-th powers bounded by `(kernelConstant K p) ^ p * ∑' m, a m ^ p`. -/
theorem tsum_rpow_tsum_kernel_le
    (hK : ∀ c x y : ℝ, 0 < c → 0 < x → 0 < y → K (c * x) (c * y) = (ENNReal.ofReal c)⁻¹ * K x y)
    {p q : ℝ} (hpq : p.HolderConjugate q)
    (hdec₁ : AntitoneOn (fun x ↦ K x 1 * ENNReal.ofReal (x ^ (-p⁻¹))) (Ioi 0))
    (hdec₂ : AntitoneOn (fun y ↦ K 1 y * ENNReal.ofReal (y ^ (-q⁻¹))) (Ioi 0))
    (a : ℕ → ℝ≥0∞) :
    ∑' n : ℕ, (∑' m : ℕ, K ((m : ℝ) + 1) ((n : ℝ) + 1) * a m) ^ p ≤
      kernelConstant K p ^ p * ∑' m, a m ^ p :=
  ENNReal.tsum_rpow_tsum_mul_le_of_forall_tsum_tsum_mul_le hpq fun b _ ↦
    tsum_tsum_kernel_le hK hpq hdec₁ hdec₂ a b

/-- **The transposed series operator bound.** Under the same weighted section conditions,
the transposed kernel acts on sequences with exponent `q` and the same constant
`kernelConstant K p`. -/
theorem tsum_rpow_tsum_kernel_transpose_le
    (hK : ∀ c x y : ℝ, 0 < c → 0 < x → 0 < y → K (c * x) (c * y) = (ENNReal.ofReal c)⁻¹ * K x y)
    {p q : ℝ} (hpq : p.HolderConjugate q)
    (hdec₁ : AntitoneOn (fun x ↦ K x 1 * ENNReal.ofReal (x ^ (-p⁻¹))) (Ioi 0))
    (hdec₂ : AntitoneOn (fun y ↦ K 1 y * ENNReal.ofReal (y ^ (-q⁻¹))) (Ioi 0))
    (b : ℕ → ℝ≥0∞) :
    ∑' m : ℕ, (∑' n : ℕ, K ((m : ℝ) + 1) ((n : ℝ) + 1) * b n) ^ q ≤
      kernelConstant K p ^ q * ∑' n, b n ^ q := by
  rw [← kernelConstant_transpose hK hpq]
  exact tsum_rpow_tsum_kernel_le (K := fun x y ↦ K y x)
    (fun c x y hc hx hy ↦ hK c y x hc hy hx) hpq.symm hdec₂ hdec₁ b

end TauCeti
