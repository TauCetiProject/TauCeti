/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import TauCeti.QuantumGroups.TwoSidedBoson.Basic

/-!
# Different divided-power levels of boson strings are orthogonal for a contravariant form

Let `l`, `L` be the left multiplication and the left removal operator of a
`TauCeti.TwoSidedBoson` with parameter `p ≠ p⁻¹`, and let `φ` be a bilinear form for which `l` and
`c L` are adjoint to each other, on both sides, for a constant `c`. On Lusztig's half algebra this
holds with `c = 1` for Kashiwara's form and with `c = (1 - p²)⁻¹` for Lusztig's form. This file
computes `φ` on the divided powers `l^(a) x`, `l^(b) y` of vectors `x`, `y` with `L x = L y = 0`.

## Main results

* `TauCeti.TwoSidedBoson.apply_dividedLeft_dividedLeft`: in this situation `φ (l^(a) x) (l^(b) y)`
  is zero for `a ≠ b`, and for `a = b` it is `φ x y` times `cᵃ ∏ (1 + p² + ⋯ + p^(2s))⁻¹`, over
  `s < a`.

## References

* M. Kashiwara, *On crystal bases of the q-analogue of universal enveloping algebras*, Duke
  Math. J. 63 (1991), §§3.4, 5.1.
* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §§1.2, 1.4.
-/

public section

open Finset

namespace TauCeti.TwoSidedBoson

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {p : K} (M : TwoSidedBoson p V)

/-- **Different divided-power levels of the strings are orthogonal.** Let `φ` be a bilinear form for
which left multiplication `l` and `c` times the left removal operator `L` are adjoint to each other,
on both sides, and let `x`, `y` be killed by `L`. If `p ≠ p⁻¹`, then `φ (l^(a) x) (l^(b) y)` is
zero for `a ≠ b`, and for `a = b` it is `cᵃ ∏ (1 + p² + ⋯ + p^(2s))⁻¹ φ x y`, over `s < a`. -/
theorem apply_dividedLeft_dividedLeft {φ : LinearMap.BilinForm K V} {c : K}
    (hl : LinearMap.IsAdjointPair φ φ M.mulLeft (c • M.removeLeft : Module.End K V))
    (hr : LinearMap.IsAdjointPair φ φ (c • M.removeLeft : Module.End K V) M.mulLeft) {x y : V}
    (hx : M.removeLeft x = 0) (hy : M.removeLeft y = 0) (hp : p - p⁻¹ ≠ 0) (a b : ℕ) :
    φ (M.dividedLeft a x) (M.dividedLeft b y) =
      if a = b then
        c ^ a * (∏ s ∈ range a, (∑ k ∈ range (s + 1), p ^ (2 * k))⁻¹) * φ x y else 0 := by
  induction a generalizing b with
  | zero =>
    rcases b with _ | b
    · simp
    · rw [M.dividedLeft_succ, map_smul, ← hr]
      simp [hx]
  | succ a ih =>
    rcases b with _ | b
    · rw [M.dividedLeft_succ, LinearMap.map_smul₂, hl]
      simp [hy]
    by_cases hb : quantumFactorial p (b + 1) = 0
    · -- here `l^(b+1) = 0`, and for `a = b` a factor on the right is zero
      rw [M.dividedLeft_apply (b + 1), hb, inv_zero, zero_smul, map_zero]
      split_ifs with hab
      · obtain rfl : a = b := Nat.succ_injective hab
        obtain ⟨s, hs, h⟩ := quantumFactorial_eq_zero_iff.1 hb
        rw [prod_eq_zero (mem_range.2 hs), mul_zero, zero_mul]
        rw [sum_range_pow_two_mul_eq_pow_mul_quantumInteger hp, h, mul_zero, inv_zero]
      · rfl
    · have hsum : (∑ k ∈ range (a + 1), p ^ (2 * k))⁻¹ =
          (quantumInteger p ((a : ℤ) + 1))⁻¹ * p ^ (-a : ℤ) := by
        rw [sum_range_pow_two_mul_eq_pow_mul_quantumInteger hp, mul_inv_rev, zpow_neg,
          zpow_natCast]
      have hL : (c • M.removeLeft : Module.End K V) (M.dividedLeft (b + 1) y) =
          (c * p ^ (-b : ℤ)) • M.dividedLeft b y := by
        simp [M.removeLeft_dividedLeft_succ hb, hy, mul_smul]
      rw [M.dividedLeft_succ a x, LinearMap.map_smul₂, hl, hL, map_smul, ih]
      by_cases hab : a = b
      · subst hab
        simp only [ite_true, smul_eq_mul, prod_range_succ, hsum]
        ring
      · simp [hab]

end TauCeti.TwoSidedBoson
