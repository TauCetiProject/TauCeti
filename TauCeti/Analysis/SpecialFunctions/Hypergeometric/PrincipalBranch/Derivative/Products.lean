/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Derivative.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Contiguous
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Transformations
import TauCeti.Analysis.Calculus.IteratedDeriv.Weighted
import TauCeti.Analysis.Complex.RealDeriv
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.Derivative
import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.Gauss
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Derivatives of the Gauss hypergeometric function on the cut plane

Write `𝐅(a, b; c; z) = Complex.regularizedGaussHypergeometric a b c z` for the principal branch of
the regularized Gauss function on the cut plane `1 - z ∈ slitPlane`, and
`F(a, b; c; z) = Γ(c) 𝐅(a, b; c; z) = Complex.gaussHypergeometric a b c z`. This file proves
DLMF 15.5.3–15.5.9 for products of these functions with principal powers of `z` and `1 - z`.

The formulas for `𝐅` hold for all complex `a`, `b`, `c` and all `n : ℕ`. So do those for `F` in
which the third parameter does not decrease, where both sides are `0` at the poles of `Γ(c)`; where
it decreases to `c - n`, we require only `(c - n)ₙ ≠ 0`. The operators
`(z d/dz z)ⁿ` and `((1 - z) d/dz (1 - z))ⁿ` of DLMF are the `n`-th iterates of
`g ↦ (z ↦ z (d/dz)(z g(z)))` and of `g ↦ (z ↦ (1 - z) (d/dz)((1 - z) g(z)))`. Formulas with a
power of `z` are on the cut plane with `z ∈ slitPlane`.

DLMF 15.5.3 and 15.5.4 specialize 16.3.3 and 16.3.4, respectively. Euler’s transformation
takes 15.5.3 to 15.5.5, 15.5.2 to 15.5.6, and 15.5.4 to 15.5.9. The contiguous relations
in `PrincipalBranch.Contiguous` give the first steps of 15.5.7 and 15.5.8.

## Main results

* `Complex.iterate_mul_deriv_mul_cpow_mul_regularizedGaussHypergeometric`: DLMF 15.5.3.
* `Complex.iteratedDeriv_cpow_mul_regularizedGaussHypergeometric`: DLMF 15.5.4.
* `Complex.iterate_mul_deriv_mul_cpow_mul_one_sub_cpow_mul_regularizedGaussHypergeometric`:
  DLMF 15.5.5.
* `Complex.iteratedDeriv_one_sub_cpow_mul_regularizedGaussHypergeometric`: DLMF 15.5.6.
* `Complex.iterate_one_sub_mul_deriv_one_sub_cpow_mul_regularizedGaussHypergeometric`:
  DLMF 15.5.7.
* `Complex.iterate_one_sub_mul_deriv_cpow_mul_one_sub_cpow_mul_regularizedGaussHypergeometric`:
  DLMF 15.5.8.
* `Complex.iteratedDeriv_cpow_mul_one_sub_cpow_mul_regularizedGaussHypergeometric`: DLMF 15.5.9.

Each has a companion for `Complex.gaussHypergeometric`, and each of 15.5.3–15.5.9 has its first
step as a `HasDerivAt` statement.

## References

* NIST *Digital Library of Mathematical Functions*, §15.5(i),
  <https://dlmf.nist.gov/15.5.i>.

The statements follow B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
`DLMF/Hypergeometric/Derivatives.lean`, where they are proved for the series on the unit disk.
-/

public section

open Set Filter
open scoped Topology

namespace Complex

variable {a b c z : ℂ}

/-! ### One differentiation of a product with powers -/

/-- The first step of DLMF 15.5.3:
`(d/dz)(z · z^{a - 1} 𝐅(a, b; c; z)) = a z^{a - 1} 𝐅(a + 1, b; c; z)`. -/
theorem hasDerivAt_mul_cpow_mul_regularizedGaussHypergeometric (a b c : ℂ) (hz : z ∈ slitPlane)
    (hz₁ : 1 - z ∈ slitPlane) :
    HasDerivAt (fun t => t * (t ^ (a - 1) * regularizedGaussHypergeometric a b c t))
      (a * (z ^ (a - 1) * regularizedGaussHypergeometric (a + 1) b c z)) z := by
  have hd : z ∈ hgDomain (a ::ₘ {b}) {c} := by
    rw [hgDomain_of_card_eq (by simp)]
    exact hz₁
  simpa only [← Multiset.insert_eq_cons,
    regularizedGeneralizedHypergeometric_pair_singleton, mul_assoc]
    using hasDerivAt_mul_cpow_mul_regularizedGeneralizedHypergeometric (by simp) hz hd

/-- The first step of DLMF 15.5.4:
`(d/dz)(z^{c - 1} 𝐅(a, b; c; z)) = z^{c - 2} 𝐅(a, b; c - 1; z)`. -/
theorem hasDerivAt_cpow_mul_regularizedGaussHypergeometric (a b c : ℂ) (hz : z ∈ slitPlane)
    (hz₁ : 1 - z ∈ slitPlane) :
    HasDerivAt (fun t => t ^ (c - 1) * regularizedGaussHypergeometric a b c t)
      (z ^ (c - 2) * regularizedGaussHypergeometric a b (c - 1) z) z := by
  have hd : z ∈ hgDomain {a, b} (c ::ₘ (0 : Multiset ℂ)) := by
    rw [hgDomain_of_card_eq (by simp)]
    exact hz₁
  simpa only [Multiset.cons_zero, regularizedGeneralizedHypergeometric_pair_singleton,
    show c - 1 - 1 = c - 2 by ring]
    using hasDerivAt_cpow_mul_regularizedGeneralizedHypergeometric (by simp) hz hd

-- Euler’s transformation with the complementary parameters, oriented to remove the power.
private theorem one_sub_cpow_mul_eq (a b c z : ℂ) :
    (1 - z) ^ (a + b - c) * regularizedGaussHypergeometric a b c z =
      regularizedGaussHypergeometric (c - a) (c - b) c z := by
  rw [regularizedGaussHypergeometric_euler (c - a) (c - b) c, sub_sub_cancel, sub_sub_cancel,
    show a - (c - b) = a + b - c by ring]

/-- The first step of DLMF 15.5.6: `(d/dz)((1 - z)^{a + b - c} 𝐅(a, b; c; z))
= (c - a) (c - b) (1 - z)^{a + b - c - 1} 𝐅(a, b; c + 1; z)`. -/
theorem hasDerivAt_one_sub_cpow_mul_regularizedGaussHypergeometric (a b c : ℂ)
    (hz : 1 - z ∈ slitPlane) :
    HasDerivAt (fun t => (1 - t) ^ (a + b - c) * regularizedGaussHypergeometric a b c t)
      ((c - a) * (c - b) *
        ((1 - z) ^ (a + b - c - 1) * regularizedGaussHypergeometric a b (c + 1) z)) z := by
  simpa only [show a + b - c - 1 = a + b - (c + 1) by ring,
    one_sub_cpow_mul_eq,
    show c + 1 - a = c - a + 1 by ring,
    show c + 1 - b = c - b + 1 by ring]
    using hasDerivAt_regularizedGaussHypergeometric (c - a) (c - b) c hz

/-- The first step of DLMF 15.5.7: `(d/dz)((1 - z) · (1 - z)^{a - 1} 𝐅(a, b; c; z))
= -a (c - b) (1 - z)^{a - 1} 𝐅(a + 1, b; c + 1; z)`. -/
theorem hasDerivAt_one_sub_mul_one_sub_cpow_mul_regularizedGaussHypergeometric (a b c : ℂ)
    (hz : 1 - z ∈ slitPlane) :
    HasDerivAt (fun t => (1 - t) * ((1 - t) ^ (a - 1) * regularizedGaussHypergeometric a b c t))
      (-(a * (c - b)) *
        ((1 - z) ^ (a - 1) * regularizedGaussHypergeometric (a + 1) b (c + 1) z)) z := by
  have h := ((hasDerivAt_id z).const_sub 1).mul
    ((((hasDerivAt_id z).const_sub 1).cpow_const (c := a - 1) hz).mul
      (hasDerivAt_regularizedGaussHypergeometric a b c hz))
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply, id]
  linear_combination
    -(a - 1) * regularizedGaussHypergeometric a b c z *
      mul_cpow_sub_one (slitPlane_ne_zero hz) (a - 1) +
    (1 - z) ^ (a - 1) * regularizedGaussHypergeometric_contiguous_a_add_one_c_add_one a b c z

/-- The derivative of `z ^ s (1 - z) ^ r 𝐅(a, b; c; z)`, with the lowest powers factored out. -/
private theorem hasDerivAt_cpow_mul_one_sub_cpow_mul (a b c s r : ℂ) (hz : z ∈ slitPlane)
    (hz₁ : 1 - z ∈ slitPlane) :
    HasDerivAt (fun t => t ^ s * (1 - t) ^ r * regularizedGaussHypergeometric a b c t)
      (z ^ (s - 1) * (1 - z) ^ (r - 1) *
        ((s * (1 - z) - r * z) * regularizedGaussHypergeometric a b c z +
          z * (1 - z) *
            (a * b * regularizedGaussHypergeometric (a + 1) (b + 1) (c + 1) z))) z := by
  have h := (((hasDerivAt_id z).cpow_const (c := s) hz).mul
    (((hasDerivAt_id z).const_sub 1).cpow_const (c := r) hz₁)).mul
      (hasDerivAt_regularizedGaussHypergeometric a b c hz₁)
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply, id, ← mul_cpow_sub_one (slitPlane_ne_zero hz) s,
    ← mul_cpow_sub_one (slitPlane_ne_zero hz₁) r]
  ring

/-- The first step of DLMF 15.5.5:
`(d/dz)(z · z^{c - a - 1} (1 - z)^{a + b - c} 𝐅(a, b; c; z))
= (c - a) z^{c - a - 1} (1 - z)^{a + b - c - 1} 𝐅(a - 1, b; c; z)`. -/
theorem hasDerivAt_mul_cpow_mul_one_sub_cpow_mul_regularizedGaussHypergeometric (a b c : ℂ)
    (hz : z ∈ slitPlane) (hz₁ : 1 - z ∈ slitPlane) :
    HasDerivAt
      (fun t => t * (t ^ (c - a - 1) * (1 - t) ^ (a + b - c) *
        regularizedGaussHypergeometric a b c t))
      ((c - a) * (z ^ (c - a - 1) * (1 - z) ^ (a + b - c - 1) *
        regularizedGaussHypergeometric (a - 1) b c z)) z := by
  simpa only [show a + b - c - 1 = a - 1 + b - c by ring,
    mul_assoc,
    one_sub_cpow_mul_eq,
    show c - (a - 1) = c - a + 1 by ring]
    using hasDerivAt_mul_cpow_mul_regularizedGaussHypergeometric (c - a) (c - b) c hz hz₁

/-- The first step of DLMF 15.5.8:
`(d/dz)((1 - z) · z^{c - 1} (1 - z)^{b - c} 𝐅(a, b; c; z))
= z^{c - 2} (1 - z)^{b - c} 𝐅(a - 1, b; c - 1; z)`. -/
theorem hasDerivAt_one_sub_mul_cpow_mul_one_sub_cpow_mul_regularizedGaussHypergeometric
    (a b c : ℂ) (hz : z ∈ slitPlane) (hz₁ : 1 - z ∈ slitPlane) :
    HasDerivAt
      (fun t => (1 - t) * (t ^ (c - 1) * (1 - t) ^ (b - c) *
        regularizedGaussHypergeometric a b c t))
      (z ^ (c - 2) * (1 - z) ^ (b - c) * regularizedGaussHypergeometric (a - 1) b (c - 1) z)
      z := by
  rw [show c - 2 = c - 1 - 1 by ring]
  refine (((hasDerivAt_id z).const_sub 1).mul (hasDerivAt_cpow_mul_one_sub_cpow_mul a b c (c - 1)
    (b - c) hz hz₁)).congr_deriv ?_
  simp only [id, ← mul_cpow_sub_one (slitPlane_ne_zero hz) (c - 1),
    ← mul_cpow_sub_one (slitPlane_ne_zero hz₁) (b - c)]
  linear_combination z ^ (c - 1 - 1) * ((1 - z) * (1 - z) ^ (b - c - 1)) *
    regularizedGaussHypergeometric_contiguous_a_sub_one_c_sub_one a b c z

/-- The first step of DLMF 15.5.9:
`(d/dz)(z^{c - 1} (1 - z)^{a + b - c} 𝐅(a, b; c; z))
= z^{c - 2} (1 - z)^{a + b - c - 1} 𝐅(a - 1, b - 1; c - 1; z)`. -/
theorem hasDerivAt_cpow_mul_one_sub_cpow_mul_regularizedGaussHypergeometric (a b c : ℂ)
    (hz : z ∈ slitPlane) (hz₁ : 1 - z ∈ slitPlane) :
    HasDerivAt
      (fun t => t ^ (c - 1) * (1 - t) ^ (a + b - c) * regularizedGaussHypergeometric a b c t)
      (z ^ (c - 2) * (1 - z) ^ (a + b - c - 1) *
        regularizedGaussHypergeometric (a - 1) (b - 1) (c - 1) z) z := by
  simpa only [show a + b - c - 1 = a - 1 + (b - 1) - (c - 1) by ring,
    mul_assoc,
    one_sub_cpow_mul_eq,
    show c - 1 - (a - 1) = c - a by ring,
    show c - 1 - (b - 1) = c - b by ring]
    using hasDerivAt_cpow_mul_regularizedGaussHypergeometric (c - a) (c - b) c hz hz₁

/-! ### Higher derivatives of `𝐅` -/

/-- **DLMF 15.5.3**, regularized: `(z d/dz z)ⁿ (z^{a - 1} 𝐅(a, b; c; z))
= (a)ₙ z^{a + n - 1} 𝐅(a + n, b; c; z)`, for all complex `a`, `b`, `c`. -/
theorem iterate_mul_deriv_mul_cpow_mul_regularizedGaussHypergeometric (n : ℕ) (a b c : ℂ)
    (hz : z ∈ slitPlane) (hz₁ : 1 - z ∈ slitPlane) :
    (fun g : ℂ → ℂ => fun z => z * deriv (fun t => t * g t) z)^[n]
        (fun t => t ^ (a - 1) * regularizedGaussHypergeometric a b c t) z =
      (ascPochhammer ℂ n).eval a *
        (z ^ (a + n - 1) * regularizedGaussHypergeometric (a + n) b c z) := by
  have hd : z ∈ hgDomain (a ::ₘ {b}) {c} := by
    rw [hgDomain_of_card_eq (by simp)]
    exact hz₁
  simpa only [← Multiset.insert_eq_cons,
    regularizedGeneralizedHypergeometric_pair_singleton, mul_assoc]
    using iterate_cpow_mul_16_3_3 (by simp) n hz hd

/-- **DLMF 15.5.4**, regularized: `(d/dz)ⁿ (z^{c - 1} 𝐅(a, b; c; z))
= z^{c - n - 1} 𝐅(a, b; c - n; z)`, for all complex `a`, `b`, `c`. -/
theorem iteratedDeriv_cpow_mul_regularizedGaussHypergeometric (n : ℕ) (a b c : ℂ)
    (hz : z ∈ slitPlane) (hz₁ : 1 - z ∈ slitPlane) :
    iteratedDeriv n (fun t => t ^ (c - 1) * regularizedGaussHypergeometric a b c t) z =
      z ^ (c - n - 1) * regularizedGaussHypergeometric a b (c - n) z := by
  have hd : z ∈ hgDomain {a, b} (c ::ₘ (0 : Multiset ℂ)) := by
    rw [hgDomain_of_card_eq (by simp)]
    exact hz₁
  simpa only [Multiset.cons_zero, regularizedGeneralizedHypergeometric_pair_singleton]
    using iteratedDeriv_cpow_mul_16_3_4 (by simp) n hz hd

/-- **DLMF 15.5.5**, regularized: `(z d/dz z)ⁿ (z^{c - a - 1} (1 - z)^{a + b - c} 𝐅(a, b; c; z))
= (c - a)ₙ z^{c - a + n - 1} (1 - z)^{a - n + b - c} 𝐅(a - n, b; c; z)`, for all complex `a`, `b`,
`c`. -/
theorem iterate_mul_deriv_mul_cpow_mul_one_sub_cpow_mul_regularizedGaussHypergeometric (n : ℕ)
    (a b c : ℂ) (hz : z ∈ slitPlane) (hz₁ : 1 - z ∈ slitPlane) :
    (fun g : ℂ → ℂ => fun z => z * deriv (fun t => t * g t) z)^[n]
        (fun t => t ^ (c - a - 1) * (1 - t) ^ (a + b - c) *
          regularizedGaussHypergeometric a b c t) z =
      (ascPochhammer ℂ n).eval (c - a) * (z ^ (c - a + n - 1) * (1 - z) ^ (a - n + b - c) *
        regularizedGaussHypergeometric (a - n) b c z) := by
  simpa only [mul_assoc,
    one_sub_cpow_mul_eq,
    show c - (a - n) = c - a + n by ring]
    using iterate_mul_deriv_mul_cpow_mul_regularizedGaussHypergeometric n (c - a) (c - b) c hz hz₁

/-- **DLMF 15.5.6**, regularized: `(d/dz)ⁿ ((1 - z)^{a + b - c} 𝐅(a, b; c; z))
= (c - a)ₙ (c - b)ₙ (1 - z)^{a + b - c - n} 𝐅(a, b; c + n; z)` on the cut plane, for all complex
`a`, `b`, `c`. -/
theorem iteratedDeriv_one_sub_cpow_mul_regularizedGaussHypergeometric (n : ℕ) (a b c : ℂ)
    (hz : 1 - z ∈ slitPlane) :
    iteratedDeriv n (fun t => (1 - t) ^ (a + b - c) * regularizedGaussHypergeometric a b c t) z =
      (ascPochhammer ℂ n).eval (c - a) * (ascPochhammer ℂ n).eval (c - b) *
        ((1 - z) ^ (a + b - c - n) * regularizedGaussHypergeometric a b (c + n) z) := by
  simpa only [show a + b - c - n = a + b - (c + n) by ring,
    one_sub_cpow_mul_eq,
    show c + n - a = c - a + n by ring,
    show c + n - b = c - b + n by ring]
    using iteratedDeriv_regularizedGaussHypergeometric (c - a) (c - b) c n hz

/-- **DLMF 15.5.7**, regularized: `((1 - z) d/dz (1 - z))ⁿ ((1 - z)^{a - 1} 𝐅(a, b; c; z))
= (-1)ⁿ (a)ₙ (c - b)ₙ (1 - z)^{a + n - 1} 𝐅(a + n, b; c + n; z)` on the cut plane, for all complex
`a`, `b`, `c`. -/
theorem iterate_one_sub_mul_deriv_one_sub_cpow_mul_regularizedGaussHypergeometric (n : ℕ)
    (a b c : ℂ) (hz : 1 - z ∈ slitPlane) :
    (fun g : ℂ → ℂ => fun z => (1 - z) * deriv (fun t => (1 - t) * g t) z)^[n]
        (fun t => (1 - t) ^ (a - 1) * regularizedGaussHypergeometric a b c t) z =
      (-1) ^ n * (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval (c - b) *
        ((1 - z) ^ (a + n - 1) * regularizedGaussHypergeometric (a + n) b (c + n) z) := by
  have h := TauCeti.iterate_weight_smul_deriv_smul_eqOn_of_tower (n := n) (fun t => 1 - t)
    (F := fun k t => (-1) ^ k * (ascPochhammer ℂ k).eval a * (ascPochhammer ℂ k).eval (c - b) *
      ((1 - t) ^ (a + k - 1) * regularizedGaussHypergeometric (a + k) b (c + k) t))
    isOpen_setOf_one_sub_mem_slitPlane (fun k _ x hx => by
      refine (TauCeti.weight_smul_deriv_smul_const_smul (fun t => 1 - t) _
        (hasDerivAt_one_sub_mul_one_sub_cpow_mul_regularizedGaussHypergeometric (a + k) b (c + k)
          hx)).trans ?_
      rw [smul_eq_mul, smul_eq_mul, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
        Nat.cast_succ, ← add_assoc, ← add_assoc, add_sub_cancel_right,
        ← mul_cpow_sub_one (slitPlane_ne_zero hx) (a + k)]
      ring) hz
  simpa using h

/-- **DLMF 15.5.8**, regularized:
`((1 - z) d/dz (1 - z))ⁿ (z^{c - 1} (1 - z)^{b - c} 𝐅(a, b; c; z))
= z^{c - n - 1} (1 - z)^{b - c + n} 𝐅(a - n, b; c - n; z)`, for all complex `a`, `b`, `c`. -/
theorem iterate_one_sub_mul_deriv_cpow_mul_one_sub_cpow_mul_regularizedGaussHypergeometric (n : ℕ)
    (a b c : ℂ) (hz : z ∈ slitPlane) (hz₁ : 1 - z ∈ slitPlane) :
    (fun g : ℂ → ℂ => fun z => (1 - z) * deriv (fun t => (1 - t) * g t) z)^[n]
        (fun t => t ^ (c - 1) * (1 - t) ^ (b - c) * regularizedGaussHypergeometric a b c t) z =
      z ^ (c - n - 1) * (1 - z) ^ (b - c + n) *
        regularizedGaussHypergeometric (a - n) b (c - n) z := by
  have h := TauCeti.iterate_weight_smul_deriv_smul_eqOn_of_tower (n := n) (fun t => 1 - t)
    (F := fun k t => t ^ (c - k - 1) * (1 - t) ^ (b - c + k) *
      regularizedGaussHypergeometric (a - k) b (c - k) t)
    isOpen_slitPlane_inter_setOf_one_sub_mem_slitPlane (fun k _ x hx => by
      have hk := hasDerivAt_one_sub_mul_cpow_mul_one_sub_cpow_mul_regularizedGaussHypergeometric
        (a - k) b (c - k) hx.1 hx.2
      simp only [← sub_add b c (k : ℂ)] at hk
      simp only [smul_eq_mul, hk.deriv]
      rw [show c - (k + 1 : ℕ) - 1 = c - k - 2 by push_cast; ring,
        show b - c + (k + 1 : ℕ) = b - c + k + 1 by push_cast; ring,
        show a - ((k + 1 : ℕ) : ℂ) = a - k - 1 by push_cast; ring,
        show c - ((k + 1 : ℕ) : ℂ) = c - k - 1 by push_cast; ring,
        TauCeti.cpow_add_one_of_ne_zero (slitPlane_ne_zero hx.2)]
      ring) ⟨hz, hz₁⟩
  simpa using h

/-- **DLMF 15.5.9**, regularized: `(d/dz)ⁿ (z^{c - 1} (1 - z)^{a + b - c} 𝐅(a, b; c; z))
= z^{c - n - 1} (1 - z)^{a + b - c - n} 𝐅(a - n, b - n; c - n; z)`, for all complex `a`, `b`,
`c`. -/
theorem iteratedDeriv_cpow_mul_one_sub_cpow_mul_regularizedGaussHypergeometric (n : ℕ)
    (a b c : ℂ) (hz : z ∈ slitPlane) (hz₁ : 1 - z ∈ slitPlane) :
    iteratedDeriv n
        (fun t => t ^ (c - 1) * (1 - t) ^ (a + b - c) * regularizedGaussHypergeometric a b c t) z =
      z ^ (c - n - 1) * (1 - z) ^ (a + b - c - n) *
        regularizedGaussHypergeometric (a - n) (b - n) (c - n) z := by
  simpa only [show a + b - c - n = a - n + (b - n) - (c - n) by ring,
    mul_assoc,
    one_sub_cpow_mul_eq,
    show c - n - (a - n) = c - a by ring,
    show c - n - (b - n) = c - b by ring]
    using iteratedDeriv_cpow_mul_regularizedGaussHypergeometric n (c - a) (c - b) c hz hz₁

/-! ### Higher derivatives of `F`

The formulas as printed in DLMF, for `F(a, b; c; z) = Γ(c) 𝐅(a, b; c; z)`.
On the cut `[1, ∞)` both sides vanish by the zero extension of `F` and the convention for
`deriv` at points of nondifferentiability. -/

private theorem iterate_weight_mul_deriv_mul_gaussHypergeometric_of_one_sub_notMem_slitPlane
    (p q : ℂ → ℂ) (n : ℕ) (a b c : ℂ) (hz : 1 - z ∉ slitPlane) :
    (fun g : ℂ → ℂ => fun w => p w * deriv (fun u => p u * g u) w)^[n]
      (fun t => q t * gaussHypergeometric a b c t) z = 0 := by
  apply iterate_weight_mul_deriv_mul_eq_zero_of_forall_add_ofReal
  intro t ht
  rw [gaussHypergeometric_of_one_sub_notMem_slitPlane, mul_zero]
  exact fun h => hz (by
    simpa only [sub_add_eq_sub_sub, sub_add_cancel] using TauCeti.add_ofReal_mem_slitPlane h ht)

/-- **DLMF 15.5.3**: `(z d/dz z)ⁿ (z^{a - 1} F(a, b; c; z))
= (a)ₙ z^{a + n - 1} F(a + n, b; c; z)`. At `c ∈ {0, -1, -2, …}` both sides are `0`. -/
theorem iterate_mul_deriv_mul_cpow_mul_gaussHypergeometric (n : ℕ) (a b c : ℂ)
    (hz : z ∈ slitPlane) :
    (fun g : ℂ → ℂ => fun z => z * deriv (fun t => t * g t) z)^[n]
        (fun t => t ^ (a - 1) * gaussHypergeometric a b c t) z =
      (ascPochhammer ℂ n).eval a *
        (z ^ (a + n - 1) * gaussHypergeometric (a + n) b c z) := by
  by_cases hz₁ : 1 - z ∈ slitPlane
  · rw [mul_gaussHypergeometric_eq (fun t => t ^ (a - 1)) (·),
      TauCeti.iterate_weight_mul_deriv_mul_const_mul (fun t => t),
      iterate_mul_deriv_mul_cpow_mul_regularizedGaussHypergeometric n a b c hz hz₁,
      gaussHypergeometric_def]
    ring
  · simpa only [gaussHypergeometric_of_one_sub_notMem_slitPlane hz₁,
      mul_zero] using
      iterate_weight_mul_deriv_mul_gaussHypergeometric_of_one_sub_notMem_slitPlane
        (·) (fun t => t ^ (a - 1)) n a b c hz₁

/-- **DLMF 15.5.4**: `(d/dz)ⁿ (z^{c - 1} F(a, b; c; z))
= (c - n)ₙ z^{c - n - 1} F(a, b; c - n; z)`, for `(c - n)ₙ ≠ 0`. -/
theorem iteratedDeriv_cpow_mul_gaussHypergeometric (n : ℕ) (a b : ℂ)
    (hc : (ascPochhammer ℂ n).eval (c - n) ≠ 0) (hz : z ∈ slitPlane) :
    iteratedDeriv n (fun t => t ^ (c - 1) * gaussHypergeometric a b c t) z =
      (ascPochhammer ℂ n).eval (c - n) *
        (z ^ (c - n - 1) * gaussHypergeometric a b (c - n) z) := by
  by_cases hz₁ : 1 - z ∈ slitPlane
  · rw [mul_gaussHypergeometric_eq (fun t => t ^ (c - 1)) (·), iteratedDeriv_const_mul_field,
      iteratedDeriv_cpow_mul_regularizedGaussHypergeometric n a b c hz hz₁, gaussHypergeometric_def,
      Gamma_eq_ascPochhammer_mul_Gamma_sub hc]
    ring
  · simpa only [one_mul, iteratedDeriv_eq_iterate,
      gaussHypergeometric_of_one_sub_notMem_slitPlane hz₁,
      mul_zero] using
      iterate_weight_mul_deriv_mul_gaussHypergeometric_of_one_sub_notMem_slitPlane
        (fun _ => 1) (fun t => t ^ (c - 1)) n a b c hz₁

/-- **DLMF 15.5.5**: `(z d/dz z)ⁿ (z^{c - a - 1} (1 - z)^{a + b - c} F(a, b; c; z))
= (c - a)ₙ z^{c - a + n - 1} (1 - z)^{a - n + b - c} F(a - n, b; c; z)`. At
`c ∈ {0, -1, -2, …}` both sides are `0`. -/
theorem iterate_mul_deriv_mul_cpow_mul_one_sub_cpow_mul_gaussHypergeometric (n : ℕ) (a b c : ℂ)
    (hz : z ∈ slitPlane) :
    (fun g : ℂ → ℂ => fun z => z * deriv (fun t => t * g t) z)^[n]
        (fun t => t ^ (c - a - 1) * (1 - t) ^ (a + b - c) * gaussHypergeometric a b c t) z =
      (ascPochhammer ℂ n).eval (c - a) * (z ^ (c - a + n - 1) * (1 - z) ^ (a - n + b - c) *
        gaussHypergeometric (a - n) b c z) := by
  by_cases hz₁ : 1 - z ∈ slitPlane
  · rw [mul_gaussHypergeometric_eq (fun t => t ^ (c - a - 1) * (1 - t) ^ (a + b - c)) (·),
      TauCeti.iterate_weight_mul_deriv_mul_const_mul (fun t => t),
      iterate_mul_deriv_mul_cpow_mul_one_sub_cpow_mul_regularizedGaussHypergeometric n a b c hz hz₁,
      gaussHypergeometric_def]
    ring
  · simpa only [gaussHypergeometric_of_one_sub_notMem_slitPlane hz₁,
      mul_zero] using
      iterate_weight_mul_deriv_mul_gaussHypergeometric_of_one_sub_notMem_slitPlane
        (·) (fun t => t ^ (c - a - 1) * (1 - t) ^ (a + b - c)) n a b c hz₁

/-- **DLMF 15.5.6**: `(d/dz)ⁿ ((1 - z)^{a + b - c} F(a, b; c; z))
= ((c - a)ₙ (c - b)ₙ / (c)ₙ) (1 - z)^{a + b - c - n} F(a, b; c + n; z)`. At
`c ∈ {0, -1, -2, …}` both sides are `0`. -/
theorem iteratedDeriv_one_sub_cpow_mul_gaussHypergeometric (n : ℕ) (a b c : ℂ) :
    iteratedDeriv n (fun t => (1 - t) ^ (a + b - c) * gaussHypergeometric a b c t) z =
      (ascPochhammer ℂ n).eval (c - a) * (ascPochhammer ℂ n).eval (c - b) /
          (ascPochhammer ℂ n).eval c *
        ((1 - z) ^ (a + b - c - n) * gaussHypergeometric a b (c + n) z) := by
  by_cases hz : 1 - z ∈ slitPlane
  · rw [mul_gaussHypergeometric_eq (fun t => (1 - t) ^ (a + b - c)) (·),
      iteratedDeriv_const_mul_field,
      iteratedDeriv_one_sub_cpow_mul_regularizedGaussHypergeometric n a b c hz,
      gaussHypergeometric_def, Gamma_eq_Gamma_add_div_ascPochhammer n c]
    ring
  · simpa only [one_mul, iteratedDeriv_eq_iterate,
      gaussHypergeometric_of_one_sub_notMem_slitPlane hz,
      mul_zero] using
      iterate_weight_mul_deriv_mul_gaussHypergeometric_of_one_sub_notMem_slitPlane
        (fun _ => 1) (fun t => (1 - t) ^ (a + b - c)) n a b c hz

/-- **DLMF 15.5.7**: `((1 - z) d/dz (1 - z))ⁿ ((1 - z)^{a - 1} F(a, b; c; z))
= ((-1)ⁿ (a)ₙ (c - b)ₙ / (c)ₙ) (1 - z)^{a + n - 1} F(a + n, b; c + n; z)`. At
`c ∈ {0, -1, -2, …}` both sides are `0`. -/
theorem iterate_one_sub_mul_deriv_one_sub_cpow_mul_gaussHypergeometric (n : ℕ) (a b c : ℂ) :
    (fun g : ℂ → ℂ => fun z => (1 - z) * deriv (fun t => (1 - t) * g t) z)^[n]
        (fun t => (1 - t) ^ (a - 1) * gaussHypergeometric a b c t) z =
      (-1) ^ n * (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval (c - b) /
          (ascPochhammer ℂ n).eval c *
        ((1 - z) ^ (a + n - 1) * gaussHypergeometric (a + n) b (c + n) z) := by
  by_cases hz : 1 - z ∈ slitPlane
  · rw [mul_gaussHypergeometric_eq (fun t => (1 - t) ^ (a - 1)) (·),
      TauCeti.iterate_weight_mul_deriv_mul_const_mul (fun t => 1 - t),
      iterate_one_sub_mul_deriv_one_sub_cpow_mul_regularizedGaussHypergeometric n a b c hz,
      gaussHypergeometric_def, Gamma_eq_Gamma_add_div_ascPochhammer n c]
    ring
  · simpa only [gaussHypergeometric_of_one_sub_notMem_slitPlane hz,
      mul_zero] using
      iterate_weight_mul_deriv_mul_gaussHypergeometric_of_one_sub_notMem_slitPlane
        (1 - ·) (fun t => (1 - t) ^ (a - 1)) n a b c hz

/-- **DLMF 15.5.8**: `((1 - z) d/dz (1 - z))ⁿ (z^{c - 1} (1 - z)^{b - c} F(a, b; c; z))
= (c - n)ₙ z^{c - n - 1} (1 - z)^{b - c + n} F(a - n, b; c - n; z)`, for `(c - n)ₙ ≠ 0`. -/
theorem iterate_one_sub_mul_deriv_cpow_mul_one_sub_cpow_mul_gaussHypergeometric (n : ℕ) (a b : ℂ)
    (hc : (ascPochhammer ℂ n).eval (c - n) ≠ 0) (hz : z ∈ slitPlane) :
    (fun g : ℂ → ℂ => fun z => (1 - z) * deriv (fun t => (1 - t) * g t) z)^[n]
        (fun t => t ^ (c - 1) * (1 - t) ^ (b - c) * gaussHypergeometric a b c t) z =
      (ascPochhammer ℂ n).eval (c - n) * (z ^ (c - n - 1) * (1 - z) ^ (b - c + n) *
        gaussHypergeometric (a - n) b (c - n) z) := by
  by_cases hz₁ : 1 - z ∈ slitPlane
  · rw [mul_gaussHypergeometric_eq (fun t => t ^ (c - 1) * (1 - t) ^ (b - c)) (·),
      TauCeti.iterate_weight_mul_deriv_mul_const_mul (fun t => 1 - t),
      iterate_one_sub_mul_deriv_cpow_mul_one_sub_cpow_mul_regularizedGaussHypergeometric n a b c hz
        hz₁, gaussHypergeometric_def, Gamma_eq_ascPochhammer_mul_Gamma_sub hc]
    ring
  · simpa only [gaussHypergeometric_of_one_sub_notMem_slitPlane hz₁,
      mul_zero] using
      iterate_weight_mul_deriv_mul_gaussHypergeometric_of_one_sub_notMem_slitPlane
        (1 - ·) (fun t => t ^ (c - 1) * (1 - t) ^ (b - c)) n a b c hz₁

/-- **DLMF 15.5.9**: `(d/dz)ⁿ (z^{c - 1} (1 - z)^{a + b - c} F(a, b; c; z))
= (c - n)ₙ z^{c - n - 1} (1 - z)^{a + b - c - n} F(a - n, b - n; c - n; z)`, for `(c - n)ₙ ≠ 0`. -/
theorem iteratedDeriv_cpow_mul_one_sub_cpow_mul_gaussHypergeometric (n : ℕ) (a b : ℂ)
    (hc : (ascPochhammer ℂ n).eval (c - n) ≠ 0) (hz : z ∈ slitPlane) :
    iteratedDeriv n
        (fun t => t ^ (c - 1) * (1 - t) ^ (a + b - c) * gaussHypergeometric a b c t) z =
      (ascPochhammer ℂ n).eval (c - n) * (z ^ (c - n - 1) * (1 - z) ^ (a + b - c - n) *
        gaussHypergeometric (a - n) (b - n) (c - n) z) := by
  by_cases hz₁ : 1 - z ∈ slitPlane
  · rw [mul_gaussHypergeometric_eq (fun t => t ^ (c - 1) * (1 - t) ^ (a + b - c)) (·),
      iteratedDeriv_const_mul_field,
      iteratedDeriv_cpow_mul_one_sub_cpow_mul_regularizedGaussHypergeometric n a b c hz hz₁,
      gaussHypergeometric_def, Gamma_eq_ascPochhammer_mul_Gamma_sub hc]
    ring
  · simpa only [one_mul, iteratedDeriv_eq_iterate,
      gaussHypergeometric_of_one_sub_notMem_slitPlane hz₁,
      mul_zero] using
      iterate_weight_mul_deriv_mul_gaussHypergeometric_of_one_sub_notMem_slitPlane
        (fun _ => 1) (fun t => t ^ (c - 1) * (1 - t) ^ (a + b - c)) n a b c hz₁

end Complex
