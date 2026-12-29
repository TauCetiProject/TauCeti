/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.CayleyBasis
public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.Basic
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.ElementaryPairs
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.InvSub

/-!
# The rational eigenfunctions of the Hilbert transform

The functions `φ_n (t) = (1 + i t) ^ n / (1 - i t) ^ (n + 1)`, `n ∈ ℤ`, are eigenfunctions of the
Hilbert transform `H f (x) = π⁻¹ p.v. ∫ f(y) / (x - y) dy`: at every point `x` of the line,
`H φ_n (x) = -i φ_n (x)` for `n ≥ 0` and `H φ_n (x) = i φ_n (x)` for `n < 0`. Up to the factor
`π ^ (-1/2)` they are the Hilbert basis `TauCeti.cayleyRationalBasis` of `L²(ℝ)`.

The proof rests on the recurrence `φ_{n+1} (t) = 2 i φ_n(t) / (t + i) - φ_n(t)` and on the rule
`TauCeti.HasHilbertTransformAt.inv_sub_smul` for the division by a linear factor. The integral of
`φ_n(t) / (t + i)`, which enters this rule, is a multiple of an inner product of two members of the
basis and is `0` for `n ≥ 0`, so the eigenvalue `-i` passes from `φ_n` to `φ_{n+1}`. The case
`n < 0` follows by conjugation.

## Main results

* `TauCeti.hasHilbertTransformAt_cayleyRational`, `TauCeti.hilbertTransform_cayleyRational`: the
  eigenvalue equation for the normalized functions `TauCeti.cayleyRational n`.
* `TauCeti.hasHilbertTransformAt_cayley`: the eigenvalue equation for `φ_n`.

## References

* F. W. King, *Hilbert Transforms*, Volume 1, Cambridge University Press, 2009, (4.328)–(4.344),
  pp. 195–197.

A prior formalization is in B. Braams, `lean-SFIT` (<https://github.com/bjbraams/lean-SFIT>), file
`SFIT/Hilbert/Cayley.lean`, `SFIT.Hilbert.hasHilbertTransformAt_cayley`, which expands `φ_n` in
powers of `(t ± i)⁻¹` instead.
-/

public section

open Complex Filter MeasureTheory
open scoped Real

namespace TauCeti

/-- The factor `1 - i t`, in terms of `t + i`. -/
private theorem one_sub_I_mul (t : ℝ) : 1 - I * t = -I * ((t : ℂ) - -I) := by
  linear_combination I_sq

/-- `φ_0` is a multiple of the Cauchy kernel at `-i`. -/
private theorem cayleyRational_zero (t : ℝ) :
    cayleyRational 0 t = (√π : ℂ)⁻¹ * I * ((t : ℂ) - -I)⁻¹ := by
  rw [cayleyRational_def, zpow_zero, zero_add, zpow_one, one_sub_I_mul, one_div, mul_inv, inv_neg,
    inv_I, neg_neg, mul_assoc]

/-- The product of `φ_n` with the Cauchy kernel at `-i` is a multiple of `φ_0 φ_n`. -/
private theorem inv_sub_mul_cayleyRational (n : ℤ) (t : ℝ) :
    ((t : ℂ) - -I)⁻¹ * cayleyRational n t =
      -(√π : ℂ) * I * (cayleyRational 0 t * cayleyRational n t) := by
  have hπ : (√π : ℂ) * (√π : ℂ)⁻¹ = 1 :=
    mul_inv_cancel₀ (ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 Real.pi_pos))
  rw [cayleyRational_zero]
  linear_combination (((t : ℂ) - -I)⁻¹ * cayleyRational n t) * (I_sq * (√π : ℂ) * (√π : ℂ)⁻¹ - hπ)

/-- The recurrence `φ_{n+1} = 2 i φ_n / (t + i) - φ_n`. -/
private theorem cayleyRational_add_one (n : ℤ) (t : ℝ) :
    cayleyRational (n + 1) t =
      2 * I * (((t : ℂ) - -I)⁻¹ * cayleyRational n t) - cayleyRational n t := by
  have h₂ : 1 - I * (t : ℂ) ≠ 0 := ne_zero_of_re_pos (by simp)
  have h₃ : 1 + I * (t : ℂ) ≠ 0 := ne_zero_of_re_pos (by simp)
  have h₄ : (t : ℂ) - -I = I * (1 - I * t) := by linear_combination (t : ℂ) * I_sq
  rw [cayleyRational_def, cayleyRational_def, zpow_add_one₀ h₂ (n + 1), zpow_add_one₀ h₃, h₄]
  field_simp
  ring

/-- For `n ≥ 0` the eigenvalue is `-i`. -/
private theorem hasHilbertTransformAt_cayleyRational_natCast (n : ℕ) (x : ℝ) :
    HasHilbertTransformAt (cayleyRational n) (-I * cayleyRational n x) x := by
  induction n with
  | zero =>
    have h := (hasHilbertTransformAt_inv_ofReal_sub (z := -I) (by simp) x).const_smul
      ((√π : ℂ)⁻¹ * I)
    convert h using 1
    · ext t
      simp [cayleyRational_zero]
    · simp [cayleyRational_zero, Real.sign_of_neg]
      ring
  | succ n ih =>
    have hmem := memLp_cayleyRational n
    have hg : Integrable fun t : ℝ ↦ ((t : ℂ) - -I)⁻¹ • cayleyRational n t := by
      simp only [smul_eq_mul, inv_sub_mul_cayleyRational]
      exact ((memLp_cayleyRational 0).integrable_mul hmem).const_mul _
    have hint : ∫ t : ℝ, ((t : ℂ) - -I)⁻¹ • cayleyRational n t = 0 := by
      simp only [smul_eq_mul, inv_sub_mul_cayleyRational, integral_const_mul,
        integral_cayleyRational_mul_cayleyRational]
      rw [ite_eq_right (by omega), mul_zero]
    have hrec : cayleyRational (n + 1 : ℕ) =
        (2 * I) • (fun t : ℝ ↦ ((t : ℂ) - -I)⁻¹ • cayleyRational n t) - cayleyRational n := by
      ext t
      simp only [Nat.cast_add_one, cayleyRational_add_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hz : (x : ℂ) ≠ -I := fun h ↦ by simpa using congrArg im h
    rw [hrec]
    convert ((ih.inv_sub_smul hz hg).const_smul (2 * I)).sub ih
      (eventually_nhdsWithin_of_forall fun ε hε ↦ integrableOn_inv_sub_smul_of_memLp le_rfl
        ENNReal.one_ne_top (memLp_one_iff_integrable.2 (hg.smul (2 * I))) x hε)
      (eventually_nhdsWithin_of_forall fun ε hε ↦ integrableOn_inv_sub_smul_of_memLp one_le_two
        ENNReal.ofNat_ne_top hmem x hε) using 1
    rw [hint, smul_zero, add_zero]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- **The rational eigenfunctions of the Hilbert transform**, normalized in `L²(ℝ)`. For
`φ_n (t) = π ^ (-1/2) (1 + i t) ^ n / (1 - i t) ^ (n + 1)` the principal value `H φ_n (x)` exists at
every point `x`, and it is `-i φ_n (x)` for `n ≥ 0` and `i φ_n (x)` for `n < 0`. -/
theorem hasHilbertTransformAt_cayleyRational (n : ℤ) (x : ℝ) :
    HasHilbertTransformAt (cayleyRational n) ((if 0 ≤ n then -I else I) * cayleyRational n x)
      x := by
  split_ifs with hn
  · lift n to ℕ using hn
    exact hasHilbertTransformAt_cayleyRational_natCast n x
  · -- `φ_n` is the conjugate of `φ_{-n-1}`.
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -n - 1)
    obtain rfl : n = -m - 1 := by omega
    have h := (hasHilbertTransformAt_cayleyRational_natCast m x).continuousLinearMap_comp
      (eventually_nhdsWithin_of_forall fun ε hε ↦ integrableOn_inv_sub_smul_of_memLp one_le_two
        ENNReal.ofNat_ne_top (memLp_cayleyRational m) x hε) conjCLE.toContinuousLinearMap
    simpa [conj_cayleyRational] using h

/-- The Hilbert transform of `φ_n (t) = π ^ (-1/2) (1 + i t) ^ n / (1 - i t) ^ (n + 1)` is `-i φ_n`
for `n ≥ 0` and `i φ_n` for `n < 0`. -/
@[simp]
theorem hilbertTransform_cayleyRational (n : ℤ) :
    hilbertTransform (cayleyRational n) = (if 0 ≤ n then -I else I) • cayleyRational n :=
  funext fun x ↦ (hasHilbertTransformAt_cayleyRational n x).hilbertTransform_eq

/-- **The rational eigenfunctions of the Hilbert transform.** For
`φ_n (t) = (1 + i t) ^ n / (1 - i t) ^ (n + 1)` the principal value `H φ_n (x)` exists at every
point `x`, and it is `-i φ_n (x)` for `n ≥ 0` and `i φ_n (x)` for `n < 0`. -/
theorem hasHilbertTransformAt_cayley (n : ℤ) (x : ℝ) :
    HasHilbertTransformAt (fun t : ℝ ↦ (1 + I * t) ^ n / (1 - I * t) ^ (n + 1))
      ((if 0 ≤ n then -I else I) * ((1 + I * x) ^ n / (1 - I * x) ^ (n + 1))) x := by
  have hπ : (√π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 Real.pi_pos)
  have hφ (t : ℝ) : (1 + I * t) ^ n / (1 - I * t) ^ (n + 1) = (√π : ℂ) • cayleyRational n t := by
    rw [cayleyRational_def, smul_eq_mul, mul_inv_cancel_left₀ hπ]
  simp only [hφ, mul_smul_comm]
  exact (hasHilbertTransformAt_cayleyRational n x).const_smul (√π : ℂ)

end TauCeti
