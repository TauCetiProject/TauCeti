/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Neville
public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.ImaginaryAxis
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.ODE.ExistUnique
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Derivative
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.ImaginaryTransformation
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Zeros
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.AGM

/-!
# Jacobian elliptic functions for purely imaginary parameters

For `τ = it`, `t > 0`, the functions `sn(·|it)`, `cn(·|it)`, `dn(·|it)`, which are quotients of
theta functions, extend the functions `sn(·, k)`, `cn(·, k)`, `dn(·, k)` of a real variable, which
are defined through the amplitude: both triples solve `s′ = cd`, `c′ = -sd`, `d′ = -k²sc` with the
initial values `(0, 1, 1)`. The imaginary transformation then gives their values at `K + ix`
in terms of the complementary modulus (DLMF Tables 22.4.3 and 22.6.1).

The real-axis proof is adapted from B. Braams, [lean-DLMF](https://github.com/bjbraams/lean-DLMF),
`DLMF/JacobiElliptic/SpecialValues/RealBridges.lean`.
-/

public section

open Complex Set

namespace TauCeti

open TauCeti.Real (jacobiSn jacobiCn jacobiDn legendreK)

/-- For `0 < k² < 1` the real and imaginary quarter periods are independent over `ℝ`. -/
theorem linearIndependent_legendreK_I_mul_legendreK_sqrt {k : ℝ} (hk₀ : k ≠ 0)
    (hk : k ^ 2 < 1) :
    LinearIndependent ℝ ![(legendreK k : ℂ), I * legendreK √(1 - k ^ 2)] := by
  have hKpos := Real.legendreK_pos hk
  have hK'pos := Real.legendreK_pos (Real.sq_sqrt_one_sub_sq_lt_one hk₀)
  refine LinearIndependent.pair_iff.2 fun a b hab ↦ ?_
  simpa [hKpos.ne', hK'pos.ne'] using And.intro (congrArg re hab) (congrArg im hab)

/-- The quarter period at `it` is `K(k(it))` for positive `t` and zero otherwise. -/
theorem jacobiK_I_mul_eq_ite (t : ℝ) :
    jacobiK (I * t) = if 0 < t then (legendreK (thetaModulus (I * t)).re : ℂ) else 0 := by
  rw [jacobiK_def]
  split_ifs with ht
  · exact (legendreK_thetaModulus ht).1.symm
  · simp [jacobiThetaThree_undef (τ := I * t) _ (by simpa using le_of_not_gt ht)]

/-- On the real axis the Neville denominator at `it` is nonzero exactly when `t > 0`. -/
theorem nevilleTheta_n_I_mul_ofReal_ne_zero_iff (t x : ℝ) :
    nevilleTheta .n (I * t) x ≠ 0 ↔ 0 < t := by
  constructor
  · exact fun hn ↦ lt_of_not_ge fun ht ↦ hn (nevilleTheta_undef _ (by simpa using ht) _)
  intro ht h
  obtain ⟨m, n, hmn⟩ := (nevilleTheta_eq_zero_iff (by simpa using ht) x).2.2.2.1 h
  have hK : 0 < legendreK (thetaModulus (I * t)).re := Real.legendreK_pos
    (pow_lt_one₀ (thetaModulus_I_mul_re_pos ht).le
      (Real.thetaModulus_I_mul_re_lt_one t) two_ne_zero)
  rw [jacobiK_I_mul_eq_ite, ite_eq_left ht] at hmn
  have him := congrArg im hmn
  have hodd : ((2 * n + 1 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 * n + 1 ≠ 0)
  push_cast at hodd
  simp [ht.ne', hK.ne', hodd] at him

/-- For `t > 0`, on the real axis `sn(·|it)`, `cn(·|it)`, `dn(·|it)` are the functions of a real
variable with modulus `k = k(it)`. For nonpositive `t` they vanish. -/
private theorem jacobiTau_I_mul_ofReal (t x : ℝ) :
    jacobiSnTau (I * t) x =
      (if 0 < t then (jacobiSn (thetaModulus (I * t)).re x : ℂ) else 0) ∧
      jacobiCnTau (I * t) x =
        (if 0 < t then (jacobiCn (thetaModulus (I * t)).re x : ℂ) else 0) ∧
        jacobiDnTau (I * t) x =
          if 0 < t then (jacobiDn (thetaModulus (I * t)).re x : ℂ) else 0 := by
  rcases le_or_gt t 0 with ht | ht
  · simp [ht.not_gt, jacobiGlaisherTau_def, nevilleTheta_undef (τ := I * t) _ (by simpa using ht)]
  simp only [ite_eq_left ht]
  have hk := pow_lt_one₀ (thetaModulus_I_mul_re_pos ht).le
    (Real.thetaModulus_I_mul_re_lt_one t) two_ne_zero
  have hkτ := Real.ofReal_re_thetaModulus_I_mul t
  set k := (thetaModulus (I * t)).re
  let v : ℂ × ℂ × ℂ → ℂ × ℂ × ℂ := fun p ↦
    (p.2.1 * p.2.2, -(p.1 * p.2.2), -((k : ℂ) ^ 2 * p.1 * p.2.1))
  have hv : ContDiff ℝ 1 v := by fun_prop
  have hf : IsIntegralCurveOn (fun y : ℝ ↦
      (jacobiSnTau (I * t) y, jacobiCnTau (I * t) y, jacobiDnTau (I * t) y)) (fun _ ↦ v) univ := by
    intro y _
    have hy := (nevilleTheta_n_I_mul_ofReal_ne_zero_iff t y).2 ht
    have h3 := (hasDerivAt_jacobiDnTau hy).comp_ofReal
    rw [← hkτ] at h3
    exact ((hasDerivAt_jacobiSnTau hy).comp_ofReal.prodMk
      ((hasDerivAt_jacobiCnTau hy).comp_ofReal.prodMk h3)).hasDerivWithinAt
  have hg : IsIntegralCurveOn (fun y : ℝ ↦ ((jacobiSn k y : ℂ), (jacobiCn k y : ℂ),
      (jacobiDn k y : ℂ))) (fun _ ↦ v) univ := by
    intro y _
    refine (((Real.hasDerivAt_jacobiSn hk y).ofReal_comp.prodMk
      ((Real.hasDerivAt_jacobiCn hk y).ofReal_comp.prodMk
        (Real.hasDerivAt_jacobiDn hk y).ofReal_comp)).congr_deriv ?_).hasDerivWithinAt
    simp [v]
  have h := hf.eqOn_of_contDiffAt hg isPreconnected_univ (fun _ _ ↦ hv.contDiffAt) (mem_univ 0)
    (by simp [ht]) (mem_univ x)
  simpa only [Prod.mk.injEq] using h

/-- On the real axis `sn(x|it)` equals `sn(x, k(it))` for positive `t` and zero otherwise. -/
theorem jacobiSnTau_I_mul_ofReal (t x : ℝ) :
    jacobiSnTau (I * t) x =
      if 0 < t then (jacobiSn (thetaModulus (I * t)).re x : ℂ) else 0 :=
  (jacobiTau_I_mul_ofReal t x).1

/-- On the real axis `cn(x|it)` equals `cn(x, k(it))` for positive `t` and zero otherwise. -/
theorem jacobiCnTau_I_mul_ofReal (t x : ℝ) :
    jacobiCnTau (I * t) x =
      if 0 < t then (jacobiCn (thetaModulus (I * t)).re x : ℂ) else 0 :=
  (jacobiTau_I_mul_ofReal t x).2.1

/-- On the real axis `dn(x|it)` equals `dn(x, k(it))` for positive `t` and zero otherwise. -/
theorem jacobiDnTau_I_mul_ofReal (t x : ℝ) :
    jacobiDnTau (I * t) x =
      if 0 < t then (jacobiDn (thetaModulus (I * t)).re x : ℂ) else 0 :=
  (jacobiTau_I_mul_ofReal t x).2.2

/-! ### The Jacobian functions on the line through `K` and `K + iK′` -/

/-- At parameter `i/t` with `t > 0`, the values of `nd`, `sd` and `cd` at real `x` are
`1/dn`, `sn/dn` and `cn/dn` at `x` for the complementary modulus `k′`. -/
private theorem jacobiGlaisherTau_div_dn_ofReal {t : ℝ} (ht : 0 < t) (x : ℝ) :
    jacobiGlaisherTau .n .d (-1 / (I * t)) x =
        ((jacobiDn (thetaComplModulus (I * t)).re x)⁻¹ : ℝ) ∧
      jacobiGlaisherTau .s .d (-1 / (I * t)) x = ((jacobiSn (thetaComplModulus (I * t)).re x /
        jacobiDn (thetaComplModulus (I * t)).re x : ℝ) : ℂ) ∧
      jacobiGlaisherTau .c .d (-1 / (I * t)) x = ((jacobiCn (thetaComplModulus (I * t)).re x /
        jacobiDn (thetaComplModulus (I * t)).re x : ℝ) : ℂ) := by
  have hn := (nevilleTheta_n_I_mul_ofReal_ne_zero_iff _ x).2 (inv_pos.2 ht)
  rw [Real.neg_one_div_I_mul, ← Real.thetaModulus_I_mul_inv]
  push_cast
  rw [← ofReal_inv, ← (jacobiSnTau_I_mul_ofReal _ x).trans (ite_eq_left (inv_pos.2 ht)),
    ← (jacobiCnTau_I_mul_ofReal _ x).trans (ite_eq_left (inv_pos.2 ht)),
    ← (jacobiDnTau_I_mul_ofReal _ x).trans (ite_eq_left (inv_pos.2 ht))]
  simp only [jacobiGlaisherTau_def, inv_div, div_div_div_cancel_right₀ hn, and_self]

/-- The function `sn` on the line through `K` and `K + iK′`: `sn(K + ix|it) = 1 / dn(x, k′)` for
`t > 0` and real `x`, with `K = K(it)` and `k′ = k′(it)`. -/
theorem jacobiSnTau_jacobiK_add_I_mul {t : ℝ} (ht : 0 < t) (x : ℝ) :
    jacobiSnTau (I * t) (jacobiK (I * t) + I * x) =
      ((jacobiDn (thetaComplModulus (I * t)).re x)⁻¹ : ℝ) := by
  rw [add_comm, jacobiSnTau_add_jacobiK, (jacobiGlaisherTau_I_mul_other_nine _ _).1,
    (jacobiGlaisherTau_div_dn_ofReal ht x).1]

/-- The function `cn` on the line through `K` and `K + iK′`:
`cn(K + ix|it) = -ik′ sn(x, k′) / dn(x, k′)` for real `t` and `x`, with `K = K(it)` and
`k′ = k′(it)`. For `t ≤ 0` both sides are the junk value `0`. -/
theorem jacobiCnTau_jacobiK_add_I_mul (t x : ℝ) :
    jacobiCnTau (I * t) (jacobiK (I * t) + I * x) =
      -I * ((thetaComplModulus (I * t)).re * (jacobiSn (thetaComplModulus (I * t)).re x /
        jacobiDn (thetaComplModulus (I * t)).re x) : ℝ) := by
  rcases le_or_gt t 0 with ht | ht
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef (τ := I * t) _ (by simpa using ht),
      thetaComplModulus_undef (τ := I * t) (by simpa using ht)]
  rw [add_comm, jacobiCnTau_add_jacobiK, (jacobiGlaisherTau_I_mul_other_nine _ _).2.1,
    (jacobiGlaisherTau_div_dn_ofReal ht x).2.1, ofReal_mul,
    Real.ofReal_re_thetaComplModulus_I_mul]
  ring

/-- The function `dn` on the line through `K` and `K + iK′`:
`dn(K + ix|it) = k′ cn(x, k′) / dn(x, k′)` for real `t` and `x`, with `K = K(it)` and
`k′ = k′(it)`. For `t ≤ 0` both sides are the junk value `0`. -/
theorem jacobiDnTau_jacobiK_add_I_mul (t x : ℝ) :
    jacobiDnTau (I * t) (jacobiK (I * t) + I * x) =
      ((thetaComplModulus (I * t)).re * (jacobiCn (thetaComplModulus (I * t)).re x /
        jacobiDn (thetaComplModulus (I * t)).re x) : ℝ) := by
  rcases le_or_gt t 0 with ht | ht
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef (τ := I * t) _ (by simpa using ht),
      thetaComplModulus_undef (τ := I * t) (by simpa using ht)]
  rw [add_comm, jacobiDnTau_add_jacobiK, (jacobiGlaisherTau_I_mul_other_nine _ _).2.2.1,
    (jacobiGlaisherTau_div_dn_ofReal ht x).2.2, ofReal_mul,
    Real.ofReal_re_thetaComplModulus_I_mul]

end TauCeti
