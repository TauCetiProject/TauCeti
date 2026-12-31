/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Neville
public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.ImaginaryAxis
public import TauCeti.Analysis.SpecialFunctions.Lame.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.ODE.ExistUnique
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Derivative
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.ImaginaryTransformation
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Periods
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Zeros
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.AGM
import TauCeti.Analysis.SpecialFunctions.Lame.Zeros

/-!
# Lamé polynomials of a complex variable

Let `sn`, `cn`, `dn` be the Jacobian elliptic functions of a complex variable `z` with parameter
`τ`, and let `K = K(τ)`, `iK′ = τK`. For `s, c, d ∈ {0, 1}` and a polynomial `P` the function

  `F(z) = sn^s cn^c dn^d P(sn² z)`

is meromorphic on `ℂ`, and `F(z + 2mK + 2niK′) = (-1)^{m(s + c) + n(c + d)} F(z)` for all integers
`m`, `n`. So `F` is doubly periodic: it has the real period `2K` if `s = c` and `4K` otherwise, and
the imaginary period `2iK′` if `c = d` and `4iK′` otherwise. These are the periods of the eight
types of Lamé polynomials in DLMF Table 29.12.1.

For `τ = it`, `t > 0`, the modulus `k` lies in `(0, 1)` and `F` extends the function
`sn^s cn^c dn^d P(sn²)` of a real variable. If this is a Lamé polynomial, then the zeros of `P` in
`(0, 1)` correspond to the zeros of `F` in `(0, K)`, and the other zeros of `P`, which lie in
`(1, k⁻²)`, correspond to the zeros of `F` on the open segment from `K` to `K + iK′`, by
`sn²(K + ix, k) = dn(x, k′)⁻²`. In total `F` has `deg P` zeros on the two segments.

## Main definitions

* `TauCeti.lameTypeFactorTau τ s c d`: the type factor `sn^s cn^c dn^d` of a complex variable.

## Main results

* `TauCeti.meromorphic_lameTypeFactorTau_mul_aeval`: `F` is meromorphic.
* `TauCeti.lameTypeFactorTau_mul_aeval_add_lattice`: the translations by `2mK + 2niK′`.
* `TauCeti.periodic_lameTypeFactorTau_mul_aeval`: the periods of DLMF Table 29.12.1.
* `TauCeti.lameTypeFactorTau_mul_aeval_ofReal`: the values on the real axis.
* `TauCeti.exists_meromorphic_periodic_eq_lameTypeFactor_mul_eval`: for `0 < k² < 1`, the function
  `sn^s cn^c dn^d P(sn²)` of a real variable extends to a meromorphic function on `ℂ` with these
  periods.
* `TauCeti.lameTypeFactorTau_mul_aeval_jacobiK_add_I_mul_eq_zero_iff`: the zeros on the open
  segment from `K` to `K + iK′`.
* `TauCeti.lamePolynomial_zeros_segment`: for a Lamé polynomial, these correspond to the zeros of
  `P` in `(1, k⁻²)`, and there are `deg P` minus the number of zeros in `(0, K)` of them.

## Attribution

The statements correspond to parts of B. Braams, `lean-DLMF`
(https://github.com/bjbraams/lean-DLMF), `DLMF/Lame/Polynomials/Zeros.lean`
(`ncard_zeros_lamePolynomialE_vertical`, `ncard_zeros_lamePolynomialE_real`), where the count on the
segment follows from Sturm's oscillation theorem. The proof here uses the zeros of `P` instead.
The proof that the Jacobian functions with parameter `it` agree on the real axis with those of a
real variable is adapted from `DLMF/JacobiElliptic/SpecialValues/RealBridges.lean` there.

## References

* NIST *Digital Library of Mathematical Functions*, §29.12(i), Table 29.12.1, and §29.12(iii);
  §22.2 and Tables 22.4.3, 22.6.1 for the Jacobian functions.
* E. T. Whittaker, G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §§22.11, 22.4, 23.46.
-/

public section

noncomputable section

open Complex Polynomial Set

namespace TauCeti

open TauCeti.Real (jacobiSn jacobiCn jacobiDn legendreK)

/-! ### The Jacobian functions on the real axis

For `τ = it`, `t > 0`, the functions `sn(·|it)`, `cn(·|it)`, `dn(·|it)`, which are quotients of
theta functions, extend the functions `sn(·, k)`, `cn(·, k)`, `dn(·, k)` of a real variable, which
are defined through the amplitude: both triples solve `s′ = cd`, `c′ = -sd`, `d′ = -k²sc` with the
initial values `(0, 1, 1)`. -/

private theorem thetaModulus_I_mul_re_sq_lt_one {t : ℝ} (ht : 0 < t) :
    (thetaModulus (I * t)).re ^ 2 < 1 :=
  pow_lt_one₀ (thetaModulus_I_mul_re_pos ht).le (Real.thetaModulus_I_mul_re_lt_one t) two_ne_zero

private theorem thetaComplModulus_I_mul_re_sq_lt_one {t : ℝ} (ht : 0 < t) :
    (thetaComplModulus (I * t)).re ^ 2 < 1 :=
  pow_lt_one₀ (thetaComplModulus_I_mul_re_pos ht).le (Real.thetaComplModulus_I_mul_re_lt_one t)
    two_ne_zero

/-- The quarter period at `τ = it` is the complete elliptic integral `K(k)` of `k = k(it)`. -/
private theorem jacobiK_I_mul_eq_legendreK {t : ℝ} (ht : 0 < t) :
    jacobiK (I * t) = legendreK (thetaModulus (I * t)).re := by
  rw [jacobiK_def, (legendreK_thetaModulus ht).1]

/-- For `t > 0` the functions `sn(·|it)`, `cn(·|it)`, `dn(·|it)` have no poles on the real axis. -/
private theorem nevilleTheta_n_I_mul_ofReal_ne_zero {t : ℝ} (ht : 0 < t) (x : ℝ) :
    nevilleTheta .n (I * t) x ≠ 0 := fun h ↦ by
  obtain ⟨m, n, hmn⟩ := (nevilleTheta_eq_zero_iff (by simpa using ht) x).2.2.2.1 h
  have hK : 0 < legendreK (thetaModulus (I * t)).re := Real.legendreK_pos
    (thetaModulus_I_mul_re_sq_lt_one ht)
  rw [jacobiK_I_mul_eq_legendreK ht] at hmn
  have him := congrArg im hmn
  have hodd : ((2 * n + 1 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 * n + 1 ≠ 0)
  push_cast at hodd
  simp [ht.ne', hK.ne', hodd] at him

/-- For `t > 0`, on the real axis `sn(·|it)`, `cn(·|it)`, `dn(·|it)` are the functions of a real
variable with modulus `k = k(it)`. -/
private theorem jacobiTau_I_mul_ofReal {t : ℝ} (ht : 0 < t) (x : ℝ) :
    jacobiSnTau (I * t) x = jacobiSn (thetaModulus (I * t)).re x ∧
      jacobiCnTau (I * t) x = jacobiCn (thetaModulus (I * t)).re x ∧
        jacobiDnTau (I * t) x = jacobiDn (thetaModulus (I * t)).re x := by
  have hk := thetaModulus_I_mul_re_sq_lt_one ht
  have hkτ := Real.ofReal_re_thetaModulus_I_mul t
  set k := (thetaModulus (I * t)).re
  let v : ℂ × ℂ × ℂ → ℂ × ℂ × ℂ := fun p ↦
    (p.2.1 * p.2.2, -(p.1 * p.2.2), -((k : ℂ) ^ 2 * p.1 * p.2.1))
  have hv : ContDiff ℝ 1 v := by fun_prop
  have hf : IsIntegralCurveOn (fun y : ℝ ↦
      (jacobiSnTau (I * t) y, jacobiCnTau (I * t) y, jacobiDnTau (I * t) y)) (fun _ ↦ v) univ := by
    intro y _
    have hy := nevilleTheta_n_I_mul_ofReal_ne_zero ht y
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

/-! ### The Jacobian functions on the line through `K` and `K + iK′` -/

/-- The three functions at `K + ix` are Glaisher quotients at `ix`, and these are quotients of
`sn`, `cn`, `dn` at `x` for the parameter `i/t`, whose modulus is `k′`. -/
private theorem jacobiGlaisherTau_div_dn_ofReal {t : ℝ} (ht : 0 < t) (x : ℝ) :
    jacobiGlaisherTau .n .d (-1 / (I * t)) x =
        ((jacobiDn (thetaComplModulus (I * t)).re x)⁻¹ : ℝ) ∧
      jacobiGlaisherTau .s .d (-1 / (I * t)) x = ((jacobiSn (thetaComplModulus (I * t)).re x /
        jacobiDn (thetaComplModulus (I * t)).re x : ℝ) : ℂ) ∧
      jacobiGlaisherTau .c .d (-1 / (I * t)) x = ((jacobiCn (thetaComplModulus (I * t)).re x /
        jacobiDn (thetaComplModulus (I * t)).re x : ℝ) : ℂ) := by
  have hn := nevilleTheta_n_I_mul_ofReal_ne_zero (inv_pos.2 ht) x
  rw [Real.neg_one_div_I_mul, ← Real.thetaModulus_I_mul_inv]
  push_cast
  rw [← ofReal_inv, ← (jacobiTau_I_mul_ofReal (inv_pos.2 ht) x).1,
    ← (jacobiTau_I_mul_ofReal (inv_pos.2 ht) x).2.1,
    ← (jacobiTau_I_mul_ofReal (inv_pos.2 ht) x).2.2]
  simp only [jacobiGlaisherTau_def, inv_div, div_div_div_cancel_right₀ hn, and_self]

/-- The function `sn` on the line through `K` and `K + iK′`: `sn(K + ix|it) = 1 / dn(x, k′)` for
`t > 0` and real `x`, with `K = K(it)` and `k′ = k′(it)`. -/
private theorem jacobiSnTau_jacobiK_add_I_mul {t : ℝ} (ht : 0 < t) (x : ℝ) :
    jacobiSnTau (I * t) (jacobiK (I * t) + I * x) =
      ((jacobiDn (thetaComplModulus (I * t)).re x)⁻¹ : ℝ) := by
  rw [add_comm, jacobiSnTau_add_jacobiK, (jacobiGlaisherTau_I_mul_other_nine _ _).1,
    (jacobiGlaisherTau_div_dn_ofReal ht x).1]

/-- The function `cn` on the line through `K` and `K + iK′`:
`cn(K + ix|it) = -ik′ sn(x, k′) / dn(x, k′)` for real `t` and `x`, with `K = K(it)` and
`k′ = k′(it)`. For `t ≤ 0` both sides are the junk value `0`. -/
private theorem jacobiCnTau_jacobiK_add_I_mul (t x : ℝ) :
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
private theorem jacobiDnTau_jacobiK_add_I_mul (t x : ℝ) :
    jacobiDnTau (I * t) (jacobiK (I * t) + I * x) =
      ((thetaComplModulus (I * t)).re * (jacobiCn (thetaComplModulus (I * t)).re x /
        jacobiDn (thetaComplModulus (I * t)).re x) : ℝ) := by
  rcases le_or_gt t 0 with ht | ht
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef (τ := I * t) _ (by simpa using ht),
      thetaComplModulus_undef (τ := I * t) (by simpa using ht)]
  rw [add_comm, jacobiDnTau_add_jacobiK, (jacobiGlaisherTau_I_mul_other_nine _ _).2.2.1,
    (jacobiGlaisherTau_div_dn_ofReal ht x).2.2, ofReal_mul,
    Real.ofReal_re_thetaComplModulus_I_mul]

/-! ### The type factor -/

/-- The type factor `sn^s cn^c dn^d` of a Lamé polynomial at the complex number `z`, for
`s c d : Bool`, with the Jacobian elliptic functions of parameter `τ`. -/
def lameTypeFactorTau (τ : ℂ) (s c d : Bool) (z : ℂ) : ℂ :=
  (if s then jacobiSnTau τ z else 1) * (if c then jacobiCnTau τ z else 1) *
    (if d then jacobiDnTau τ z else 1)

/-- The defining formula of `lameTypeFactorTau`. -/
theorem lameTypeFactorTau_def (τ : ℂ) (s c d : Bool) (z : ℂ) :
    lameTypeFactorTau τ s c d z = (if s then jacobiSnTau τ z else 1) *
      (if c then jacobiCnTau τ z else 1) * (if d then jacobiDnTau τ z else 1) := (rfl)

/-- The type factor of type `u` is `1`. -/
@[simp]
theorem lameTypeFactorTau_false (τ z : ℂ) : lameTypeFactorTau τ false false false z = 1 := by
  simp [lameTypeFactorTau_def]

/-! ### Meromorphy and periods -/

/-- The type factor `sn^s cn^c dn^d` is meromorphic on `ℂ`, for every `τ`. -/
theorem meromorphic_lameTypeFactorTau (τ : ℂ) (s c d : Bool) :
    Meromorphic (lameTypeFactorTau τ s c d) := by
  have h (p q : JacobiLetter) (b : Bool) :
      Meromorphic fun z ↦ if b then jacobiGlaisherTau p q τ z else 1 := by
    cases b
    · simpa using Meromorphic.const (1 : ℂ)
    · simpa using meromorphic_jacobiGlaisherTau_of_any p q τ
  exact ((h .s .n s).mul (h .c .n c)).mul (h .d .n d)

/-- **Lattice translations of the type factor**: `sn^s cn^c dn^d` is multiplied by
`(-1)^{m(s + c) + n(c + d)}` under `z ↦ z + 2mK + 2niK′`, for all integers `m`, `n`. -/
theorem lameTypeFactorTau_add_lattice (τ : ℂ) (s c d : Bool) (z : ℂ) (m n : ℤ) :
    lameTypeFactorTau τ s c d (z + (2 * m * jacobiK τ + 2 * n * τ * jacobiK τ)) =
      (-1) ^ (m * (s.toNat + c.toNat) + n * (c.toNat + d.toNat)) * lameTypeFactorTau τ s c d z := by
  have h1 : (-1 : ℂ) ≠ 0 := by norm_num
  cases s <;> cases c <;> cases d <;>
    simp only [lameTypeFactorTau_def, jacobiSnTau_add_lattice, jacobiCnTau_add_lattice,
      jacobiDnTau_add_lattice, Bool.toNat_true, Bool.toNat_false, Bool.false_eq_true, ite_true,
      ite_false, zpow_add₀ h1, mul_add, Nat.cast_one, Nat.cast_zero, mul_one, mul_zero, zpow_zero,
      one_mul] <;>
    ring

section

variable {R : Type*} [CommSemiring R] [Algebra R ℂ]

/-- **Lamé polynomials are meromorphic**: `sn^s cn^c dn^d P(sn²)` is a meromorphic function on `ℂ`,
for every polynomial `P` and every `τ`. -/
theorem meromorphic_lameTypeFactorTau_mul_aeval (τ : ℂ) (s c d : Bool) (P : R[X]) :
    Meromorphic fun z ↦ lameTypeFactorTau τ s c d z * aeval (jacobiSnTau τ z ^ 2) P := by
  refine (meromorphic_lameTypeFactorTau τ s c d).mul ?_
  simp only [aeval_eq_sum_range, Algebra.smul_def]
  exact Meromorphic.fun_sum fun i _ ↦ (Meromorphic.const _).mul
    (meromorphic_jacobiGlaisherTau_of_any .s .n τ).fun_pow.fun_pow

/-- **Lattice translations of a Lamé polynomial**: for every polynomial `P`, the function
`sn^s cn^c dn^d P(sn²)` is multiplied by `(-1)^{m(s + c) + n(c + d)}` under
`z ↦ z + 2mK + 2niK′`, for all integers `m`, `n`. -/
theorem lameTypeFactorTau_mul_aeval_add_lattice (τ : ℂ) (s c d : Bool) (P : R[X]) (z : ℂ)
    (m n : ℤ) :
    lameTypeFactorTau τ s c d (z + (2 * m * jacobiK τ + 2 * n * τ * jacobiK τ)) *
        aeval (jacobiSnTau τ (z + (2 * m * jacobiK τ + 2 * n * τ * jacobiK τ)) ^ 2) P =
      (-1) ^ (m * (s.toNat + c.toNat) + n * (c.toNat + d.toNat)) *
        (lameTypeFactorTau τ s c d z * aeval (jacobiSnTau τ z ^ 2) P) := by
  have h : ((-1 : ℂ) ^ m) ^ 2 = 1 := by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; simp
  rw [lameTypeFactorTau_add_lattice, jacobiSnTau_add_lattice, mul_pow, h, one_mul, mul_assoc]

/-- **The periods of the Lamé polynomials** (DLMF Table 29.12.1): `sn^s cn^c dn^d P(sn²)` has the
period `2K` if `s = c` and `4K` otherwise, and the period `2iK′` if `c = d` and `4iK′` otherwise,
where `iK′ = τK`, for every polynomial `P` and every `τ`. -/
theorem periodic_lameTypeFactorTau_mul_aeval (τ : ℂ) (s c d : Bool) (P : R[X]) :
    Function.Periodic (fun z ↦ lameTypeFactorTau τ s c d z * aeval (jacobiSnTau τ z ^ 2) P)
        ((if s = c then 2 else 4) * jacobiK τ) ∧
      Function.Periodic (fun z ↦ lameTypeFactorTau τ s c d z * aeval (jacobiSnTau τ z ^ 2) P)
        ((if c = d then 2 else 4) * τ * jacobiK τ) := by
  have h (m n : ℤ) := fun z ↦ lameTypeFactorTau_mul_aeval_add_lattice τ s c d P z m n
  refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩
  · have h1 := h (if s = c then 1 else 2) 0 z
    have he : (-1 : ℂ) ^ ((if s = c then 1 else 2 : ℤ) * (s.toNat + c.toNat) +
        0 * (c.toNat + d.toNat)) = 1 := by
      cases s <;> cases c <;> simp [zpow_ofNat]
    rw [he, one_mul] at h1
    convert h1 using 4
    split_ifs <;> push_cast <;> ring
  · have h1 := h 0 (if c = d then 1 else 2) z
    have he : (-1 : ℂ) ^ (0 * (s.toNat + c.toNat) +
        (if c = d then 1 else 2 : ℤ) * (c.toNat + d.toNat)) = 1 := by
      cases c <;> cases d <;> simp [zpow_ofNat]
    rw [he, one_mul] at h1
    convert h1 using 4
    split_ifs <;> push_cast <;> ring

end

/-! ### The real axis -/

/-- On the real axis the type factor `sn^s cn^c dn^d` with parameter `it`, `t > 0`, is the type
factor of a real variable with modulus `k = k(it)`. -/
theorem lameTypeFactorTau_ofReal {t : ℝ} (ht : 0 < t) (s c d : Bool) (x : ℝ) :
    lameTypeFactorTau (I * t) s c d x = lameTypeFactor (thetaModulus (I * t)).re s c d x := by
  obtain ⟨hs, hc, hd⟩ := jacobiTau_I_mul_ofReal ht x
  rw [lameTypeFactorTau_def, lameTypeFactor_def, hs, hc, hd]
  push_cast [apply_ite Complex.ofReal]
  rfl

/-- **Extension from the real axis**: for `t > 0` and a real polynomial `P`, the function
`sn^s cn^c dn^d P(sn²)` with parameter `it` takes on the real axis the values of the function of a
real variable with modulus `k = k(it)`. -/
theorem lameTypeFactorTau_mul_aeval_ofReal {t : ℝ} (ht : 0 < t) (s c d : Bool) (P : ℝ[X]) (x : ℝ) :
    lameTypeFactorTau (I * t) s c d x * aeval (jacobiSnTau (I * t) x ^ 2) P =
      ((lameTypeFactor (thetaModulus (I * t)).re s c d x *
        P.eval (jacobiSn (thetaModulus (I * t)).re x ^ 2) : ℝ) : ℂ) := by
  rw [lameTypeFactorTau_ofReal ht, (jacobiTau_I_mul_ofReal ht x).1, ← ofReal_pow,
    ← RCLike.ofReal_eq_complex_ofReal, aeval_ofReal, RCLike.ofReal_eq_complex_ofReal, ofReal_mul]

/-- **Lamé polynomials extend to doubly periodic meromorphic functions** (DLMF Table 29.12.1). For
`k ≠ 0`, `k² < 1` and a real polynomial `P`, there is a meromorphic function on `ℂ` that equals
`sn^s cn^c dn^d P(sn²)` on the real axis and has the period `2K` if `s = c` and `4K` otherwise, and
the period `2iK′` if `c = d` and `4iK′` otherwise. Here `K = K(k)` and `iK′ = iK(√(1 - k²))` are
linearly independent over `ℝ`. -/
theorem exists_meromorphic_periodic_eq_lameTypeFactor_mul_eval {k : ℝ} (hk₀ : k ≠ 0)
    (hk : k ^ 2 < 1) (s c d : Bool) (P : ℝ[X]) :
    LinearIndependent ℝ ![(legendreK k : ℂ), I * legendreK √(1 - k ^ 2)] ∧
      ∃ F : ℂ → ℂ, Meromorphic F ∧
        (∀ x : ℝ, F x = ((lameTypeFactor k s c d x * P.eval (jacobiSn k x ^ 2) : ℝ) : ℂ)) ∧
        Function.Periodic F ((if s = c then 2 else 4) * legendreK k) ∧
        Function.Periodic F ((if c = d then 2 else 4) * (I * legendreK √(1 - k ^ 2))) := by
  have hKpos := Real.legendreK_pos hk
  have hK'pos := Real.legendreK_pos (Real.sq_sqrt_one_sub_sq_lt_one hk₀)
  refine ⟨LinearIndependent.pair_iff.2 fun a b hab ↦ ?_, ?_⟩
  · have hre := congrArg re hab
    have him := congrArg im hab
    simpa [hKpos.ne', hK'pos.ne'] using And.intro hre him
  -- all functions are even in the modulus, so `|k| = k(it)` for some `t > 0`
  have hF (x : ℝ) : lameTypeFactor |k| s c d x * P.eval (jacobiSn |k| x ^ 2) =
      lameTypeFactor k s c d x * P.eval (jacobiSn k x ^ 2) := by
    rcases abs_choice k with h | h <;>
      simp [h, lameTypeFactor_def, Real.jacobiSn_neg_modulus, Real.jacobiCn_neg_modulus,
        Real.jacobiDn_neg_modulus]
  obtain ⟨t, ⟨ht, hkt⟩, -⟩ := existsUnique_thetaModulus_eq (abs_pos.2 hk₀)
    ((sq_lt_one_iff_abs_lt_one k).1 hk)
  have hre : (thetaModulus (I * t)).re = |k| := by rw [hkt, ofReal_re]
  have hK : jacobiK (I * t) = legendreK k := by
    rw [jacobiK_I_mul_eq_legendreK ht, hre, Real.legendreK_abs]
  have hK' : I * legendreK √(1 - k ^ 2) = I * t * jacobiK (I * t) := by
    have h := (legendreK_thetaModulus ht).2
    rw [thetaComplModulus_I_mul_re_eq_sqrt ht, hre, sq_abs, Real.legendreK_abs] at h
    rw [h, hK]
    push_cast
    ring
  have hper := periodic_lameTypeFactorTau_mul_aeval (I * t) s c d P
  refine ⟨_, meromorphic_lameTypeFactorTau_mul_aeval (I * t) s c d P, fun x ↦ ?_, ?_, ?_⟩
  · rw [lameTypeFactorTau_mul_aeval_ofReal ht, hre, hF]
  · rw [← hK]
    exact hper.1
  · rw [hK', ← mul_assoc]
    exact hper.2

/-! ### The segment from `K` to `K + iK′` -/

/-- For `t > 0` the type factor `sn^s cn^c dn^d` with parameter `it` has no zeros on the open
segment from `K` to `K + iK′`. -/
theorem lameTypeFactorTau_jacobiK_add_I_mul_ne_zero {t : ℝ} (ht : 0 < t) (s c d : Bool) {x : ℝ}
    (hx : x ∈ Ioo 0 (legendreK (thetaComplModulus (I * t)).re)) :
    lameTypeFactorTau (I * t) s c d (jacobiK (I * t) + I * x) ≠ 0 := by
  have hk₀ : thetaComplModulus (I * t) ≠ 0 := by
    rw [← Real.ofReal_re_thetaComplModulus_I_mul, ofReal_ne_zero]
    exact (thetaComplModulus_I_mul_re_pos ht).ne'
  have hk : (thetaComplModulus (I * t)).re ^ 2 < 1 :=
    thetaComplModulus_I_mul_re_sq_lt_one ht
  have hsn := Real.jacobiSn_pos hk ⟨hx.1, by linarith [hx.1, hx.2]⟩
  have hcn := Real.jacobiCn_pos hk ⟨by linarith [hx.1, hx.2], hx.2⟩
  have hdn := Real.jacobiDn_pos hk x
  rw [lameTypeFactorTau_def, jacobiSnTau_jacobiK_add_I_mul ht, jacobiCnTau_jacobiK_add_I_mul,
    jacobiDnTau_jacobiK_add_I_mul]
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;> split_ifs <;>
    simp [hk₀, hsn.ne', hcn.ne', hdn.ne']

/-- **The zeros on the open segment from `K` to `K + iK′`**: for `t > 0`, a real polynomial `P` and
`0 < x < K′`, the function `sn^s cn^c dn^d P(sn²)` with parameter `it` vanishes at `K + ix` if and
only if `P` vanishes at `sn²(K + ix) = dn(x, k′)⁻²`. -/
theorem lameTypeFactorTau_mul_aeval_jacobiK_add_I_mul_eq_zero_iff {t : ℝ} (ht : 0 < t)
    (s c d : Bool) (P : ℝ[X]) {x : ℝ}
    (hx : x ∈ Ioo 0 (legendreK (thetaComplModulus (I * t)).re)) :
    lameTypeFactorTau (I * t) s c d (jacobiK (I * t) + I * x) *
        aeval (jacobiSnTau (I * t) (jacobiK (I * t) + I * x) ^ 2) P = 0 ↔
      P.eval (jacobiDn (thetaComplModulus (I * t)).re x ^ 2)⁻¹ = 0 := by
  rw [mul_eq_zero, or_iff_right (lameTypeFactorTau_jacobiK_add_I_mul_ne_zero ht s c d hx),
    jacobiSnTau_jacobiK_add_I_mul ht, ← ofReal_pow,
    ← RCLike.ofReal_eq_complex_ofReal, aeval_ofReal, RCLike.ofReal_eq_zero, inv_pow]

/-- **The zeros of a Lamé polynomial on the segment from `K` to `K + iK′`.** Let `t > 0`, let
`k = k(it)` and `k′ = k′(it)`, and let `sn^s cn^c dn^d P(sn²)` be a Lamé polynomial of modulus `k`.
Then `x ↦ sn²(K + ix) = dn(x, k′)⁻²` maps the zeros `K + ix`, `0 < x < K′`, of its extension to `ℂ`
bijectively onto the zeros of `P` in `(1, ∞)`. The number of these zeros is `deg P` minus the number
of zeros of the Lamé polynomial in `(0, K)`. -/
theorem lamePolynomial_zeros_segment {t : ℝ} (ht : 0 < t) {n : ℕ} {h : ℝ} {s c d : Bool} {P : ℝ[X]}
    (hP : IsLamePolynomial n (thetaModulus (I * t)).re h s c d P) :
    BijOn (fun x ↦ (jacobiDn (thetaComplModulus (I * t)).re x ^ 2)⁻¹)
        {x ∈ Ioo 0 (legendreK (thetaComplModulus (I * t)).re) |
          lameTypeFactorTau (I * t) s c d (jacobiK (I * t) + I * x) *
            aeval (jacobiSnTau (I * t) (jacobiK (I * t) + I * x) ^ 2) P = 0}
        {ξ ∈ Ioi 1 | P.eval ξ = 0} ∧
      {x ∈ Ioo 0 (legendreK (thetaComplModulus (I * t)).re) |
          lameTypeFactorTau (I * t) s c d (jacobiK (I * t) + I * x) *
            aeval (jacobiSnTau (I * t) (jacobiK (I * t) + I * x) ^ 2) P = 0}.ncard +
        {z ∈ Ioo 0 (legendreK (thetaModulus (I * t)).re) |
          lameTypeFactor (thetaModulus (I * t)).re s c d z *
            P.eval (jacobiSn (thetaModulus (I * t)).re z ^ 2) = 0}.ncard = P.natDegree := by
  have hk'₀ := thetaComplModulus_I_mul_re_pos ht
  have hk' : (thetaComplModulus (I * t)).re ^ 2 < 1 :=
    thetaComplModulus_I_mul_re_sq_lt_one ht
  have hkk : 1 - (thetaComplModulus (I * t)).re ^ 2 = (thetaModulus (I * t)).re ^ 2 := by
    linarith [thetaModulus_I_mul_re_sq_add_thetaComplModulus_I_mul_re_sq ht]
  obtain ⟨hnd, hcard, hmem, hlt, -⟩ := lamePolynomial_zeros
    ⟨thetaModulus_I_mul_re_pos ht, Real.thetaModulus_I_mul_re_lt_one t⟩ hP
  have hroot {ξ : ℝ} : ξ ∈ P.roots ↔ P.eval ξ = 0 := mem_roots hP.ne_zero
  have hbij := Real.bijOn_inv_jacobiDn_sq hk'₀.ne' hk'
  rw [hkk] at hbij
  have hB : BijOn (fun x ↦ (jacobiDn (thetaComplModulus (I * t)).re x ^ 2)⁻¹)
      {x ∈ Ioo 0 (legendreK (thetaComplModulus (I * t)).re) |
        lameTypeFactorTau (I * t) s c d (jacobiK (I * t) + I * x) *
          aeval (jacobiSnTau (I * t) (jacobiK (I * t) + I * x) ^ 2) P = 0}
      {ξ ∈ Ioi 1 | P.eval ξ = 0} := by
    refine ⟨fun x hx ↦ ⟨(hbij.mapsTo hx.1).1, ?_⟩, hbij.injOn.mono fun x hx ↦ hx.1, ?_⟩
    · exact (lameTypeFactorTau_mul_aeval_jacobiK_add_I_mul_eq_zero_iff ht s c d P hx.1).1 hx.2
    · rintro ξ ⟨hξ, hξ0⟩
      have hξ' : ξ ∈ Ioo 1 ((thetaModulus (I * t)).re ^ 2)⁻¹ :=
        (hmem ξ (hroot.2 hξ0)).resolve_left fun h1 ↦ lt_asymm h1.2 hξ
      obtain ⟨x, hx, rfl⟩ := hbij.surjOn hξ'
      exact ⟨x, ⟨hx, (lameTypeFactorTau_mul_aeval_jacobiK_add_I_mul_eq_zero_iff ht s c d P hx).2
        hξ0⟩, rfl⟩
  refine ⟨hB, ?_⟩
  have hset : {ξ ∈ Ioi 1 | P.eval ξ = 0} = ((P.roots.filter (¬ · < 1)).toFinset : Set ℝ) := by
    ext ξ
    simp only [mem_ofPred_eq, mem_Ioi, Multiset.coe_toFinset, Multiset.mem_filter, hroot, not_lt]
    refine ⟨fun hξ ↦ ⟨hξ.2, hξ.1.le⟩, fun hξ ↦ ⟨?_, hξ.1⟩⟩
    exact (hmem ξ (hroot.2 hξ.1)).elim (fun h1 ↦ absurd h1.2 hξ.2.not_gt) fun h1 ↦ h1.1
  rw [← hB.injOn.ncard_image, hB.image_eq, hset, ncard_coe_finset,
    Multiset.toFinset_card_of_nodup (hnd.filter _), ← hlt, add_comm, ← Multiset.card_add,
    Multiset.filter_add_not, hcard]

end TauCeti
