/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Lame.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.RingTheory.Polynomial.Wronskian
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Real.Sqrt
import TauCeti.MeasureTheory.Integral.IntervalIntegral.SeparatedDifference

/-!
# Double orthogonality of Lamé polynomials

Let `k` be a real modulus, `k' = √(1 - k²)`, `K = K(k)` and `K' = K(k')`. A Lamé polynomial
`E(z) = sn^s(z) cn^c(z) dn^d(z) P(sn² z)` is considered on two segments: on `[0, K]`, and on the
segment `K + it`, `0 ≤ t ≤ K'`, of the complex plane. There

`sn(K + it, k) = 1 / dn(t, k')`, `cn(K + it, k) = -i k' sn(t, k') / dn(t, k')`,
`dn(K + it, k) = k' cn(t, k') / dn(t, k')`,

so `E(K + it)` is `(-i)^c` times the real function `V(t) P(dn(t, k')⁻²)`, where `V` is the *vertical
type factor* `TauCeti.lameTypeFactorVertical`. This file uses that real function only.

For Lamé polynomials `E`, `E*` of the same type, of orders `n`, `n*` and eigenvalues `h`, `h*`, this
file proves on both segments the linear relation

`(h - h*) ∫ E E* = (n(n + 1) - n*(n* + 1)) k² ∫ sn² E E*`,

hence the orthogonality of `E` and `E*` for `n = n*`, `h ≠ h*`, and with the weight `sn²` for
`h = h*`, `n ≠ n*`; and, for `(n, h) ≠ (n*, h*)`, the orthogonality of the products `E(x) E(K + it)`
on the rectangle `[0, K] × [0, K']` with the weight `sn²(K + it) - sn² x` (DLMF §29.14).

## Proof

Let `ξ` be `sn²(x, k)` on the first segment and `dn(t, k')⁻²` on the second, let
`Φ = ξ(1 - ξ)(1 - k²ξ)` and `T = ξ^s (1 - ξ)^c (1 - k²ξ)^d`, and let `W = P P*' - P' P*` be the
Wronskian of the polynomial parts. On both segments `ξ'² = 4σΦ(ξ)` and `ξ'' = 2σΦ'(ξ)`, with `σ = 1`
on the first and `σ = -1` on the second, and the eigenvalue equations of `P` and `P*` give

`(ξ' (T W)(ξ))' = σ (h - h* - (n(n + 1) - n*(n* + 1)) k² ξ) (T P P*)(ξ)`.

Since `ξ'` vanishes at the ends of both segments, integration gives the linear relation. So the
vectors `(∫ E E*, ∫ sn² E E*)` for the two segments are both orthogonal to the nonzero vector
`(h - h*, -(n(n + 1) - n*(n* + 1)) k²)`. Their determinant vanishes, and it is the double integral.
No boundary behaviour of `E` itself is needed, and all eight types are treated at once.

## Main definitions

* `TauCeti.lameTypeFactorVertical k s c d t`: the type factor at `K + it`, without the constant
  factor `(-i)^c`.

## Main results

* `TauCeti.lameTypeFactorVertical_sq`: its square is `(-1)^c (ξ^s (1 - ξ)^c (1 - k²ξ)^d)` at
  `ξ = dn(t, k')⁻²`.
* `TauCeti.IsLamePolynomial.sub_mul_integral_mul_eq` and
  `TauCeti.IsLamePolynomial.sub_mul_integral_vertical_mul_eq`: the linear relations.
* `TauCeti.IsLamePolynomial.integral_mul_eq_zero` and
  `TauCeti.IsLamePolynomial.integral_vertical_mul_eq_zero`: orthogonality for the same order and
  different eigenvalues.
* `TauCeti.IsLamePolynomial.integral_sq_mul_eq_zero` and
  `TauCeti.IsLamePolynomial.integral_vertical_inv_sq_mul_eq_zero`: orthogonality with the weight
  `sn²` for the same eigenvalue and different orders.
* `TauCeti.lame_double_orthogonal`: the double orthogonality.

## Implementation notes

The integrals are meaningful for `0 < k² < 1`, but the statements hold for every real `k`. For
`k = 0` one has `k' = 1` and the integral `K(1)` diverges, so that `legendreK 1 = 0` and the
integrals over `[0, K']` are `0`. For `k² ≥ 1` the functions `sn` and `cn` have the values `sin` and
`cos`, and the only Lamé polynomials are the constants, with `n = 0` and `h = 0`.

## References

* NIST *Digital Library of Mathematical Functions*, §29.14, 29.14.1–29.14.10,
  <https://dlmf.nist.gov/29.14>.
* G. Dassios, *Ellipsoidal Harmonics*, Cambridge University Press, 2012, §4.5, Theorems 4.1–4.3.
* The double orthogonality is also formalized in B. Braams, `lean-DLMF`
  (<https://github.com/bjbraams/lean-DLMF>), `DLMF/Lame/Polynomials/Orthogonality.lean`, by Green's
  identity in the complex plane.
-/

public section

noncomputable section

open Polynomial Set
open scoped Real Topology

namespace TauCeti

open TauCeti.Real (jacobiSn jacobiCn jacobiDn legendreK)

/-! ### The type factor on the vertical segment -/

/-- The type factor `sn^s cn^c dn^d` on the segment `K + it`, without the constant factor `(-i)^c`:
with `k' = √(1 - k²)` it is the product of `1 / dn(t, k')` if `s`, of `k' sn(t, k') / dn(t, k')` if
`c`, and of `k' cn(t, k') / dn(t, k')` if `d`. -/
def lameTypeFactorVertical (k : ℝ) (s c d : Bool) (t : ℝ) : ℝ :=
  (if s then (jacobiDn √(1 - k ^ 2) t)⁻¹ else 1) *
    (if c then √(1 - k ^ 2) * jacobiSn √(1 - k ^ 2) t / jacobiDn √(1 - k ^ 2) t else 1) *
    (if d then √(1 - k ^ 2) * jacobiCn √(1 - k ^ 2) t / jacobiDn √(1 - k ^ 2) t else 1)

/-- The defining formula of `lameTypeFactorVertical`. -/
theorem lameTypeFactorVertical_def (k : ℝ) (s c d : Bool) (t : ℝ) :
    lameTypeFactorVertical k s c d t =
      (if s then (jacobiDn √(1 - k ^ 2) t)⁻¹ else 1) *
        (if c then √(1 - k ^ 2) * jacobiSn √(1 - k ^ 2) t / jacobiDn √(1 - k ^ 2) t else 1) *
        (if d then √(1 - k ^ 2) * jacobiCn √(1 - k ^ 2) t / jacobiDn √(1 - k ^ 2) t else 1) :=
  (rfl)

variable {k h h' : ℝ} {n n' : ℕ} {s c d : Bool} {P P' : ℝ[X]}

/-- The integral `K(1)` diverges, so `legendreK 1` has the junk value `0`. This is the length of the
vertical segment at `k = 0`. -/
private theorem legendreK_eq_zero_of_modulus_one : legendreK 1 = 0 := by
  rw [Real.legendreK_def, Real.legendreF_def]
  refine intervalIntegral.integral_undef (not_intervalIntegrable_of_sub_inv_isBigO_punctured
    (c := π / 2) (Asymptotics.IsBigO.of_bound 1 ?_) (by positivity) right_mem_uIcc)
  have hcos : ∀ᶠ θ in 𝓝[≠] (π / 2), 0 < |Real.cos θ| := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Ioo_mem_nhds (by positivity : 0 < π / 2) (by linarith [Real.pi_pos] : π / 2 < π))]
      with θ hne hθ
    refine abs_pos.2 fun h ↦ hne <|
      Real.injOn_cos ⟨hθ.1.le, hθ.2.le⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ ?_
    rw [h, Real.cos_pi_div_two]
  filter_upwards [hcos] with θ hθ
  rw [one_pow, one_mul, one_mul, ← Real.cos_sq', ← sq_abs, neg_div,
    Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq (abs_nonneg _), norm_inv,
    norm_inv, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
  refine inv_anti₀ hθ ?_
  rw [← Real.sin_pi_div_two_sub, abs_sub_comm θ]
  exact Real.abs_sin_le_abs

/-- For `0 < k² ≤ 1` and `k' = √(1 - k²)`, the square of the vertical type factor is
`(-1)^c ξ^s (1 - ξ)^c (1 - k²ξ)^d` at `ξ = dn(t, k')⁻²`, which is at least `1`. -/
theorem lameTypeFactorVertical_sq (hk₀ : k ≠ 0) (hk : k ^ 2 ≤ 1) (s c d : Bool) (t : ℝ) :
    lameTypeFactorVertical k s c d t ^ 2 = (-1) ^ c.toNat *
      (typeFactorSq k s c d).eval (jacobiDn √(1 - k ^ 2) t ^ 2)⁻¹ := by
  have hk1 := Real.sq_sqrt_one_sub_sq_lt_one hk₀
  have hD := (Real.jacobiDn_pos hk1 t).ne'
  have hS := Real.jacobiDn_sq_add_sq_mul_jacobiSn_sq hk1.le t
  have hC := Real.jacobiSn_sq_add_jacobiCn_sq √(1 - k ^ 2) t
  have hcn : (√(1 - k ^ 2) * jacobiSn √(1 - k ^ 2) t / jacobiDn √(1 - k ^ 2) t) ^ 2 =
      -(1 - (jacobiDn √(1 - k ^ 2) t ^ 2)⁻¹) := by
    field_simp
    linear_combination hS
  have hdn : (√(1 - k ^ 2) * jacobiCn √(1 - k ^ 2) t / jacobiDn √(1 - k ^ 2) t) ^ 2 =
      1 - k ^ 2 * (jacobiDn √(1 - k ^ 2) t ^ 2)⁻¹ := by
    field_simp
    linear_combination √(1 - k ^ 2) ^ 2 * hC - hS +
      Real.sq_sqrt_one_sub_sq ((sq_le_one_iff_abs_le_one k).1 hk)
  cases s <;> cases c <;> cases d <;>
    simp [lameTypeFactorVertical, typeFactorSq_def, mul_pow, hcn, hdn, -neg_sub]

private theorem mul_eq_eval_typeFactorSq (hk : k ^ 2 ≤ 1) (P P' : ℝ[X]) (x : ℝ) :
    lameTypeFactor k s c d x * P.eval (jacobiSn k x ^ 2) *
        (lameTypeFactor k s c d x * P'.eval (jacobiSn k x ^ 2)) =
      (typeFactorSq k s c d * P * P').eval (jacobiSn k x ^ 2) := by
  rw [eval_mul, eval_mul, ← lameTypeFactor_sq hk]
  ring

private theorem vertical_mul_eq_eval_typeFactorSq (hk₀ : k ≠ 0) (hk : k ^ 2 ≤ 1)
    (P P' : ℝ[X]) (t : ℝ) :
    lameTypeFactorVertical k s c d t * P.eval (jacobiDn √(1 - k ^ 2) t ^ 2)⁻¹ *
        (lameTypeFactorVertical k s c d t * P'.eval (jacobiDn √(1 - k ^ 2) t ^ 2)⁻¹) =
      (-1) ^ c.toNat *
        (typeFactorSq k s c d * P * P').eval (jacobiDn √(1 - k ^ 2) t ^ 2)⁻¹ := by
  rw [eval_mul, eval_mul]
  linear_combination P.eval (jacobiDn √(1 - k ^ 2) t ^ 2)⁻¹ *
    P'.eval (jacobiDn √(1 - k ^ 2) t ^ 2)⁻¹ * lameTypeFactorVertical_sq hk₀ hk s c d t

/-! ### Moduli with `k² ≥ 1` -/

/-- For `k² ≥ 1` the functions `sn`, `cn`, `dn` have the values `sin`, `cos` and `√(1 - k² sin²)`.
Where the radicand is positive, the square of `sn^s cn^c dn^d P(sn²)` is a polynomial in `sin²`. -/
private theorem sq_eq_eval_of_one_le_sq (hk : 1 ≤ k ^ 2) (P : ℝ[X]) {z : ℝ}
    (hz : 0 < 1 - k ^ 2 * Real.sin z ^ 2) :
    (lameTypeFactor k s c d z * P.eval (jacobiSn k z ^ 2)) ^ 2 =
      (typeFactorSq k s c d * P ^ 2).eval (Real.sin z ^ 2) := by
  have hsn : jacobiSn k z = Real.sin z := by
    rw [Real.jacobiSn_def, Real.jacobiAm_of_one_le_sq hk, id]
  have hcn : jacobiCn k z = Real.cos z := by
    rw [Real.jacobiCn_def, Real.jacobiAm_of_one_le_sq hk, id]
  have hdn : jacobiDn k z ^ 2 = 1 - k ^ 2 * Real.sin z ^ 2 := by
    rw [Real.jacobiDn_def, hsn, Real.sq_sqrt hz.le]
  rw [eval_mul, eval_pow, mul_pow, hsn]
  congr 1
  cases s <;> cases c <;> cases d <;>
    simp [lameTypeFactor_def, typeFactorSq_def, mul_pow, hsn, hcn, hdn, Real.cos_sq']

/-- For `k² ≥ 1` the equation satisfied by the square `U(sin²)` of a Lamé polynomial is an identity
between polynomials. -/
private theorem two_mul_X_mul_derivative_sq_add_eq (hk : 1 ≤ k ^ 2)
    (hP : IsLamePolynomial n k h s c d P) {U : ℝ[X]} (hU : U = typeFactorSq k s c d * P ^ 2) :
    2 * X * (1 - X) * derivative U ^ 2 + 2 * (C (n * (n + 1) * k ^ 2) * X - C h) * U ^ 2 =
      U * (4 * X * (1 - X) * derivative (derivative U) + 2 * (1 - 2 * X) * derivative U) := by
  obtain ⟨hu, hode⟩ := (isHillSolution_ofReal_iff h _).1 hP.isHillSolution
  set u := fun z ↦ lameTypeFactor k s c d z * P.eval (jacobiSn k z ^ 2)
  have hsn (z : ℝ) : jacobiSn k z = Real.sin z := by
    rw [Real.jacobiSn_def, Real.jacobiAm_of_one_le_sq hk, id]
  have hV : IsOpen {z : ℝ | 0 < 1 - k ^ 2 * Real.sin z ^ 2} :=
    isOpen_lt continuous_const (by fun_prop)
  have hsq {z : ℝ} (hz : 0 < 1 - k ^ 2 * Real.sin z ^ 2) : u z ^ 2 = U.eval (Real.sin z ^ 2) :=
    hU ▸ sq_eq_eval_of_one_le_sq hk P hz
  have hd₁ (z : ℝ) : HasDerivAt u (deriv u z) z :=
    (hu.differentiable two_ne_zero z).hasDerivAt
  have hd₂ (z : ℝ) : HasDerivAt (deriv u) (deriv (deriv u) z) z :=
    ((contDiff_succ_iff_deriv (n := 1).1 hu).2.2.differentiable one_ne_zero z).hasDerivAt
  have hsin (z : ℝ) : HasDerivAt (fun z ↦ Real.sin z ^ 2) (2 * Real.sin z * Real.cos z) z := by
    simpa using (Real.hasDerivAt_sin z).fun_pow 2
  -- The first and the second derivative of `u² = U(sin²)`.
  have h₁ {z : ℝ} (hz : 0 < 1 - k ^ 2 * Real.sin z ^ 2) : 2 * u z * deriv u z =
      (derivative U).eval (Real.sin z ^ 2) * (2 * Real.sin z * Real.cos z) :=
    ((by simpa using (hd₁ z).fun_pow 2 : HasDerivAt (fun z ↦ u z ^ 2) _ z).congr_of_eventuallyEq
      (by filter_upwards [hV.mem_nhds hz] with y hy using (hsq hy).symm)).unique
      ((U.hasDerivAt _).comp z (hsin z))
  have h₂ {z : ℝ} (hz : 0 < 1 - k ^ 2 * Real.sin z ^ 2) :=
    ((((hd₁ z).const_mul 2).mul (hd₂ z)).congr_of_eventuallyEq
      (by filter_upwards [hV.mem_nhds hz] with y hy using (h₁ hy).symm)).unique
      ((((derivative U).hasDerivAt _).comp z (hsin z)).mul
        (((Real.hasDerivAt_sin z).const_mul 2).mul (Real.hasDerivAt_cos z)))
  have hk₀ : 0 < k ^ 2 := one_pos.trans_le hk
  refine eq_of_infinite_eval_eq _ _ ((Ioo_infinite (inv_pos.2 hk₀)).mono fun ξ hξ ↦ ?_)
  -- A point `ξ` of `(0, k⁻²)` is `sin² z` for some `z`.
  obtain ⟨z, rfl⟩ : ∃ z, Real.sin z ^ 2 = ξ :=
    ⟨Real.arcsin √ξ, by
      rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg ξ])
        (Real.sqrt_le_one.2 (hξ.2.le.trans (inv_le_one_of_one_le₀ hk))), Real.sq_sqrt hξ.1.le]⟩
  have hz : 0 < 1 - k ^ 2 * Real.sin z ^ 2 := by
    have := mul_lt_mul_of_pos_left hξ.2 hk₀
    rw [mul_inv_cancel₀ hk₀.ne'] at this
    linarith
  have h₀ := hsq hz
  have h₁ := h₁ hz
  have h₂ := h₂ hz
  have h₃ : deriv (deriv u) z + (h + lamePotential n k z) * u z = 0 := hode z
  rw [lamePotential_def, hsn] at h₃
  simp only [Function.comp_apply, Pi.mul_apply] at h₂
  simp only [mem_ofPred_eq, eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_C, eval_one,
    eval_ofNat, ← h₀] at h₁ h₂ ⊢
  linear_combination u z ^ 2 * h₂ -
    (u z * deriv u z + Real.sin z * Real.cos z * (derivative U).eval (Real.sin z ^ 2)) * h₁ -
    2 * u z ^ 3 * h₃ +
    (u z ^ 2 * (4 * Real.sin z ^ 2 * (derivative (derivative U)).eval (Real.sin z ^ 2) +
        2 * (derivative U).eval (Real.sin z ^ 2)) -
      2 * Real.sin z ^ 2 * (derivative U).eval (Real.sin z ^ 2) ^ 2) * Real.cos_sq' z

/-- In the identity of `two_mul_X_mul_derivative_sq_add_eq` with a nonzero factor `a` in the
potential, the term `a X U²` has a degree greater than all others unless `U` is constant. -/
private theorem natDegree_eq_zero_of_two_mul_X_mul_eq {a : ℝ} (ha : a ≠ 0) {U : ℝ[X]}
    (hode : 2 * X * (1 - X) * derivative U ^ 2 + 2 * (C a * X - C h) * U ^ 2 =
      U * (4 * X * (1 - X) * derivative (derivative U) + 2 * (1 - 2 * X) * derivative U)) :
    U.natDegree = 0 := by
  by_contra hn
  have hU₀ : U ≠ 0 := ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hn)
  set n := U.natDegree with hdeg
  have h₁ := natDegree_derivative_le U
  have h₂ := natDegree_derivative_le (derivative U)
  have hXU : (X * derivative U).natDegree ≤ n := (natDegree_mul_le_of_le natDegree_X_le h₁).trans
    (by omega)
  have hXXU : (X * (X * derivative (derivative U))).natDegree ≤ n := by
    rcases eq_or_ne (derivative U).natDegree 0 with h0 | h0
    · simp [derivative_of_natDegree_zero h0]
    · exact (natDegree_mul_le_of_le natDegree_X_le
        (natDegree_mul_le_of_le natDegree_X_le h₂)).trans (by omega)
  have hXU' : (X * derivative (derivative U)).natDegree ≤ n :=
    (natDegree_mul_le_of_le natDegree_X_le h₂).trans (by omega)
  -- The term with `X U²` has degree `2n + 1`, all others at most `2n`.
  have hpoly : C (2 * a) * (X * (U * U)) =
      U * (C 4 * (X * derivative (derivative U)) - C 4 * (X * (X * derivative (derivative U))) +
        C 2 * derivative U - C 4 * (X * derivative U)) -
      C 2 * (X * derivative U * derivative U) + C 2 * (X * derivative U * (X * derivative U)) +
      C (2 * h) * (U * U) := by
    rw [C_mul (a := 2) (b := h), C_mul (a := 2) (b := a), map_ofNat C, map_ofNat C]
    linear_combination hode
  have hmul {p q : ℝ[X]} (b : ℝ) (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) :
      (C b * (p * q)).natDegree ≤ n + n :=
    (natDegree_C_mul_le _ _).trans (natDegree_mul_le_of_le hp hq)
  have hC {p : ℝ[X]} (b : ℝ) (hp : p.natDegree ≤ n) : (C b * p).natDegree ≤ n :=
    (natDegree_C_mul_le _ _).trans hp
  have hsub {p q : ℝ[X]} {m : ℕ} (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ m) :
      (p - q).natDegree ≤ m :=
    (natDegree_sub_le_of_le hp hq).trans (max_self m).le
  have hU' : (derivative U).natDegree ≤ n := h₁.trans (by omega)
  have hle := natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
    (hsub (natDegree_mul_le_of_le le_rfl (hsub (natDegree_add_le_of_degree_le
      (hsub (hC 4 hXU') (hC 4 hXXU)) (hC 2 hU')) (hC 4 hXU))) (hmul 2 hXU hU'))
    (hmul 2 hXU hXU)) (hmul (2 * h) le_rfl le_rfl)
  rw [← hpoly, natDegree_C_mul (mul_ne_zero two_ne_zero ha),
    natDegree_X_mul (mul_ne_zero hU₀ hU₀), natDegree_mul hU₀ hU₀, ← hdeg] at hle
  omega

/-- For `k² ≥ 1` a Lamé polynomial has order `0` and eigenvalue `0`. -/
private theorem eq_zero_and_eq_zero_of_one_le_sq (hk : 1 ≤ k ^ 2)
    (hP : IsLamePolynomial n k h s c d P) : n = 0 ∧ h = 0 := by
  have hk₀ : k ≠ 0 := by
    rintro rfl
    norm_num at hk
  set U := typeFactorSq k s c d * P ^ 2 with hU
  have hode := two_mul_X_mul_derivative_sq_add_eq hk hP hU
  have hU₀ : U ≠ 0 := mul_ne_zero (typeFactorSq_ne_zero k s c d) (pow_ne_zero 2 hP.ne_zero)
  have hdeg : U.natDegree = n := by
    rw [hU, natDegree_mul (typeFactorSq_ne_zero k s c d) (pow_ne_zero 2 hP.ne_zero),
      natDegree_pow, natDegree_typeFactorSq hk₀, ← hP.two_mul_natDegree_add_lameTypeDegree]
    ring
  have hn : n = 0 := by
    by_contra hn
    exact hn (hdeg ▸ natDegree_eq_zero_of_two_mul_X_mul_eq (by positivity) hode)
  subst hn
  obtain ⟨a, ha⟩ := natDegree_eq_zero.1 hdeg
  have ha₀ : a ≠ 0 := fun h ↦ hU₀ (by rw [← ha, h, C_0])
  refine ⟨rfl, ?_⟩
  have := congrArg (eval 0) hode
  simpa [← ha, ha₀] using this

/-! ### The linear relation on a segment -/

/-- Lagrange's identity for two eigenvectors of `lamePolynomialOperator`, as an identity of
polynomials: with `Φ = ξ(1 - ξ)(1 - k²ξ)`, `T = ξ^s (1 - ξ)^c (1 - k²ξ)^d` and `W = P P*' - P' P*`,
`2 Φ' (T W) + 4 Φ (T W)' = (h - h* - (n(n + 1) - n*(n* + 1)) k² ξ) T P P*`. -/
private theorem two_mul_derivative_mul_add_eq (hP : lamePolynomialOperator n k s c d P = h • P)
    (hP' : lamePolynomialOperator n' k s c d P' = h' • P') :
    2 * derivative (typeFactorSq k true true true) *
          (typeFactorSq k s c d * wronskian P P') +
        4 * typeFactorSq k true true true *
          derivative (typeFactorSq k s c d * wronskian P P') =
      (C (h - h') - C ((n * (n + 1) - n' * (n' + 1)) * k ^ 2) * X) *
        (typeFactorSq k s c d * P * P') := by
  rw [lamePolynomialOperator_apply, smul_eq_C_mul] at hP hP'
  have hT : 4 * typeFactorSq k true true true * derivative (typeFactorSq k s c d) +
      2 * derivative (typeFactorSq k true true true) * typeFactorSq k s c d =
      2 * (C (1 + 2 * (s.toNat : ℝ)) * (1 - X) * (1 - C (k ^ 2) * X) -
          C (1 + 2 * (c.toNat : ℝ)) * X * (1 - C (k ^ 2) * X) -
          C ((1 + 2 * (d.toNat : ℝ)) * k ^ 2) * X * (1 - X)) * typeFactorSq k s c d := by
    cases s <;> cases c <;> cases d <;>
      simp [typeFactorSq_def, map_ofNat C, -map_pow] <;> ring
  have hΦ : typeFactorSq k true true true = X * (1 - X) * (1 - C (k ^ 2) * X) := by
    simp [typeFactorSq_def]
  simp only [wronskian, derivative_mul, derivative_sub]
  simp only [map_sub, map_mul (C : ℝ →+* ℝ[X])] at hP hP' hT ⊢
  linear_combination (P * derivative P' - derivative P * P') * hT +
    typeFactorSq k s c d * P' * hP - typeFactorSq k s c d * P * hP' +
    4 * typeFactorSq k s c d *
      (P * derivative (derivative P') - derivative (derivative P) * P') * hΦ

/-- The linear relation on a segment parametrized by `ξ`, where `ξ'² = 4σΦ(ξ)` and
`ξ'' = 2σΦ'(ξ)` with `Φ = ξ(1 - ξ)(1 - k²ξ)`, and `ξ'` vanishes at both ends. -/
private theorem sub_mul_integral_eval_eq (hP : lamePolynomialOperator n k s c d P = h • P)
    (hP' : lamePolynomialOperator n' k s c d P' = h' • P') {ξ ξ' : ℝ → ℝ} {σ a b : ℝ}
    (hσ : σ ≠ 0) (hξ : ∀ z, HasDerivAt ξ (ξ' z) z)
    (hξ' : ∀ z, HasDerivAt ξ'
      (σ * (2 * (derivative (typeFactorSq k true true true)).eval (ξ z))) z)
    (hsq : ∀ z, ξ' z ^ 2 = σ * (4 * (typeFactorSq k true true true).eval (ξ z)))
    (ha : ξ' a = 0) (hb : ξ' b = 0) :
    (h - h') * ∫ z in a..b, (typeFactorSq k s c d * P * P').eval (ξ z) =
      (n * (n + 1) - n' * (n' + 1)) * k ^ 2 *
        ∫ z in a..b, ξ z * (typeFactorSq k s c d * P * P').eval (ξ z) := by
  set G := typeFactorSq k s c d * wronskian P P'
  set R := typeFactorSq k s c d * P * P'
  have hderiv (z : ℝ) : HasDerivAt (fun z ↦ ξ' z * G.eval (ξ z))
      (σ * ((h - h') * R.eval (ξ z) -
        (n * (n + 1) - n' * (n' + 1)) * k ^ 2 * (ξ z * R.eval (ξ z)))) z := by
    refine ((hξ' z).mul ((G.hasDerivAt (ξ z)).comp z (hξ z))).congr_deriv ?_
    have := congrArg (eval (ξ z)) (two_mul_derivative_mul_add_eq hP hP')
    simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_ofNat] at this
    simp only [G, R, Function.comp_apply, eval_mul]
    linear_combination σ * this + (derivative G).eval (ξ z) * hsq z
  have hc : Continuous ξ := continuous_iff_continuousAt.2 fun z ↦ (hξ z).continuousAt
  have h₁ : Continuous fun z ↦ R.eval (ξ z) := R.continuous.comp hc
  have h₂ : Continuous fun z ↦ ξ z * R.eval (ξ z) := hc.mul h₁
  have h₀ := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ hderiv z)
    (Continuous.intervalIntegrable (by fun_prop) a b)
  rw [ha, hb, zero_mul, zero_mul, sub_zero, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((h₁.const_mul _).intervalIntegrable _ _)
      ((h₂.const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h₀
  exact sub_eq_zero.1 ((mul_eq_zero.1 h₀).resolve_left hσ)

private theorem mul_add_one_sub_ne_zero (hn : n ≠ n') :
    (n * (n + 1) - n' * (n' + 1) : ℝ) ≠ 0 := by
  rw [show (n * (n + 1) - n' * (n' + 1) : ℝ) = (n - n') * (n + n' + 1) by ring]
  exact mul_ne_zero (sub_ne_zero.2 (Nat.cast_injective.ne hn)) (by positivity)

/-- At `k = 0` the eigenvalue of a Lamé polynomial is determined by its type and degree. -/
private theorem eq_sq_of_isLamePolynomial_zero (hP : IsLamePolynomial n 0 h s c d P) :
    h = (2 * P.natDegree + s.toNat + c.toNat) ^ 2 := by
  have hL := congrArg (fun Q : ℝ[X] ↦ Q.coeff P.natDegree)
    ((isLamePolynomial_iff (by norm_num)).1 hP).2.apply_eq_smul
  have h0 : P.coeff P.natDegree ≠ 0 := leadingCoeff_ne_zero.2 hP.ne_zero
  have h1 : P.coeff (P.natDegree + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  refine mul_right_cancel₀ h0 ?_
  cases hm : P.natDegree with
  | zero =>
    simp only [hm, coeff_zero_lamePolynomialOperator, smul_eq_C_mul, coeff_C_mul] at hL h1 ⊢
    rw [zero_add] at h1
    rw [← hL, h1]
    cases s <;> cases c <;> norm_num
  | succ m =>
    simp only [hm, coeff_succ_lamePolynomialOperator, smul_eq_C_mul, coeff_C_mul] at hL h1 ⊢
    rw [add_assoc, one_add_one_eq_two] at h1
    rw [← hL, h1]
    cases s <;> cases c <;> simp only [Bool.toNat_true, Bool.toNat_false] <;> push_cast <;> ring

namespace IsLamePolynomial

/-- **The linear relation on `[0, K]`.** For Lamé polynomials `E`, `E*` of the same type, of
orders `n`, `n*` and eigenvalues `h`, `h*`,
`(h - h*) ∫₀^K E E* = (n(n + 1) - n*(n* + 1)) k² ∫₀^K sn² E E*`. -/
theorem sub_mul_integral_mul_eq (hP : IsLamePolynomial n k h s c d P)
    (hP' : IsLamePolynomial n' k h' s c d P') :
    (h - h') * ∫ x in 0..legendreK k, lameTypeFactor k s c d x * P.eval (jacobiSn k x ^ 2) *
        (lameTypeFactor k s c d x * P'.eval (jacobiSn k x ^ 2)) =
      (n * (n + 1) - n' * (n' + 1)) * k ^ 2 * ∫ x in 0..legendreK k, jacobiSn k x ^ 2 *
        (lameTypeFactor k s c d x * P.eval (jacobiSn k x ^ 2) *
          (lameTypeFactor k s c d x * P'.eval (jacobiSn k x ^ 2))) := by
  obtain hk | hk := lt_or_ge (k ^ 2) 1
  swap
  · obtain ⟨rfl, rfl⟩ := eq_zero_and_eq_zero_of_one_le_sq hk hP
    obtain ⟨rfl, rfl⟩ := eq_zero_and_eq_zero_of_one_le_sq hk hP'
    simp
  simp_rw [mul_eq_eval_typeFactorSq hk.le]
  refine sub_mul_integral_eval_eq (σ := 1) ((isLamePolynomial_iff hk).1 hP).2.apply_eq_smul
    ((isLamePolynomial_iff hk).1 hP').2.apply_eq_smul one_ne_zero
    (Real.hasDerivAt_jacobiSn_sq hk) (fun z ↦ ?_) (fun z ↦ ?_) (by simp) (by simp [hk])
  · refine (((Real.hasDerivAt_jacobiSn hk z).const_mul 2).mul
      (Real.hasDerivAt_jacobiCn_mul_jacobiDn hk z)).congr_deriv ?_
    simp [typeFactorSq_def, -map_pow]
    linear_combination 2 * Real.jacobiCn_mul_jacobiDn_sq hk.le z
  · simp [typeFactorSq_def, -map_pow]
    linear_combination 4 * jacobiSn k z ^ 2 * Real.jacobiCn_mul_jacobiDn_sq hk.le z

/-- **The linear relation on the segment `K + it`, `0 ≤ t ≤ K'`.** For `k' = √(1 - k²)` and Lamé
polynomials `E`, `E*` of the same type, of orders `n`, `n*` and eigenvalues `h`, `h*`,
`(h - h*) ∫₀^{K'} E E* dt = (n(n + 1) - n*(n* + 1)) k² ∫₀^{K'} sn² E E* dt`, with the functions
taken at `K + it`, where `sn² = dn(t, k')⁻²`. -/
theorem sub_mul_integral_vertical_mul_eq (hP : IsLamePolynomial n k h s c d P)
    (hP' : IsLamePolynomial n' k h' s c d P') :
    (h - h') * ∫ t in 0..legendreK √(1 - k ^ 2),
        lameTypeFactorVertical k s c d t * P.eval (jacobiDn √(1 - k ^ 2) t ^ 2)⁻¹ *
          (lameTypeFactorVertical k s c d t * P'.eval (jacobiDn √(1 - k ^ 2) t ^ 2)⁻¹) =
      (n * (n + 1) - n' * (n' + 1)) * k ^ 2 * ∫ t in 0..legendreK √(1 - k ^ 2),
        (jacobiDn √(1 - k ^ 2) t ^ 2)⁻¹ *
          (lameTypeFactorVertical k s c d t * P.eval (jacobiDn √(1 - k ^ 2) t ^ 2)⁻¹ *
            (lameTypeFactorVertical k s c d t * P'.eval (jacobiDn √(1 - k ^ 2) t ^ 2)⁻¹)) := by
  obtain hk | hk := lt_or_ge (k ^ 2) 1
  swap
  · obtain ⟨rfl, rfl⟩ := eq_zero_and_eq_zero_of_one_le_sq hk hP
    obtain ⟨rfl, rfl⟩ := eq_zero_and_eq_zero_of_one_le_sq hk hP'
    simp
  rcases eq_or_ne k 0 with rfl | hk₀
  · simp [legendreK_eq_zero_of_modulus_one]
  simp_rw [vertical_mul_eq_eval_typeFactorSq hk₀ hk.le, mul_left_comm _ ((-1 : ℝ) ^ c.toNat)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    mul_left_comm, mul_left_comm _ ((-1 : ℝ) ^ c.toNat)]
  congr 1
  have hk' := Real.sq_sqrt_one_sub_sq ((sq_le_one_iff_abs_le_one k).1 hk.le)
  have hk1 := Real.sq_sqrt_one_sub_sq_lt_one hk₀
  set k' := √(1 - k ^ 2)
  have hD (t : ℝ) := (Real.jacobiDn_pos hk1 t).ne'
  have hS (t : ℝ) := Real.jacobiDn_sq_add_sq_mul_jacobiSn_sq hk1.le t
  have hC (t : ℝ) := Real.jacobiSn_sq_add_jacobiCn_sq k' t
  refine sub_mul_integral_eval_eq (σ := -1)
    (ξ' := fun t ↦ 2 * k' ^ 2 * (jacobiSn k' t * jacobiCn k' t) / jacobiDn k' t ^ 3)
    ((isLamePolynomial_iff hk).1 hP).2.apply_eq_smul
    ((isLamePolynomial_iff hk).1 hP').2.apply_eq_smul (by norm_num)
    (fun t ↦ ?_) (fun t ↦ ?_) (fun t ↦ ?_) (by simp) (by simp [hk1])
  · refine (((Real.hasDerivAt_jacobiDn hk1 t).fun_pow 2).fun_inv
      (pow_ne_zero 2 (hD t))).congr_deriv ?_
    have := hD t
    field_simp
    push_cast
    ring
  · refine (((((Real.hasDerivAt_jacobiSn hk1 t).mul (Real.hasDerivAt_jacobiCn hk1 t)).const_mul
      (2 * k' ^ 2))).div ((Real.hasDerivAt_jacobiDn hk1 t).fun_pow 3)
      (pow_ne_zero 3 (hD t))).congr_deriv ?_
    have := hD t
    simp [typeFactorSq_def, -map_pow]
    field_simp
    grind
  · have := hD t
    simp [typeFactorSq_def, -map_pow]
    field_simp
    grind

/-- Two Lamé polynomials of the same type and order with different eigenvalues are orthogonal on
`[0, K]`. -/
theorem integral_mul_eq_zero (hP : IsLamePolynomial n k h s c d P)
    (hP' : IsLamePolynomial n k h' s c d P') (hh : h ≠ h') :
    ∫ x in 0..legendreK k, lameTypeFactor k s c d x * P.eval (jacobiSn k x ^ 2) *
      (lameTypeFactor k s c d x * P'.eval (jacobiSn k x ^ 2)) = 0 := by
  have := hP.sub_mul_integral_mul_eq hP'
  rw [sub_self, zero_mul, zero_mul] at this
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hh)

/-- Two Lamé polynomials of the same type and order with different eigenvalues are orthogonal on the
segment `K + it`, `0 ≤ t ≤ K'`. -/
theorem integral_vertical_mul_eq_zero (hP : IsLamePolynomial n k h s c d P)
    (hP' : IsLamePolynomial n k h' s c d P') (hh : h ≠ h') :
    ∫ t in 0..legendreK √(1 - k ^ 2),
      lameTypeFactorVertical k s c d t * P.eval (jacobiDn √(1 - k ^ 2) t ^ 2)⁻¹ *
        (lameTypeFactorVertical k s c d t * P'.eval (jacobiDn √(1 - k ^ 2) t ^ 2)⁻¹) = 0 := by
  have := hP.sub_mul_integral_vertical_mul_eq hP'
  rw [sub_self, zero_mul, zero_mul] at this
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hh)

/-- Two Lamé polynomials of the same type and eigenvalue with different orders are orthogonal on
`[0, K]` with the weight `sn²`. -/
theorem integral_sq_mul_eq_zero (hP : IsLamePolynomial n k h s c d P)
    (hP' : IsLamePolynomial n' k h s c d P') (hn : n ≠ n') :
    ∫ x in 0..legendreK k, jacobiSn k x ^ 2 *
      (lameTypeFactor k s c d x * P.eval (jacobiSn k x ^ 2) *
        (lameTypeFactor k s c d x * P'.eval (jacobiSn k x ^ 2))) = 0 := by
  -- At `k = 0` the eigenvalue and the type determine the order.
  have hk₀ : k ≠ 0 := by
    rintro rfl
    have h₁ := (eq_sq_of_isLamePolynomial_zero hP).symm.trans (eq_sq_of_isLamePolynomial_zero hP')
    have h₂ := hP.two_mul_natDegree_add_lameTypeDegree
    have h₃ := hP'.two_mul_natDegree_add_lameTypeDegree
    norm_cast at h₁
    have := Nat.pow_left_injective two_ne_zero h₁
    omega
  have := hP.sub_mul_integral_mul_eq hP'
  rw [sub_self, zero_mul] at this
  exact (mul_eq_zero.1 this.symm).resolve_left
    (mul_ne_zero (mul_add_one_sub_ne_zero hn) (pow_ne_zero 2 hk₀))

/-- For `k' = √(1 - k²)`, two Lamé polynomials of the same type and eigenvalue with different
orders are orthogonal on the segment `K + it`, `0 ≤ t ≤ K'`, with the weight
`sn²(K + it) = dn(t, k')⁻²`. -/
theorem integral_vertical_inv_sq_mul_eq_zero
    (hP : IsLamePolynomial n k h s c d P) (hP' : IsLamePolynomial n' k h s c d P') (hn : n ≠ n') :
    ∫ t in 0..legendreK √(1 - k ^ 2), (jacobiDn √(1 - k ^ 2) t ^ 2)⁻¹ *
      (lameTypeFactorVertical k s c d t * P.eval (jacobiDn √(1 - k ^ 2) t ^ 2)⁻¹ *
        (lameTypeFactorVertical k s c d t * P'.eval (jacobiDn √(1 - k ^ 2) t ^ 2)⁻¹)) = 0 := by
  rcases eq_or_ne k 0 with rfl | hk₀
  · simp [legendreK_eq_zero_of_modulus_one]
  have := hP.sub_mul_integral_vertical_mul_eq hP'
  rw [sub_self, zero_mul] at this
  exact (mul_eq_zero.1 this.symm).resolve_left
    (mul_ne_zero (mul_add_one_sub_ne_zero hn) (pow_ne_zero 2 hk₀))

end IsLamePolynomial

/-! ### The double orthogonality -/

/-- **Double orthogonality of Lamé polynomials** (DLMF 29.14.1–29.14.10; Dassios, Theorem 4.1). Let
`k' = √(1 - k²)`, and let `E`, `E*` be Lamé polynomials of the same type, of orders `n`, `n*` and
eigenvalues `h`, `h*`, with `(n, h) ≠ (n*, h*)`. Then the products `E(x) E(K + it)` and
`E*(x) E*(K + it)` are orthogonal on `[0, K] × [0, K']` with the weight
`sn²(K + it, k) - sn²(x, k) = dn(t, k')⁻² - sn²(x, k)`. The factor `(-i)^c` of `E(K + it)` is left
out, see `TauCeti.lameTypeFactorVertical`. -/
theorem lame_double_orthogonal (hP : IsLamePolynomial n k h s c d P)
    (hP' : IsLamePolynomial n' k h' s c d P') (hne : (n, h) ≠ (n', h')) :
    ∫ x in 0..legendreK k, ∫ t in 0..legendreK √(1 - k ^ 2),
      ((jacobiDn √(1 - k ^ 2) t ^ 2)⁻¹ - jacobiSn k x ^ 2) *
        (lameTypeFactor k s c d x * P.eval (jacobiSn k x ^ 2) *
          (lameTypeFactorVertical k s c d t * P.eval (jacobiDn √(1 - k ^ 2) t ^ 2)⁻¹)) *
        (lameTypeFactor k s c d x * P'.eval (jacobiSn k x ^ 2) *
          (lameTypeFactorVertical k s c d t * P'.eval (jacobiDn √(1 - k ^ 2) t ^ 2)⁻¹)) = 0 := by
  obtain hk | hk := lt_or_ge (k ^ 2) 1
  swap
  · obtain ⟨rfl, rfl⟩ := eq_zero_and_eq_zero_of_one_le_sq hk hP
    obtain ⟨rfl, rfl⟩ := eq_zero_and_eq_zero_of_one_le_sq hk hP'
    exact absurd rfl hne
  rcases eq_or_ne k 0 with rfl | hk₀
  · simp [legendreK_eq_zero_of_modulus_one]
  have hk1 := Real.sq_sqrt_one_sub_sq_lt_one hk₀
  have hξ : Continuous fun x ↦ jacobiSn k x ^ 2 := (Real.continuous_jacobiSn k).pow 2
  have hη : Continuous fun t ↦ (jacobiDn √(1 - k ^ 2) t ^ 2)⁻¹ :=
    ((Real.continuous_jacobiDn _).pow 2).inv₀ fun t ↦ pow_ne_zero 2 (Real.jacobiDn_pos hk1 t).ne'
  have h₁ := hP.sub_mul_integral_mul_eq hP'
  have h₂ := hP.sub_mul_integral_vertical_mul_eq hP'
  have hE : Continuous fun x ↦ lameTypeFactor k s c d x * P.eval (jacobiSn k x ^ 2) *
      (lameTypeFactor k s c d x * P'.eval (jacobiSn k x ^ 2)) := by
    simp_rw [mul_eq_eval_typeFactorSq hk.le]
    exact (Polynomial.continuous _).comp hξ
  have hV : Continuous fun t ↦
      lameTypeFactorVertical k s c d t * P.eval (jacobiDn √(1 - k ^ 2) t ^ 2)⁻¹ *
        (lameTypeFactorVertical k s c d t * P'.eval (jacobiDn √(1 - k ^ 2) t ^ 2)⁻¹) := by
    simp_rw [vertical_mul_eq_eval_typeFactorSq hk₀ hk.le]
    exact ((Polynomial.continuous _).comp hη).const_mul _
  have hdet := intervalIntegral.integral_integral_apply_sub_apply_mul_mul
    (𝕜 := ℝ) (μ := MeasureTheory.volume) (ν := MeasureTheory.volume)
    (hE.intervalIntegrable 0 (legendreK k)) ((hξ.mul hE).intervalIntegrable _ _)
    (hV.intervalIntegrable 0 (legendreK √(1 - k ^ 2))) ((hη.mul hV).intervalIntegrable _ _)
  refine Eq.trans (intervalIntegral.integral_congr fun x _ ↦
    intervalIntegral.integral_congr fun t _ ↦ by ring) (hdet.trans ?_)
  -- The two vectors of integrals are orthogonal to `(h - h*, -(n(n + 1) - n*(n* + 1)) k²) ≠ 0`.
  rw [← Matrix.det_fin_two_of]
  refine Matrix.exists_mulVec_eq_zero_iff.1
    ⟨![h - h', -((n * (n + 1) - n' * (n' + 1)) * k ^ 2)], fun h0 ↦ ?_, ?_⟩
  · have hn : n = n' := by
      by_contra hn
      exact mul_ne_zero (mul_add_one_sub_ne_zero hn) (pow_ne_zero 2 hk₀)
        (neg_eq_zero.1 (congrFun h0 1))
    exact hne (Prod.ext hn (sub_eq_zero.1 (congrFun h0 0)))
  · refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
      simp only [Matrix.mulVec, Matrix.of_apply, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Pi.zero_apply]
    · linear_combination h₁
    · linear_combination h₂

end TauCeti
