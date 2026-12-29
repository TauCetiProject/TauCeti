/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.RationalMap.Deformation.VectorFieldsAlong.Basic
public import TauCeti.FieldTheory.RatFunc.Degree
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Polynomial.Wronskian
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta
import TauCeti.RingTheory.Polynomial.DegreeLT
import TauCeti.RingTheory.Polynomial.Wronskian

/-!
# Trivial infinitesimal deformations of a rational map

The holomorphic vector fields on the projective line are the fields `a(z) ∂/∂z` with `a` a
polynomial of degree at most `2`. The *coboundary* of such a field along a rational function `f`
is

```text
δ_f a = a ∘ f - f' a,
```

a holomorphic vector field along `f`, that is, an element of `T_f` (`RatFunc.vectorFieldsAlong`).
The elements `δ_f a` are the *trivial* infinitesimal deformations of `f`: they are the first-order
variations of the conjugates `φ_t ∘ f ∘ φ_t⁻¹` of `f` by Möbius maps `φ_t = id + t a + o(t)`.

This file defines the linear map `δ_f` and shows that it is injective when `f` has degree
`d ≥ 2` and the characteristic is zero: no nonzero holomorphic vector field on the projective line
is invariant under `f`. Hence the trivial deformations form a space of dimension `3` in `T_f`, which
has dimension `2 d + 1`, and the quotient of `T_f` by them has dimension `2 d - 2`. Over `ℂ`, this
is the dimension of the moduli space of rational maps of degree `d`, and it bounds the number of
independent quasiconformal deformations of `f`.

Both hypotheses are needed. The field `z ∂/∂z` is invariant under `f(z) = 2 z`, of degree `1`; and
in characteristic `p` it is invariant under `f(z) = z ^ (p + 1)`.

The proof is algebraic. Let `f = P / Q` in lowest terms, with Wronskian `W = Q P' - Q' P`, so that
`f' = W / Q²`. The equation `δ_f a = 0` reads `a₀ Q² + a₁ P Q + a₂ P² = a W`, and implies an
identity between `a`, `Q`, `W` and the derivatives of `a`, `Q`, `W`. At a zero `z` of `W`, a
critical point of `f`, comparing the terms of lowest order of this identity gives `a = 0`. If `W`
has no zeros in an algebraic closure, then it is constant and `f` has degree at most `1`.

## Main definitions

* `RatFunc.coboundary f`: the linear map `δ_f` from the polynomials of degree at most `2` to `T_f`.

## Main results

* `RatFunc.coe_coboundary_apply`: `δ_f a = a ∘ f - f' a`.
* `RatFunc.coe_coboundary_eq_div`: `δ_f a` as a fraction with denominator `Q²`, for `f = P / Q`.
* `RatFunc.coboundary_injective`: in characteristic zero, if `f` has degree at least `2`, then `δ_f`
  is injective.
* `RatFunc.finrank_range_coboundary`: in this case, the image of `δ_f` has dimension `3`.
* `RatFunc.finrank_quotient_range_coboundary`: in this case, `dim T_f / im δ_f = 2 d - 2`.

## References

* C. T. McMullen, *Riemann Surfaces, Dynamics and Geometry*, course notes, Harvard University,
  §5.10.
-/

public section

open Polynomial

namespace Polynomial

variable {K : Type*} [Field K] {P Q a : K[X]} {c₀ c₁ c₂ : K}

/-- Suppose that `c₀ Q² + c₁ P Q + c₂ P² = a W` with `W = W(Q, P)`, where `a ≠ 0` has degree at most
`2` and the same discriminant as `c₀ + c₁ X + c₂ X²`. This identity involves the derivatives of `a`,
`Q` and `W`, but not `P`. It comes from squaring
`(2 c₂ P + c₁ Q) W = Q a' W + a (Q W' - 2 W Q')`, which is a combination of the equation and its
derivative. -/
private theorem mul_sq_add_eq_mul_wronskian_pow_three (ha : a.natDegree ≤ 2) (ha₀ : a ≠ 0)
    (h : C c₀ * Q ^ 2 + C c₁ * (P * Q) + C c₂ * P ^ 2 = a * wronskian Q P)
    (hdisc : c₁ ^ 2 - 4 * c₀ * c₂ = a.coeff 1 ^ 2 - 4 * a.coeff 0 * a.coeff 2) :
    a * (Q * derivative (wronskian Q P) - 2 * wronskian Q P * derivative Q) ^ 2 +
      2 * derivative a * Q * wronskian Q P *
        (Q * derivative (wronskian Q P) - 2 * wronskian Q P * derivative Q) +
      4 * C (a.coeff 2) * Q ^ 2 * wronskian Q P ^ 2 = 4 * C c₂ * wronskian Q P ^ 3 := by
  have hG : (2 * C c₂ * P + C c₁ * Q) * wronskian Q P = Q * derivative a * wronskian Q P +
      a * (Q * derivative (wronskian Q P) - 2 * wronskian Q P * derivative Q) := by
    have hd := congrArg derivative h
    simp only [derivative_add, derivative_mul, derivative_C, derivative_sq, zero_mul,
      zero_add] at hd
    have hW : wronskian Q P = Q * derivative P - derivative Q * P := by rw [wronskian]
    rw [C_ofNat] at hd
    linear_combination (2 * C c₂ * P + C c₁ * Q) * hW + Q * hd - 2 * derivative Q * h
  have hD : derivative a ^ 2 = C c₁ ^ 2 - 4 * C c₀ * C c₂ + 4 * C (a.coeff 2) * a := by
    have hc : C c₁ ^ 2 - 4 * C c₀ * C c₂ =
        C (a.coeff 1) ^ 2 - 4 * C (a.coeff 0) * C (a.coeff 2) := by
      simpa only [map_sub, map_mul, map_pow, map_ofNat] using congrArg C hdisc
    have ha' := eq_quadratic_of_degree_le_two (natDegree_le_iff_degree_le.1 ha)
    have hda : derivative a = C (a.coeff 1) + 2 * C (a.coeff 2) * X := by
      conv_lhs => rw [ha']
      simp only [derivative_add, derivative_mul, derivative_C, derivative_X_sq, derivative_X,
        C_ofNat]
      ring
    rw [hc, hda]
    linear_combination -4 * C (a.coeff 2) * ha'
  refine mul_left_cancel₀ ha₀ ?_
  linear_combination
    -((2 * C c₂ * P + C c₁ * Q) * wronskian Q P + Q * derivative a * wronskian Q P +
      a * (Q * derivative (wronskian Q P) - 2 * wronskian Q P * derivative Q)) * hG
    + 4 * C c₂ * wronskian Q P ^ 2 * h - Q ^ 2 * wronskian Q P ^ 2 * hD

/-- Let `z` be a root of `V t ^ (m + 1)`, `t = X - z`, with `V` and `Q` nonzero at `z`. If a
polynomial `a` of degree at most `2` satisfies the identity below, where `N(z) = (m + 1) Q(z) V(z)`,
then `a = 0`: its Taylor coefficients at `z` vanish one after the other. -/
private theorem eq_zero_of_mul_sq_add_eq [CharZero K] {V N : K[X]} {z : K} {m : ℕ}
    (ha : a.natDegree ≤ 2) (hQV : Q.eval z * V.eval z ≠ 0)
    (hN : N.eval z = (m + 1) * (Q.eval z * V.eval z))
    (h : a * N ^ 2 + 2 * derivative a * Q * (X - C z) * V * N +
      4 * C (a.coeff 2) * Q ^ 2 * (X - C z) ^ 2 * V ^ 2 =
        4 * C c₂ * (X - C z) ^ (m + 3) * V ^ 3) : a = 0 := by
  have h1 : (m + 1 : K) ≠ 0 := by exact_mod_cast m.succ_ne_zero
  have h3 : (m + 3 : K) ≠ 0 := by exact_mod_cast (m + 2).succ_ne_zero
  -- The Taylor expansion `a = p₀ + p₁ t + p₂ t²` at `z`.
  obtain ⟨p₀, p₁, p₂, hp₂, hap⟩ : ∃ p₀ p₁ p₂ : K, p₂ = a.coeff 2 ∧
      a = C p₀ + C p₁ * (X - C z) + C p₂ * (X - C z) ^ 2 := by
    refine ⟨a.eval z, a.coeff 1 + 2 * a.coeff 2 * z, a.coeff 2, rfl, ?_⟩
    have ha' := eq_quadratic_of_degree_le_two (natDegree_le_iff_degree_le.1 ha)
    have he := congrArg (eval z) ha'
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow] at he
    rw [he]
    simp only [map_add, map_mul, map_pow, map_ofNat]
    linear_combination ha'
  set t : K[X] := X - C z
  have ht₀ : t ≠ 0 := X_sub_C_ne_zero z
  have ht : t.eval z = 0 := by simp [t]
  have hda : derivative a = C p₁ + 2 * C p₂ * t := by
    rw [hap]
    simp only [t, derivative_add, derivative_mul, derivative_C, derivative_X_sub_C_sq,
      derivative_X_sub_C, C_ofNat]
    ring
  rw [← hp₂, hda, hap] at h
  -- Order `0` gives `p₀ (m + 1)² = 0`.
  obtain rfl : p₀ = 0 := by
    simpa [ht, hN, h1, left_ne_zero_of_mul hQV, right_ne_zero_of_mul hQV] using
      congrArg (eval z) h
  simp only [map_zero, zero_add] at h
  -- Order `1` gives `p₁ (m + 1) (m + 3) = 0`.
  have h₁ : (C p₁ + C p₂ * t) * N ^ 2 + 2 * (C p₁ + 2 * C p₂ * t) * Q * V * N +
      4 * C p₂ * Q ^ 2 * t * V ^ 2 = 4 * C c₂ * t ^ (m + 2) * V ^ 3 :=
    mul_left_cancel₀ ht₀ (by linear_combination h)
  obtain rfl : p₁ = 0 := by
    have h' := congrArg (eval z) h₁
    simp only [eval_add, eval_mul, eval_C, eval_pow, ht, hN, eval_ofNat] at h'
    refine (mul_eq_zero.1 (?_ : p₁ * ((m + 1) * (m + 3) * (Q.eval z * V.eval z) ^ 2) = 0)
      ).resolve_right (mul_ne_zero (mul_ne_zero h1 h3) (pow_ne_zero 2 hQV))
    linear_combination h'
  simp only [map_zero, zero_add] at h₁
  -- Order `2` gives `p₂ (m + 3)² = 0`.
  have h₂ : C p₂ * (N + 2 * Q * V) ^ 2 = 4 * C c₂ * t ^ (m + 1) * V ^ 3 :=
    mul_left_cancel₀ ht₀ (by linear_combination h₁)
  obtain rfl : p₂ = 0 := by
    have h' := congrArg (eval z) h₂
    simp only [eval_add, eval_mul, eval_C, eval_pow, ht, hN, eval_ofNat] at h'
    refine (mul_eq_zero.1 (?_ : p₂ * ((m + 3) * (Q.eval z * V.eval z)) ^ 2 = 0)).resolve_right
      (pow_ne_zero 2 (mul_ne_zero h3 hQV))
    linear_combination h'
  simp [hap]

/-- Suppose that `c₀ Q² + c₁ P Q + c₂ P² = a W` with `W = W(Q, P) ≠ 0`, where `a` has degree at most
`2` and the same discriminant as `c₀ + c₁ X + c₂ X²`. If `W` has a root which is not a root of `Q`,
then `a = 0`. -/
private theorem eq_zero_of_isRoot_wronskian_of_eval_ne_zero [CharZero K] {z : K}
    (ha : a.natDegree ≤ 2)
    (h : C c₀ * Q ^ 2 + C c₁ * (P * Q) + C c₂ * P ^ 2 = a * wronskian Q P)
    (hdisc : c₁ ^ 2 - 4 * c₀ * c₂ = a.coeff 1 ^ 2 - 4 * a.coeff 0 * a.coeff 2)
    (hW : wronskian Q P ≠ 0) (hz : (wronskian Q P).IsRoot z) (hQ : Q.eval z ≠ 0) : a = 0 := by
  by_contra ha₀
  have key := mul_sq_add_eq_mul_wronskian_pow_three ha ha₀ h hdisc
  generalize wronskian Q P = W at key hW hz
  -- Write `W = t ^ (m + 1) V` with `V(z) ≠ 0`; then `Q W' - 2 W Q' = t ^ m N`.
  obtain ⟨V, hWV, hV⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd W hW z
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero ((rootMultiplicity_pos hW).2 hz).ne'
  rw [hm, Nat.succ_eq_add_one] at hWV
  rw [dvd_iff_isRoot, IsRoot.def] at hV
  let N := Q * (((m + 1 : ℕ) : K[X]) * V + (X - C z) * derivative V) -
    2 * (X - C z) * V * derivative Q
  have hN : N.eval z = (m + 1) * (Q.eval z * V.eval z) := by
    simp [N]
    ring
  have hM : Q * derivative W - 2 * W * derivative Q = (X - C z) ^ m * N := by
    rw [hWV, derivative_mul, derivative_X_sub_C_pow]
    simp only [N, Nat.add_sub_cancel, map_natCast]
    ring
  rw [hM, hWV] at key
  refine ha₀ (eq_zero_of_mul_sq_add_eq (c₂ := c₂) ha (mul_ne_zero hQ hV) hN
    (mul_left_cancel₀ (pow_ne_zero (2 * m) (X_sub_C_ne_zero z)) ?_))
  linear_combination key

/-- Let `P` and `Q` be coprime, with `W(Q, P) ≠ 0`. If a polynomial `a` of degree at most `2`
satisfies `a₀ Q² + a₁ P Q + a₂ P² = a W(Q, P)`, and `W(Q, P)` has a root, then `a = 0`. -/
private theorem eq_zero_of_isRoot_wronskian [CharZero K] {z : K} (hPQ : IsCoprime P Q)
    (ha : a.natDegree ≤ 2)
    (h : C (a.coeff 0) * Q ^ 2 + C (a.coeff 1) * (P * Q) + C (a.coeff 2) * P ^ 2 =
      a * wronskian Q P)
    (hW : wronskian Q P ≠ 0) (hz : (wronskian Q P).IsRoot z) : a = 0 := by
  by_cases hQ : Q.eval z = 0
  · -- At a common root of `Q` and `W`, exchange `P` and `Q`.
    have hP : P.eval z ≠ 0 := fun hP ↦ not_isUnit_X_sub_C z
      (hPQ.isUnit_of_dvd' (dvd_iff_isRoot.2 hP) (dvd_iff_isRoot.2 hQ))
    rw [← wronskian_neg_eq] at h hW hz
    refine neg_eq_zero.1 (eq_zero_of_isRoot_wronskian_of_eval_ne_zero (P := Q) (Q := P)
      (c₀ := a.coeff 2) (c₁ := a.coeff 1) (c₂ := a.coeff 0) (z := z) (by rwa [natDegree_neg])
      (by linear_combination h) (by simp only [coeff_neg]; ring) (neg_ne_zero.1 hW)
      (by simpa using hz) hP)
  · exact eq_zero_of_isRoot_wronskian_of_eval_ne_zero ha h rfl hW hz hQ

/-- The conclusion of `eq_zero_of_isRoot_wronskian` holds as soon as `W(Q, P)` has a root in an
extension of the field. -/
private theorem eq_zero_of_isRoot_map_wronskian {L : Type*} [Field L] [CharZero L] (φ : K →+* L)
    {z : L} (hPQ : IsCoprime P Q) (ha : a.natDegree ≤ 2)
    (h : C (a.coeff 0) * Q ^ 2 + C (a.coeff 1) * (P * Q) + C (a.coeff 2) * P ^ 2 =
      a * wronskian Q P)
    (hW : wronskian Q P ≠ 0) (hz : ((wronskian Q P).map φ).IsRoot z) : a = 0 := by
  have h' := congrArg (map φ) h
  rw [← Polynomial.map_ne_zero_iff φ.injective] at hW
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
    ← Polynomial.coeff_map φ, map_wronskian] at h' hW hz
  exact (Polynomial.map_eq_zero_iff φ.injective).1 (eq_zero_of_isRoot_wronskian
    (hPQ.map (mapRingHom φ)) (natDegree_map_le.trans ha) h' hW hz)

/-- Let `P` and `Q` be coprime, of degree not both at most `1`, over a field of characteristic zero.
If a polynomial `a` of degree at most `2` satisfies `a₀ Q² + a₁ P Q + a₂ P² = a W(Q, P)`, then
`a = 0`. -/
private theorem eq_zero_of_eq_mul_wronskian [CharZero K] (hPQ : IsCoprime P Q)
    (hd : 2 ≤ max P.natDegree Q.natDegree) (ha : a.natDegree ≤ 2)
    (h : C (a.coeff 0) * Q ^ 2 + C (a.coeff 1) * (P * Q) + C (a.coeff 2) * P ^ 2 =
      a * wronskian Q P) : a = 0 := by
  have hW : wronskian Q P ≠ 0 := fun hW ↦ by
    obtain ⟨hQ', hP'⟩ := hPQ.symm.wronskian_eq_zero_iff.1 hW
    have := derivative_eq_zero.1 hQ'
    have := derivative_eq_zero.1 hP'
    omega
  -- The Wronskian is not constant, so it has a root in an algebraic closure.
  have hdeg := max_natDegree_le_natDegree_wronskian_add_one hW
  have : CharZero (AlgebraicClosure K) := algebraRat.charZero _
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root
    ((wronskian Q P).map (algebraMap K (AlgebraicClosure K))) (by
      rw [degree_map]
      exact (natDegree_pos_iff_degree_pos.1 (by omega)).ne')
  exact eq_zero_of_isRoot_map_wronskian _ hPQ ha h hW hz

end Polynomial

namespace RatFunc

variable {K : Type*} [Field K]

/-- For `f = P / Q` in lowest terms and `a` of degree at most `2`, the fraction `a ∘ f - f' a` has
the numerator `a₀ Q² + a₁ P Q + a₂ P² - a W(Q, P)` over the denominator `Q²`. -/
private theorem aeval_sub_eq_div (f : RatFunc K) {a : K[X]} (ha : a.natDegree ≤ 2) :
    aeval f a - algebraMap K[X] (RatFunc K) (wronskian f.denom f.num) /
        algebraMap K[X] (RatFunc K) (f.denom ^ 2) * algebraMap K[X] (RatFunc K) a =
      algebraMap K[X] (RatFunc K) (Polynomial.C (a.coeff 0) * f.denom ^ 2 +
          Polynomial.C (a.coeff 1) * (f.num * f.denom) + Polynomial.C (a.coeff 2) * f.num ^ 2 -
          a * wronskian f.denom f.num) / algebraMap K[X] (RatFunc K) (f.denom ^ 2) := by
  have hQ : algebraMap K[X] (RatFunc K) f.denom ≠ 0 := algebraMap_ne_zero f.denom_ne_zero
  have hf : f * algebraMap K[X] (RatFunc K) f.denom = algebraMap K[X] (RatFunc K) f.num :=
    (eq_div_iff hQ).1 f.num_div_denom.symm
  rw [aeval_eq_sum_range' (n := 3) (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, map_sub, map_add, map_mul, map_pow,
    algebraMap_C, ← hf, Algebra.smul_def, algebraMap_eq_C]
  field_simp
  ring

/-- The numerator of `a ∘ f - f' a` has degree at most `2 d`. -/
private theorem natDegree_numerator_le {P Q a : K[X]} (ha : a.natDegree ≤ 2) :
    (Polynomial.C (a.coeff 0) * Q ^ 2 + Polynomial.C (a.coeff 1) * (P * Q) +
      Polynomial.C (a.coeff 2) * P ^ 2 - a * wronskian Q P).natDegree ≤
        2 * max P.natDegree Q.natDegree := by
  have hP := le_max_left P.natDegree Q.natDegree
  have hQ := le_max_right P.natDegree Q.natDegree
  set d := max P.natDegree Q.natDegree
  -- The Wronskian has degree at most `2 d - 2`, and it vanishes when `d = 0`.
  have hW : (a * wronskian Q P).natDegree ≤ 2 * d := by
    rcases Nat.eq_zero_or_pos d with hd | hd
    · simp [wronskian, derivative_of_natDegree_zero (p := P) (by omega),
        derivative_of_natDegree_zero (p := Q) (by omega)]
    · have := natDegree_wronskian_le hQ hP
      exact natDegree_mul_le.trans (by omega)
  refine (natDegree_sub_le_of_le (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
    ?_ ?_) ?_) hW).trans (max_self _).le <;> refine (natDegree_C_mul_le _ _).trans ?_
  · exact natDegree_pow_le_of_le 2 hQ
  · exact natDegree_mul_le.trans (by omega)
  · exact natDegree_pow_le_of_le 2 hP

/-- **Trivial infinitesimal deformations.** The coboundary `δ_f a = a ∘ f - f' a` of a holomorphic
vector field `a(z) ∂/∂z` on the projective line, `a` a polynomial of degree at most `2`, along a
rational function `f`. It is a holomorphic vector field along `f`: the first-order variation of the
conjugates of `f` by the Möbius maps `id + t a + o(t)`. -/
noncomputable def coboundary (f : RatFunc K) : degreeLE K 2 →ₗ[K] f.vectorFieldsAlong :=
  (((aeval f).toLinearMap - (LinearMap.mulLeft K
      (algebraMap K[X] (RatFunc K) (wronskian f.denom f.num) /
        algebraMap K[X] (RatFunc K) (f.denom ^ 2))).comp
      (IsScalarTower.toAlgHom K K[X] (RatFunc K)).toLinearMap).domRestrict
        (degreeLE K 2)).codRestrict f.vectorFieldsAlong fun a ↦ by
    have ha := natDegree_le_iff_degree_le.2 (mem_degreeLE.1 a.property)
    exact mem_vectorFieldsAlong_iff.2 ⟨_, natDegree_numerator_le ha, aeval_sub_eq_div f ha⟩

/-- The coboundary of `a` along `f` is `a ∘ f - f' a`, where the derivative of `f = P / Q` is
`f' = W(Q, P) / Q²`. -/
theorem coe_coboundary_apply (f : RatFunc K) (a : degreeLE K 2) :
    (f.coboundary a : RatFunc K) =
      aeval f (a : K[X]) - algebraMap K[X] (RatFunc K) (wronskian f.denom f.num) /
        algebraMap K[X] (RatFunc K) (f.denom ^ 2) * algebraMap K[X] (RatFunc K) a := (rfl)

/-- For `f = P / Q` in lowest terms, the coboundary of `a = a₀ + a₁ X + a₂ X²` along `f` is the
fraction with numerator `a₀ Q² + a₁ P Q + a₂ P² - a W(Q, P)` and denominator `Q²`. -/
theorem coe_coboundary_eq_div (f : RatFunc K) (a : degreeLE K 2) :
    (f.coboundary a : RatFunc K) =
      algebraMap K[X] (RatFunc K) (Polynomial.C ((a : K[X]).coeff 0) * f.denom ^ 2 +
          Polynomial.C ((a : K[X]).coeff 1) * (f.num * f.denom) +
          Polynomial.C ((a : K[X]).coeff 2) * f.num ^ 2 - a * wronskian f.denom f.num) /
        algebraMap K[X] (RatFunc K) (f.denom ^ 2) :=
  aeval_sub_eq_div f (natDegree_le_iff_degree_le.2 (mem_degreeLE.1 a.property))

/-- Every vector field is invariant under the identity. -/
@[simp]
theorem coboundary_X : (X : RatFunc K).coboundary = 0 := by
  ext a
  simp [coe_coboundary_apply, wronskian, aeval_X_left_eq_algebraMap]

/-- **No nonzero holomorphic vector field is invariant.** In characteristic zero, if `f` has degree
at least `2`, then a holomorphic vector field `a` on the projective line with `δ_f a = 0` is
zero. -/
theorem coboundary_injective [CharZero K] {f : RatFunc K} (hf : 2 ≤ f.mapDegree) :
    Function.Injective f.coboundary := by
  refine (injective_iff_map_eq_zero _).2 fun a h ↦ Subtype.ext ?_
  have ha := natDegree_le_iff_degree_le.2 (mem_degreeLE.1 a.property)
  have hQ : algebraMap K[X] (RatFunc K) (f.denom ^ 2) ≠ 0 :=
    algebraMap_ne_zero (pow_ne_zero 2 f.denom_ne_zero)
  have h' := congrArg (Subtype.val : f.vectorFieldsAlong → RatFunc K) h
  rw [coe_coboundary_eq_div, ZeroMemClass.coe_zero, div_eq_zero_iff,
    or_iff_left hQ, map_eq_zero_iff _ (algebraMap_injective K), sub_eq_zero] at h'
  exact eq_zero_of_eq_mul_wronskian f.isCoprime_num_denom (mapDegree_def f ▸ hf) ha h'

/-- In characteristic zero, the trivial infinitesimal deformations of a rational function of degree
at least `2` form a space of dimension `3`. -/
theorem finrank_range_coboundary [CharZero K] {f : RatFunc K} (hf : 2 ≤ f.mapDegree) :
    Module.finrank K (LinearMap.range f.coboundary) = 3 := by
  rw [LinearMap.finrank_range_of_inj (coboundary_injective hf), ← Nat.cast_ofNat (n := 2),
    ← degreeLT_succ_eq_degreeLE, finrank_degreeLT]

/-- **Infinitesimal deformations modulo the trivial ones.** In characteristic zero, for a rational
function `f` of degree `d ≥ 2`, the quotient of `T_f` by the coboundaries of the holomorphic vector
fields on the projective line has dimension `2 d - 2`. -/
theorem finrank_quotient_range_coboundary [CharZero K] {f : RatFunc K} (hf : 2 ≤ f.mapDegree) :
    Module.finrank K (f.vectorFieldsAlong ⧸ LinearMap.range f.coboundary) =
      2 * f.mapDegree - 2 := by
  have h := (LinearMap.range f.coboundary).finrank_quotient_add_finrank
  rw [finrank_range_coboundary hf, finrank_vectorFieldsAlong, ← mapDegree_def] at h
  omega

end RatFunc
