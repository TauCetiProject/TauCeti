/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.FieldTheory.RatFunc.Degree

/-!
# A nontrivial inseparable form of the affine line

Let `k` be a field of prime characteristic `p` and let `a : k`. The curve `y ^ p = x + a x ^ p` has
coordinate ring `TauCeti.InseparableLine p a`. Over any extension `L` that contains a `p`-th root
`b` of `a` it is a line, with coordinate `y - b x`, since `(y - b x) ^ p = x`. Over `k` itself it is
a line only if `a` already has a `p`-th root in `k`: if `x` and `y` were polynomials `P` and `Q` in
one variable, then comparing leading coefficients in `Q ^ p = P + a P ^ p` would make `a` a `p`-th
power.

So for `a` without a `p`-th root, for instance the variable of a rational function field, this is a
form of the polynomial ring in one variable that is split by a purely inseparable extension and is
not trivial. This shows that the separability hypothesis of
`AlgEquiv.nonempty_algEquiv_polynomial_of_isSeparable` cannot be dropped.

## Main definitions

* `TauCeti.InseparableLine`: the coordinate ring of `y ^ p = x + a x ^ p`, with coordinates
  `TauCeti.InseparableLine.x` and `TauCeti.InseparableLine.y`.
* `TauCeti.InseparableLine.baseChangeEquiv`: over an extension containing a `p`-th root of `a`, it
  becomes a polynomial ring in one variable.

## Main results

* `TauCeti.InseparableLine.nonempty_algEquiv_polynomial_iff`: in characteristic `p`, it is a
  polynomial ring in one variable over `k` if and only if `a` has a `p`-th root in `k`.
* `TauCeti.InseparableLine.isEmpty_algEquiv_polynomial_ratFunc_X`: it is not one when `a` is the
  variable of a rational function field.

## References

* P. Das, *A note on factorial `𝔸¹`-forms with retractions*, arXiv:2002.02124, Example 2.
-/

public section

open Polynomial
open scoped TensorProduct

namespace TauCeti

/-- The coordinate ring of the curve `y ^ p = x + a x ^ p` over `k`, presented as the extension of
`k[x]` by a root `y` of `Y ^ p - (x + a x ^ p)`. -/
abbrev InseparableLine {k : Type*} [CommRing k] (p : ℕ) (a : k) : Type _ :=
  AdjoinRoot (X ^ p - C (X + C a * X ^ p) : k[X][X])

namespace InseparableLine

section
variable {k : Type*} [CommRing k] {p : ℕ} {a : k}

/-- The coordinate `x` of the curve `y ^ p = x + a x ^ p`. -/
noncomputable def x (p : ℕ) (a : k) : InseparableLine p a := AdjoinRoot.of _ X

/-- The coordinate `y` of the curve `y ^ p = x + a x ^ p`. -/
noncomputable def y (p : ℕ) (a : k) : InseparableLine p a := AdjoinRoot.root _

/-- The equation of the curve. -/
theorem y_pow : y p a ^ p = x p a + algebraMap k _ a * x p a ^ p := by
  have h : y p a ^ p = AdjoinRoot.of _ (X + C a * X ^ p) := by
    rw [y, ← AdjoinRoot.mk_X, ← map_pow, ← AdjoinRoot.mk_C]
    exact AdjoinRoot.mk_eq_mk.2 dvd_rfl
  rw [h]
  simp [x, AdjoinRoot.algebraMap_eq']

/-- Two algebra morphisms out of the coordinate ring agree if they agree on `x` and `y`. -/
@[ext]
theorem algHom_ext {B : Type*} [CommRing B] [Algebra k B] {f g : InseparableLine p a →ₐ[k] B}
    (hx : f (x p a) = g (x p a)) (hy : f (y p a) = g (y p a)) : f = g :=
  AdjoinRoot.algHom_ext' (Polynomial.algHom_ext hx) hy

/-- The algebra morphism out of the coordinate ring given by a point `(u, v)` of the curve
`y ^ p = x + a x ^ p`. -/
noncomputable def lift {B : Type*} [CommRing B] [Algebra k B] (u v : B)
    (h : v ^ p = u + algebraMap k B a * u ^ p) : InseparableLine p a →ₐ[k] B :=
  AdjoinRoot.liftAlgHom _ (aeval u) v (by
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero]
    simpa using h)

@[simp]
theorem lift_x {B : Type*} [CommRing B] [Algebra k B] (u v : B)
    (h : v ^ p = u + algebraMap k B a * u ^ p) : lift u v h (x p a) = u := by
  simp [lift, x]

@[simp]
theorem lift_y {B : Type*} [CommRing B] [Algebra k B] (u v : B)
    (h : v ^ p = u + algebraMap k B a * u ^ p) : lift u v h (y p a) = v := by
  simp [lift, y]

variable [hp : Fact p.Prime] [CharP k p] {L : Type*} [CommRing L] [Algebra k L]

omit hp in
/-- An algebra over a ring of characteristic `p` is annihilated by `p`. The algebra may be zero, so
it need not have characteristic `p` itself. -/
private theorem natCast_mul_eq_zero {B : Type*} [CommRing B] [Algebra k B] (w : B) :
    (p : B) * w = 0 := by
  rw [← map_natCast (algebraMap k B), CharP.cast_eq_zero, map_zero, zero_mul]

/-- If `b` is a `p`-th root of `a`, then `(y - b x) ^ p = x`. -/
private theorem sub_pow_eq {b : L} (hb : b ^ p = algebraMap k L a) :
    (1 ⊗ₜ y p a - b ⊗ₜ x p a) ^ p = (1 : L) ⊗ₜ[k] x p a := by
  rw [sub_pow_eq_pow_sub_pow_of_natCast_mul_eq_zero hp.out (natCast_mul_eq_zero (k := k) _),
    Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, y_pow, one_pow, hb,
    TensorProduct.tmul_add, Algebra.algebraMap_eq_smul_one a, Algebra.algebraMap_eq_smul_one a,
    smul_mul_assoc, one_mul, TensorProduct.smul_tmul, add_sub_cancel_right]

/-- Over an algebra `L` that contains a `p`-th root `b` of `a`, the curve `y ^ p = x + a x ^ p` is a
line with coordinate `y - b x`; its coordinates are `x = X ^ p` and `y = X + b X ^ p`. -/
noncomputable def baseChangeEquiv (b : L) (hb : b ^ p = algebraMap k L a) :
    L ⊗[k] InseparableLine p a ≃ₐ[L] L[X] :=
  AlgEquiv.ofAlgHom
    (Algebra.TensorProduct.lift (Algebra.ofId L L[X])
      (lift (X ^ p) (X + C b * X ^ p) (by
        rw [add_pow_eq_pow_add_pow_of_natCast_mul_eq_zero hp.out (natCast_mul_eq_zero (k := k) _),
          mul_pow, ← C_pow, hb, Polynomial.algebraMap_apply])) fun _ _ ↦ .all _ _)
    (aeval (1 ⊗ₜ y p a - b ⊗ₜ x p a))
    (by ext; simp)
    (Algebra.TensorProduct.ext (by ext)
      (algHom_ext (by simp [sub_pow_eq hb]) (by simp [sub_pow_eq hb])))

@[simp]
theorem baseChangeEquiv_one_tmul_x (b : L) (hb : b ^ p = algebraMap k L a) :
    baseChangeEquiv b hb (1 ⊗ₜ x p a) = X ^ p := by
  simp [baseChangeEquiv]

@[simp]
theorem baseChangeEquiv_one_tmul_y (b : L) (hb : b ^ p = algebraMap k L a) :
    baseChangeEquiv b hb (1 ⊗ₜ y p a) = X + C b * X ^ p := by
  simp [baseChangeEquiv]

@[simp]
theorem baseChangeEquiv_symm_X (b : L) (hb : b ^ p = algebraMap k L a) :
    (baseChangeEquiv b hb).symm X = 1 ⊗ₜ y p a - b ⊗ₜ x p a := by
  simp [baseChangeEquiv]

end

section
variable {k : Type*} [Field k] {p : ℕ} {a : k} [hp : Fact p.Prime]

/-- If the curve `y ^ p = x + a x ^ p` is a line over `k`, then `a` is a `p`-th power in `k`. This
holds in every characteristic. -/
theorem exists_pow_eq_of_algEquiv (e : InseparableLine p a ≃ₐ[k] k[X]) :
    ∃ b : k, b ^ p = a := by
  obtain rfl | ha := eq_or_ne a 0
  · exact ⟨0, zero_pow hp.out.ne_zero⟩
  set P := e (x p a)
  set Q := e (y p a)
  have h : Q ^ p = P + C a * P ^ p := by
    simpa [P, Q, Algebra.smul_def] using congrArg e (y_pow (p := p) (a := a))
  have hP : 0 < P.natDegree := by
    by_contra! h0
    have h1 : x p a = algebraMap k _ (P.coeff 0) := by
      apply e.injective
      rw [e.commutes]
      exact eq_C_of_natDegree_le_zero h0
    have hinj : Function.Injective (AdjoinRoot.of (X ^ p - C (X + C a * X ^ p) : k[X][X])) :=
      AdjoinRoot.of.injective_of_degree_ne_zero (by
        rw [degree_X_pow_sub_C hp.out.pos]; exact_mod_cast hp.out.ne_zero)
    exact X_ne_C _ (hinj h1)
  have hlt : P.natDegree < (C a * P ^ p).natDegree := by
    rw [natDegree_C_mul ha, natDegree_pow]
    exact lt_mul_left hP hp.out.one_lt
  have hlc := congrArg leadingCoeff h
  rw [leadingCoeff_add_of_degree_lt (degree_lt_degree hlt), leadingCoeff_mul, leadingCoeff_C,
    leadingCoeff_pow, leadingCoeff_pow] at hlc
  have hP0 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt hP)
  exact ⟨Q.leadingCoeff / P.leadingCoeff, by
    rw [div_pow, hlc, mul_div_cancel_right₀ _ (pow_ne_zero p hP0)]⟩

/-- In characteristic `p`, the curve `y ^ p = x + a x ^ p` is a line over `k` if and only if `a` is
a `p`-th power in `k`. -/
theorem nonempty_algEquiv_polynomial_iff [CharP k p] :
    Nonempty (InseparableLine p a ≃ₐ[k] k[X]) ↔ ∃ b : k, b ^ p = a :=
  ⟨fun ⟨e⟩ ↦ exists_pow_eq_of_algEquiv e, fun ⟨b, hb⟩ ↦
    ⟨(Algebra.TensorProduct.lid k _).symm.trans (baseChangeEquiv b hb)⟩⟩

/-- For the variable `t` of a rational function field, the curve `y ^ p = x + t x ^ p` is not a
line. In characteristic `p` it becomes one over any extension that contains a `p`-th root of `t`, by
`TauCeti.InseparableLine.baseChangeEquiv`. -/
theorem isEmpty_algEquiv_polynomial_ratFunc_X :
    IsEmpty (InseparableLine p (RatFunc.X : RatFunc k) ≃ₐ[RatFunc k] (RatFunc k)[X]) := by
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨b, hb⟩ := exists_pow_eq_of_algEquiv e
  have hdeg := congrArg RatFunc.intDegree hb
  rw [RatFunc.intDegree_pow, RatFunc.intDegree_X] at hdeg
  exact hp.out.one_lt.ne' (Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 ⟨_, hdeg.symm⟩))

end
end InseparableLine
end TauCeti
