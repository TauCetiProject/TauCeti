/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Exp
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Specialization

/-!
# Two specializations of the symmetric functions

Checks of the convolution group of specializations of
`TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Specialization`:

* the convolution inverse of the evaluation at one element `x` sends `h₁` to `-x`, `hₙ` to `0`
  for `n ≥ 2` and `eₙ` to `(-x)ⁿ`; when `A` is a domain and `x ≠ 0`, it is not the evaluation at
  any finite family, since an evaluation at `k` elements sends `eₙ` to `0` for `n > k`;
* the rational specialization with `p₁ ↦ 1` and `pₙ ↦ 0` for `n ≥ 2` sends `hₙ` to `1 / n!`, so
  its generating series `∑ₙ φ(hₙ) tⁿ` is `exp(t)`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 2.
-/

public section

namespace TauCeti.Examples

open DirectSum Finset MvPolynomial WithConv TauCeti.SymmetricFunction

section OneElement

variable {R : Type*} [CommRing R] {A : Type*} [CommRing A] [Algebra R A]

/-- An evaluation at `d` elements sends `eₙ` to `0` for `n > d`. -/
theorem eval_of_stableEsymm_of_lt {d n : ℕ} (a : Fin d → A) (h : d < n) :
    eval R a (of _ n (stableEsymm R n)) = 0 := by
  rw [eval_of, coe_stableSymmetricProj_stableEsymm,
    MvPolynomial.esymm_eq_zero_of_card_lt (by simpa using h), map_zero]

/-- The evaluation at one element `x` sends `hₙ` to `xⁿ`. -/
theorem eval_single_of_stableHsymm (x : A) (n : ℕ) :
    eval R ![x] (of _ n (stableHsymm R n)) = x ^ n := by
  rw [eval_of, coe_stableSymmetricProj_stableHsymm, hsymm, Fintype.sum_unique,
    map_multiset_prod, Multiset.map_map]
  have : ((aeval (R := R) ![x]) ∘ X : Fin 1 → A) = fun _ => x := funext fun i => by
    rw [Function.comp_apply, aeval_X, Subsingleton.elim i 0, Matrix.cons_val_zero]
  rw [this, Multiset.map_const', Multiset.prod_replicate]
  exact congrArg (x ^ ·) (default : Sym (Fin 1) n).property

/-- The inverse of the evaluation at one element `x` sends `h₁` to `-x`. -/
example (x : A) : (toConv (eval R ![x]))⁻¹ (of _ 1 (stableHsymm R 1)) = -x := by
  simp

/-- The inverse of the evaluation at one element sends `hₙ` to `0` for `n ≥ 2`. -/
example (x : A) {n : ℕ} (hn : 2 ≤ n) :
    (toConv (eval R ![x]))⁻¹ (of _ n (stableHsymm R n)) = 0 := by
  rw [convInv_apply_of_stableHsymm, ofConv_toConv, eval_of_stableEsymm_of_lt _ (by omega),
    smul_zero]

/-- The inverse of the evaluation at one element `x` sends `eₙ` to `(-x)ⁿ`. -/
example (x : A) (n : ℕ) : (toConv (eval R ![x]))⁻¹ (of _ n (stableEsymm R n)) = (-x) ^ n := by
  rw [convInv_apply_of_stableEsymm, ofConv_toConv, eval_single_of_stableHsymm, Algebra.smul_def,
    map_pow, map_neg, map_one, neg_pow x]

/-- Over a domain, the inverse of the evaluation at a nonzero element `x` is not the evaluation at
any finite family: an evaluation at `d` elements sends `e_(d + 1)` to `0`, while the inverse sends
it to `(-x)^(d + 1) ≠ 0`. -/
example [IsDomain A] {x : A} (hx : x ≠ 0) {d : ℕ} (a : Fin d → A) :
    toConv (eval R a) ≠ (toConv (eval R ![x]))⁻¹ := by
  intro h
  have := congrArg (fun φ : WithConv (SymmetricFunction R →ₐ[R] A) =>
    φ (of _ (d + 1) (stableEsymm R (d + 1)))) h
  simp only [eval_of_stableEsymm_of_lt a d.lt_succ_self, convInv_apply_of_stableEsymm,
    eval_single_of_stableHsymm, Algebra.smul_def, map_pow, map_neg, map_one, ← neg_pow] at this
  exact pow_ne_zero _ (neg_ne_zero.2 hx) this.symm

end OneElement

section Exp

/-- The rational specialization with `p₁ ↦ 1` and `pₙ ↦ 0` for `n ≥ 2` is unchanged by the
involution `ω`, which multiplies `pₙ` by `(-1)ⁿ⁺¹`. -/
theorem liftPsum_single_zero_one_comp_omega :
    (liftPsum ℚ (Pi.single 0 (1 : ℚ))).comp (omega ℚ).toAlgHom = liftPsum ℚ (Pi.single 0 (1 : ℚ)) :=
  algHom_ext_of_stablePsum fun r => by
    rcases r with _ | r <;> simp [omega_of_stablePsum]

/-- The rational specialization with `p₁ ↦ 1` and `pₙ ↦ 0` for `n ≥ 2` sends `eₙ` to `1 / n!`, by
Newton's identities. -/
theorem liftPsum_single_zero_one_of_stableEsymm (n : ℕ) :
    liftPsum ℚ (Pi.single 0 (1 : ℚ)) (of _ n (stableEsymm ℚ n)) = 1 / n.factorial := by
  induction n with
  | zero => simp [stableEsymm_zero, of_stableSymmetricOne]
  | succ n ih =>
    have h := congrArg (liftPsum ℚ (Pi.single 0 (1 : ℚ))) (mul_of_stableEsymm_eq_sum ℚ n)
    rw [map_mul, map_sum, sum_eq_single (n, 0) (fun p hp hne => ?_) (by simp)] at h
    · simp only [map_add, map_natCast, map_one, map_mul, pow_zero, one_mul,
        liftPsum_apply_of_stablePsum, Pi.single_eq_same, mul_one, ih] at h
      rw [eq_div_iff (by positivity)] at h
      rw [eq_div_iff (by positivity), Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      linear_combination h
    · have hp2 : p.2 ≠ 0 := fun h0 => hne (Prod.ext (by simpa [h0] using mem_antidiagonal.1 hp) h0)
      simp [hp2]

/-- The rational specialization with `p₁ ↦ 1` and `pₙ ↦ 0` for `n ≥ 2` sends `hₙ = ω(eₙ)` to
`1 / n!`, since it is unchanged by `ω`. -/
theorem liftPsum_single_zero_one_of_stableHsymm (n : ℕ) :
    liftPsum ℚ (Pi.single 0 (1 : ℚ)) (of _ n (stableHsymm ℚ n)) = 1 / n.factorial := by
  have h := DFunLike.congr_fun liftPsum_single_zero_one_comp_omega (of _ n (stableEsymm ℚ n))
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, omega_of_stableEsymm] at h
  rw [h, liftPsum_single_zero_one_of_stableEsymm]

/-- The rational specialization with `p₁ ↦ 1` and `pₙ ↦ 0` for `n ≥ 2` has generating series
`exp(t)`. -/
example : hsymmSeriesHom ℚ ℚ (toConv (liftPsum ℚ (Pi.single 0 (1 : ℚ)))) = PowerSeries.exp ℚ := by
  ext n
  rw [coeff_hsymmSeriesHom, PowerSeries.coeff_exp, ofConv_toConv,
    liftPsum_single_zero_one_of_stableHsymm, Algebra.algebraMap_self, RingHom.id_apply]

end Exp

end TauCeti.Examples
