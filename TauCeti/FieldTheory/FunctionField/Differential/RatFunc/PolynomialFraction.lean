/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.FieldTheory.FunctionField.Differential.RatFunc.Residue
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Trace
import Mathlib.Algebra.Polynomial.Div
import Mathlib.FieldTheory.KummerPolynomial

/-!
# Residues of polynomial fractions

For a monic irreducible polynomial `q`, the residue of `(r / q^n) dx` at the place
of `q` is `(r %ₘ q^n).coeff (n * q.natDegree - 1)`.

In characteristic `p`, suppose `X^p - C a` is irreducible. At its place, the local
component of `(x^(p-1) / (x^p - a)) dx` is `1`, while the residue-field trace
vanishes on every element.

## Main results

* `TauCeti.repartitionDualComponent_ratFuncWeilDifferential_adicOfIrreducible_div_pow_modByMonic`
  preserves the local component when the numerator is replaced by `r %ₘ (q ^ n)`,
  the remainder modulo `q^n` when `q` is monic.
* `TauCeti.repartitionDualComponent_ratFuncWeilDifferential_adicOfIrreducible_div_pow_eq_coeff`
  gives the remainder-coefficient formula.
* `TauCeti.repartitionDualComponent_ratFuncWeilDifferential_X_pow_pred_div_X_pow_sub_C_eq_one`
  computes the component at the place of `X^p - C a`.
* `TauCeti.repartitionDualComponent_ratFuncWeilDifferential_X_pow_pred_div_X_pow_sub_C_ne_trace`
  compares this component with the residue-field trace in characteristic `p`.

## References

* J. Tate, *Residues of differentials on curves*, Ann. Sci. École Norm. Sup. (4) 1
  (1968), §3, Theorem 3 and its corollary.
-/

public section

open Polynomial

namespace TauCeti

open Place

variable {k : Type*} [Field k]

/-- The local component of `(r / q^n) dx` at the place of `q` is unchanged when
the numerator is replaced by `r %ₘ (q ^ n)`. For monic `q` this is the remainder
modulo `q^n`, and the discarded polynomial `r /ₘ (q ^ n)` is regular at that place. -/
theorem repartitionDualComponent_ratFuncWeilDifferential_adicOfIrreducible_div_pow_modByMonic
    {q : k[X]} (hq : Irreducible q) (r : k[X]) (n : ℕ) :
    repartitionDualComponent (ratFuncWeilDifferential k) (adicOfIrreducible hq)
      (algebraMap k[X] (RatFunc k) r / (algebraMap k[X] (RatFunc k) q) ^ n) =
    repartitionDualComponent (ratFuncWeilDifferential k) (adicOfIrreducible hq)
      (algebraMap k[X] (RatFunc k) (r %ₘ (q ^ n)) /
        (algebraMap k[X] (RatFunc k) q) ^ n) := by
  set Q := algebraMap k[X] (RatFunc k) q ^ n
  have hQ : Q ≠ 0 := pow_ne_zero _ (RatFunc.algebraMap_ne_zero hq.ne_zero)
  have hdiv : algebraMap k[X] (RatFunc k) r / Q =
      algebraMap k[X] (RatFunc k) (r %ₘ (q ^ n)) / Q +
        algebraMap k[X] (RatFunc k) (r /ₘ (q ^ n)) := by
    apply (div_eq_iff hQ).2
    rw [add_mul, div_mul_cancel₀ _ hQ, mul_comm _ Q]
    simp only [Q, ← map_pow, ← map_mul, ← map_add, modByMonic_add_div]
  have hmem := algebraMap_mem_integers_adicOfIrreducible hq (r /ₘ (q ^ n))
  rw [hdiv, map_add, repartitionDualComponent_ratFuncWeilDifferential_of_ne_infty
    (adicOfIrreducible_ne_infty hq) hmem, add_zero]

/-- **Polynomial formula for residues.** If `q` is monic irreducible,
the residue of `(r / q^n) dx` at the place of `q` is the coefficient of
degree `n * q.natDegree - 1` of the remainder of `r` modulo `q^n`.
This computation uses no separability assumption on `q`. -/
theorem repartitionDualComponent_ratFuncWeilDifferential_adicOfIrreducible_div_pow_eq_coeff
    {q : k[X]} (hq : Irreducible q) (hm : q.Monic) (r : k[X]) (n : ℕ) :
    repartitionDualComponent (ratFuncWeilDifferential k) (adicOfIrreducible hq)
      (algebraMap k[X] (RatFunc k) r / (algebraMap k[X] (RatFunc k) q) ^ n) =
      (r %ₘ (q ^ n)).coeff (n * q.natDegree - 1) := by
  rw [repartitionDualComponent_ratFuncWeilDifferential_adicOfIrreducible_div_pow_modByMonic hq r n]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  set s := r %ₘ (q ^ n)
  have hqpos := hq.natDegree_pos
  have hpow : q ^ n ≠ 1 := by
    intro h
    have := congrArg natDegree h
    rw [natDegree_pow, natDegree_one] at this
    exact (Nat.mul_ne_zero hn hqpos.ne') this
  have hdeg : s.natDegree < n * q.natDegree := by
    rw [← natDegree_pow]
    exact natDegree_modByMonic_lt _ (hm.pow _) hpow
  by_cases heq : s.natDegree + 1 = n * q.natDegree
  · rw [
      repartitionDualComponent_ratFuncWeilDifferential_adicOfIrreducible_div_pow_eq_leadingCoeff_div
        hq heq,
      hm.leadingCoeff, one_pow, div_one, leadingCoeff]
    congr 1
    omega
  · rw [repartitionDualComponent_ratFuncWeilDifferential_adicOfIrreducible_div_pow_eq_zero
      hq (by omega)]
    symm
    exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- At the place of the irreducible polynomial `x^p - a`, the differential
`x^(p-1) dx/(x^p-a)` has residue one, even in characteristic `p`. -/
theorem repartitionDualComponent_ratFuncWeilDifferential_X_pow_pred_div_X_pow_sub_C_eq_one
    {p : ℕ} {a : k} (hq : Irreducible (X ^ p - C a : k[X])) :
    repartitionDualComponent (ratFuncWeilDifferential k) (adicOfIrreducible hq)
      (RatFunc.X ^ (p - 1) / (RatFunc.X ^ p - RatFunc.C a)) = 1 := by
  have hp := ne_zero_of_irreducible_X_pow_sub_C hq
  have hdeg : (X ^ (p - 1) : k[X]).natDegree + 1 = 1 * (X ^ p - C a).natDegree := by
    rw [natDegree_X_pow, natDegree_X_pow_sub_C]
    omega
  have h :=
    repartitionDualComponent_ratFuncWeilDifferential_adicOfIrreducible_div_pow_eq_leadingCoeff_div
      hq hdeg
  simpa only [map_pow, RatFunc.algebraMap_X, map_sub, RatFunc.algebraMap_C, pow_one,
    leadingCoeff_pow, leadingCoeff_X, one_pow, (monic_X_pow_sub_C a hp).leadingCoeff,
    div_one] using h

/-- **The inseparable residue example.** If `x^p-a` is irreducible in
characteristic `p`, the local component of `x^(p-1) dx/(x^p-a)` at its place
is one, while the ordinary residue-field trace is zero. -/
theorem repartitionDualComponent_ratFuncWeilDifferential_X_pow_pred_div_X_pow_sub_C_ne_trace
    {p : ℕ} [CharP k p] {a : k} (hq : Irreducible (X ^ p - C a : k[X]))
    (u : (adicOfIrreducible hq).ResidueField) :
    repartitionDualComponent (ratFuncWeilDifferential k) (adicOfIrreducible hq)
        (RatFunc.X ^ (p - 1) / (RatFunc.X ^ p - RatFunc.C a)) ≠
      Algebra.trace k (adicOfIrreducible hq).ResidueField u := by
  rw [repartitionDualComponent_ratFuncWeilDifferential_X_pow_pred_div_X_pow_sub_C_eq_one,
    trace_residueField_adicOfIrreducible_X_pow_sub_C_eq_zero, LinearMap.zero_apply]
  exact one_ne_zero

end TauCeti
