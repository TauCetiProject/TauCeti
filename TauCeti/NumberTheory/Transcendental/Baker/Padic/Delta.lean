/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.NumberTheory.Transcendental.Baker.Delta
import Mathlib.RingTheory.Polynomial.Pochhammer
import TauCeti.NumberTheory.LcmUpto
import TauCeti.NumberTheory.Padics.PadicNorm
import TauCeti.NumberTheory.Padics.Polynomial

/-!
# Baker's binomial polynomials at `p`-adic integers

Baker's binomial polynomial `Δ(X; k) = (X + 1) ⋯ (X + k) / k!` and its divided derivatives

`Δ(x; k, l, m) = (1 / m!) (d / dx) ^ m (Δ(x; k) ^ l)`

are written `(hasseDeriv m (Ring.multichoose (X + 1 : ℚ[X]) k ^ l)).eval x`, as in
`TauCeti.NumberTheory.Transcendental.Baker.Delta`. If each of `1, …, k` divides an integer `L`,
then `L ^ m Δ(x; k, l, m)` is an integer for every integer `x`
(`TauCeti.pow_mul_eval_hasseDeriv_multichoose_X_add_one_pow_mem_range_intCast`). The natural
numbers are dense in `ℤ_p`, so the same polynomial takes values of norm at most one at every
`p`-adic integer. With `L = lcm(1, …, k)`, whose `p`-part `p ^ ⌊log_p k⌋` is at most `k`
(`Padic.inv_natCast_le_norm_lcmUpto`), this gives `‖Δ(x; k, l, m)‖ ≤ k ^ m` on `ℤ_p`: in
additive form, `v_p(Δ(x; k, l, m)) ≥ -m log k / log p`.

These are the estimates for the polynomial factors of the auxiliary functions in Yu's
`p`-adic method: their first factor is `Δ(q⁻ᴶ y + λ₋₁; L₋₁ + 1, λ₀ + 1, τ₀)` at a `p`-adic
integer, since the auxiliary prime `q` is different from `p`.

## Main results

* `PadicInt.norm_pow_mul_aeval_hasseDeriv_multichoose_X_add_one_pow_le_one`:
  `‖L ^ m Δ(x; k, l, m)‖ ≤ 1` for `x ∈ ℤ_p`.
* `PadicInt.norm_aeval_hasseDeriv_multichoose_X_add_one_pow_le`: `‖Δ(x; k, l, m)‖ ≤ k ^ m` for
  `x ∈ ℤ_p`.
* `PadicInt.norm_factorial_pow_mul_coeff_multichoose_X_add_one_pow_comp_le_one`: the polynomial
  `k! ^ e Δ(u X + m; k) ^ e` has coefficients of norm at most one for `u, m ∈ ℤ_p`.

## References

* K. Yu, *Linear forms in p-adic logarithms. II*, Compositio Math. 74 (1990), 15–113, (1.9),
  (1.10), (2.50) and the proof of Lemma 2.2.
-/

public section

open Polynomial
open scoped Nat

variable {p : ℕ} [Fact p.Prime]

namespace PadicInt

/-- **Baker's denominator bound at `p`-adic integers.** If each of `1, …, k` divides the integer
`L`, then `L ^ m Δ(x; k, l, m)` has norm at most one for every `x ∈ ℤ_p`. -/
theorem norm_pow_mul_aeval_hasseDeriv_multichoose_X_add_one_pow_le_one (x : ℤ_[p]) {k : ℕ}
    {L : ℤ} (hL : ∀ j ∈ Finset.Icc 1 k, (j : ℤ) ∣ L) (l m : ℕ) :
    ‖(L : ℚ_[p]) ^ m *
      aeval (x : ℚ_[p]) (hasseDeriv m (Ring.multichoose (X + 1 : ℚ[X]) k ^ l))‖ ≤ 1 := by
  have h := norm_aeval_coe_le_one_of_forall_eval_natCast_mem_range
    (P := C ((L : ℚ) ^ m) * hasseDeriv m (Ring.multichoose (X + 1 : ℚ[X]) k ^ l)) (fun n ↦ by
      rw [eval_mul, eval_C]
      exact_mod_cast
        TauCeti.pow_mul_eval_hasseDeriv_multichoose_X_add_one_pow_mem_range_intCast hL l m n)
    x
  rwa [map_mul, aeval_C, map_pow, map_intCast] at h

/-- **Yu's `p`-adic size bound for Baker's divided derivatives.** For every `x ∈ ℤ_p`,
`‖Δ(x; k, l, m)‖ ≤ k ^ m`: in additive form, `v_p(Δ(x; k, l, m)) ≥ -m log k / log p`. -/
theorem norm_aeval_hasseDeriv_multichoose_X_add_one_pow_le (x : ℤ_[p]) (k l m : ℕ) :
    ‖aeval (x : ℚ_[p]) (hasseDeriv m (Ring.multichoose (X + 1 : ℚ[X]) k ^ l))‖ ≤
      (k : ℝ) ^ m := by
  rcases eq_or_ne k 0 with rfl | hk
  · rcases eq_or_ne m 0 with rfl | hm
    · simp
    · simp [hasseDeriv_apply_one m (Nat.pos_of_ne_zero hm), hm]
  have hL : ∀ j ∈ Finset.Icc 1 k, ((j : ℕ) : ℤ) ∣ ((Nat.lcmUpto k : ℕ) : ℤ) := fun j hj ↦ by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
    exact_mod_cast Nat.dvd_lcmUpto (by omega) h2
  have h := x.norm_pow_mul_aeval_hasseDeriv_multichoose_X_add_one_pow_le_one hL l m
  rw [norm_mul, norm_pow, Int.cast_natCast] at h
  have hpos : 0 < ‖(Nat.lcmUpto k : ℚ_[p])‖ ^ m :=
    pow_pos (norm_pos_iff.2 (Nat.cast_ne_zero.2 (Nat.lcmUpto_ne_zero k))) m
  calc _ ≤ (‖(Nat.lcmUpto k : ℚ_[p])‖ ^ m)⁻¹ := by
        rw [← one_div, le_div_iff₀ hpos, mul_comm]
        exact h
    _ ≤ ((k : ℝ)⁻¹ ^ m)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity)
          (Padic.inv_natCast_le_norm_lcmUpto k) m)
    _ = (k : ℝ) ^ m := by rw [inv_pow, inv_inv]

/-- **Integrality of the coefficients of `k! ^ e Δ(u X + m; k) ^ e`.** Since `k! Δ(X; k)` is the
integer polynomial `(X + 1) ⋯ (X + k)` (`TauCeti.factorial_mul_multichoose_X_add_one`), every
coefficient of `k! ^ e Δ(u X + m; k) ^ e` has norm at most one when `u` and `m` are `p`-adic
integers. This is Yu's normalization (2.81) of the polynomial factors of his auxiliary functions. -/
theorem norm_factorial_pow_mul_coeff_multichoose_X_add_one_pow_comp_le_one (u m : ℤ_[p])
    (k e j : ℕ) :
    ‖(k ! : ℚ_[p]) ^ e * (((Ring.multichoose (X + 1 : ℚ[X]) k ^ e).map
      (algebraMap ℚ ℚ_[p])).comp (C (u : ℚ_[p]) * X + C (m : ℚ_[p]))).coeff j‖ ≤ 1 := by
  have hpoly : C ((k ! : ℚ_[p]) ^ e) * ((Ring.multichoose (X + 1 : ℚ[X]) k ^ e).map
      (algebraMap ℚ ℚ_[p])).comp (C (u : ℚ_[p]) * X + C (m : ℚ_[p])) =
        (((ascPochhammer ℤ_[p] k).comp (C u * X + C (m + 1))) ^ e).map
          (algebraMap ℤ_[p] ℚ_[p]) := by
    have hk := congrArg (Polynomial.map (algebraMap ℚ ℚ_[p]))
      (TauCeti.factorial_mul_multichoose_X_add_one k)
    simp only [Polynomial.map_mul, Polynomial.map_natCast, map_comp, ascPochhammer_map,
      Polynomial.map_add, map_X, Polynomial.map_one] at hk
    -- Absorb the scalar `k! ^ e` into the `e`-th power: `k! ^ e Δ(f; k) ^ e = (k! Δ(f; k)) ^ e`.
    have hscal : C ((k ! : ℚ_[p]) ^ e) * ((Ring.multichoose (X + 1 : ℚ[X]) k ^ e).map
        (algebraMap ℚ ℚ_[p])).comp (C (u : ℚ_[p]) * X + C (m : ℚ_[p])) =
          (((k ! : ℚ_[p][X]) * (Ring.multichoose (X + 1 : ℚ[X]) k).map
            (algebraMap ℚ ℚ_[p])).comp (C (u : ℚ_[p]) * X + C (m : ℚ_[p]))) ^ e := by
      simp [mul_pow, pow_comp]
    -- Substitute `k! Δ(X; k) = (ascPochhammer k).comp (X + 1)` and pull back to `ℤ_p`.
    rw [hscal, hk, Polynomial.map_pow, map_comp, ascPochhammer_map, comp_assoc]
    simp [add_comp, add_assoc, PadicInt.algebraMap_apply]
  rw [← coeff_C_mul, hpoly, coeff_map]
  exact norm_le_one _

end PadicInt
