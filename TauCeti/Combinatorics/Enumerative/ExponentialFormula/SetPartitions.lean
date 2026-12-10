/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Combinatorics.Enumerative.Stirling
public import TauCeti.Combinatorics.Enumerative.ExponentialFormula
import TauCeti.Order.Partition.Finpartition
import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Set partitions, Stirling numbers and Bell numbers

Mathlib defines the Stirling numbers of the second kind `Nat.stirlingSecond n k` and the Bell
numbers `Nat.bell n` by their recursions. This file identifies their exponential generating
functions over a commutative `ℚ`-algebra `R`, and proves that `Nat.stirlingSecond (#s) k` counts
the partitions of a finite set `s` into `k` blocks.

The two series are identified through their derivatives. Differentiating an exponential
generating function shifts its sequence, so the recursion
`S(n + 1, k + 1) = (k + 1) S(n, k + 1) + S(n, k)` says that `F = (k + 1)! egf S(·, k + 1)` solves
`F' = (k + 1) (F + k! egf S(·, k))`, and so does `(eˣ - 1)^(k + 1)`. Likewise the recursion
`B(n + 1) = ∑ᵢ (n choose i) B(n - i)` says that `egf B` solves `F' = eˣ F`, and so does
`exp (eˣ - 1)`. A solution of `F' = w F` is determined by its constant coefficient
(`PowerSeries.eq_of_mul_derivative_eq_mul`).

For the count, the exponential formula with the weight `c = (0, 1, 1, ...)`, whose exponential
generating function is `eˣ - 1`, shows that `k!` times the number of partitions of `Fin n` into
`k` blocks is `n! [Xⁿ] (eˣ - 1)^k = k! S(n, k)`. An enumeration of `s` transports partitions of
`Fin #s` to partitions of `s` (`Finpartition.comap_bijective_of_injOn`).

## Main statements

* `TauCeti.factorial_smul_egf_stirlingSecond`: `k! ∑ₙ S(n, k) Xⁿ / n! = (eˣ - 1)^k`.
* `TauCeti.egf_bell`: `∑ₙ Bₙ Xⁿ / n! = exp (eˣ - 1)`.
* `Finset.card_finpartition_filter_card_parts`: a finite set `s` has `S(#s, k)` partitions into
  exactly `k` blocks.

## References

* Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, Cambridge University Press,
  2009, §II.3.1, Figure II.3 and (13), pp. 107–109.
* Herbert S. Wilf, *generatingfunctionology*, second edition, Academic Press, 1994, §3.6,
  (3.6.1) and (3.6.2), p. 83.
-/

public section

open scoped Nat

namespace TauCeti

open Finset PowerSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- **Exponential generating function of the Stirling numbers of the second kind**
(Flajolet–Sedgewick, (13) and §II.3.1; Wilf, (3.6.1) and (3.6.2)). For every `k`,
`k! ∑ₙ S(n, k) Xⁿ / n! = (eˣ - 1)^k`. -/
theorem factorial_smul_egf_stirlingSecond (k : ℕ) :
    (k ! : R) • egf (fun n => (Nat.stirlingSecond n k : R)) = (exp R - 1) ^ k := by
  let : HasUniqueDiv R := .of_module_rat R
  induction k with
  | zero =>
    ext n
    rcases n with _ | n <;> simp [Nat.stirlingSecond_succ_zero]
  | succ k ih =>
    -- Both sides `F` solve `F' = (k + 1) (F + (eˣ - 1)^k)` with `F(0) = 0`.
    have hS : (fun n => (Nat.stirlingSecond (n + 1) (k + 1) : R)) =
        (k + 1 : R) • (fun n => (Nat.stirlingSecond n (k + 1) : R)) +
          fun n => (Nat.stirlingSecond n k : R) := by
      ext n
      simp [Nat.stirlingSecond_succ_succ]
    have hF : d⁄dX (((k + 1)! : R) • egf fun n => (Nat.stirlingSecond n (k + 1) : R)) =
        C (k + 1 : R) * ((((k + 1)! : R) • egf fun n => (Nat.stirlingSecond n (k + 1) : R)) +
          (exp R - 1) ^ k) := by
      rw [← ih, Derivation.map_smul, derivative_egf, hS, egf_add, egf_smul, Nat.factorial_succ]
      simp only [smul_eq_C_mul, map_mul, map_natCast, Nat.cast_mul, Nat.cast_succ, map_add,
        map_one]
      ring
    have hG : d⁄dX ((exp R - 1) ^ (k + 1)) =
        C (k + 1 : R) * ((exp R - 1) ^ (k + 1) + (exp R - 1) ^ k) := by
      rw [derivative_pow, map_sub, derivative_exp, Derivation.map_one_eq_zero, sub_zero,
        add_tsub_cancel_right, map_add, map_natCast, map_one]
      -- Write `eˣ` as `(eˣ - 1) + 1`.
      generalize exp R = e
      obtain ⟨E, rfl⟩ : ∃ E, e = E + 1 := ⟨e - 1, (sub_add_cancel e 1).symm⟩
      rw [add_sub_cancel_right]
      push_cast
      ring
    refine sub_eq_zero.1 (eq_of_mul_derivative_eq_mul (u := 1) (w := C (k + 1 : R)) (Q := 0)
      (by simp) ?_ ?_ (by simp))
    · simp [Nat.stirlingSecond_zero_succ, constantCoeff_exp]
    · rw [one_mul, map_sub, hF, hG]
      ring

/-- **Exponential generating function of the Bell numbers** (Flajolet–Sedgewick, (13) and
§II.3.1; Wilf, (3.6.1) and (3.6.2)): `∑ₙ Bₙ Xⁿ / n! = exp (eˣ - 1)`, where `Bₙ` is Mathlib's
`Nat.bell n`. -/
theorem egf_bell : egf (fun n => (Nat.bell n : R)) = (exp R).subst (exp R - 1) := by
  let : HasUniqueDiv R := .of_module_rat R
  have hc : constantCoeff (exp R - 1) = 0 := by simp [constantCoeff_exp]
  -- Both sides `F` solve `F' = eˣ F` with `F(0) = 1`.
  refine eq_of_mul_derivative_eq_mul (u := 1) (w := exp R) (by simp) ?_ ?_ ?_
  · rw [constantCoeff_egf, constantCoeff_subst_of_constantCoeff_zero' hc, constantCoeff_exp]
    simp
  · rw [one_mul, derivative_egf]
    ext n
    simp only [coeff_egf, coeff_mul, coeff_exp, Nat.bell_succ', Nat.cast_sum, Nat.cast_mul,
      mul_sum]
    refine sum_congr rfl fun ⟨i, j⟩ hij => ?_
    obtain rfl : i + j = n := mem_antidiagonal.1 hij
    -- `1 / (i + j)! * (i + j choose i) = 1 / i! * (1 / j!)`
    have hC : ((i + j).choose j : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (Nat.le_add_left j i)).ne'
    have h : (1 / (i + j)! : ℚ) * ((i + j).choose i : ℕ) = 1 / i ! * (1 / j !) := by
      rw [← Nat.add_choose_mul_factorial_mul_factorial i j, Nat.choose_symm_add]
      push_cast
      field_simp
    rw [← mul_assoc, ← mul_assoc, ← map_natCast (algebraMap ℚ R) ((i + j).choose i), ← map_mul,
      ← map_mul, h]
  · rw [one_mul, derivative_subst (HasSubst.of_constantCoeff_zero' hc), derivative_exp, map_sub,
      derivative_exp, Derivation.map_one_eq_zero, sub_zero, mul_comm]

end TauCeti

namespace Finset

open TauCeti PowerSeries

/-- **Stirling numbers count set partitions** (Flajolet–Sedgewick, §II.3.1; Wilf, §3.6): for
every finite set `s` and every `k`, the number of partitions of `s` into exactly `k` blocks is
the Stirling number of the second kind `S(#s, k)`. -/
theorem card_finpartition_filter_card_parts {α : Type*} [DecidableEq α] (s : Finset α) (k : ℕ) :
    #{P : Finpartition s | #P.parts = k} = Nat.stirlingSecond #s k := by
  -- Transport to `Fin n` along an enumeration of `s`.
  have hs : univ.image (fun i => (s.equivFin.symm i : α)) = s := by
    ext a
    refine ⟨fun h => ?_, fun ha => mem_image.2 ⟨s.equivFin ⟨a, ha⟩, mem_univ _, by simp⟩⟩
    obtain ⟨i, -, rfl⟩ := mem_image.1 h
    exact (s.equivFin.symm i).property
  obtain ⟨n, f, hf, rfl⟩ : ∃ (n : ℕ) (f : Fin n → α), Function.Injective f ∧ univ.image f = s :=
    ⟨#s, fun i => s.equivFin.symm i,
      fun i j hij => s.equivFin.symm.injective (Subtype.val_injective hij), hs⟩
  have hb := Finpartition.comap_bijective_of_injOn (s := univ) hf.injOn
  have hcard : #{P : Finpartition (univ.image f) | #P.parts = k} =
      #{P : Finpartition (univ : Finset (Fin n)) | #P.parts = k} :=
    card_bij (fun P _ => P.comap f) (fun P hP => by simpa using hP)
      (fun _ _ _ _ h => hb.1 h) fun Q hQ => by
        obtain ⟨P, rfl⟩ := hb.2 Q
        exact ⟨P, by simpa using hQ, rfl⟩
  rw [hcard, card_image_of_injective _ hf, card_univ, Fintype.card_fin]
  -- The exponential formula with the weight `(0, 1, 1, ...)` counts the partitions of `Fin n`.
  let c : ℕ → ℚ := fun m => if m = 0 then 0 else 1
  have hegf : egf c = exp ℚ - 1 := by
    ext m
    rcases m with _ | m <;> simp [c, coeff_exp]
  have hprod (P : Finpartition (univ : Finset (Fin n))) : ∏ B ∈ P.parts, c #B = 1 :=
    prod_eq_one fun B hB => by simp [c, (P.nonempty_of_mem_parts hB).ne_empty]
  have h := factorial_mul_coeff_egf_pow c (by simp [c]) n k
  simp only [hprod, sum_const, nsmul_eq_mul, mul_one, hegf, ← factorial_smul_egf_stirlingSecond,
    coeff_smul, coeff_egf, Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul] at h
  have hk : (k ! : ℚ) * #{P : Finpartition (univ : Finset (Fin n)) | #P.parts = k} =
      k ! * Nat.stirlingSecond n k := by
    rw [← h]
    field_simp
  exact_mod_cast mul_left_cancel₀ (by positivity) hk

end Finset
