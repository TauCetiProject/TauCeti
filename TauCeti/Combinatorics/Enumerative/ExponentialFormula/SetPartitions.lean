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
functions over a `ℚ`-algebra `R` (commutative for the Bell numbers, where the substitution
`PowerSeries.subst` needs it), and proves that `Nat.stirlingSecond (#s) k` counts
the partitions of a finite set `s` into `k` blocks.

The two series are identified through their derivatives. Differentiating an exponential
generating function shifts its sequence, so the recursion
`S(n + 1, k + 1) = (k + 1) S(n, k + 1) + S(n, k)` says that `F = (k + 1)! egf S(·, k + 1)` solves
`F' = (k + 1) (F + k! egf S(·, k))`, and so does `(eˣ - 1)^(k + 1)`. The Stirling series over
`ℚ` maps to every `ℚ`-algebra. Likewise the recursion `B(n + 1) = ∑ᵢ (n choose i) B(n - i)` says
that `egf B` solves `F' = eˣ F` (`TauCeti.egf_mul_egf`), and so does `exp (eˣ - 1)`. A solution of
`F' = w F` is determined by its constant coefficient (`PowerSeries.eq_of_mul_derivative_eq_mul`).

The exponential formula with `k` blocks, `TauCeti.factorial_mul_coeff_egf_pow`, is stated for the
partitions of `Fin n`; an enumeration of a finite set `s` transports it to the partitions of `s`
(`Finpartition.comap_bijective_of_injOn`), which preserves the block sizes. For the count, the
weight `c = (0, 1, 1, ...)`, whose exponential generating function is `eˣ - 1`, shows that `k!`
times the number of partitions of `s` into `k` blocks is `n! [Xⁿ] (eˣ - 1)^k = k! S(n, k)` with
`n = #s`.

## Main statements

* `TauCeti.factorial_smul_egf_stirlingSecond`: `k! ∑ₙ S(n, k) Xⁿ / n! = (eˣ - 1)^k`.
* `TauCeti.egf_bell`: `∑ₙ Bₙ Xⁿ / n! = exp (eˣ - 1)`.
* `Finset.factorial_card_mul_coeff_egf_pow`: the exponential formula with `k` blocks on a finite
  set `s`: `(#s)! [X^#s] (egf c)^k = k! ∑_P ∏ B ∈ P.parts, c #B` over the partitions `P` of `s`
  into `k` blocks, for `c 0 = 0`.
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

variable {R : Type*}

/-- **Exponential generating function of the Stirling numbers of the second kind**
(Flajolet–Sedgewick, (13) and §II.3.1; Wilf, (3.6.1) and (3.6.2)). For every `k`,
`k! ∑ₙ S(n, k) Xⁿ / n! = (eˣ - 1)^k`. -/
theorem factorial_smul_egf_stirlingSecond [Ring R] [Algebra ℚ R] (k : ℕ) :
    (k ! : R) • egf (fun n => (Nat.stirlingSecond n k : R)) = (exp R - 1) ^ k := by
  -- The identity over `ℚ` maps to `R` along `algebraMap ℚ R`.
  suffices h : (k ! : ℚ) • egf (fun n => (Nat.stirlingSecond n k : ℚ)) = (exp ℚ - 1) ^ k by
    have hmap := congrArg (map (algebraMap ℚ R)) h
    rw [smul_eq_C_mul]
    simpa [smul_eq_C_mul, map_exp] using hmap
  let : HasUniqueDiv ℚ := .of_module_rat ℚ
  induction k with
  | zero =>
    ext n
    rcases n with _ | n <;> simp [Nat.stirlingSecond_succ_zero]
  | succ k ih =>
    set E := exp ℚ - 1 with hE
    set F := ((k + 1)! : ℚ) • egf fun n => (Nat.stirlingSecond n (k + 1) : ℚ) with hF
    -- `F` and `E^(k + 1)` both solve `D' = (k + 1) (D + E^k)` and vanish at `0`.
    have hS : d⁄dX (egf fun n => (Nat.stirlingSecond n (k + 1) : ℚ)) =
        (k + 1 : ℚ) • (egf fun n => (Nat.stirlingSecond n (k + 1) : ℚ)) +
          egf fun n => (Nat.stirlingSecond n k : ℚ) := by
      rw [derivative_egf, ← egf_smul, ← egf_add]
      congr 1
      ext n
      simp [Nat.stirlingSecond_succ_succ]
    have hdF : d⁄dX F = (k + 1 : ℚ) • (F + E ^ k) := by
      rw [hF, Derivation.map_smul, hS, ← ih, Nat.factorial_succ]
      push_cast
      module
    have hk (x : ℚ⟦X⟧) : (k + 1 : ℚ) • x = ((k + 1 : ℕ) : ℚ⟦X⟧) * x := by
      rw [smul_eq_C_mul]
      simp
    have hdE : d⁄dX E = E + 1 := by
      simp [hE, derivative_exp]
    have hdG : d⁄dX (E ^ (k + 1)) = (k + 1 : ℚ) • (E ^ (k + 1) + E ^ k) := by
      rw [hk, derivative_pow, hdE, add_tsub_cancel_right]
      ring
    refine sub_eq_zero.1 (eq_of_mul_derivative_eq_mul (u := 1) (w := ((k + 1 : ℕ) : ℚ⟦X⟧))
      (Q := 0) (by simp) ?_ ?_ (by simp))
    · simp [hF, hE, Nat.stirlingSecond_zero_succ, constantCoeff_exp]
    · rw [one_mul, map_sub, hdF, hdG, ← smul_sub, hk]
      ring

/-- **Exponential generating function of the Bell numbers** (Flajolet–Sedgewick, (13) and
§II.3.1; Wilf, (3.6.1) and (3.6.2)): `∑ₙ Bₙ Xⁿ / n! = exp (eˣ - 1)`, where `Bₙ` is Mathlib's
`Nat.bell n`. -/
theorem egf_bell [CommRing R] [Algebra ℚ R] :
    egf (fun n => (Nat.bell n : R)) = (exp R).subst (exp R - 1) := by
  let : HasUniqueDiv R := .of_module_rat R
  have hc : constantCoeff (exp R - 1) = 0 := by simp [constantCoeff_exp]
  -- Both sides `F` solve `F' = eˣ F` with `F(0) = 1`.
  refine eq_of_mul_derivative_eq_mul (u := 1) (w := exp R) (by simp) ?_ ?_ ?_
  · rw [constantCoeff_egf, constantCoeff_subst_of_constantCoeff_zero' hc, constantCoeff_exp]
    simp
  · -- The recursion of `Nat.bell` is the binomial convolution with the constant sequence `1`.
    rw [one_mul, derivative_egf, ← egf_one, egf_mul_egf]
    congr 1
    ext n
    simp [hurwitzMul_eq_sum_antidiagonal, Nat.bell_succ']
  · have hd : d⁄dX (exp R - 1) = exp R := by simp [derivative_exp]
    rw [one_mul, derivative_subst (HasSubst.of_constantCoeff_zero' hc), derivative_exp, hd,
      mul_comm]

end TauCeti

namespace Finset

open TauCeti PowerSeries

/-- **The exponential formula with `k` blocks, on a finite set.** If `c 0 = 0`, then for every
finite set `s`, `(#s)!` times the coefficient of `X^#s` in `(egf c)^k` is `k!` times the sum,
over the partitions `P` of `s` into exactly `k` blocks, of `∏ B ∈ P.parts, c #B`. -/
theorem factorial_card_mul_coeff_egf_pow {α R : Type*} [DecidableEq α] [CommSemiring R]
    [Algebra ℚ R] (s : Finset α) (c : ℕ → R) (hc : c 0 = 0) (k : ℕ) :
    ((#s)! : R) * coeff #s (egf c ^ k) =
      k ! * ∑ P : Finpartition s with #P.parts = k, ∏ B ∈ P.parts, c #B := by
  -- Transport to `Fin n` along an enumeration of `s`.
  obtain ⟨n, f, hf, rfl⟩ : ∃ (n : ℕ) (f : Fin n → α), Function.Injective f ∧ univ.image f = s :=
    ⟨#s, (↑) ∘ s.equivFin.symm, Subtype.val_injective.comp s.equivFin.symm.injective, by
      ext a
      simpa using ⟨fun ⟨i, hi⟩ => hi ▸ (s.equivFin.symm i).property,
        fun ha => ⟨s.equivFin ⟨a, ha⟩, by simp⟩⟩⟩
  rw [card_image_of_injective _ hf, card_univ, Fintype.card_fin,
    TauCeti.factorial_mul_coeff_egf_pow c hc, sum_filter, sum_filter]
  congr 1
  -- Pulling back along `f` matches the partitions and preserves the block sizes.
  refine (Fintype.sum_bijective _ (Finpartition.comap_bijective_of_injOn hf.injOn) _ _
    fun P => ?_).symm
  rw [Finpartition.card_parts_comap, Finpartition.prod_parts_comap]
  refine if_congr Iff.rfl (prod_congr rfl fun C hC => ?_) rfl
  rw [← card_image_of_injective _ hf, Finpartition.image_filter_mem_of_mem_parts hC]

/-- **Stirling numbers count set partitions** (Flajolet–Sedgewick, §II.3.1; Wilf, §3.6): for
every finite set `s` and every `k`, the number of partitions of `s` into exactly `k` blocks is
the Stirling number of the second kind `S(#s, k)`. -/
theorem card_finpartition_filter_card_parts {α : Type*} [DecidableEq α] (s : Finset α) (k : ℕ) :
    #{P : Finpartition s | #P.parts = k} = Nat.stirlingSecond #s k := by
  -- The exponential formula with the weight `(0, 1, 1, ...)` counts the partitions of `s`.
  let c : ℕ → ℚ := fun m => if m = 0 then 0 else 1
  have hegf : egf c = exp ℚ - 1 := by
    ext m
    rcases m with _ | m <;> simp [c, coeff_exp]
  have hprod (P : Finpartition s) : ∏ B ∈ P.parts, c #B = 1 :=
    prod_eq_one fun B hB => by simp [c, (P.nonempty_of_mem_parts hB).ne_empty]
  have hk : (k ! : ℚ) * #{P : Finpartition s | #P.parts = k} = k ! * Nat.stirlingSecond #s k :=
    calc (k ! : ℚ) * #{P : Finpartition s | #P.parts = k}
        = k ! * ∑ P : Finpartition s with #P.parts = k, ∏ B ∈ P.parts, c #B := by simp [hprod]
      _ = (#s)! * coeff #s ((k ! : ℚ) • egf fun n => (Nat.stirlingSecond n k : ℚ)) := by
        rw [factorial_smul_egf_stirlingSecond, ← hegf,
          factorial_card_mul_coeff_egf_pow s c (by simp [c])]
      _ = k ! * Nat.stirlingSecond #s k := by
        rw [coeff_smul, smul_eq_mul, mul_left_comm, factorial_mul_coeff_egf]
  exact_mod_cast mul_left_cancel₀ (by positivity) hk

end Finset
