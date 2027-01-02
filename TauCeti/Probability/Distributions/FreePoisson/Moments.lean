/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.FreePoisson.Basic
public import TauCeti.Probability.Distributions.Semicircle.Basic
public import TauCeti.Combinatorics.NoncrossingPartition.Basic
import TauCeti.Combinatorics.NoncrossingPartition.Catalan
import TauCeti.Probability.Distributions.MarchenkoPastur.Moments
import TauCeti.Probability.Distributions.Semicircle.Moments
import TauCeti.Probability.Moments.CompactDeterminacy

/-!
# Moments of the free Poisson law

By the moment–cumulant formula, the moments of the free Poisson law `π_{r, c}` of rate `r` and
jump size `c` are

`∫ x ^ n dπ_{r, c} = c ^ n * ∑_{π ∈ NC(n)} r ^ |π|`,

where `|π|` is the number of blocks of the noncrossing partition `π`. At `r = 1` these are
`c ^ n * catalan n`, the even moments of a centred semicircle law of variance `c`, so the square of
a centred semicircular variable of variance `v` has the law `π_{1, v}`.

## Main results

* `TauCeti.Probability.integral_pow_card_freePoisson_eq_sum_prod`: for a finite set `s` in a
  linear order, `∫ x ^ #s dπ_{r, c} = ∑_{π ∈ NC(s)} ∏_{B ∈ π} r c ^ #B`.
* `TauCeti.Probability.integral_pow_freePoisson`: the moments
  `∫ x ^ n dπ_{r, c} = c ^ n * ∑_{π ∈ NC(n)} r ^ |π|`.
* `TauCeti.Probability.integral_sq_freePoisson`: the second moment `r c ^ 2 + (r c) ^ 2`, so the
  variance of `π_{r, c}` is `r c ^ 2`.
* `TauCeti.Probability.map_sq_semicircleReal_zero`: the square of a centred semicircle law of
  variance `v` is `π_{1, v}`.

## References

* A. Nica, R. Speicher, *Lectures on the Combinatorics of Free Probability*, Lecture 12, for the
  moments of free Poisson laws and the square of a semicircular element.
-/

public section

noncomputable section

open Finset MeasureTheory NNReal

namespace TauCeti.Probability

/-- **Moment–cumulant formula for the free Poisson law.** For a finite set `s` in a linear order,
`∫ x ^ #s dπ_{r, c} = ∑_{π ∈ NC(s)} ∏_{B ∈ π} r c ^ #B`. -/
theorem integral_pow_card_freePoisson_eq_sum_prod {α : Type*} [LinearOrder α] (r : ℝ≥0) (c : ℝ)
    (s : Finset α) :
    ∫ x, x ^ #s ∂freePoisson r c =
      ∑ π : NoncrossingPartition s, ∏ B ∈ π.val.parts, (r : ℝ) * c ^ #B := by
  rw [freePoisson_def, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [mul_pow (_ * c)]
  rw [integral_const_mul, integral_pow_card_marchenkoPastur_eq_sum_prod, mul_sum]
  refine sum_congr rfl fun P _ ↦ ?_
  rw [← P.val.sum_card_parts, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  -- A block of size `m ≥ 1` has the weight `(r c) ^ m (1 / r) ^ (m - 1) = r c ^ m`.
  refine prod_congr rfl fun B hB ↦ ?_
  have hpos := (P.val.nonempty_of_mem_parts hB).card_pos
  rw [NNReal.coe_inv, mul_pow, mul_right_comm, inv_pow,
    ← pow_sub_of_lt _ (Nat.sub_lt hpos one_pos), Nat.sub_sub_self (m := 1) hpos, pow_one]

/-- **Moments of the free Poisson law.** `∫ x ^ n dπ_{r, c} = c ^ n * ∑_{π ∈ NC(n)} r ^ |π|`,
where `|π|` is the number of blocks of `π`. -/
theorem integral_pow_freePoisson (r : ℝ≥0) (c : ℝ) (n : ℕ) :
    ∫ x, x ^ n ∂freePoisson r c =
      c ^ n * ∑ π : NoncrossingPartition (univ : Finset (Fin n)), (r : ℝ) ^ #π.val.parts := by
  have h := integral_pow_card_freePoisson_eq_sum_prod r c (univ : Finset (Fin n))
  rw [card_univ, Fintype.card_fin] at h
  rw [h, mul_sum]
  refine sum_congr rfl fun P _ ↦ ?_
  rw [prod_mul_distrib, prod_const, prod_pow_eq_pow_sum, P.val.sum_card_parts, card_univ,
    Fintype.card_fin, mul_comm]

/-- The free Poisson law `π_{r, c}` has second moment `r c ^ 2 + (r c) ^ 2`, so its variance is
`r c ^ 2`. -/
@[simp]
theorem integral_sq_freePoisson (r : ℝ≥0) (c : ℝ) :
    ∫ x, x ^ 2 ∂freePoisson r c = r * c ^ 2 + (r * c) ^ 2 := by
  rw [freePoisson_def, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [mul_pow (_ * c)]
  rw [integral_const_mul, integral_sq_marchenkoPastur, NNReal.coe_inv]
  have h : (r : ℝ) ^ 2 * (r : ℝ)⁻¹ = r := by
    simpa using (pow_sub_of_lt (r : ℝ) one_lt_two).symm
  linear_combination c ^ 2 * h

/-- **The square of a semicircular variable is free Poisson.** The pushforward of the centred
semicircle law of variance `v` under `x ↦ x ^ 2` is the free Poisson law of rate `1` and jump
size `v`: both have the moments `v ^ n * catalan n`. -/
theorem map_sq_semicircleReal_zero (v : ℝ≥0) :
    (semicircleReal 0 v).map (· ^ 2) = freePoisson 1 v := by
  have hv : (2 * √(v : ℝ)) ^ 2 = v * (1 + √((1 : ℝ≥0) : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt v.coe_nonneg, NNReal.coe_one, Real.sqrt_one]
    ring
  -- Both laws are carried by `[0, 4 v]` and have the moments `v ^ n * catalan n`.
  have hsq : ∀ᵐ x ∂(semicircleReal 0 v).map (· ^ 2),
      x ∈ Set.uIcc 0 ((v : ℝ) * (1 + √((1 : ℝ≥0) : ℝ)) ^ 2) := by
    refine (ae_map_iff (by fun_prop) measurableSet_uIcc).2 ?_
    filter_upwards [ae_mem_Icc_semicircleReal 0 v] with x ⟨h1, h2⟩
    exact Set.mem_uIcc.2 (Or.inl ⟨sq_nonneg x, hv ▸ sq_le_sq' (by linarith) (by linarith)⟩)
  refine TauCeti.Measure.ext_of_forall_integral_pow_eq_of_support isCompact_uIcc (ae_iff.1 hsq)
    (freePoisson_compl_uIcc 1 v) fun n ↦ ?_
  rw [integral_map (by fun_prop) (by fun_prop), integral_pow_freePoisson]
  simp_rw [← pow_mul]
  rw [integral_pow_two_mul_semicircleReal_zero]
  simp [NoncrossingPartition.card_fin_eq_catalan]

end TauCeti.Probability
