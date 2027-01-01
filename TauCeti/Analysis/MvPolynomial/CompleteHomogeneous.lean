/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
import TauCeti.RingTheory.PowerSeries.Geometric.Basic

/-!
# The growth of the complete homogeneous symmetric polynomials at a point

For numbers `z₁, …, zₙ` in a normed field, the complete homogeneous symmetric polynomials `hₘ(z)`
are the coefficients of the power series `∏ᵢ (1 - zᵢ X)⁻¹`, whose radius of convergence is
`(maxᵢ ‖zᵢ‖)⁻¹`. So the growth of `hₘ(z)` bounds every `zᵢ`, with no cancellation between different
`zᵢ` of the same absolute value: if `hₘ(z) = o(r ^ m)` for some `r > 0`, then `‖zᵢ‖ < r` for every
`i`.

The proof multiplies the series by the factors `1 - zⱼ X` for `j ≠ i`, which preserves the growth
condition and leaves the geometric series `∑ₘ zᵢ ^ m Xᵐ`.

## Main results

* `TauCeti.coeff_mul_one_sub_C_mul_X_isLittleO`: multiplication by `1 - a X` preserves the power
  series with coefficients `o(r ^ n)`.
* `TauCeti.norm_lt_of_eval_hsymm_isLittleO`: the bound.
-/

public section

open Asymptotics Filter Finset

namespace TauCeti

variable {ι 𝕜 : Type*} [Fintype ι] [NormedField 𝕜] {z : ι → 𝕜} {r : ℝ}

/-- Multiplication by `1 - a X` preserves the power series with coefficients `o(r ^ n)`. -/
theorem coeff_mul_one_sub_C_mul_X_isLittleO {A : Type*} [NormedCommRing A] {P : PowerSeries A}
    (hP : (fun n ↦ PowerSeries.coeff n P) =o[atTop] fun n ↦ r ^ n) (a : A) :
    (fun n ↦ PowerSeries.coeff n (P * (1 - PowerSeries.C a * PowerSeries.X))) =o[atTop]
      fun n ↦ r ^ n := by
  have hP' : (fun n ↦ PowerSeries.coeff (n - 1) P) =o[atTop] fun n ↦ r ^ n := by
    rcases eq_or_ne r 0 with rfl | hr
    · -- almost all coefficients of `P` are zero
      have h0 : (fun n : ℕ ↦ (0 : ℝ) ^ n) =ᶠ[atTop] fun _ ↦ 0 :=
        (eventually_ne_atTop 0).mono fun n hn ↦ zero_pow hn
      rw [isLittleO_congr .rfl h0, isLittleO_zero_right_iff] at hP ⊢
      exact (tendsto_sub_atTop_nat 1).eventually hP
    · refine (hP.comp_tendsto (tendsto_sub_atTop_nat 1)).trans_isBigO
        (.of_bound ‖r‖⁻¹ ((eventually_ge_atTop 1).mono fun n hn ↦ ?_))
      rw [Function.comp_apply, ← pow_sub_one_mul (by lia : n ≠ 0) r, norm_mul, mul_comm ‖_‖ ‖r‖,
        inv_mul_cancel_left₀ (norm_ne_zero_iff.2 hr)]
  refine (hP.sub (hP'.const_mul_left a)).congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_) .rfl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hX : P * (1 - PowerSeries.C a * PowerSeries.X) =
      P - PowerSeries.C a * (P * PowerSeries.X) := by ring
  simp [hX, PowerSeries.coeff_succ_mul_X]

/-- **The growth of `hₘ(z)` bounds every `zᵢ`.** If the values `hₘ(z)` of the complete homogeneous
symmetric polynomials at a finite family `z` are `o(r ^ m)` for some `r > 0`, then `‖zᵢ‖ < r` for
every `i`. -/
theorem norm_lt_of_eval_hsymm_isLittleO [DecidableEq ι] (hr : 0 < r)
    (h : (fun m ↦ MvPolynomial.eval z (MvPolynomial.hsymm ι 𝕜 m)) =o[atTop] fun m ↦ r ^ m)
    (i : ι) : ‖z i‖ < r := by
  set H : PowerSeries 𝕜 := PowerSeries.mk fun m ↦ MvPolynomial.aeval z (MvPolynomial.hsymm ι 𝕜 m)
  have hs (s : Finset ι) : (fun m ↦ PowerSeries.coeff m
      (H * ∏ j ∈ s, (1 - PowerSeries.C (z j) * PowerSeries.X))) =o[atTop] fun m ↦ r ^ m := by
    induction s using Finset.induction_on with
    | empty => simpa [H, MvPolynomial.coe_aeval_eq_eval] using h
    | insert j s hj ih =>
      rw [prod_insert hj, mul_comm (1 - _), ← mul_assoc]
      exact coeff_mul_one_sub_C_mul_X_isLittleO ih (z j)
  -- removing the factors with `j ≠ i` leaves the geometric series of `z i`
  have hgeom : H * ∏ j ∈ univ.erase i, (1 - PowerSeries.C (z j) * PowerSeries.X) =
      PowerSeries.mk (z i ^ ·) := by
    have h1 := powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (z i)
    have h2 := mk_aeval_hsymm_mul_prod_one_sub_C_mul_X (R := 𝕜) z
    rw [← mul_prod_erase _ _ (mem_univ i)] at h2
    linear_combination PowerSeries.mk (z i ^ ·) * h2 -
      (H * ∏ j ∈ univ.erase i, (1 - PowerSeries.C (z j) * PowerSeries.X)) * h1
  have hi := hs (univ.erase i)
  simp only [hgeom, PowerSeries.coeff_mk] at hi
  by_contra! hri
  have hO : (fun m : ℕ ↦ r ^ m) =O[atTop] (z i ^ ·) := IsBigO.of_bound' (.of_forall fun m ↦ ?_)
  · exact isLittleO_irrefl (.of_forall fun m ↦ pow_ne_zero m hr.ne') (hO.trans_isLittleO hi)
  rw [norm_pow, norm_pow, Real.norm_of_nonneg hr.le]
  gcongr

end TauCeti
