/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.PrimeTwistSum
public import TauCeti.NumberTheory.PrimeCounting.SumPrimes

/-!
# The main term of the even prime-twist sum

In the first moment of Luo, Rudnick and Sarnak, the even prime-twist sum of the values
`L(β, (π ⊗ χ) × π')` is asymptotic to `(1 / 2) ∑_q q`, the sum over the primes `Q < q ≤ 2Q`
not dividing the conductor `f`. Even orthogonality isolates this main term as the contribution of
the coefficient `n = 1`: there every selected character takes the value `1`, so it is the number
of selected pairs `(q, χ)`, the even prime-twist sum of the constant family `1`.

This file determines that main term. Since `f ≠ 0` has only finitely many prime divisors, for
`Q ≥ f` the moduli are all the primes in `(Q, 2Q]`, and the prime number theorem
(`TauCeti.tendsto_sum_primesLE_div`) gives `∑_q q ~ (3 / 2) Q ^ 2 / log Q`, with
`3 / 2 = (2 ^ 2 - 1) / 2`. A prime `q` carries `(q - 1) / 2 - 1` even nontrivial characters, so
the number of selected pairs is `(1 / 2) ∑_q q` up to an error of at most `2 Q`, and is asymptotic
to `(3 / 4) Q ^ 2 / log Q`.

## Main results

* `TauCeti.DirichletCharacter.tendsto_sum_primeTwistModuli_div`:
  `(∑_{q} q) / (Q ^ 2 / log Q) → 3 / 2` for `f ≠ 0`.
* `TauCeti.DirichletCharacter.abs_evenPrimeTwistSum_one_sub_le`: the number of selected pairs
  `(q, χ)` differs from `(1 / 2) ∑_q q` by at most `2 Q`.
* `TauCeti.DirichletCharacter.tendsto_evenPrimeTwistSum_one_div`: the number of selected pairs,
  divided by `Q ^ 2 / log Q`, tends to `3 / 4` for `f ≠ 0`.

## References

* W. Luo, Z. Rudnick and P. Sarnak, *On Selberg's eigenvalue conjecture*, Geom. Funct. Anal. 5
  (1995), 387–401, Proposition 3.1 and its proof.
-/

public section

open Filter Finset
open scoped Topology

namespace TauCeti.DirichletCharacter

/-- **The sum of the prime-twist moduli.** For `f ≠ 0`, the sum of the primes `Q < q ≤ 2Q` not
dividing `f` is asymptotic to `(3 / 2) Q ^ 2 / log Q`. -/
theorem tendsto_sum_primeTwistModuli_div {f : ℕ} (hf : f ≠ 0) :
    Tendsto (fun Q : ℕ ↦ (∑ q ∈ primeTwistModuli f Q, (q : ℝ)) / ((Q : ℝ) ^ 2 / Real.log Q))
      atTop (𝓝 (3 / 2)) := by
  set S : ℕ → ℝ := fun n ↦ ∑ p ∈ Nat.primesLE n, (p : ℝ)
  have hcast : Tendsto (fun Q : ℕ ↦ (Q : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  -- The primes up to `Q` and up to `2Q`, each normalized by its own `x ^ 2 / log x`.
  have hS (c : ℕ) (hc : 0 < c) :
      Tendsto (fun Q : ℕ ↦ S (c * Q) / (((c * Q : ℕ) : ℝ) ^ 2 / Real.log (c * Q : ℕ))) atTop
        (𝓝 (1 / 2)) := by
    refine (tendsto_sum_primesLE_div.comp (tendsto_natCast_atTop_atTop.comp
      (tendsto_id.const_mul_atTop' hc))).congr fun Q ↦ ?_
    have h : ⌊(c : ℝ) * Q⌋₊ = c * Q := by exact_mod_cast Nat.floor_natCast (c * Q)
    simp [S, h]
  -- `log Q / log (2Q) → 1`.
  have hlog : Tendsto (fun Q : ℕ ↦ (1 + Real.log 2 / Real.log Q)⁻¹) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds.add ((tendsto_inv_atTop_zero.comp
      (Real.tendsto_log_atTop.comp hcast)).const_mul (Real.log 2))).inv₀
        (by norm_num : (1 : ℝ) + Real.log 2 * 0 ≠ 0)
  have hlim := ((hS 2 two_pos).const_mul 4 |>.mul hlog).sub
    (by simpa only [one_mul] using hS 1 one_pos)
  rw [show (4 : ℝ) * (1 / 2) * 1 - 1 / 2 = 3 / 2 by norm_num] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop f, eventually_ge_atTop 2] with Q hfQ hQ
  have hQ1 : 1 < (Q : ℝ) := by exact_mod_cast hQ
  have hlogQ : 0 < Real.log Q := Real.log_pos hQ1
  rw [primeTwistModuli_eq_sdiff hf hfQ, sum_sdiff_eq_sub (Nat.primesLE_mono (by omega)),
    Nat.cast_mul, Nat.cast_ofNat, Real.log_mul two_ne_zero (by positivity)]
  simp only [S]
  field_simp
  ring

variable {R : Type*} [CommRing R] [IsDomain R]

/-- **The main term of the even prime-twist sum, up to `O(Q)`.** The number of selected pairs
`(q, χ)`, primes `Q < q ≤ 2Q` not dividing `f` and even nontrivial characters `χ` of level `q`,
differs from `(1 / 2) ∑_q q` by at most `2 Q`. -/
theorem abs_evenPrimeTwistSum_one_sub_le {f Q : ℕ}
    (hR : ∀ q ∈ primeTwistModuli f Q, HasEnoughRootsOfUnity R (Monoid.exponent (ZMod q)ˣ)) :
    |evenPrimeTwistSum f Q (fun (q : ℕ) (_ : DirichletCharacter R q) ↦ (1 : ℝ)) -
        (∑ q ∈ primeTwistModuli f Q, (q : ℝ)) / 2| ≤ 2 * Q := by
  rw [evenPrimeTwistSum_const hR, sum_div, ← sum_sub_distrib]
  calc |∑ q ∈ primeTwistModuli f Q, (((q - 1) / 2 - 1) • (1 : ℝ) - (q : ℝ) / 2)|
      ≤ ∑ q ∈ primeTwistModuli f Q, |((q - 1) / 2 - 1) • (1 : ℝ) - (q : ℝ) / 2| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _q ∈ primeTwistModuli f Q, (2 : ℝ) := sum_le_sum fun q _ ↦ ?_
    _ = 2 * #(primeTwistModuli f Q) := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ 2 * Q := by
        gcongr
        exact_mod_cast card_primeTwistModuli_le f Q
  -- Each level `q` carries `(q - 1) / 2 - 1` characters, between `q / 2 - 2` and `q / 2`.
  have h1 : (2 : ℝ) * (((q - 1) / 2 - 1 : ℕ) : ℝ) ≤ q := by
    exact_mod_cast (by omega : 2 * ((q - 1) / 2 - 1) ≤ q)
  have h2 : (q : ℝ) ≤ 2 * (((q - 1) / 2 - 1 : ℕ) : ℝ) + 4 := by
    exact_mod_cast (by omega : q ≤ 2 * ((q - 1) / 2 - 1) + 4)
  rw [nsmul_eq_mul, mul_one, abs_le]
  constructor <;> linarith

/-- **The main term of the even prime-twist sum.** For `f ≠ 0`, the number of selected pairs
`(q, χ)`, primes `Q < q ≤ 2Q` not dividing `f` and even nontrivial characters `χ` of level `q`,
is asymptotic to `(3 / 4) Q ^ 2 / log Q`. -/
theorem tendsto_evenPrimeTwistSum_one_div {f : ℕ} (hf : f ≠ 0)
    (hR : ∀ q : ℕ, q.Prime → HasEnoughRootsOfUnity R (Monoid.exponent (ZMod q)ˣ)) :
    Tendsto (fun Q : ℕ ↦
      evenPrimeTwistSum f Q (fun (q : ℕ) (_ : DirichletCharacter R q) ↦ (1 : ℝ)) /
        ((Q : ℝ) ^ 2 / Real.log Q)) atTop (𝓝 (3 / 4)) := by
  -- The error `2 Q` is negligible against `Q ^ 2 / log Q`.
  have herr : Tendsto (fun Q : ℕ ↦ 2 * (Q : ℝ) / ((Q : ℝ) ^ 2 / Real.log Q)) atTop (𝓝 0) := by
    have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).const_mul 2
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with Q hQ
    have : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ
    simp only [Function.comp_apply, id]
    field_simp
  have hdiff : Tendsto (fun Q : ℕ ↦
      evenPrimeTwistSum f Q (fun (q : ℕ) (_ : DirichletCharacter R q) ↦ (1 : ℝ)) /
          ((Q : ℝ) ^ 2 / Real.log Q) -
        (∑ q ∈ primeTwistModuli f Q, (q : ℝ)) / ((Q : ℝ) ^ 2 / Real.log Q) / 2) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ herr
    filter_upwards [eventually_gt_atTop 1] with Q hQ
    have hD : 0 < (Q : ℝ) ^ 2 / Real.log Q :=
      div_pos (by positivity) (Real.log_pos (by exact_mod_cast hQ))
    rw [Real.norm_eq_abs, div_right_comm _ _ (2 : ℝ), ← sub_div, abs_div, abs_of_pos hD]
    gcongr
    exact abs_evenPrimeTwistSum_one_sub_le fun q hq ↦ hR q (mem_primeTwistModuli.mp hq).2.1
  have h := ((tendsto_sum_primeTwistModuli_div hf).div_const 2).add hdiff
  rw [show (3 / 2 : ℝ) / 2 + 0 = 3 / 4 by norm_num] at h
  exact h.congr fun Q ↦ by ring

end TauCeti.DirichletCharacter
