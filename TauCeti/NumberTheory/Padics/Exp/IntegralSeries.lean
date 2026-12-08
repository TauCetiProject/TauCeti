/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Algebra.Logarithm
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.RingTheory.PowerSeries.EvalAt
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Normed.Algebra.Logarithm.Basic
import TauCeti.NumberTheory.Padics.Exp.Disc

/-!
# The `p`-adic exponential and logarithm as integral series on `ℤ_p`

Let `r₀ = p ^ (-1 / (p - 1))` be the radius of the `p`-adic exponential, and let `m` be a depth
with `‖pᵐ‖ < r₀`, that is `1 < (p - 1) m`: any `m ≥ 1` for odd `p`, and `m ≥ 2` for `p = 2`. On
the principal units `1 + pᵐℤ_p` the exponential and the logarithm are inverse to each other, and
in the coordinates `w ↦ 1 + pᵐ w` and `s ↦ pᵐ s` both are integral analytic maps of `ℤ_p`:

* `w ↦ log (1 + pᵐ w) / pᵐ = ∑_{n ≥ 1} (-1) ^ (n + 1) p ^ (m (n - 1)) wⁿ / n`
  (`TauCeti.exists_isRestricted_pow_mul_evalAt_eq_log`);
* `s ↦ (exp (pᵐ s) - 1) / pᵐ = ∑_{n ≥ 1} p ^ (m (n - 1)) sⁿ / n!`
  (`TauCeti.exists_isRestricted_one_add_pow_mul_evalAt_eq_exp`).

In both cases the coefficients lie in `ℤ_p` and tend to zero: the series are restricted at the
unit radius over `ℤ_p`. The bound comes from the sharp factorial estimate behind the radius of the
exponential: the `n`-th terms `xⁿ / n!` and `(-1) ^ (n + 1) xⁿ / n` have norm at most
`‖x‖ (‖x‖ / r₀) ^ (n - 1)` (`TauCeti.norm_inv_factorial_smul_pow_le`,
`TauCeti.norm_neg_one_pow_div_natCast_smul_pow_le`), so after division by `x = pᵐ` the
coefficients are bounded by `(‖pᵐ‖ / r₀) ^ (n - 1)`, which tends to zero.

These integral series change the coordinate on the disc `1 + pᵐℤ_p` between the multiplicative
coordinate `w` and the logarithmic coordinate `s`; substituted into a restricted series they
transport analyticity on discs between the two coordinates.

## References

* P. Colmez, *Fonctions d'une variable p-adique*, Astérisque 330 (2010), §I.6.
* N. Koblitz, *p-adic Numbers, p-adic Analysis, and Zeta-Functions*, 2nd ed., Chapter IV, §1.
-/

public section

open Filter Topology NormedSpace PowerSeries
open scoped Nat

namespace TauCeti

variable {p : ℕ} [hp : Fact p.Prime]

/-- A series whose terms `e n • xⁿ` obey the exponential-type bound `‖x‖ (‖x‖ / r₀) ^ (n - 1)`,
for `0 < ‖x‖ < r₀`, becomes an integral series restricted at the unit radius after the constant
term is dropped and the rest is divided by `x`: its value at `w ∈ ℤ_p`, times `x`, is the sum of
`e n • (x w)ⁿ` minus the constant term `e 0`. -/
private theorem exists_isRestricted_mul_evalAt_eq_sub {e : ℕ → ℚ_[p]} {x : ℚ_[p]} (hx0 : x ≠ 0)
    (hx : ‖x‖ < amiceRadius p 0)
    (he : ∀ n ≠ 0, ‖e n • x ^ n‖ ≤ ‖x‖ * (‖x‖ / amiceRadius p 0) ^ (n - 1)) :
    ∃ G : ℤ_[p]⟦X⟧, G.IsRestricted 1 ∧ ∀ (w : ℤ_[p]) {y : ℚ_[p]},
      HasSum (fun n ↦ e n • (x * w) ^ n) y → x * ((G.evalAt w : ℤ_[p]) : ℚ_[p]) = y - e 0 := by
  set ρ := ‖x‖ / amiceRadius p 0
  have hx0' : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hρ0 : 0 ≤ ρ := div_nonneg hx0'.le (amiceRadius_pos 0).le
  have hρ1 : ρ < 1 := (div_lt_one (amiceRadius_pos 0)).mpr hx
  -- Dividing the bound by `‖x‖`: the `n`-th coefficient has norm at most `ρ ^ (n - 1) ≤ 1`.
  have hb : ∀ n ≠ 0, ‖e n • x ^ n / x‖ ≤ ρ ^ (n - 1) := fun n hn ↦ by
    rw [norm_div, div_le_iff₀ hx0', mul_comm]
    exact he n hn
  have hb1 : ∀ n ≠ 0, ‖e n • x ^ n / x‖ ≤ 1 := fun n hn ↦
    (hb n hn).trans (pow_le_one₀ hρ0 hρ1.le)
  let G : ℤ_[p]⟦X⟧ := PowerSeries.mk fun n ↦ if hn : n = 0 then 0 else ⟨e n • x ^ n / x, hb1 n hn⟩
  have hcoeff : ∀ n, ((coeff n G : ℤ_[p]) : ℚ_[p]) = if n = 0 then 0 else e n • x ^ n / x :=
    fun n ↦ by by_cases hn : n = 0 <;> simp [G, hn]
  have hG : G.IsRestricted 1 := by
    refine (isRestricted_iff' 1 G).mpr <| squeeze_zero' (.of_forall fun _ ↦ by positivity) ?_
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).comp (tendsto_sub_atTop_nat 1))
    filter_upwards [eventually_ne_atTop 0] with n hn
    simpa [PadicInt.norm_def, hcoeff, hn] using hb n hn
  refine ⟨G, hG, fun w y hy ↦ ?_⟩
  -- Map the evaluation series of `G` to `ℚ_p`, multiply by `x`, and compare it with the series of
  -- `y` with its constant term replaced by `0`.
  have hq := ((hG.hasSum_evalAt (PadicInt.norm_le_one w)).map PadicInt.Coe.ringHom
    continuous_subtypeVal).mul_left x
  have h := hq.unique ((hy.update 0 0).congr_fun fun n ↦ ?_)
  · simpa [sub_eq_neg_add] using h
  rcases eq_or_ne n 0 with rfl | hn
  · simp [G]
  · simp only [Function.comp_apply, smul_eq_mul, map_mul, PadicInt.Coe.ringHom_apply, map_pow,
      hcoeff, hn, ↓reduceIte, Function.update_of_ne hn]
    field_simp
    ring

/-- **The logarithm on `1 + pᵐℤ_p` as an integral series.** For `1 < (p - 1) m`, there is a power
series `σ` over `ℤ_p`, restricted at the unit radius, with `pᵐ σ(w) = log (1 + pᵐ w)` for every
`w ∈ ℤ_p`. -/
theorem exists_isRestricted_pow_mul_evalAt_eq_log {m : ℕ} (hm : 1 < (p - 1) * m) :
    ∃ σ : ℤ_[p]⟦X⟧, σ.IsRestricted 1 ∧
      ∀ w : ℤ_[p],
        (p : ℚ_[p]) ^ m * ((σ.evalAt w : ℤ_[p]) : ℚ_[p]) = log (1 + (p : ℚ_[p]) ^ m * w) := by
  have hx := norm_p_pow_lt_amiceRadius_zero (p := p) hm
  obtain ⟨σ, hσ, hev⟩ := exists_isRestricted_mul_evalAt_eq_sub (e := fun n ↦ (-1) ^ (n + 1) / n)
    (pow_ne_zero m (Nat.cast_ne_zero.mpr hp.out.ne_zero)) hx
    fun n hn ↦ norm_neg_one_pow_div_natCast_smul_pow_le _ hn
  refine ⟨σ, hσ, fun w ↦ ?_⟩
  have hw : ‖(p : ℚ_[p]) ^ m * w‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) w.property).trans_lt
      (hx.trans (amiceRadius_lt_one 0))
  rw [hev w (hasSum_log_of_norm_sub_one_lt_one ℚ_[p] (y := 1 + (p : ℚ_[p]) ^ m * w)
    (by rwa [add_sub_cancel_left]) |>.congr_fun fun n ↦ by rw [add_sub_cancel_left])]
  simp

/-- **The exponential on `pᵐℤ_p` as an integral series.** For `1 < (p - 1) m`, there is a power
series `τ` over `ℤ_p`, restricted at the unit radius, with `1 + pᵐ τ(s) = exp (pᵐ s)` for every
`s ∈ ℤ_p`. -/
theorem exists_isRestricted_one_add_pow_mul_evalAt_eq_exp {m : ℕ} (hm : 1 < (p - 1) * m) :
    ∃ τ : ℤ_[p]⟦X⟧, τ.IsRestricted 1 ∧
      ∀ s : ℤ_[p],
        1 + (p : ℚ_[p]) ^ m * ((τ.evalAt s : ℤ_[p]) : ℚ_[p]) = exp ((p : ℚ_[p]) ^ m * s) := by
  have hx := norm_p_pow_lt_amiceRadius_zero (p := p) hm
  obtain ⟨τ, hτ, hev⟩ := exists_isRestricted_mul_evalAt_eq_sub (e := fun n ↦ (n ! : ℚ_[p])⁻¹)
    (pow_ne_zero m (Nat.cast_ne_zero.mpr hp.out.ne_zero)) hx
    fun n hn ↦ norm_inv_factorial_smul_pow_le _ hn
  refine ⟨τ, hτ, fun s ↦ ?_⟩
  have hs : ‖(p : ℚ_[p]) ^ m * s‖ < amiceRadius p 0 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) s.property).trans_lt hx
  rw [hev s (expSeries_hasSum_exp_of_norm_lt hs)]
  simp

end TauCeti
