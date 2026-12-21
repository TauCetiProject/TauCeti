/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.NumberTheory.Padics.WeightSpace.AnalyticExtension
public import TauCeti.NumberTheory.Padics.WeightSpace.AnalyticLevel
import Mathlib.Analysis.Normed.Algebra.Ultra
import TauCeti.Analysis.Normed.Ring.CompactMonoid
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.NumberTheory.Padics.Exp.Binomial

/-!
# Power series expansions of `κ(cz + d)`

Let `K` be a complete normed field over `ℚ_[p]`, put `q = p ^ k` with
`k = TauCeti.padicUnitsDepth p`, and let `κ : ℤ_pˣ → Kˣ` be a weight. At a unit level
`m = h + k`, put `1 + t = κ(exp (pᵐ))`, which is `κ(γ ^ (p ^ h))` for the generator `γ = exp q`,
and suppose `‖t‖ < r₀ = p ^ (-1 / (p - 1))`.
Then `κ` extends analytically to the disc `‖y - 1‖ ≤ ‖pᵐ‖` by
`κ'(y) = exp ((log y / pᵐ) · log (1 + t))` (`TauCeti.WeightSpace.analyticExtension`), and
multiplicatively to `ℤ_pˣ (1 + pᵐ𝒪_K)`. This file expands the factor

`κ(cz + d) = κ(d₁) κ'(1 + u₀ + cz / d₁)`,   `d = d₁ (1 + u₀)`, `d₁ ∈ ℤ_pˣ`,

as a power series in `z`, the scalar form of the expansion of `[cz + d]` in the proof of
Liu–Wan–Xiao, Proposition 3.14.

Write `1 + u₀ + cz / d₁ = (1 + u₀)(1 + c'z)` with `c' = c / (d₁ (1 + u₀))`, of norm `‖c‖`. The
logarithm turns the product into a sum, so that

`κ(d₁) κ'(1 + u₀ + cz / d₁) = κ(d₁) κ'(1 + u₀) · exp (s log (1 + c'z))
  = κ(d₁) κ'(1 + u₀) ∑ₙ (s choose n) c'ⁿ zⁿ`,

with `s = log (1 + t) / pᵐ`, by the binomial expansion of `exp (s log (1 + y))`
(`TauCeti.hasSum_choose_mul_pow_exp_mul_log`). The exponent `s` has norm `‖t‖ / ‖pᵐ‖`, which may
exceed one, but in the products `s c'` it is compensated by `‖c‖`.

* **Radius bounds** (`TauCeti.WeightSpace.exists_powerSeries_hasSum_analyticExtension`): if
  `‖u₀‖ < r₀`, `‖u₀‖ ‖t‖ < ‖pᵐ‖ r₀` and the radius `r` satisfies `r ‖c‖ < r₀` and
  `r ‖c‖ ‖t‖ < ‖pᵐ‖ r₀`, then on the disc `‖z‖ ≤ r` the factor is the sum of one power series
  whose coefficients satisfy `‖aₙ‖ rⁿ ≤ 1`, and whose constant term `κ(d₁) κ'(1 + u₀)` has norm
  one: its Gauss norm at radius `r` is one.
* **The closed unit disc** (`TauCeti.WeightSpace.exists_powerSeries_hasSum_weight_factor`): if
  `‖T_κ‖ < r_h`, the analyticity criterion for the cosets of `1 + pᵐℤ_p`
  (`TauCeti.WeightSpace.exists_eval_eq_weight_iff`), and `‖u₀‖, ‖c‖ ≤ ‖pᵐ‖`, the radius `r = 1`
  qualifies: the factor is a power series on the closed unit disc with Gauss norm one.
* **Algebraic weights** (`TauCeti.WeightSpace.inclusion_pow_apply_mul_analyticExtension`): for
  the weight `x ↦ xⁿ`, the factor is `(cz + d) ^ n`.

## References

* R. Liu, D. Wan and L. Xiao, *The eigencurve over the boundary of weight space*, Duke Math. J.
  166 (2017), proof of Proposition 3.14.
* P. Colmez, *Fonctions d'une variable p-adique*, Astérisque 330 (2010), §I.6.
-/

public section

open NormedSpace
open PowerSeries (coeff constantCoeff mk)
open scoped PowerSeries

namespace TauCeti.WeightSpace

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
  [CompleteSpace K]

omit [CompleteSpace K] in
/-- The terms `(s choose n) c'ⁿ` have weighted norm at most one at a radius `r ≥ 0` with
`r ‖c'‖ ≤ r₀` and `‖s‖ r ‖c'‖ ≤ r₀`. -/
private theorem norm_choose_mul_pow_mul_pow_le_one [CharZero K] {s c' : K} {r : ℝ} (hr : 0 ≤ r)
    (hrc : r * ‖c'‖ ≤ amiceRadius p 0) (hsrc : ‖s‖ * (r * ‖c'‖) ≤ amiceRadius p 0) (n : ℕ) :
    ‖Ring.choose s n * c' ^ n‖ * r ^ n ≤ 1 := by
  have hrc0 : 0 ≤ r * ‖c'‖ := mul_nonneg hr (norm_nonneg c')
  have hmax : max ‖s‖ 1 * (r * ‖c'‖) ≤ amiceRadius p 0 :=
    (max_mul_of_nonneg _ _ hrc0).trans_le (max_le hsrc (by rwa [one_mul]))
  rw [norm_mul, norm_pow, mul_assoc, ← mul_pow, mul_comm ‖c'‖]
  exact (norm_choose_mul_pow_le s n hrc0).trans
    (pow_le_one₀ (div_nonneg (mul_nonneg (le_max_of_le_right zero_le_one) hrc0)
      (amiceRadius_pos 0).le) ((div_le_one (amiceRadius_pos 0)).mpr hmax))

/-- For `a` and `1 + w` within `r₀` of `1`, and small exponents,
`exp (s log (a (1 + w))) = exp (s log a) exp (s log (1 + w))`. -/
private theorem exp_mul_log_mul_one_add {s a w : K} (ha : ‖a - 1‖ < amiceRadius p 0)
    (hw : ‖w‖ < amiceRadius p 0) (hsa : ‖s‖ * ‖a - 1‖ < amiceRadius p 0)
    (hsw : ‖s‖ * ‖w‖ < amiceRadius p 0) :
    exp (s * log (a * (1 + w))) = exp (s * log a) * exp (s * log (1 + w)) := by
  have := IsUltrametricDist.of_normedAlgebra ℚ_[p] (L := K)
  have hw' : ‖1 + w - 1‖ < amiceRadius p 0 := by rwa [add_sub_cancel_left]
  rw [log_mul_of_norm_sub_one_lt ha hw', mul_add, exp_add_of_norm_lt
    (by rwa [norm_mul, norm_log_of_norm_sub_one_lt ha])
    (by rwa [norm_mul, norm_log_of_norm_sub_one_lt hw', add_sub_cancel_left])]

/-- The constant factor `κ(d₁) κ'(1 + u₀)` has norm one. -/
private theorem norm_apply_mul_analyticExtension_one_add (κ : WeightSpace p K) {h : ℕ}
    (ht : ‖(κ (padicUnitsGenerator p ^ p ^ h) : K) - 1‖ < amiceRadius p 0) (d₁ : ℤ_[p]ˣ) {u₀ : K}
    (hu₀ : ‖u₀‖ < amiceRadius p 0)
    (hu₀t : ‖u₀‖ * ‖(κ (padicUnitsGenerator p ^ p ^ h) : K) - 1‖ <
      ‖(p : ℚ_[p]) ^ (h + padicUnitsDepth p)‖ * amiceRadius p 0) :
    ‖(κ d₁ : K) * κ.analyticExtension h (1 + u₀)‖ = 1 := by
  have := IsUltrametricDist.of_normedAlgebra ℚ_[p] (L := K)
  have hP : 0 < ‖(p : ℚ_[p]) ^ (h + padicUnitsDepth p)‖ :=
    norm_pos_iff.mpr (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero))
  rw [← add_sub_cancel_left 1 u₀] at hu₀ hu₀t
  have hlt : ‖κ.analyticExtension h (1 + u₀) - 1‖ < 1 :=
    (norm_analyticExtension_sub_one_le κ ht hu₀ hu₀t).trans_lt <| by
      rw [div_lt_one hP]
      exact hu₀t.trans (mul_lt_of_lt_one_right hP (amiceRadius_lt_one 0))
  rw [norm_mul, ContinuousMonoidHom.norm_apply_eq_one_of_compactSpace κ d₁, one_mul]
  simpa using norm_one_add_mul_of_norm_lt_one hlt 1

/-- **The factor `κ(d₁) κ'(1 + u₀ + cz / d₁)` as a power series, with radius bounds.** Let `κ` be
a weight with `‖t‖ < r₀`, where `1 + t = κ(γ ^ (p ^ h)) = κ(exp (pᵐ))` at the unit level
`m = h + k`. Let `d₁ ∈ ℤ_pˣ`, and let `u₀` satisfy `‖u₀‖ < r₀` and `‖u₀‖ ‖t‖ < ‖pᵐ‖ r₀`. If the
radius `r` satisfies `r ‖c‖ < r₀` and `r ‖c‖ ‖t‖ < ‖pᵐ‖ r₀`, then there is a power series `F` with
`‖[zⁿ] F‖ rⁿ ≤ 1` for every `n`, with constant coefficient of norm one, whose sum at every `z` with
`‖z‖ ≤ r` is `κ(d₁) κ'(1 + u₀ + cz / d₁)`, for the analytic extension `κ'` of `κ`. -/
theorem exists_powerSeries_hasSum_analyticExtension (κ : WeightSpace p K) {h : ℕ}
    (ht : ‖(κ (padicUnitsGenerator p ^ p ^ h) : K) - 1‖ < amiceRadius p 0) (d₁ : ℤ_[p]ˣ)
    {u₀ c : K} {r : ℝ} (hu₀ : ‖u₀‖ < amiceRadius p 0)
    (hu₀t : ‖u₀‖ * ‖(κ (padicUnitsGenerator p ^ p ^ h) : K) - 1‖ <
      ‖(p : ℚ_[p]) ^ (h + padicUnitsDepth p)‖ * amiceRadius p 0)
    (hrc : r * ‖c‖ < amiceRadius p 0)
    (hrct : r * ‖c‖ * ‖(κ (padicUnitsGenerator p ^ p ^ h) : K) - 1‖ <
      ‖(p : ℚ_[p]) ^ (h + padicUnitsDepth p)‖ * amiceRadius p 0) :
    ∃ F : K⟦X⟧, (∀ n, ‖coeff n F‖ * r ^ n ≤ 1) ∧ ‖constantCoeff F‖ = 1 ∧
      ∀ z : K, ‖z‖ ≤ r → HasSum (fun n ↦ coeff n F * z ^ n)
        ((κ d₁ : K) * κ.analyticExtension h (1 + u₀ + c * z / padicIntAlgebraMap p K d₁)) := by
  -- On an empty disc, the constant series `1` qualifies.
  rcases lt_or_ge r 0 with hr | hr
  · exact ⟨1, fun n ↦ by cases n <;> simp, by simp, fun z hz ↦ by linarith [norm_nonneg z]⟩
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have := IsUltrametricDist.of_normedAlgebra ℚ_[p] (L := K)
  have hP : 0 < ‖(p : ℚ_[p]) ^ (h + padicUnitsDepth p)‖ :=
    norm_pos_iff.mpr (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero))
  set t : K := (κ (padicUnitsGenerator p ^ p ^ h) : K) - 1 with ht_def
  set P : ℚ_[p] := (p : ℚ_[p]) ^ (h + padicUnitsDepth p)
  set D : K := padicIntAlgebraMap p K d₁ with hD_def
  have hD : ‖D‖ = 1 := by rw [hD_def, norm_padicIntAlgebraMap, PadicInt.norm_units]
  have hD0 : D ≠ 0 := norm_ne_zero_iff.mp (by rw [hD]; exact one_ne_zero)
  -- The exponent `s = log (1 + t) / pᵐ`, of norm `‖t‖ / ‖pᵐ‖`.
  set s : K := P⁻¹ • log (κ (padicUnitsGenerator p ^ p ^ h) : K) with hs_def
  have hs : ‖s‖ = ‖t‖ / ‖P‖ := by
    rw [hs_def, norm_smul, norm_log_of_norm_sub_one_lt ht, norm_inv, ← ht_def, inv_mul_eq_div]
  have hext (y : K) : κ.analyticExtension h y = exp (s * log y) := by
    rw [analyticExtension_def, hs_def, smul_mul_assoc, smul_mul_assoc, mul_comm]
  -- `1 + u₀ + cz / d₁ = (1 + u₀)(1 + c'z)` with `c' = c / (d₁ (1 + u₀))`, of norm `‖c‖`.
  have ha : ‖1 + u₀‖ = 1 := by
    simpa using norm_one_add_mul_of_norm_lt_one (hu₀.trans (amiceRadius_lt_one 0)) 1
  have ha0 : 1 + u₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; exact one_ne_zero)
  set c' : K := c / (D * (1 + u₀)) with hc'_def
  have hc' : ‖c'‖ = ‖c‖ := by rw [hc'_def, norm_div, norm_mul, hD, ha, mul_one, div_one]
  have hfac (z : K) : 1 + u₀ + c * z / D = (1 + u₀) * (1 + c' * z) := by
    rw [hc'_def]; field_simp
  set A : K := (κ d₁ : K) * κ.analyticExtension h (1 + u₀) with hA_def
  have hA : ‖A‖ = 1 := norm_apply_mul_analyticExtension_one_add κ ht d₁ hu₀ hu₀t
  refine ⟨mk fun n ↦ A * (Ring.choose s n * c' ^ n), fun n ↦ ?_, ?_, fun z hz ↦ ?_⟩
  · rw [PowerSeries.coeff_mk, norm_mul, hA, one_mul]
    refine norm_choose_mul_pow_mul_pow_le_one hr (by rw [hc']; exact hrc.le) ?_ n
    rw [hc', hs, div_mul_eq_mul_div, div_le_iff₀ hP]
    nlinarith [hrct]
  · simp [hA]
  · -- On the disc, the factor is `A · exp (s log (1 + c'z)) = A ∑ₙ (s choose n) (c'z)ⁿ`.
    have hw : ‖c' * z‖ ≤ r * ‖c‖ := by
      rw [norm_mul, hc', mul_comm]
      exact mul_le_mul_of_nonneg_right hz (norm_nonneg c)
    have hw0 : ‖c' * z‖ < amiceRadius p 0 := hw.trans_lt hrc
    have hsw : ‖s‖ * ‖c' * z‖ < amiceRadius p 0 := by
      rw [hs, div_mul_eq_mul_div, div_lt_iff₀ hP]
      nlinarith [mul_le_mul_of_nonneg_left hw (norm_nonneg t)]
    have hsu : ‖s‖ * ‖1 + u₀ - 1‖ < amiceRadius p 0 := by
      rw [add_sub_cancel_left, hs, div_mul_eq_mul_div, div_lt_iff₀ hP]
      linarith
    rw [hfac, hext, exp_mul_log_mul_one_add (by rwa [add_sub_cancel_left]) hw0 hsu hsw, ← hext,
      ← mul_assoc, ← hA_def]
    refine ((hasSum_choose_mul_pow_exp_mul_log hw0 hsw).mul_left A).congr_fun fun n ↦ ?_
    rw [PowerSeries.coeff_mk, mul_pow]
    ring

/-- **The factor `κ(cz + d)` on the closed unit disc**, at the unit level `m = h + k`, where
`q = p ^ k`. Let `κ` be a weight analytic on the cosets of `1 + pᵐℤ_p`, that is with
`‖T_κ‖ < r_h` (`TauCeti.WeightSpace.exists_eval_eq_weight_iff`), let `d₁ ∈ ℤ_pˣ` and let
`‖u₀‖, ‖c‖ ≤ ‖pᵐ‖`. Then `κ(d₁) κ'(1 + u₀ + cz / d₁)`, which is `κ(cz + d)` for
`d = d₁ (1 + u₀)` and the analytic extension `κ'` of `κ`, is on the closed unit disc the sum of one
power series whose coefficients have norm at most one and whose constant coefficient has norm one:
its Gauss norm is one. -/
theorem exists_powerSeries_hasSum_weight_factor (κ : WeightSpace p K) {h : ℕ}
    (hκ : ‖κ.coord‖ < amiceRadius p h) (d₁ : ℤ_[p]ˣ) {u₀ c : K}
    (hu₀ : ‖u₀‖ ≤ ‖(p : ℚ_[p]) ^ (h + padicUnitsDepth p)‖)
    (hc : ‖c‖ ≤ ‖(p : ℚ_[p]) ^ (h + padicUnitsDepth p)‖) :
    ∃ F : K⟦X⟧, (∀ n, ‖coeff n F‖ ≤ 1) ∧ ‖constantCoeff F‖ = 1 ∧
      ∀ z : K, ‖z‖ ≤ 1 → HasSum (fun n ↦ coeff n F * z ^ n)
        ((κ d₁ : K) * κ.analyticExtension h (1 + u₀ + c * z / padicIntAlgebraMap p K d₁)) := by
  have := IsUltrametricDist.of_normedAlgebra ℚ_[p] (L := K)
  have ht := (norm_apply_padicUnitsGenerator_pow_sub_one_lt_iff κ h).mpr hκ
  have hP := norm_pow_add_padicUnitsDepth_lt_amiceRadius (p := p) h
  have hP0 : 0 < ‖(p : ℚ_[p]) ^ (h + padicUnitsDepth p)‖ :=
    norm_pos_iff.mpr (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero))
  -- A bound `‖x‖ ≤ ‖pᵐ‖` gives `‖x‖ ‖t‖ < ‖pᵐ‖ r₀`.
  have hmul {x : ℝ} (hx : x ≤ ‖(p : ℚ_[p]) ^ (h + padicUnitsDepth p)‖) :
      x * ‖(κ (padicUnitsGenerator p ^ p ^ h) : K) - 1‖ <
        ‖(p : ℚ_[p]) ^ (h + padicUnitsDepth p)‖ * amiceRadius p 0 :=
    (mul_le_mul_of_nonneg_right hx (norm_nonneg _)).trans_lt (mul_lt_mul_of_pos_left ht hP0)
  obtain ⟨F, hF, hF0, hFs⟩ := exists_powerSeries_hasSum_analyticExtension κ ht d₁
    (hu₀.trans_lt hP) (hmul hu₀) (by rw [one_mul]; exact hc.trans_lt hP)
    (by rw [one_mul]; exact hmul hc)
  exact ⟨F, fun n ↦ by simpa using hF n, hF0, hFs⟩

/-- **The factor of an algebraic weight.** For the weight `x ↦ xⁿ`, and `d₁ ∈ ℤ_pˣ`, `u₀`, `c`, `z`
with `‖u₀ + cz / d₁‖ ≤ ‖pᵐ‖`, the factor `κ(d₁) κ'(1 + u₀ + cz / d₁)` is `(cz + d) ^ n` for
`d = d₁ (1 + u₀)`. -/
theorem inclusion_pow_apply_mul_analyticExtension (n h : ℕ) (d₁ : ℤ_[p]ˣ) {u₀ c z : K}
    (hy : ‖u₀ + c * z / padicIntAlgebraMap p K d₁‖ ≤ ‖(p : ℚ_[p]) ^ (h + padicUnitsDepth p)‖) :
    ((inclusion (p := p) K ^ n) d₁ : K) *
        (inclusion (p := p) K ^ n).analyticExtension h
          (1 + u₀ + c * z / padicIntAlgebraMap p K d₁) =
      (c * z + padicIntAlgebraMap p K d₁ * (1 + u₀)) ^ n := by
  have := IsUltrametricDist.of_normedAlgebra ℚ_[p] (L := K)
  have hD0 : padicIntAlgebraMap p K d₁ ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_padicIntAlgebraMap, PadicInt.norm_units]
    exact one_ne_zero
  have hκ : ((inclusion (p := p) K ^ n) d₁ : K) = padicIntAlgebraMap p K d₁ ^ n := by
    simp [coe_inclusion_apply]
  rw [analyticExtension_inclusion_pow n h (by rwa [add_assoc, add_sub_cancel_left]), hκ,
    ← mul_pow]
  congr 1
  field_simp
  ring

end TauCeti.WeightSpace
