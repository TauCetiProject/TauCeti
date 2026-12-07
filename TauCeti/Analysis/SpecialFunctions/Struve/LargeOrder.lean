/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import TauCeti.Analysis.SpecialFunctions.Struve.Basic
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Remainder
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.Analysis.SpecialFunctions.Struve.RelativeBound

/-!
# Growth of the Struve functions in the order

For fixed `z` and `δ > 0`, as `ν → ∞` in the closed sector `|ph ν| ≤ π − δ`,

`𝐇_ν(z) ∼ 𝐋_ν(z) ∼ (z / (π ν √2)) exp(ν (1 + ln z − ln 2 − ln ν))`,

with principal logarithms (DLMF 11.6.5, where the exponential is written as `(e z / (2ν))^ν`).
The split logarithms specify the branch. For `z ≠ 0` and `ν ≠ 0`, the principal power of the
quotient agrees when `arg z - arg ν ∈ (-π, π]`; wrapping can change its value in general.
The filter is `cobounded ℂ ⊓ 𝓟 {ν | |arg ν| ≤ π − δ}`. For `z = 0` both sides vanish for large
`ν`; for `z ≠ 0` this is the leading behaviour of the series.

The proof has two steps. Write `𝐅₁₂(b₁, b₂; x) = Complex.regularizedHGFun {1} {b₁, b₂} x`. The
relative bound for the Struve series
(`Complex.norm_Gamma_mul_Gamma_mul_regularizedHGFun_sub_one_lt`) shows that
`Γ(3/2) Γ(ν + 3/2) 𝐅₁₂(3/2, ν + 3/2; x) → 1` in the sector, since every factor `ν + 3/2 + n` has
modulus at least `|ν| sin (δ / 2)`. So both functions are asymptotic to the first
term `(z/2)^{ν+1} / (Γ(3/2) Γ(ν + 3/2))` of their series. The shifted sector form of
Stirling's formula (`Complex.isEquivalent_Gamma_add_cobounded_sector`) turns that term into the
right-hand side.

## Main results

* `Complex.isEquivalent_struveH_large_order`: DLMF 11.6.5 for `𝐇_ν`.
* `Complex.isEquivalent_struveL_large_order`: DLMF 11.6.5 for `𝐋_ν`.

## References

* *NIST Digital Library of Mathematical Functions*, §11.6(ii), Eq. 11.6.5,
  <https://dlmf.nist.gov/11.6.E5>.

The statement and the strategy (Stirling for the leading term of the series, the rest of the
series being negligible) follow B. Braams, `lean-DLMF`, <https://github.com/bjbraams/lean-DLMF>,
file `DLMF/Struve/Asymptotics/LargeOrder.lean` (`struveH_large_order`, `struveL_large_order`,
`struve_lead_eq`, `struve_lead_isEquivalent`); the tail estimate is replaced by the relative bound
and Binet's function by the Stirling remainder.
-/

public section

open Filter Asymptotics Bornology Topology
open scoped Real

namespace Complex

/-- Substituting Stirling's leading term into the first Struve coefficient gives the
right-hand side of DLMF 11.6.5. -/
private theorem cpow_div_stirling_eq {z ν : ℂ} (hz : z ≠ 0) (hν : ν ≠ 0) :
    (z / 2) ^ (ν + 1) /
      (Gamma (3 / 2) * (√(2 * π) * exp ((ν + 1) * log ν - ν))) =
      z / (π * ν * √2) * exp (ν * (1 + log z - log 2 - log ν)) := by
  have hlog2 : log (z / 2) = log z - log 2 := by
    apply (log_div_eq_sub_log_iff hz two_ne_zero).2
    simpa using And.intro (neg_pi_lt_arg z) (arg_le_pi z)
  have hsqrt : (√(2 * π) : ℂ) = √2 * √π := by
    rw [Real.sqrt_mul zero_le_two]
    push_cast
    ring
  have hπ : (√π : ℂ) * √π = π := by
    rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have h2 : (√2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hπ0 : (√π : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  rw [Gamma_three_halves, hsqrt, cpow_def_of_ne_zero
    (div_ne_zero hz two_ne_zero), hlog2]
  have e1 : z / (π * ν * √2) = exp (log z - log ν) / (√π * √π * √2) := by
    rw [exp_sub, exp_log hz, exp_log hν, hπ]
    field_simp
  have e2 (X Y : ℂ) :
      exp X / (√π / 2 * (√2 * √π * exp Y)) = exp (X - Y + log 2) / (√π * √π * √2) := by
    rw [exp_add, exp_sub, exp_log two_ne_zero]
    field_simp
  rw [e1, e2, div_mul_eq_mul_div, ← exp_add]
  congr 2
  ring

/-- The common form of DLMF 11.6.5 for `𝐇_ν` and `𝐋_ν`: for every `z`, `x` and `δ > 0`,
`(z/2)^{ν+1} 𝐅₁₂(3/2, ν + 3/2; x)` is asymptotic to the right-hand side of DLMF 11.6.5 as
`ν → ∞` in `|arg ν| ≤ π − δ`; for `z = 0` both sides vanish once `ν ≠ −1`. -/
private theorem isEquivalent_cpow_mul_regularizedHGFun (z x : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    (fun ν => (z / 2) ^ (ν + 1) * regularizedHGFun {1} {3 / 2, ν + 3 / 2} x)
      ~[cobounded ℂ ⊓ 𝓟 {ν | |arg ν| ≤ π - δ}]
      fun ν => z / (π * ν * √2) * exp (ν * (1 + log z - log 2 - log ν)) := by
  rcases eq_or_ne z 0 with rfl | hz
  · refine IsEquivalent.refl.congr_left ?_
    filter_upwards [(eventually_ne_cobounded (-1)).filter_mono inf_le_left] with ν hν
    rw [zero_div, zero_div, zero_mul, zero_cpow fun h => hν (eq_neg_of_add_eq_zero_left h),
      zero_mul]
  have hΓ := (IsEquivalent.refl (u := fun _ : ℂ => Gamma (3 / 2))).mul
    (Complex.isEquivalent_Gamma_add_cobounded_sector (3 / 2) hδ)
  have hlead := (IsEquivalent.refl (u := fun ν : ℂ => (z / 2) ^ (ν + 1))).div hΓ
  have hlead' : (fun ν => (z / 2) ^ (ν + 1) / (Gamma (3 / 2) * Gamma (ν + 3 / 2)))
      ~[cobounded ℂ ⊓ 𝓟 {ν | |arg ν| ≤ π - δ}]
      fun ν => z / (π * ν * √2) * exp (ν * (1 + log z - log 2 - log ν)) := by
    refine hlead.congr_right ?_
    filter_upwards [eventually_ne_cobounded 0 |>.filter_mono inf_le_left] with ν hν
    simp only [Pi.div_apply, Pi.mul_apply]
    have hνshift : ν + 3 / 2 - 1 / 2 = ν + 1 := by norm_num [add_sub_assoc]
    rw [hνshift]
    exact cpow_div_stirling_eq hz hν
  have h := hlead'.mul ((isEquivalent_const_iff_tendsto one_ne_zero).2
    (tendsto_Gamma_mul_Gamma_mul_regularizedHGFun x hδ))
  simp only [Pi.mul_def, Function.const_apply, mul_one] at h
  refine h.congr_left ?_
  filter_upwards [eventually_add_mem_slitPlane_cobounded_sector (3 / 2) hδ] with ν hν
  have hΓ : Gamma (3 / 2) * Gamma (ν + 3 / 2) ≠ 0 := mul_ne_zero
    (Gamma_ne_zero_of_re_pos (by norm_num))
    (Gamma_ne_zero (TauCeti.ne_neg_natCast_of_mem_slitPlane hν))
  generalize Gamma (3 / 2) * Gamma (ν + 3 / 2) = g at hΓ ⊢
  field_simp

/-- **Growth of `𝐇_ν` in the order** (DLMF 11.6.5). For every `z` and `δ > 0`, as `ν → ∞` in the
sector `|arg ν| ≤ π − δ`,
`𝐇_ν(z) ∼ (z / (π ν √2)) exp(ν (1 + ln z − ln 2 − ln ν))`, with principal logarithms. For
`z = 0` both sides vanish once `ν ≠ −1`. -/
theorem isEquivalent_struveH_large_order (z : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    (fun ν => struveH ν z) ~[cobounded ℂ ⊓ 𝓟 {ν | |arg ν| ≤ π - δ}]
      fun ν => z / (π * ν * √2) * exp (ν * (1 + log z - log 2 - log ν)) :=
  (isEquivalent_cpow_mul_regularizedHGFun z _ hδ).congr_left
    (.of_forall fun ν => (struveH_def ν z).symm)

/-- **Growth of `𝐋_ν` in the order** (DLMF 11.6.5). For every `z` and `δ > 0`, as `ν → ∞` in the
sector `|arg ν| ≤ π − δ`,
`𝐋_ν(z) ∼ (z / (π ν √2)) exp(ν (1 + ln z − ln 2 − ln ν))`, with principal logarithms. For
`z = 0` both sides vanish once `ν ≠ −1`. -/
theorem isEquivalent_struveL_large_order (z : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    (fun ν => struveL ν z) ~[cobounded ℂ ⊓ 𝓟 {ν | |arg ν| ≤ π - δ}]
      fun ν => z / (π * ν * √2) * exp (ν * (1 + log z - log 2 - log ν)) :=
  (isEquivalent_cpow_mul_regularizedHGFun z _ hδ).congr_left
    (.of_forall fun ν => (struveL_def ν z).symm)

end Complex
