/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.Asymptotics.Expansion.Basic
public import TauCeti.Analysis.SpecialFunctions.Airy.Coefficients
public import TauCeti.Analysis.SpecialFunctions.Airy.Basic
import TauCeti.Analysis.SpecialFunctions.Airy.Connection
import TauCeti.Analysis.SpecialFunctions.Airy.LargeArgument
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Pow.Sector

/-!
# The expansions of `Bi` and `Bi′` for large argument

With `ζ = (2/3) z^{3/2}` (principal branch), the second Airy function and its derivative have the
asymptotic expansions (DLMF 9.7.7 and 9.7.8)

* `Bi(z) = e^ζ / (√π z^{1/4}) (∑_{k < N} u_k ζ^{-k} + O(|ζ|^{-N}))`,
* `Bi′(z) = z^{1/4} e^ζ / √π (∑_{k < N} v_k ζ^{-k} + O(|ζ|^{-N}))`

as `z → ∞` in `|arg z| ≤ π/3 - δ`, for every `δ > 0`, with the coefficients `u_k` and `v_k` of
DLMF 9.7.2 (`TauCeti.airyU`, `TauCeti.airyV`).

By the connection formula `Bi(z) = e^{-πi/6} Ai(z e^{-2πi/3}) + e^{πi/6} Ai(z e^{2πi/3})`, the
expansions follow from those of `Ai` and `Ai′` in `|arg z| ≤ π - δ`. At both points `z e^{±2πi/3}`
the coordinate `ζ` has the value `-ζ(z)`, and the two terms have the same expansion.

## Main results

* `TauCeti.hasAsymptoticExpansion_airyBi`, `TauCeti.isBigO_airyBi_sub_sum`: the expansion of `Bi`
  in the sector `|arg z| ≤ π/3 - δ`, for `Bi` divided by its prefactor and for `Bi` itself.
* `TauCeti.hasAsymptoticExpansion_deriv_airyBi`, `TauCeti.isBigO_deriv_airyBi_sub_sum`: the
  expansion of `Bi′` in the same sector, in the same two forms.

## References

* *NIST Digital Library of Mathematical Functions*, 9.2.10, 9.7.2, 9.7.7 and 9.7.8,
  <https://dlmf.nist.gov/9.2>, <https://dlmf.nist.gov/9.7>.
-/

public section

open Asymptotics Bornology Complex Filter
open scoped Real

namespace TauCeti

/-- The coordinate `ζ = (2/3) z^{3/2}` of the expansions. -/
local notation "ζ[" z "]" => (2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)

/-- Along `z → ∞` in the sector `|arg z| ≤ π/3 - δ`, the rotations by `φ = ±2π/3` add `φ` to the
principal argument, and take the sector into `|arg z| ≤ π - δ`. -/
private theorem eventually_arg_mul_exp {φ δ : ℝ} (hφ : |φ| = 2 * π / 3) (hδ : 0 < δ) :
    ∀ᶠ z in cobounded ℂ ⊓ 𝓟 {z : ℂ | |arg z| ≤ π / 3 - δ},
      arg (z * exp (φ * I)) = arg z + φ ∧ |arg (z * exp (φ * I))| ≤ π - δ := by
  filter_upwards [mem_inf_of_left (eventually_ne_cobounded (0 : ℂ)),
    mem_inf_of_right (mem_principal_self _)] with z hz0 (hz : |arg z| ≤ π / 3 - δ)
  have h : |arg z + φ| ≤ π - δ := (abs_add_le _ _).trans (by linarith)
  have harg : arg (z * exp (φ * I)) = arg z + φ :=
    (arg_mul_exp_mul_I_eq_add_iff hz0).2
      ⟨by linarith [(abs_le.1 h).1], by linarith [(abs_le.1 h).2]⟩
  exact ⟨harg, harg ▸ h⟩

/-- The rotations by `φ = ±2π/3` change the sign of `ζ`. -/
private theorem two_thirds_mul_cpow_rotate {φ : ℝ} (hφ : |φ| = 2 * π / 3) {z : ℂ}
    (hz : arg (z * exp (φ * I)) = arg z + φ) : ζ[z * exp (φ * I)] = -ζ[z] := by
  have hexp : exp (φ * I * (3 / 2)) = -1 := by
    rcases eq_or_eq_neg_of_abs_eq hφ with rfl | rfl
    · rw [← exp_pi_mul_I]
      push_cast
      ring_nf
    · rw [← exp_neg_pi_mul_I]
      push_cast
      ring_nf
  rw [mul_exp_mul_I_cpow_of_arg_eq hz, hexp]
  ring

/-- An expansion in the powers of `ζ⁻¹` in the sector `|arg z| ≤ π - δ` gives, by a rotation
through `φ = ±2π/3`, an expansion in `|arg z| ≤ π/3 - δ`, whose coefficients have alternating signs
relative to the given ones because the rotation changes the sign of `ζ`. -/
private theorem hasAsymptoticExpansion_rotate {φ δ : ℝ} (hφ : |φ| = 2 * π / 3) (hδ : 0 < δ)
    {c : ℕ → ℂ} {f : ℂ → ℂ}
    (hf : HasAsymptoticExpansion (cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π - δ})
      (fun k z ↦ (ζ[z] ^ k)⁻¹) (fun k ↦ (-1) ^ k * c k) f) :
    HasAsymptoticExpansion (cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π / 3 - δ})
      (fun k z ↦ (ζ[z] ^ k)⁻¹) c (fun z ↦ f (z * exp (φ * I))) := by
  have hlim : Tendsto (fun z ↦ z * exp (φ * I)) (cobounded ℂ ⊓ 𝓟 {z : ℂ | |arg z| ≤ π / 3 - δ})
      (cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π - δ}) :=
    tendsto_inf.2 ⟨(tendsto_mul_right_cobounded (exp_ne_zero _)).mono_left inf_le_left,
      tendsto_principal.2 ((eventually_arg_mul_exp hφ hδ).mono fun _ h ↦ h.2)⟩
  refine ((hf.comp_tendsto hlim).smul_scale (κ := fun k ↦ (-1) ^ k) fun k ↦ ?_).congr_coeff
    fun k ↦ ?_
  · filter_upwards [eventually_arg_mul_exp hφ hδ] with z hz
    rw [two_thirds_mul_cpow_rotate hφ hz.1, neg_pow, mul_inv, ← inv_pow, inv_neg_one]
  · rw [smul_eq_mul, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- The rotations `e^{∓2πi/3}` of the connection formulas in the form `e^{iφ}` with `φ` real. -/
private theorem exp_two_pi_mul_I_div_three_eq :
    exp (-(2 * π * I / 3)) = exp ((-(2 * π / 3) : ℝ) * I) ∧
      exp (2 * π * I / 3) = exp ((2 * π / 3 : ℝ) * I) := by
  constructor <;>
  · push_cast
    ring_nf

/-- The mean of the expansions at the two points `z e^{∓2πi/3}`. -/
private theorem hasAsymptoticExpansion_mean_rotations {δ : ℝ} (hδ : 0 < δ) {c : ℕ → ℂ} {f : ℂ → ℂ}
    (hf : HasAsymptoticExpansion (cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π - δ})
      (fun k z ↦ (ζ[z] ^ k)⁻¹) (fun k ↦ (-1) ^ k * c k) f) :
    HasAsymptoticExpansion (cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π / 3 - δ}) (fun k z ↦ (ζ[z] ^ k)⁻¹) c
      (fun z ↦ 2⁻¹ * (f (z * exp (-(2 * π * I / 3))) + f (z * exp (2 * π * I / 3)))) := by
  have hφ : |2 * π / 3| = 2 * π / 3 := abs_of_pos (by positivity)
  rw [exp_two_pi_mul_I_div_three_eq.1, exp_two_pi_mul_I_div_three_eq.2]
  refine (((hasAsymptoticExpansion_rotate (by rwa [abs_neg]) hδ hf).add
    (hasAsymptoticExpansion_rotate hφ hδ hf)).const_smul (2⁻¹ : ℂ)).congr_coeff fun k ↦ ?_
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

/-- The values of `ζ` and of the fourth root at the two points `z e^{∓2πi/3}`. -/
private theorem eventually_rotations_eq {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ z in cobounded ℂ ⊓ 𝓟 {z : ℂ | |arg z| ≤ π / 3 - δ},
      (ζ[z * exp (-(2 * π * I / 3))] = -ζ[z] ∧ ζ[z * exp (2 * π * I / 3)] = -ζ[z]) ∧
        (z * exp (-(2 * π * I / 3))) ^ (1 / 4 : ℂ) = exp (-(π * I / 6)) * z ^ (1 / 4 : ℂ) ∧
        (z * exp (2 * π * I / 3)) ^ (1 / 4 : ℂ) = exp (π * I / 6) * z ^ (1 / 4 : ℂ) := by
  have hφ : |2 * π / 3| = 2 * π / 3 := abs_of_pos (by positivity)
  have hφ' : |-(2 * π / 3)| = 2 * π / 3 := by rwa [abs_neg]
  filter_upwards [eventually_arg_mul_exp hφ hδ, eventually_arg_mul_exp hφ' hδ] with z hz hz'
  rw [exp_two_pi_mul_I_div_three_eq.1, exp_two_pi_mul_I_div_three_eq.2]
  refine ⟨⟨two_thirds_mul_cpow_rotate hφ' hz'.1, two_thirds_mul_cpow_rotate hφ hz.1⟩, ?_, ?_⟩
  · rw [mul_exp_mul_I_cpow_of_arg_eq hz'.1]
    push_cast
    ring_nf
  · rw [mul_exp_mul_I_cpow_of_arg_eq hz.1]
    push_cast
    ring_nf

/-- The absolute form of an expansion of `Q g` in the powers of `ζ⁻¹`: if `C P Q = 1`, then
`g = C P (∑_{k < N} c k ζ^{-k} + O(|ζ|^{-N}))`. -/
private theorem isBigO_sub_mul_sum {l : Filter ℂ} {c : ℕ → ℂ} {g P Q : ℂ → ℂ} {C : ℂ}
    (h : HasAsymptoticExpansion l (fun k z ↦ (ζ[z] ^ k)⁻¹) c (fun z ↦ Q z * g z))
    (hPQ : ∀ᶠ z in l, C * P z * Q z = 1) (N : ℕ) :
    (fun z ↦ g z - C * P z * ∑ k ∈ Finset.range N, c k / ζ[z] ^ k) =O[l]
      fun z ↦ ‖P z‖ / ‖ζ[z]‖ ^ N := by
  refine ((((isBigO_refl P l).const_mul_left C).mul (h.isBigO N)).norm_right).congr' ?_
    (.of_forall fun z ↦ by simp only [norm_mul, norm_inv, norm_pow, div_eq_mul_inv])
  filter_upwards [hPQ] with z hz
  simp only [smul_eq_mul, mul_comm _ (c _), ← div_eq_mul_inv]
  linear_combination g z * hz

/-! ### The expansion of `Bi` -/

/-- **The expansion of `Bi` for large argument, normalized** (DLMF 9.7.7). Writing
`ζ = (2/3) z^{3/2}`, for every `δ > 0`, as `z → ∞` in `|arg z| ≤ π/3 - δ`,
`√π z^{1/4} e^{-ζ} Bi(z) ∼ ∑ u_k ζ^{-k}`. The sector is empty for `δ > π/3`. -/
theorem hasAsymptoticExpansion_airyBi {δ : ℝ} (hδ : 0 < δ) :
    HasAsymptoticExpansion (cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π / 3 - δ})
      (fun k z ↦ (((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)) ^ k)⁻¹) (fun k ↦ (airyU k : ℂ))
      (fun z ↦ √π * z ^ (1 / 4 : ℂ) * exp (-((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ))) * airyBi z) := by
  refine (hasAsymptoticExpansion_mean_rotations hδ (hasAsymptoticExpansion_airyAi hδ)).congr' ?_
  filter_upwards [eventually_rotations_eq hδ] with z ⟨⟨hζ, hζ'⟩, hq, hq'⟩
  rw [hζ, hζ', hq, hq', airyBi_eq_airyAi_rotations]
  ring

/-- **The expansion of `Bi` for large argument** (DLMF 9.7.7). Writing `ζ = (2/3) z^{3/2}`, for
every `δ > 0` and every `N`, as `z → ∞` in `|arg z| ≤ π/3 - δ`,
`Bi(z) - e^ζ/(√π z^{1/4}) ∑_{k < N} u_k ζ^{-k} = O(|e^ζ / z^{1/4}| |ζ|^{-N})`. The sector is empty
for `δ > π/3`. -/
theorem isBigO_airyBi_sub_sum {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    (fun z : ℂ ↦ airyBi z - exp ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)) / (√π * z ^ (1 / 4 : ℂ)) *
        ∑ k ∈ Finset.range N, (airyU k : ℂ) / ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)) ^ k)
      =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π / 3 - δ}]
      fun z ↦ ‖exp ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)) / z ^ (1 / 4 : ℂ)‖ /
        ‖(2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)‖ ^ N := by
  have hπ : (√π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  refine (isBigO_sub_mul_sum (P := fun z ↦ exp ζ[z] / z ^ (1 / 4 : ℂ)) (C := (√π : ℂ)⁻¹)
    (hasAsymptoticExpansion_airyBi hδ) ?_ N).congr_left fun z ↦ by
      rw [inv_mul_eq_div, div_div, mul_comm (z ^ _)]
  filter_upwards [mem_inf_of_left (eventually_ne_cobounded (0 : ℂ))] with z hz
  have hz4 : z ^ (1 / 4 : ℂ) ≠ 0 := (cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2 hz
  rw [exp_neg]
  field_simp

/-! ### The expansion of `Bi′` -/

/-- **The expansion of `Bi′` for large argument, normalized** (DLMF 9.7.8). Writing
`ζ = (2/3) z^{3/2}`, for every `δ > 0`, as `z → ∞` in `|arg z| ≤ π/3 - δ`,
`√π z^{-1/4} e^{-ζ} Bi′(z) ∼ ∑ v_k ζ^{-k}`. The sector is empty for `δ > π/3`. -/
theorem hasAsymptoticExpansion_deriv_airyBi {δ : ℝ} (hδ : 0 < δ) :
    HasAsymptoticExpansion (cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π / 3 - δ})
      (fun k z ↦ (((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)) ^ k)⁻¹) (fun k ↦ (airyV k : ℂ))
      (fun z ↦ √π * exp (-((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ))) / z ^ (1 / 4 : ℂ) *
        deriv airyBi z) := by
  refine (hasAsymptoticExpansion_mean_rotations hδ
    (hasAsymptoticExpansion_deriv_airyAi hδ)).congr' ?_
  -- `e^{∓5πi/6} = -1 / e^{∓πi/6}`
  have h₁ : exp (-(5 * π * I / 6)) = -(exp (-(π * I / 6)))⁻¹ := by
    rw [← exp_neg, ← neg_one_mul (exp _), ← exp_neg_pi_mul_I, ← exp_add]
    ring_nf
  have h₂ : exp (5 * π * I / 6) = -(exp (π * I / 6))⁻¹ := by
    rw [← exp_neg, ← neg_one_mul (exp _), ← exp_pi_mul_I, ← exp_add]
    ring_nf
  filter_upwards [eventually_rotations_eq hδ] with z ⟨⟨hζ, hζ'⟩, hq, hq'⟩
  rw [hζ, hζ', hq, hq', deriv_airyBi_eq_deriv_airyAi_rotations, h₁, h₂]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- **The expansion of `Bi′` for large argument** (DLMF 9.7.8). Writing `ζ = (2/3) z^{3/2}`, for
every `δ > 0` and every `N`, as `z → ∞` in `|arg z| ≤ π/3 - δ`,
`Bi′(z) - z^{1/4} e^ζ/√π ∑_{k < N} v_k ζ^{-k} = O(|z^{1/4} e^ζ| |ζ|^{-N})`. The sector is empty for
`δ > π/3`. -/
theorem isBigO_deriv_airyBi_sub_sum {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    (fun z : ℂ ↦ deriv airyBi z - z ^ (1 / 4 : ℂ) * exp ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)) / √π *
        ∑ k ∈ Finset.range N, (airyV k : ℂ) / ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)) ^ k)
      =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π / 3 - δ}]
      fun z ↦ ‖z ^ (1 / 4 : ℂ) * exp ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ))‖ /
        ‖(2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)‖ ^ N := by
  have hπ : (√π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  refine (isBigO_sub_mul_sum (P := fun z ↦ z ^ (1 / 4 : ℂ) * exp ζ[z]) (C := (√π : ℂ)⁻¹)
    (hasAsymptoticExpansion_deriv_airyBi hδ) ?_ N).congr_left fun z ↦ by rw [inv_mul_eq_div]
  filter_upwards [mem_inf_of_left (eventually_ne_cobounded (0 : ℂ))] with z hz
  have hz4 : z ^ (1 / 4 : ℂ) ≠ 0 := (cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2 hz
  rw [exp_neg]
  field_simp

end TauCeti
