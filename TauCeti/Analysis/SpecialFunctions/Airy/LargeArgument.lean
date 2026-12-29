/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.Expansion.Basic
public import TauCeti.Analysis.SpecialFunctions.Airy.Coefficients
public import TauCeti.Analysis.SpecialFunctions.Airy.Real
public import TauCeti.Analysis.SpecialFunctions.Airy.Zeta
public import TauCeti.Analysis.SpecialFunctions.SchlafliIntegral.Amplitude
import TauCeti.Analysis.Asymptotics.Ritt
import TauCeti.Analysis.Calculus.Deriv.InvPow
import TauCeti.Analysis.Complex.Sector.Bounds
import TauCeti.Analysis.LaplaceTransform.BinomialKernel.Ray
import TauCeti.Analysis.SpecialFunctions.Airy.LaplaceIntegral
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The expansions of `Ai` and `Ai′` for large argument

With `ζ = (2/3) z^{3/2}` (principal branch), Airy's function and its derivative have the asymptotic
expansions (DLMF 9.7.5 and 9.7.6)

* `Ai(z) = e^{-ζ} / (2√π z^{1/4}) (∑_{k < N} (-1)^k u_k ζ^{-k} + O(|ζ|^{-N}))`,
* `Ai′(z) = -z^{1/4} e^{-ζ} / (2√π) (∑_{k < N} (-1)^k v_k ζ^{-k} + O(|ζ|^{-N}))`

as `z → ∞` in `|arg z| ≤ π - δ`, for every `δ > 0`, with the coefficients `u_k` and `v_k` of
DLMF 9.7.2 (`TauCeti.airyU`, `TauCeti.airyV`).

Up to elementary factors, `Ai(z)` is the Laplace integral of the binomial kernel
`t^{-1/6} (1 + t)^{-1/6}` at `2ζ`, taken along any ray `arg t = θ` with `|θ| < π` for which
`|(3/2) arg z + θ| < π/2` (`TauCeti.airyAi_exp_eq_rayLaplace`). Watson's lemma along the ray gives
the expansion in `|(3/2) arg z + θ| ≤ π/2 - δ`. The positive axis and two rays near the negative
axis cover the whole sector, including the directions beyond `|arg z| = 2π/3`, where `ζ` has crossed
the negative axis. The coefficients `(-1/6 choose k) Γ(k + 5/6)` of the expansion of the Laplace
integral of the kernel are `2^k Γ(5/6)` times Hankel's coefficients
`a_k(1/3) = (1/6)_k (5/6)_k / ((-2)^k k!)`, the coefficients of the expansion of `K_{1/3}`, and
these are `(-1)^k u_k` (`TauCeti.hankelCoeff_one_third`).

The remainders `R_N` and `S_N` of the two expansions, divided by their prefactors as in DLMF 9.7.18
and 9.7.19, are `Nat.airyRemainderAi` and `Nat.airyRemainderAiDeriv`. The expansion of `Ai′`
is the derivative of that of `Ai`: by Ritt's theorem
(`Asymptotics.isBigO_deriv_of_isBigO_sector`) the remainder may be differentiated in a smaller
sector, and `v_{k+1} = u_{k+1} - (k + 1/6) u_k` (`Nat.airyV_succ`) collects the derivatives of the
powers of `ζ` and of the prefactor.

On the positive axis the case `N = 1` for `Ai` gives `Ai(x) ∼ e^{-ζ}/(2√π x^{1/4})` as `x → ∞`
(`Real.isEquivalent_airyAi`).

## Main definitions

* `Nat.airyRemainderAi`, `Nat.airyRemainderAiDeriv`: the remainders `R_N(z)` and `S_N(z)`
  after `N` terms.

## Main results

* `TauCeti.hankelCoeff_one_third`: `a_k(1/3) = (-1)^k u_k`.
* `TauCeti.airyAi_eq_mul_sum_add_airyRemainderAi`,
  `TauCeti.deriv_airyAi_eq_mul_sum_add_airyRemainderAiDeriv`: `Ai` and `Ai′` through the partial
  sums and the remainders.
* `TauCeti.differentiableAt_airyRemainderAi`, `TauCeti.differentiableAt_airyRemainderAiDeriv`: both
  remainders are differentiable on the slit plane.
* `TauCeti.airyRemainderAiDeriv_eq`: `S_N` through `R_N` and its derivative.
* `TauCeti.isBigO_airyRemainderAi`, `TauCeti.isBigO_airyRemainderAiDeriv`: both remainders are
  `O(|ζ|^{-N})` in the sector `|arg z| ≤ π - δ`.
* `TauCeti.hasAsymptoticExpansion_airyAi`, `TauCeti.isBigO_airyAi_sub_sum`: the expansion of `Ai`
  in the sector `|arg z| ≤ π - δ`, for `Ai` divided by its prefactor and for `Ai` itself.
* `TauCeti.hasAsymptoticExpansion_deriv_airyAi`, `TauCeti.isBigO_deriv_airyAi_add_sum`: the
  expansion of `Ai′` in the same sector, in the same two forms.
* `Real.isEquivalent_airyAi`: the leading behaviour of `Ai` on the positive axis.

## References

* *NIST Digital Library of Mathematical Functions*, 2.4(i), 9.7.2, 9.7.5, 9.7.6, 9.7.18, 9.7.19
  and 10.17.1, <https://dlmf.nist.gov/2.4.i>, <https://dlmf.nist.gov/9.7>, <https://dlmf.nist.gov/10.17>.
-/

public section

open Asymptotics Bornology Filter Set Topology
open Complex hiding exp continuous_exp
open scoped Real

namespace TauCeti

/-- Hankel's coefficients of order `1/3` are the Airy coefficients up to sign:
`a_k(1/3) = (-1)^k u_k` (DLMF 9.7.2 and 10.17.1). -/
theorem hankelCoeff_one_third (k : ℕ) : hankelCoeff (1 / 3) k = (-1) ^ k * (airyU k : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hU : (airyU (k + 1) : ℂ) =
        (6 * k + 1) * (6 * k + 3) * (6 * k + 5) / ((2 * k + 1) * 216 * (k + 1)) * airyU k := by
      rw [Nat.airyU_succ]
      push_cast
      ring
    have h1 : (2 * k + 1 : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 1 ≠ 0)
    have h2 : (k + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero k
    rw [hankelCoeff_succ, ih, hU, pow_succ]
    field_simp
    ring

/-! ### The expansion of `Ai` -/

/-- The coordinate `ζ = (2/3) z^{3/2}` of the expansions. -/
local notation "ζ[" z "]" => (2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)

/-- The expansion of `2√π z^{1/4} e^ζ Ai(z)` in the sector covered by the Laplace integral along
one ray. -/
private theorem hasAsymptoticExpansion_airyAi_ray {θ δ : ℝ} (hθ : |θ| < π) (hδ : 0 < δ) :
    HasAsymptoticExpansion (cobounded ℂ ⊓ 𝓟 {z | |3 / 2 * arg z + θ| ≤ π / 2 - δ})
      (fun k z ↦ (ζ[z] ^ k)⁻¹) (fun k ↦ (-1) ^ k * (airyU k : ℂ))
      (fun z ↦ 2 * √π * z ^ (1 / 4 : ℂ) * cexp ζ[z] * airyAi z) := by
  have hΓ : Complex.Gamma (5 / 6) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  have hπ : (√π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have h0 : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 {z : ℂ | |3 / 2 * arg z + θ| ≤ π / 2 - δ}, z ≠ 0 :=
    mem_inf_of_left (eventually_ne_cobounded 0)
  have hW := Complex.hasAsymptoticExpansion_rayLaplace_cpow_mul_one_add_cpow (a := 5 / 6)
    (by norm_num) (-(1 / 6)) hθ hδ
  have hlim := Real.tendsto_ofReal_add_ofReal_mul_log_cobounded_sector (Real.log (4 / 3))
    (r := 3 / 2) (by norm_num) θ (π / 2 - δ)
  push_cast at hlim
  -- `e^s = 2ζ` for `s = log (4/3) + (3/2) log z`
  have hexp {z : ℂ} (hz : z ≠ 0) :
      cexp (Real.log (4 / 3) + 3 / 2 * log z) = 2 * ζ[z] := by
    rw [Complex.exp_add, ← ofReal_exp, Real.exp_log (by norm_num), cpow_def_of_ne_zero hz,
      mul_comm (log z)]
    push_cast
    ring
  refine (((((hW.comp_tendsto hlim).smul_left fun z ↦
    cexp (5 / 6 * (Real.log (4 / 3) + 3 / 2 * log z))).const_smul
      (Complex.Gamma (5 / 6))⁻¹).smul_scale (κ := fun k ↦ (2 ^ k)⁻¹) fun k ↦ ?_).congr'
        ?_).congr_coeff fun k ↦ ?_
  · filter_upwards [h0] with z hz
    rw [← Complex.exp_add, ← mul_inv, ← mul_pow, ← hexp hz, ← Complex.exp_natCast_mul,
      ← Complex.exp_neg]
    congr 1
    ring
  · filter_upwards [h0, mem_inf_of_right (mem_principal_self _)] with z hz
      (hzθ : |3 / 2 * arg z + θ| ≤ π / 2 - δ)
    have hA := airyAi_exp_eq_rayLaplace hθ (w := log z) (by rw [log_im]; linarith)
    have hE : cexp ζ[z] * cexp (-ζ[z]) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hz4 : z ^ (1 / 4 : ℂ) ≠ 0 := (cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2 hz
    have hpow (c : ℂ) : cexp (c * log z) = z ^ c := by rw [cpow_def_of_ne_zero hz, mul_comm]
    have hquarter : log z / 4 = 1 / 4 * log z := by ring
    simp only [exp_log hz, hquarter, hpow] at hA
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, hA]
    generalize cexp (5 / 6 * _) * rayLaplace _ _ _ = J
    generalize cexp ζ[z] = E at hE ⊢
    generalize cexp (-ζ[z]) = E' at hE ⊢
    field_simp
    linear_combination -J * hE
  · have e₁ : (1 / 3 : ℂ) - 1 / 2 = -(1 / 6) := by norm_num
    have e₂ : (1 / 3 : ℂ) + 1 / 2 = 5 / 6 := by norm_num
    have h := ringChoose_sub_half_mul_Gamma_add_half_add (ν := 1 / 3)
      (ne_neg_natCast_of_re_pos (by norm_num)) k
    rw [e₁, e₂, hankelCoeff_one_third] at h
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_comm (Complex.Gamma (5 / 6 + k)), h]
    field_simp

/-- **The expansion of `Ai` for large argument** (DLMF 9.7.5), as a Poincaré expansion. Writing
`ζ = (2/3) z^{3/2}`, for every `δ > 0`, `2√π z^{1/4} e^ζ Ai(z) ∼ ∑ (-1)^k u_k ζ^{-k}` as `z → ∞` in
`|arg z| ≤ π - δ`. -/
theorem hasAsymptoticExpansion_airyAi {δ : ℝ} (hδ : 0 < δ) :
    HasAsymptoticExpansion (cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π - δ})
      (fun k z ↦ (((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)) ^ k)⁻¹) (fun k ↦ (-1) ^ k * (airyU k : ℂ))
      (fun z ↦ 2 * √π * z ^ (1 / 4 : ℂ) * cexp ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)) * airyAi z) := by
  have hπ := Real.pi_pos
  -- the rays `0` and `±(π - ε)` cover the sector
  set ε := min δ (π / 2)
  have hε : 0 < ε := lt_min hδ (by positivity)
  have hε2 : ε ≤ π / 2 := min_le_right _ _
  have hθ : |π - ε| < π := abs_lt.2 ⟨by linarith, by linarith⟩
  have h₀ := hasAsymptoticExpansion_airyAi_ray (θ := 0) (by simpa) (half_pos hε)
  have h₁ := hasAsymptoticExpansion_airyAi_ray hθ (half_pos hε)
  have h₂ := hasAsymptoticExpansion_airyAi_ray (by rwa [abs_neg]) (half_pos hε)
  refine HasAsymptoticExpansion.of_isBigO fun N ↦
    (((h₀.isBigO N).sup (h₁.isBigO N)).sup (h₂.isBigO N)).mono ?_
  rw [← inf_sup_left, ← inf_sup_left, sup_principal, sup_principal]
  refine inf_le_inf_left _ (principal_mono.2 fun z (hz : |arg z| ≤ π - δ) ↦ ?_)
  have hz' := abs_le.1 (hz.trans (sub_le_sub_left (min_le_left δ (π / 2)) π))
  simp only [mem_union, mem_ofPred_eq, abs_le]
  rcases le_total (3 / 2 * arg z) (-(π / 2 - ε / 2)) with h | h
  · exact .inl (.inr ⟨by linarith, by linarith⟩)
  rcases le_total (3 / 2 * arg z) (π / 2 - ε / 2) with h' | h'
  · exact .inl (.inl ⟨by linarith, by linarith⟩)
  · exact .inr ⟨by linarith, by linarith⟩

/-- The remainder `R_N(z)` after `N` terms in the expansion of `Ai` (DLMF 9.7.18). -/
noncomputable def _root_.Nat.airyRemainderAi (N : ℕ) (z : ℂ) : ℂ :=
  airyAi z / (cexp (-((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ))) / (2 * √π * z ^ (1 / 4 : ℂ))) -
    ∑ k ∈ Finset.range N, (-1) ^ k * (airyU k : ℂ) / ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)) ^ k

/-- The defining formula for `R_N(z)`. -/
theorem _root_.Nat.airyRemainderAi_def (N : ℕ) (z : ℂ) :
    N.airyRemainderAi z =
      airyAi z / (cexp (-((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ))) / (2 * √π * z ^ (1 / 4 : ℂ))) -
        ∑ k ∈ Finset.range N, (-1) ^ k * (airyU k : ℂ) / ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)) ^ k :=
  (rfl)

/-- `Ai(z) = e^{-ζ}/(2√π z^{1/4}) (∑_{k < N} (-1)^k u_k ζ^{-k} + R_N(z))` for `z ≠ 0`
(DLMF 9.7.18). -/
theorem airyAi_eq_mul_sum_add_airyRemainderAi {z : ℂ} (hz : z ≠ 0) (N : ℕ) :
    airyAi z = cexp (-((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ))) / (2 * √π * z ^ (1 / 4 : ℂ)) *
      (∑ k ∈ Finset.range N, (-1) ^ k * (airyU k : ℂ) / ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)) ^ k +
        N.airyRemainderAi z) := by
  have hz4 : z ^ (1 / 4 : ℂ) ≠ 0 := (cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2 hz
  have hπ : (√π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  rw [Nat.airyRemainderAi_def, add_sub_cancel, mul_div_cancel₀]
  exact div_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero (mul_ne_zero two_ne_zero hπ) hz4)

/-- `R_N(z)` with the prefactor multiplied out and the sum in powers of `ζ⁻¹`. -/
private theorem airyRemainderAi_eq_mul_sub (N : ℕ) (z : ℂ) :
    N.airyRemainderAi z = 2 * √π * z ^ (1 / 4 : ℂ) * cexp ζ[z] * airyAi z -
      ∑ k ∈ Finset.range N, (-1) ^ k * (airyU k : ℂ) * ζ[z]⁻¹ ^ k := by
  simp only [Nat.airyRemainderAi_def, Complex.exp_neg, div_eq_mul_inv, inv_pow]
  congr 1
  simp only [mul_inv, inv_inv]
  ring

/-- The remainder in the expansion of `Ai` is `O(|ζ|^{-N})` as `z → ∞` in `|arg z| ≤ π - δ`. -/
theorem isBigO_airyRemainderAi {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    N.airyRemainderAi =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π - δ}]
      fun z ↦ (((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)) ^ N)⁻¹ := by
  refine ((hasAsymptoticExpansion_airyAi hδ).isBigO N).congr_left fun z ↦ ?_
  simp only [airyRemainderAi_eq_mul_sub, smul_eq_mul, inv_pow, mul_comm]

/-- **The expansion of `Ai` for large argument** (DLMF 9.7.5). Writing `ζ = (2/3) z^{3/2}`, for
every `δ > 0` and every `N`, as `z → ∞` in `|arg z| ≤ π - δ`,
`Ai(z) - e^{-ζ}/(2√π z^{1/4}) ∑_{k < N} (-1)^k u_k ζ^{-k} = O(|e^{-ζ} / z^{1/4}| |ζ|^{-N})`. -/
theorem isBigO_airyAi_sub_sum {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    (fun z : ℂ ↦ airyAi z - cexp (-((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ))) / (2 * √π * z ^ (1 / 4 : ℂ)) *
        ∑ k ∈ Finset.range N, (-1) ^ k * (airyU k : ℂ) / ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)) ^ k)
      =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π - δ}]
      fun z ↦ ‖cexp (-((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ))) / z ^ (1 / 4 : ℂ)‖ /
        ‖(2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)‖ ^ N := by
  refine (((isBigO_refl (fun z : ℂ ↦ cexp (-ζ[z]) / z ^ (1 / 4 : ℂ)) _).const_mul_left
    (2 * √π : ℂ)⁻¹).norm_right.mul (isBigO_airyRemainderAi hδ N).norm_right).congr' ?_
      (Eventually.of_forall fun z ↦ by simp only [norm_inv, norm_pow, div_eq_mul_inv])
  filter_upwards [mem_inf_of_left (eventually_ne_cobounded (0 : ℂ))] with z hz
  linear_combination -airyAi_eq_mul_sum_add_airyRemainderAi hz N

/-! ### The expansion of `Ai′` -/

/-- The remainder `S_N(z)` after `N` terms in the expansion of `Ai′` (DLMF 9.7.19). -/
noncomputable def _root_.Nat.airyRemainderAiDeriv (N : ℕ) (z : ℂ) : ℂ :=
  deriv airyAi z / (-(z ^ (1 / 4 : ℂ) * cexp (-((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ))) / (2 * √π))) -
    ∑ k ∈ Finset.range N, (-1) ^ k * (airyV k : ℂ) / ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)) ^ k

/-- The defining formula for `S_N(z)`. -/
theorem _root_.Nat.airyRemainderAiDeriv_def (N : ℕ) (z : ℂ) :
    N.airyRemainderAiDeriv z =
      deriv airyAi z /
          (-(z ^ (1 / 4 : ℂ) * cexp (-((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ))) / (2 * √π))) -
        ∑ k ∈ Finset.range N, (-1) ^ k * (airyV k : ℂ) / ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)) ^ k :=
  (rfl)

/-- `Ai′(z) = -z^{1/4} e^{-ζ}/(2√π) (∑_{k < N} (-1)^k v_k ζ^{-k} + S_N(z))` for `z ≠ 0`
(DLMF 9.7.19). -/
theorem deriv_airyAi_eq_mul_sum_add_airyRemainderAiDeriv {z : ℂ} (hz : z ≠ 0) (N : ℕ) :
    deriv airyAi z = -(z ^ (1 / 4 : ℂ) * cexp (-((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ))) / (2 * √π)) *
      (∑ k ∈ Finset.range N, (-1) ^ k * (airyV k : ℂ) / ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)) ^ k +
        N.airyRemainderAiDeriv z) := by
  have hz4 : z ^ (1 / 4 : ℂ) ≠ 0 := (cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2 hz
  have hπ : (√π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  rw [Nat.airyRemainderAiDeriv_def, add_sub_cancel, mul_div_cancel₀]
  exact neg_ne_zero.2 (div_ne_zero (mul_ne_zero hz4 (Complex.exp_ne_zero _))
    (mul_ne_zero two_ne_zero hπ))

/-- `S_N(z)` with the prefactor multiplied out and the sum in powers of `ζ⁻¹`. -/
private theorem airyRemainderAiDeriv_eq_neg_sub (N : ℕ) (z : ℂ) :
    N.airyRemainderAiDeriv z = -(2 * √π * cexp ζ[z] * deriv airyAi z / z ^ (1 / 4 : ℂ)) -
      ∑ k ∈ Finset.range N, (-1) ^ k * (airyV k : ℂ) * ζ[z]⁻¹ ^ k := by
  simp only [Nat.airyRemainderAiDeriv_def, Complex.exp_neg, div_eq_mul_inv, inv_pow]
  congr 1
  simp only [mul_inv, inv_neg, inv_inv]
  ring

/-- The derivative of the remainder on the slit plane. -/
private theorem hasDerivAt_airyRemainderAi (N : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt N.airyRemainderAi
      (2 * √π * z ^ (1 / 4 : ℂ) * cexp ζ[z] *
          (deriv airyAi z + (z ^ (1 / 2 : ℂ) + 1 / (4 * z)) * airyAi z) +
        z ^ (1 / 2 : ℂ) *
          ∑ k ∈ Finset.range N, (-1) ^ k * (airyU k : ℂ) * (k * ζ[z]⁻¹ ^ (k + 1))) z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hζ := hasDerivAt_two_thirds_mul_cpow_three_halves hz
  have hζ0 : ζ[z] ≠ 0 :=
    mul_ne_zero (by norm_num) ((cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2 hz0)
  have hP : HasDerivAt (fun z : ℂ ↦ z ^ (1 / 4 : ℂ)) (z ^ (1 / 4 : ℂ) / (4 * z)) z := by
    refine ((hasDerivAt_id z).cpow_const (c := 1 / 4) hz).congr_deriv ?_
    rw [id, cpow_sub _ _ hz0, cpow_one]
    ring
  have hsum := HasDerivAt.fun_sum (u := Finset.range N) fun k _ ↦
    ((hasDerivAt_inv_pow k hζ0).comp z hζ).const_mul ((-1) ^ k * (airyU k : ℂ))
  rw [funext (airyRemainderAi_eq_mul_sub N)]
  refine ((((hP.const_mul (2 * √π : ℂ)).fun_mul hζ.cexp).fun_mul
    (differentiable_airyAi z).hasDerivAt).fun_sub hsum).congr_deriv ?_
  have hterm (k : ℕ) : (-1) ^ k * (airyU k : ℂ) *
      (-(k : ℂ) * ζ[z]⁻¹ ^ (k + 1) * z ^ (1 / 2 : ℂ)) =
      -(z ^ (1 / 2 : ℂ) * ((-1) ^ k * (airyU k : ℂ) * (k * ζ[z]⁻¹ ^ (k + 1)))) := by
    ring
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

/-- The remainder `R_N` in the expansion of `Ai` is differentiable on the slit plane. -/
theorem differentiableAt_airyRemainderAi {z : ℂ} (hz : z ∈ slitPlane) (N : ℕ) :
    DifferentiableAt ℂ N.airyRemainderAi z :=
  (hasDerivAt_airyRemainderAi N hz).differentiableAt

/-- The remainder `S_N` in the expansion of `Ai′` is differentiable on the slit plane. -/
theorem differentiableAt_airyRemainderAiDeriv {z : ℂ} (hz : z ∈ slitPlane) (N : ℕ) :
    DifferentiableAt ℂ N.airyRemainderAiDeriv z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hζ := (hasDerivAt_two_thirds_mul_cpow_three_halves hz).differentiableAt
  have hζ0 : ζ[z] ≠ 0 :=
    mul_ne_zero (by norm_num) ((cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2 hz0)
  have hP : DifferentiableAt ℂ (fun z : ℂ ↦ z ^ (1 / 4 : ℂ)) z :=
    differentiableAt_id.cpow_const hz
  have hP0 : z ^ (1 / 4 : ℂ) ≠ 0 := (cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2 hz0
  rw [funext (airyRemainderAiDeriv_eq_neg_sub N)]
  exact (((hζ.cexp.const_mul _).fun_mul differentiable_airyAi.deriv.differentiableAt).fun_div
    hP hP0).fun_neg.fun_sub
      (.fun_sum fun k _ ↦ ((hζ.fun_inv hζ0).fun_pow k).const_mul _)

/-- The remainder in the expansion of `Ai′` through that in the expansion of `Ai` and its
derivative: `S_N = R_N + ζ⁻¹ R_N / 6 - z^{-1/2} R_N′ - (-1)^N (u_N - v_N) ζ^{-N}` on the slit
plane. -/
theorem airyRemainderAiDeriv_eq {z : ℂ} (hz : z ∈ slitPlane) (N : ℕ) :
    N.airyRemainderAiDeriv z =
      N.airyRemainderAi z + 1 / 6 * ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ))⁻¹ * N.airyRemainderAi z -
        (z ^ (1 / 2 : ℂ))⁻¹ * deriv N.airyRemainderAi z -
          (-1) ^ N * ((airyU N : ℂ) - airyV N) * ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ))⁻¹ ^ N := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hQ0 : z ^ (1 / 2 : ℂ) ≠ 0 := (cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2 hz0
  have hPP : z ^ (1 / 4 : ℂ) * z ^ (1 / 4 : ℂ) = z ^ (1 / 2 : ℂ) := by
    rw [← cpow_add _ _ hz0]
    norm_num
  have hζ : ζ[z] = 2 / 3 * (z * z ^ (1 / 2 : ℂ)) := by
    rw [show (3 / 2 : ℂ) = 1 + 1 / 2 by norm_num, cpow_add _ _ hz0, cpow_one]
  have hU : (1 + 1 / 6 * ζ[z]⁻¹) * ∑ k ∈ Finset.range N, (-1) ^ k * (airyU k : ℂ) * ζ[z]⁻¹ ^ k +
      ∑ k ∈ Finset.range N, (-1) ^ k * (airyU k : ℂ) * (k * ζ[z]⁻¹ ^ (k + 1)) =
      ∑ k ∈ Finset.range N, (-1) ^ k * (airyV k : ℂ) * ζ[z]⁻¹ ^ k -
        (-1) ^ N * ((airyU N : ℂ) - airyV N) * ζ[z]⁻¹ ^ N := by
    rw [← Nat.sum_airyU_mul_add_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hx : 1 / 6 * ζ[z]⁻¹ = (z ^ (1 / 2 : ℂ))⁻¹ * (1 / (4 * z)) := by
    rw [hζ]
    field_simp
    norm_num
  have h1 : (z ^ (1 / 2 : ℂ))⁻¹ * (2 * √π * z ^ (1 / 4 : ℂ) * cexp ζ[z]) =
      2 * √π * cexp ζ[z] / z ^ (1 / 4 : ℂ) := by
    have hP0 : z ^ (1 / 4 : ℂ) ≠ 0 := left_ne_zero_of_mul (hPP.trans_ne hQ0)
    rw [← hPP]
    generalize cexp ζ[z] = E
    field_simp
  rw [(hasDerivAt_airyRemainderAi N hz).deriv, airyRemainderAi_eq_mul_sub,
    airyRemainderAiDeriv_eq_neg_sub]
  linear_combination deriv airyAi z * h1 + hU -
    2 * √π * z ^ (1 / 4 : ℂ) * cexp ζ[z] * airyAi z * hx +
    (2 * √π * z ^ (1 / 4 : ℂ) * cexp ζ[z] * airyAi z +
      ∑ k ∈ Finset.range N, (-1) ^ k * (airyU k : ℂ) * (k * ζ[z]⁻¹ ^ (k + 1))) *
        inv_mul_cancel₀ hQ0

/-- By Ritt's theorem, the derivative of the remainder in the expansion of `Ai`, divided by
`ζ′ = z^{1/2}`, is `O(|ζ|^{-N})` as `z → ∞` in `|arg z| ≤ π - δ`. -/
theorem isBigO_inv_cpow_mul_deriv_airyRemainderAi {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    (fun z ↦ (z ^ (1 / 2 : ℂ))⁻¹ * deriv N.airyRemainderAi z)
      =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π - δ}]
      fun z ↦ (((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)) ^ N)⁻¹ := by
  -- `ζ^{-N}` is of the order of `|z|^{-3N/2}`
  have hnorm (z : ℂ) : ‖(ζ[z] ^ N)⁻¹‖ = (3 / 2) ^ N * ‖z‖ ^ (-(3 / 2 * N) : ℝ) := by
    rw [← inv_pow, norm_inv_two_thirds_mul_cpow_three_halves_pow]
  have hO : N.airyRemainderAi =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| < π - δ / 2}]
      fun z ↦ ‖z‖ ^ (-(3 / 2 * N) : ℝ) :=
    (((isBigO_airyRemainderAi (half_pos hδ) N).mono
      (inf_le_inf_left _ (principal_mono.2 (ofPred_subset_ofPred.2 fun _ ↦ le_of_lt)))).norm_right
        ).trans ((isBigO_const_mul_self ((3 / 2) ^ N) _ _).congr_left fun z ↦ (hnorm z).symm)
  have hD : DifferentiableOn ℂ N.airyRemainderAi {z | 0 < ‖z‖ ∧ |arg z| < π - δ / 2} :=
    fun z hz ↦ (differentiableAt_airyRemainderAi (mem_slitPlane_of_abs_arg_lt
      (by linarith [hz.2]) (norm_pos_iff.1 hz.1)) N).differentiableWithinAt
  have hR := isBigO_deriv_of_isBigO_sector (θ' := π - δ) (by linarith) hD hO
  have hQ : (fun z : ℂ ↦ (z ^ (1 / 2 : ℂ))⁻¹) =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π - δ}]
      fun _ ↦ (1 : ℝ) := by
    refine (((tendsto_norm_rpow_cobounded (E := ℂ) (a := -(1 / 2)) (by norm_num)).isBigO_one
      ℝ).mono inf_le_left).congr_left (fun z ↦ ?_) |>.of_norm_left
    rw [← cpow_neg, ← norm_cpow_real]
    norm_num
  refine ((hQ.mul hR).trans ?_).of_norm_right
  simp only [one_mul, hnorm]
  exact ((isBigO_norm_rpow_norm_rpow_cobounded (by linarith)).mono inf_le_left).trans
    (isBigO_self_const_mul (by positivity) _ _)

/-- The remainder in the expansion of `Ai′` is `O(|ζ|^{-N})` as `z → ∞` in `|arg z| ≤ π - δ`. -/
theorem isBigO_airyRemainderAiDeriv {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    N.airyRemainderAiDeriv =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π - δ}]
      fun z ↦ (((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)) ^ N)⁻¹ := by
  have hR := isBigO_airyRemainderAi hδ N
  have hζ : (fun z : ℂ ↦ 1 / 6 * ζ[z]⁻¹) =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π - δ}]
      fun _ ↦ (1 : ℂ) := by
    refine IsBigO.const_mul_left (((((tendsto_norm_rpow_cobounded (E := ℂ) (a := -(3 / 2))
      (by norm_num)).isBigO_one ℂ).mono inf_le_left).const_mul_left (3 / 2)).congr_left
        (fun z ↦ ?_) |>.of_norm_left) _
    simpa using (norm_inv_two_thirds_mul_cpow_three_halves_pow z 1).symm
  refine (((hR.add ((hζ.mul hR).congr_right fun z ↦ one_mul _)).sub
    (isBigO_inv_cpow_mul_deriv_airyRemainderAi hδ N)).sub
      (isBigO_const_mul_self ((-1) ^ N * ((airyU N : ℂ) - airyV N)) _ _)).congr' ?_ .rfl
  filter_upwards [mem_inf_of_left (eventually_ne_cobounded (0 : ℂ)),
    mem_inf_of_right (mem_principal_self _)] with z hz0 (hz : |arg z| ≤ π - δ)
  rw [airyRemainderAiDeriv_eq (mem_slitPlane_of_abs_arg_le hδ hz hz0), inv_pow]

/-- **The expansion of `Ai′` for large argument** (DLMF 9.7.6), as a Poincaré expansion. Writing
`ζ = (2/3) z^{3/2}`, for every `δ > 0`, `-2√π z^{-1/4} e^ζ Ai′(z) ∼ ∑ (-1)^k v_k ζ^{-k}` as `z → ∞`
in `|arg z| ≤ π - δ`. -/
theorem hasAsymptoticExpansion_deriv_airyAi {δ : ℝ} (hδ : 0 < δ) :
    HasAsymptoticExpansion (cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π - δ})
      (fun k z ↦ (((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)) ^ k)⁻¹) (fun k ↦ (-1) ^ k * (airyV k : ℂ))
      (fun z ↦ -(2 * √π * cexp ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)) * deriv airyAi z /
        z ^ (1 / 4 : ℂ))) := by
  refine HasAsymptoticExpansion.of_isBigO fun N ↦
    (isBigO_airyRemainderAiDeriv hδ N).congr_left fun z ↦ ?_
  simp only [airyRemainderAiDeriv_eq_neg_sub, smul_eq_mul, inv_pow, mul_comm]

/-- **The expansion of `Ai′` for large argument** (DLMF 9.7.6). Writing `ζ = (2/3) z^{3/2}`, for
every `δ > 0` and every `N`, as `z → ∞` in `|arg z| ≤ π - δ`,
`Ai′(z) + z^{1/4} e^{-ζ}/(2√π) ∑_{k < N} (-1)^k v_k ζ^{-k} = O(|z^{1/4} e^{-ζ}| |ζ|^{-N})`. -/
theorem isBigO_deriv_airyAi_add_sum {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    (fun z : ℂ ↦ deriv airyAi z +
        z ^ (1 / 4 : ℂ) * cexp (-((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ))) / (2 * √π) *
          ∑ k ∈ Finset.range N, (-1) ^ k * (airyV k : ℂ) / ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)) ^ k)
      =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π - δ}]
      fun z ↦ ‖z ^ (1 / 4 : ℂ) * cexp (-((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)))‖ /
        ‖(2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)‖ ^ N := by
  refine (((isBigO_refl (fun z : ℂ ↦ z ^ (1 / 4 : ℂ) * cexp (-ζ[z])) _).const_mul_left
    (-(2 * √π : ℂ)⁻¹)).norm_right.mul (isBigO_airyRemainderAiDeriv hδ N).norm_right).congr' ?_
      (Eventually.of_forall fun z ↦ by simp only [norm_inv, norm_pow, div_eq_mul_inv])
  filter_upwards [mem_inf_of_left (eventually_ne_cobounded (0 : ℂ))] with z hz
  linear_combination -deriv_airyAi_eq_mul_sum_add_airyRemainderAiDeriv hz N

/-! ### The positive axis -/

/-- **Leading behaviour of `Ai` on the positive axis** (DLMF 9.7.5 with one term): as `x → ∞`,
`Ai(x) ∼ e^{-ζ} / (2√π x^{1/4})` with `ζ = (2/3) x^{3/2}`. -/
theorem _root_.Real.isEquivalent_airyAi :
    Real.airyAi ~[atTop] fun x ↦ Real.exp (-Real.airyZeta x) / (2 * √π * x ^ (1 / 4 : ℝ)) := by
  have h := ((isBigO_airyAi_sub_sum Real.pi_pos 1).comp_tendsto
      (tendsto_ofReal_atTop_cobounded_sector le_rfl)).norm_left
  -- on the positive axis every term of the expansion is real
  have hζ (x : ℝ) (hx : 0 < x) : (2 / 3 : ℂ) * (x : ℂ) ^ (3 / 2 : ℂ) = Real.airyZeta x :=
    (Real.ofReal_airyZeta hx.le).symm
  have hq (x : ℝ) (hx : 0 < x) : (x : ℂ) ^ (1 / 4 : ℂ) = ((x ^ (1 / 4 : ℝ) : ℝ) : ℂ) := by
    rw [ofReal_cpow hx.le]
    norm_num
  have h1 : (fun x ↦ Real.airyAi x - Real.exp (-Real.airyZeta x) / (2 * √π * x ^ (1 / 4 : ℝ)))
      =O[atTop] fun x ↦ Real.exp (-Real.airyZeta x) / x ^ (1 / 4 : ℝ) / Real.airyZeta x := by
    refine (h.congr' ?_ ?_).of_norm_left
    · filter_upwards [eventually_gt_atTop 0] with x hx
      simp only [Function.comp_apply, Finset.sum_range_one, pow_zero, airyU_zero, hζ x hx, hq x hx]
      rw [← Real.ofReal_real_airyAi, ← norm_real]
      congr 1
      push_cast
      ring
    · filter_upwards [eventually_gt_atTop 0] with x hx
      simp only [Function.comp_apply, hζ x hx, hq x hx, pow_one, ← ofReal_neg, ← ofReal_exp,
        ← ofReal_div, norm_real, Real.norm_eq_abs]
      rw [abs_of_pos (Real.airyZeta_pos hx), abs_of_pos (by positivity)]
  have h2 : (fun x ↦ Real.exp (-Real.airyZeta x) / x ^ (1 / 4 : ℝ) / Real.airyZeta x) =o[atTop]
      fun x ↦ Real.exp (-Real.airyZeta x) / (2 * √π * x ^ (1 / 4 : ℝ)) := by
    have hπ : √π ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
    have ht : Tendsto (fun x ↦ 2 * √π * (Real.airyZeta x)⁻¹) atTop (𝓝 0) := by
      simpa using Real.tendsto_airyZeta_atTop.inv_tendsto_atTop.const_mul (2 * √π)
    refine ((isBigO_refl (fun x ↦ Real.exp (-Real.airyZeta x) / (2 * √π * x ^ (1 / 4 : ℝ)))
      atTop).mul_isLittleO ((isLittleO_one_iff ℝ).2 ht)).congr' (Eventually.of_forall fun x ↦ ?_)
      (Eventually.of_forall fun x ↦ mul_one _)
    field_simp
  exact (h1.trans_isLittleO h2).isEquivalent

end TauCeti
