/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.WeakForm.PrincipalPart

/-!
# Laurent parity of weak forms at irregular cusps

Let `f` be a weak form of weight `k` on `Γ ≤ SL(2, ℤ)` and let `g ∈ SL(2, ℤ)` represent a cusp
at which `Γ` contains the conjugate `g (-Tʰ) g⁻¹` of a negative translation. Writing
`-Tʰ = (-1) · Tʰ`, the central element acts in weight `k` by `(-1)ᵏ`, so
`F = f ∣[k] g` satisfies `F (τ + h) = (-1)ᵏ F τ` and has period `2h`. These translation laws
need only slash invariance and live in `Cusps.Basic`
(`TauCeti.slash_vadd_eq_of_conj_neg_T_pow_mem` and
`TauCeti.periodic_slash_comp_ofComplex_two_mul_of_conj_neg_T_pow_mem`). For `0 < h`, translation
by `h` sends the parameter `exp (2 π i τ / 2h)` to its negative. Consequently the Laurent
coefficient `aₙ` of `F` vanishes unless `n ≡ k` modulo `2`, negative `n` included. The parity
statement also covers the degenerate case `h = 0`, where `-1 ∈ Γ` and the period-zero Laurent
expansion is constant.

Changing a cusp representative by a left factor in `Γ` leaves the principal part unchanged.
At any period of `f ∣[k] g`, replacing `g` by `-g` scales it by `(-1)ᵏ`. At any positive period
`p`, replacing `g` by `g Tʲ` twists it by the phase `𝕢 p j`. These general transport laws live
in `WeakForm.PrincipalPart`. For holomorphic modular forms, the full strict-width power series
transport under `g Tʲ` is `ModularForm.qExpansionAt_mul_T_zpow`.

If `Γ` contains `g Tʰ g⁻¹`, the translate has period `h` in any weight
(`TauCeti.periodic_slash_comp_ofComplex_of_conj_T_pow_mem`). Its expansion at
period `2h` is a series in `q²`, so all odd Laurent coefficients vanish. The results provide
the parity input for studying weakly holomorphic forms at irregular cusps without imposing a
finite-index hypothesis.

## Main results

* `TauCeti.IsWeakForm.meromorphicAt_cuspFunction_slash_two_mul`: the cusp function at period
  `2h` is meromorphic at `0`.
* `TauCeti.IsWeakForm.laurentQExpansion_coeff_slash_eq_zero`: Laurent coefficients of the wrong
  parity vanish.
* `TauCeti.IsWeakForm.principalPart_slash_mul_left`,
  `TauCeti.IsWeakForm.principalPart_slash_neg`, and
  `TauCeti.IsWeakForm.principalPart_slash_mul_T_zpow`: change of representative.
* `TauCeti.IsWeakForm.laurentQExpansion_coeff_slash_eq_zero_of_conj_T_pow_mem`: in any weight,
  odd Laurent coefficients at the doubled period of a positive translation vanish.

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, §3.2, p. 74: at an irregular
  cusp `f (τ + h) = -f (τ)` in odd weight, so `f` has period `2h`.
-/

public noncomputable section

open Filter Function UpperHalfPlane ModularForm Matrix.SpecialLinearGroup
open scoped MatrixGroups Manifold Pointwise

namespace TauCeti

open TauCeti.UpperHalfPlane

variable {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {f : ℍ → ℂ} {g : SL(2, ℤ)} {h : ℕ}

namespace IsWeakForm

/-- If `Γ` contains `g (-Tʰ) g⁻¹`, the cusp function of `f ∣[k] g` at period `2h` is meromorphic
at `0`. No finiteness of the index is needed. -/
theorem meromorphicAt_cuspFunction_slash_two_mul (hf : IsWeakForm Γ k f)
    (hΓ : g * -(ModularGroup.T ^ h) * g⁻¹ ∈ Γ) :
    MeromorphicAt (cuspFunction (2 * (h : ℝ)) (f ∣[k] g)) 0 :=
  (hf.slash g).meromorphicAt_cuspFunction
    (periodic_slash_comp_ofComplex_two_mul_of_conj_neg_T_pow_mem hf.slash_eq hΓ)

/-! ### Parity of Laurent coefficients -/

/-- At a cusp where `Γ` contains `g (-Tʰ) g⁻¹`, the coefficients of the period-`2h` Laurent
expansion satisfy `(-1)ⁿ aₙ = (-1)ᵏ aₙ`. For `0 < h` its parameter is
`exp (2 π i τ / 2h)`; for `h = 0` the constant-series convention is used. -/
theorem neg_one_zpow_mul_laurentQExpansion_coeff_slash (hf : IsWeakForm Γ k f)
    (hΓ : g * -(ModularGroup.T ^ h) * g⁻¹ ∈ Γ) (n : ℤ) :
    (-1 : ℂ) ^ n * (laurentQExpansion (2 * (h : ℝ)) (f ∣[k] g)).coeff n =
      (-1 : ℂ) ^ k * (laurentQExpansion (2 * (h : ℝ)) (f ∣[k] g)).coeff n := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · have hneg : (-1 : SL(2, ℤ)) ∈ Γ := by simpa using hΓ
    rw [Nat.cast_zero, mul_zero, laurentQExpansion_of_nonpos le_rfl]
    rcases Int.even_or_odd k with hk | hk
    · rcases eq_or_ne n 0 with rfl | hn
      · simp [hk.neg_one_zpow]
      · simp [hk.neg_one_zpow, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hn]
    · rw [hf.eq_zero_of_neg_one_mem hneg hk]
      simp
  have hv := laurentQExpansion_vadd (by positivity)
    (periodic_slash_comp_ofComplex_two_mul_of_conj_neg_T_pow_mem hf.slash_eq hΓ)
    (hf.meromorphicAt_cuspFunction_slash_two_mul hΓ) (h : ℝ)
  have hfun : (fun τ : ℍ ↦ (f ∣[k] g) ((h : ℝ) +ᵥ τ)) =
      (-1 : ℂ) ^ k • (f ∣[k] g) := by
    funext τ
    simpa only [Pi.smul_apply, smul_eq_mul] using
      slash_vadd_eq_of_conj_neg_T_pow_mem hf.slash_eq hΓ τ
  have hq : Periodic.qParam (2 * (h : ℝ)) (h : ℝ) = -1 := by
    simpa [Periodic.qParam] using
      Periodic.qParam_add_half_period (h := (h : ℝ)) (by exact_mod_cast hh.ne') (0 : ℂ)
  have hu : Units.mk0 (Periodic.qParam (2 * (h : ℝ)) (h : ℝ))
      (Periodic.qParam_ne_zero _) = -1 :=
    Units.ext (by rw [Units.val_mk0, hq, Units.val_neg, Units.val_one])
  rw [hfun, laurentQExpansion_smul (hf.meromorphicAt_cuspFunction_slash_two_mul hΓ), hu] at hv
  have H := congrArg (fun x ↦ HahnSeries.coeff x n) hv.symm
  simpa only [TauCeti.LaurentSeries.coeff_rescale, HahnSeries.coeff_smul, smul_eq_mul,
    Units.val_zpow_eq_zpow_val, Units.val_neg, Units.val_one] using H

/-- **Fourier parity at the cusp.** At a cusp where `Γ` contains `g (-Tʰ) g⁻¹`, the coefficient
`aₙ` of the period-`2h` Laurent expansion of `f ∣[k] g` vanishes unless `n ≡ k` modulo `2`.
For `0 < h` the parameter is `exp (2 π i τ / 2h)`; for `h = 0` the constant-series convention
is used. This includes the inclusive principal part, `n ≤ 0`. -/
theorem laurentQExpansion_coeff_slash_eq_zero (hf : IsWeakForm Γ k f)
    (hΓ : g * -(ModularGroup.T ^ h) * g⁻¹ ∈ Γ) {n : ℤ} (hn : ¬(Even n ↔ Even k)) :
    (laurentQExpansion (2 * (h : ℝ)) (f ∣[k] g)).coeff n = 0 := by
  refine (mul_eq_mul_right_iff.mp
    (hf.neg_one_zpow_mul_laurentQExpansion_coeff_slash hΓ n)).resolve_left fun he ↦ hn ?_
  rw [neg_one_zpow_eq_ite, neg_one_zpow_eq_ite] at he
  split_ifs at he with h₁ h₂ h₂ <;> norm_num at he <;> tauto

/-! ### Positive translations in any weight -/

/-- If `Γ` contains `g Tʰ g⁻¹`, every odd Laurent coefficient of a weak form at `g`,
read at the doubled period `2h`, vanishes, in any weight. At `h = 0` this follows from
the constant-series convention. -/
theorem laurentQExpansion_coeff_slash_eq_zero_of_conj_T_pow_mem
    (hf : IsWeakForm Γ k f) (hΓ : g * ModularGroup.T ^ h * g⁻¹ ∈ Γ)
    {n : ℤ} (hn : ¬ Even n) :
    (laurentQExpansion (2 * (h : ℝ)) (f ∣[k] g)).coeff n = 0 := by
  have hper := periodic_slash_comp_ofComplex_of_conj_T_pow_mem hf.slash_eq hΓ
  have hexp := laurentQExpansion_pnat_mul hper
    ((hf.slash g).meromorphicAt_cuspFunction hper) (2 : ℕ+)
  norm_num only [PNat.val_ofNat, Nat.cast_ofNat] at hexp
  rw [hexp]
  exact _root_.LaurentSeries.coeff_expand_of_not_dvd (2 : ℕ+) _
    (by simpa only [PNat.val_ofNat, Nat.cast_ofNat, even_iff_two_dvd] using hn)

end IsWeakForm

end TauCeti
