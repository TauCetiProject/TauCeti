/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.WeakForm.PrincipalPart
public import TauCeti.NumberTheory.ModularForms.ArithmeticSubgroups
public import TauCeti.Algebra.Ring.Parity
import TauCeti.NumberTheory.ModularForms.QExpansion.Affine
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
import TauCeti.Analysis.Complex.Periodic.Basic

/-!
# Laurent parity of weak forms at irregular cusps

Let `f` be a weak form of weight `k` on `Γ ≤ SL(2, ℤ)` and let `g ∈ SL(2, ℤ)` represent a cusp
at which `Γ` contains the conjugate `g (-Tʰ) g⁻¹` of a negative translation. Writing
`-Tʰ = (-1) · Tʰ`, the central element acts in weight `k` by `(-1)ᵏ`, so
`F = f ∣[k] g` satisfies `F (τ + h) = (-1)ᵏ F τ` and has period `2h`. For `0 < h`, translation
by `h` sends the parameter `exp (2 π i τ / 2h)` to its negative. Consequently the Laurent
coefficient `aₙ` of `F` vanishes unless `n ≡ k` modulo `2`, negative `n` included. The parity
statement also covers the degenerate case `h = 0`, where `-1 ∈ Γ` and the period-zero Laurent
expansion is constant.

Changing a cusp representative by a left factor in `Γ` leaves the principal part unchanged.
At any period of `f ∣[k] g`, replacing `g` by `-g` scales it by `(-1)ᵏ`. At any positive period
`p`, replacing `g` by `g Tʲ` twists it by the phase `𝕢 p j`. These transport laws need only the
stated periodicity, not the irregular-cusp hypothesis.

In even weight, adjoining `-1` turns membership of `g Tʰ g⁻¹` into membership of
`g (-Tʰ) g⁻¹`. Thus all odd Laurent coefficients at doubled width vanish. Together with the
representative transport, this supplies the parity and root-of-unity substitution required for
the cusp expansions of `TauCetiRoadmap/NoncongruenceModularForms/README.md` §7.2.

## Main results

* `TauCeti.IsWeakForm.slash_vadd_eq_of_conj_neg_T_pow_mem`: `F (h + τ) = (-1)ᵏ F τ`.
* `TauCeti.IsWeakForm.laurentQExpansion_coeff_slash_eq_zero`: Laurent coefficients of the wrong
  parity vanish.
* `TauCeti.IsWeakForm.principalPart_slash_mul_left`,
  `TauCeti.IsWeakForm.principalPart_slash_neg`, and
  `TauCeti.IsWeakForm.principalPart_slash_mul_T_zpow`: change of representative.
* `TauCeti.IsWeakForm.laurentQExpansion_coeff_slash_eq_zero_of_even`: in even weight, odd
  Laurent coefficients at the doubled width vanish.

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

/-- **Central action and translation.** If `Γ` contains `g (-Tʰ) g⁻¹`, then the translate
`F = f ∣[k] g` of a weak form satisfies `F (h + τ) = (-1)ᵏ F τ`. -/
theorem slash_vadd_eq_of_conj_neg_T_pow_mem (hf : IsWeakForm Γ k f)
    (hΓ : g * -(ModularGroup.T ^ h) * g⁻¹ ∈ Γ) (τ : ℍ) :
    (f ∣[k] g) ((h : ℝ) +ᵥ τ) = (-1 : ℂ) ^ k * (f ∣[k] g) τ := by
  have hs : (f ∣[k] g) ∣[k] (-(ModularGroup.T ^ h)) = f ∣[k] g := by
    rw [← SlashAction.slash_mul, ← inv_mul_cancel_right (g * -(ModularGroup.T ^ h)) g,
      SlashAction.slash_mul, hf.slash_eq _ hΓ]
  have ht := congrFun hs τ
  rw [ModularForm.SL_slash_neg, Pi.smul_apply, smul_eq_mul, ← zpow_natCast,
    ModularForm.slash_T_zpow_apply, Int.cast_natCast] at ht
  calc (f ∣[k] g) ((h : ℝ) +ᵥ τ)
      = (-1 : ℂ) ^ k * ((-1 : ℂ) ^ k * (f ∣[k] g) ((h : ℝ) +ᵥ τ)) := by
        rw [← mul_assoc, TauCeti.neg_one_zpow_mul_neg_one_zpow, one_mul]
    _ = (-1 : ℂ) ^ k * (f ∣[k] g) τ := by rw [ht]

/-- If `Γ` contains `g (-Tʰ) g⁻¹`, the translate `f ∣[k] g` has period `2h`. -/
theorem periodic_slash_two_mul (hf : IsWeakForm Γ k f)
    (hΓ : g * -(ModularGroup.T ^ h) * g⁻¹ ∈ Γ) :
    Periodic ((f ∣[k] g) ∘ ofComplex) ((2 * (h : ℝ) : ℝ) : ℂ) := by
  rw [TauCeti.UpperHalfPlane.periodic_comp_ofComplex_iff]
  intro τ
  rw [two_mul, add_vadd, hf.slash_vadd_eq_of_conj_neg_T_pow_mem hΓ,
    hf.slash_vadd_eq_of_conj_neg_T_pow_mem hΓ, ← mul_assoc,
    TauCeti.neg_one_zpow_mul_neg_one_zpow, one_mul]

/-- If `Γ` contains `g (-Tʰ) g⁻¹`, the cusp function of `f ∣[k] g` at period `2h` is meromorphic
at `0`. No finiteness of the index is needed. -/
theorem meromorphicAt_cuspFunction_slash_two_mul (hf : IsWeakForm Γ k f)
    (hΓ : g * -(ModularGroup.T ^ h) * g⁻¹ ∈ Γ) :
    MeromorphicAt (cuspFunction (2 * (h : ℝ)) (f ∣[k] g)) 0 :=
  (hf.slash g).meromorphicAt_cuspFunction (hf.periodic_slash_two_mul hΓ)

/-! ### Parity of Laurent coefficients -/

/-- At a cusp where `Γ` contains `g (-Tʰ) g⁻¹`, the Laurent coefficients of `f ∣[k] g` in
`exp (2 π i τ / 2h)` satisfy `(-1)ⁿ aₙ = (-1)ᵏ aₙ`. -/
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
  have hv := laurentQExpansion_vadd (by positivity) (hf.periodic_slash_two_mul hΓ)
    (hf.meromorphicAt_cuspFunction_slash_two_mul hΓ) (h : ℝ)
  have hfun : (fun τ : ℍ ↦ (f ∣[k] g) ((h : ℝ) +ᵥ τ)) =
      (-1 : ℂ) ^ k • (f ∣[k] g) := by
    funext τ
    simpa only [Pi.smul_apply, smul_eq_mul] using
      hf.slash_vadd_eq_of_conj_neg_T_pow_mem hΓ τ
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

/-- **Fourier parity at the cusp.** At a cusp where `Γ` contains `g (-Tʰ) g⁻¹`, the Laurent
coefficient `aₙ` of `f ∣[k] g` in `exp (2 π i τ / 2h)` vanishes unless `n ≡ k` modulo `2`. This
includes the principal part, `n < 0`. -/
theorem laurentQExpansion_coeff_slash_eq_zero (hf : IsWeakForm Γ k f)
    (hΓ : g * -(ModularGroup.T ^ h) * g⁻¹ ∈ Γ) {n : ℤ} (hn : ¬(Even n ↔ Even k)) :
    (laurentQExpansion (2 * (h : ℝ)) (f ∣[k] g)).coeff n = 0 := by
  have H := hf.neg_one_zpow_mul_laurentQExpansion_coeff_slash hΓ n
  rcases Int.even_or_odd n with hn' | hn' <;> rcases Int.even_or_odd k with hk | hk
  · exact absurd ⟨fun _ ↦ hk, fun _ ↦ hn'⟩ hn
  · rw [hn'.neg_one_zpow, hk.neg_one_zpow] at H
    linear_combination H / 2
  · rw [hn'.neg_one_zpow, hk.neg_one_zpow] at H
    linear_combination -H / 2
  · exact absurd ⟨fun he ↦ absurd he (Int.not_even_iff_odd.mpr hn'),
      fun he ↦ absurd he (Int.not_even_iff_odd.mpr hk)⟩ hn

/-! ### Change of cusp representative -/

/-- The principal part does not see a left factor from `Γ`. -/
theorem principalPart_slash_mul_left (hf : IsWeakForm Γ k f) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ)
    (p : ℝ) : principalPart p (f ∣[k] (γ * g)) = principalPart p (f ∣[k] g) := by
  rw [SlashAction.slash_mul, hf.slash_eq γ hγ]

/-- At any period of `f ∣[k] g`, replacing `g` by `-g` multiplies the principal part by
`(-1)ᵏ`. -/
theorem principalPart_slash_neg (hf : IsWeakForm Γ k f) {p : ℝ}
    (hper : Periodic ((f ∣[k] g) ∘ ofComplex) p) :
    principalPart p (f ∣[k] (-g)) = (-1 : ℂ) ^ k • principalPart p (f ∣[k] g) := by
  ext n
  rw [ModularForm.SL_slash_neg, principalPart_apply,
    laurentQExpansion_smul ((hf.slash g).meromorphicAt_cuspFunction hper),
    HahnSeries.coeff_smul, smul_apply, principalPart_apply]

/-- At any positive period `p` of `f ∣[k] g`, replacing `g` by `g Tʲ` twists the principal
part by `𝕢 p j`. -/
theorem principalPart_slash_mul_T_zpow (hf : IsWeakForm Γ k f) {p : ℝ} (hp : 0 < p)
    (hper : Periodic ((f ∣[k] g) ∘ ofComplex) p) (j : ℤ) :
    principalPart p (f ∣[k] (g * ModularGroup.T ^ j)) =
      principalTwist (Units.mk0 (Periodic.qParam p (j : ℝ)) (Periodic.qParam_ne_zero _))
        (principalPart p (f ∣[k] g)) := by
  apply principalPart_eq_principalTwist_of_laurentQExpansion_eq_rescale
  have hfun : f ∣[k] (g * ModularGroup.T ^ j) = fun τ ↦ (f ∣[k] g) ((j : ℝ) +ᵥ τ) := by
    funext τ
    rw [SlashAction.slash_mul, ModularForm.slash_T_zpow_apply]
  rw [hfun]
  exact laurentQExpansion_vadd hp hper ((hf.slash g).meromorphicAt_cuspFunction hper) j

/-! ### Adjoining `-1` in even weight -/

/-- **Even weight.** If `Γ` contains `g Tʰ g⁻¹`, every odd Laurent coefficient of an
even-weight weak form at `g`, read at the doubled width `2h`, vanishes. -/
theorem laurentQExpansion_coeff_slash_eq_zero_of_even (hf : IsWeakForm Γ k f) (hk : Even k)
    (hΓ : g * ModularGroup.T ^ h * g⁻¹ ∈ Γ) {n : ℤ} (hn : ¬ Even n) :
    (laurentQExpansion (2 * (h : ℝ)) (f ∣[k] g)).coeff n = 0 :=
  (hf.adjoinNegOne hk).laurentQExpansion_coeff_slash_eq_zero
    (conj_neg_T_pow_mem_adjoinNegOne hΓ) (fun he ↦ hn (he.mpr hk))

end IsWeakForm

end TauCeti
