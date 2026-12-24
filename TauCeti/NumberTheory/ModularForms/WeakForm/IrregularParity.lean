/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.WeakForm.PrincipalPart
public import TauCeti.LinearAlgebra.Eigenspace.Involution
public import TauCeti.RingTheory.LaurentSeries.Rescale
import TauCeti.NumberTheory.ModularForms.QExpansion.Affine
import TauCeti.NumberTheory.ModularForms.QExpansion.Growth
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
import TauCeti.Analysis.Complex.Periodic.Basic

/-!
# Parity of principal parts of weak forms at irregular cusps

Let `f` be a weak form of weight `k` on `Γ ≤ SL(2, ℤ)` and let `g ∈ SL(2, ℤ)` represent a cusp
at which `Γ` contains the conjugate `g (-Tʰ) g⁻¹` of a negative translation. This is the
situation at an irregular cusp, with `h` the projective width, and at every cusp of a group
containing `-1`. The degenerate case `h = 0` says `-1 ∈ Γ`; there the period `2h` is `0`, the
expansion is a constant, and the statements below still hold. Writing `-Tʰ = (-1) · Tʰ`, the
central element acts in weight `k` by `(-1)ᵏ` and `Tʰ` acts by translation, so
`F = f ∣[k] g` satisfies `F (τ + h) = (-1)ᵏ F τ`. In the parameter
`q = exp (2 π i τ / 2h)` the translation by `h` is `q ↦ -q`, so the Laurent coefficient `aₙ` of
`F` vanishes unless `n ≡ k` modulo `2`, negative `n` included.

On principal parts, `q ↦ -q` is the involution `principalSign`, which multiplies the coefficient
of `q⁻ⁿ` by `(-1)ⁿ`. The principal part of `F` lies in its `(-1)ᵏ`-eigenspace, so the eigenspace
projection `½ (1 + (-1)ᵏ σ)` (`Module.End.eigenProjOfInvolutive`) fixes it and the opposite
projection kills it. On the space of weak forms, the principal map at the doubled width has range
in that eigenspace; composing it with the opposite projection gives zero, and composing it with the
projection itself does not change its kernel.

The hypothesis and the conclusion depend only on the cusp: the condition
`g (-Tʰ) g⁻¹ ∈ Γ` is unchanged when `g` is replaced by `γ g` with `γ ∈ Γ`, by `-g`, or by `g Tʲ`.
The principal part is unchanged under `γ g`, is multiplied by `(-1)ᵏ` under `-g`, and is twisted
by the phase `𝕢 (2h) j` under `g Tʲ` (`principalTwist`). Twists commute with `principalSign`, so
the parity projections commute with every change of representative.

In even weight a weak form on `Γ` is one on `±Γ` (`TauCeti.IsWeakForm.adjoinNegOne`), and `±Γ`
contains `g (-Tʰ) g⁻¹` as soon as `Γ` contains `g Tʰ g⁻¹`. So at every cusp of width `h`,
the expansion in `exp (2 π i τ / 2h)` of an even-weight weak form has only even exponents.

## Main definitions

* `TauCeti.UpperHalfPlane.principalTwist`: multiplying the coefficient of `q⁻ⁿ` by `u⁻ⁿ`.
* `TauCeti.UpperHalfPlane.principalSign`: the involution `q ↦ -q` of principal parts.

## Main results

* `TauCeti.UpperHalfPlane.principalPart_eq_principalTwist_of_laurentQExpansion_eq_rescale`:
  a rescaled Laurent expansion has twisted principal part.
* `TauCeti.IsWeakForm.slash_vadd_eq_of_conj_neg_T_pow_mem`: `F (h + τ) = (-1)ᵏ F τ`.
* `TauCeti.IsWeakForm.laurentQExpansion_coeff_slash_eq_zero`: Laurent coefficients of the wrong
  parity vanish.
* `TauCeti.IsWeakForm.principalPart_slash_mem_eigenspace`,
  `TauCeti.IsWeakForm.eigenProj_principalPart_slash`,
  `TauCeti.IsWeakForm.eigenProj_neg_principalPart_slash`: the principal part lies in the
  `(-1)ᵏ`-eigenspace of `principalSign`.
* `TauCeti.range_principalMap_le_eigenspace_of_neg_T_pow_mem`,
  `TauCeti.eigenProj_neg_comp_principalMap_of_neg_T_pow_mem`,
  `TauCeti.ker_eigenProj_comp_principalMap_of_neg_T_pow_mem`: range and kernel of the principal
  map on weak forms.
* `TauCeti.conj_neg_T_pow_mem_mul_left_iff`, `TauCeti.conj_neg_T_pow_mem_neg_iff`,
  `TauCeti.conj_neg_T_pow_mem_mul_T_zpow_iff`: the hypothesis depends only on the cusp.
* `TauCeti.IsWeakForm.principalPart_slash_mul_left`, `TauCeti.IsWeakForm.principalPart_slash_neg`,
  `TauCeti.IsWeakForm.principalPart_slash_mul_T_zpow`,
  `TauCeti.IsWeakForm.eigenProj_principalPart_slash_mul_T_zpow`: change of representative.
* `TauCeti.IsWeakForm.principalPart_slash_mem_eigenspace_one_of_even`: in even weight, the
  doubled-width principal part at a cusp of width `h` is even.

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, §3.2, p. 74: at an irregular
  cusp `f (τ + h) = -f (τ)` in odd weight, so `f` has period `2h`.
-/

public noncomputable section

open Filter Function UpperHalfPlane ModularForm Matrix.SpecialLinearGroup
open scoped MatrixGroups Manifold Pointwise

namespace TauCeti.UpperHalfPlane

/-! ### Twists and the sign involution of principal parts -/

/-- The twist of principal parts by a unit `u`: the coefficient of `q⁻ⁿ` is multiplied by `u⁻ⁿ`.
It is the effect on principal parts of rescaling a Laurent series by `u`. -/
def principalTwist (u : ℂˣ) : Module.End ℂ (ℕ →₀ ℂ) where
  toFun p := Finsupp.onFinset p.support (fun n ↦ ((u ^ (-(n : ℤ)) : ℂˣ) : ℂ) * p n)
    fun n hn ↦ Finsupp.mem_support_iff.mpr fun h ↦ hn (by rw [h, mul_zero])
  map_add' p q := by
    ext n
    simp [mul_add]
  map_smul' c p := by
    ext n
    simp only [Finsupp.onFinset_apply, smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

@[simp]
theorem principalTwist_apply (u : ℂˣ) (p : ℕ →₀ ℂ) (n : ℕ) :
    principalTwist u p n = ((u ^ (-(n : ℤ)) : ℂˣ) : ℂ) * p n := by
  simp only [principalTwist, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.onFinset_apply]

/-- Twists compose multiplicatively. -/
theorem principalTwist_mul (u v : ℂˣ) (p : ℕ →₀ ℂ) :
    principalTwist u (principalTwist v p) = principalTwist (u * v) p := by
  ext n
  simp only [principalTwist_apply, mul_zpow, Units.val_mul]
  ring

/-- Twists commute. -/
theorem principalTwist_comm (u v : ℂˣ) (p : ℕ →₀ ℂ) :
    principalTwist u (principalTwist v p) = principalTwist v (principalTwist u p) := by
  rw [principalTwist_mul, principalTwist_mul, mul_comm]

/-- The sign involution `q ↦ -q` of principal parts: the twist by `-1`. -/
def principalSign : Module.End ℂ (ℕ →₀ ℂ) :=
  principalTwist (-1)

/-- The twist by `-1` is `principalSign`. -/
theorem principalTwist_neg_one : principalTwist (-1) = principalSign :=
  (rfl)

@[simp]
theorem principalSign_apply (p : ℕ →₀ ℂ) (n : ℕ) :
    principalSign p n = (-1 : ℂ) ^ n * p n := by
  rw [principalSign, principalTwist_apply, zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val,
    Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, ← inv_pow, inv_neg_one]

theorem principalSign_involutive : Involutive principalSign := fun p ↦ by
  ext n
  rw [principalSign_apply, principalSign_apply, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg,
    one_pow, one_mul]

/-- `(-1)ᵏ` squares to `1`. -/
theorem neg_one_zpow_mul_self (k : ℤ) : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
  rw [← mul_zpow, neg_one_mul, neg_neg, one_zpow]

theorem neg_neg_one_zpow_mul_self (k : ℤ) : -(-1 : ℂ) ^ k * -(-1 : ℂ) ^ k = 1 := by
  rw [neg_mul_neg, neg_one_zpow_mul_self]

/-- The parity projections commute with every twist. -/
theorem eigenProjOfInvolutive_principalTwist {μ : ℂ} (hμ : μ * μ = 1) (u : ℂˣ) (p : ℕ →₀ ℂ) :
    (Module.End.eigenProjOfInvolutive principalSign_involutive hμ (principalTwist u p) :
      ℕ →₀ ℂ) =
      principalTwist u (Module.End.eigenProjOfInvolutive principalSign_involutive hμ p) := by
  rw [Module.End.coe_eigenProjOfInvolutive_apply, Module.End.coe_eigenProjOfInvolutive_apply,
    map_smul, map_add, map_smul, principalSign, principalTwist_comm]

/-! ### Principal parts of rescaled Laurent expansions -/

/-- If the Laurent expansion of `G` is that of `F` rescaled by `u`, the principal part of `G` is
the twist of that of `F` by `u`. -/
theorem principalPart_eq_principalTwist_of_laurentQExpansion_eq_rescale {h : ℝ} {F G : ℍ → ℂ}
    {u : ℂˣ}
    (hG : laurentQExpansion h G = TauCeti.LaurentSeries.rescale u (laurentQExpansion h F)) :
    principalPart h G = principalTwist u (principalPart h F) := by
  ext n
  rw [principalPart_apply, hG, TauCeti.LaurentSeries.coeff_rescale, principalTwist_apply,
    principalPart_apply]

/-- Translation by half a period is `q ↦ -q`: `𝕢 (2h) h = -1`. -/
theorem qParam_two_mul_self {h : ℝ} (hh : h ≠ 0) : Periodic.qParam (2 * h) h = -1 := by
  have H := TauCeti.Periodic.qParam_add_half (h := 2 * h) (mul_ne_zero two_ne_zero hh) 0
  have h2 : (0 : ℂ) + ((2 * h : ℝ) : ℂ) / 2 = (h : ℂ) := by push_cast; ring
  rw [h2] at H
  rw [H, Periodic.qParam, mul_zero, zero_div, Complex.exp_zero]

/-- If `F (h + τ) = c F τ` and `F` has period `2h`, then rescaling the Laurent expansion of `F` at
period `2h` by `-1` multiplies it by `c`. -/
theorem laurentQExpansion_rescale_neg_one_eq_smul {h : ℝ} (hh : 0 < h) {F : ℍ → ℂ} {c : ℂ}
    (hper : Periodic (F ∘ ofComplex) ((2 * h : ℝ) : ℂ))
    (hF : MeromorphicAt (cuspFunction (2 * h) F) 0)
    (hshift : ∀ τ, F (h +ᵥ τ) = c * F τ) :
    TauCeti.LaurentSeries.rescale (-1) (laurentQExpansion (2 * h) F) =
      c • laurentQExpansion (2 * h) F := by
  have hv := laurentQExpansion_vadd (by positivity) hper hF h
  have hfun : (fun τ ↦ F (h +ᵥ τ)) = c • F := funext fun τ ↦ by
    rw [hshift, Pi.smul_apply, smul_eq_mul]
  have hu : Units.mk0 (Periodic.qParam (2 * h) h) (Periodic.qParam_ne_zero _) = -1 :=
    Units.ext (by rw [Units.val_mk0, qParam_two_mul_self hh.ne', Units.val_neg, Units.val_one])
  rw [hfun, laurentQExpansion_smul hF, hu] at hv
  exact hv.symm

/-- Under `F (h + τ) = c F τ`, the Laurent coefficient `aₙ` at period `2h` satisfies
`(-1)ⁿ aₙ = c aₙ`. -/
theorem neg_one_zpow_mul_laurentQExpansion_coeff {h : ℝ} (hh : 0 < h) {F : ℍ → ℂ} {c : ℂ}
    (hper : Periodic (F ∘ ofComplex) ((2 * h : ℝ) : ℂ))
    (hF : MeromorphicAt (cuspFunction (2 * h) F) 0)
    (hshift : ∀ τ, F (h +ᵥ τ) = c * F τ) (n : ℤ) :
    (-1 : ℂ) ^ n * (laurentQExpansion (2 * h) F).coeff n =
      c * (laurentQExpansion (2 * h) F).coeff n := by
  have H := congrArg (fun x ↦ HahnSeries.coeff x n)
    (laurentQExpansion_rescale_neg_one_eq_smul hh hper hF hshift)
  simp only [TauCeti.LaurentSeries.coeff_rescale, HahnSeries.coeff_smul, smul_eq_mul,
    Units.val_zpow_eq_zpow_val, Units.val_neg, Units.val_one] at H
  exact H

end TauCeti.UpperHalfPlane

namespace TauCeti

open TauCeti.UpperHalfPlane

variable {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {f : ℍ → ℂ} {g : SL(2, ℤ)} {h : ℕ}

/-! ### The hypothesis depends only on the cusp -/

/-- Replacing `g` by `γ g` with `γ ∈ Γ` does not change whether `Γ` contains `g (-Tʰ) g⁻¹`. -/
theorem conj_neg_T_pow_mem_mul_left_iff {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) :
    γ * g * -(ModularGroup.T ^ h) * (γ * g)⁻¹ ∈ Γ ↔ g * -(ModularGroup.T ^ h) * g⁻¹ ∈ Γ := by
  have he : γ * g * -(ModularGroup.T ^ h) * (γ * g)⁻¹ =
      γ * (g * -(ModularGroup.T ^ h) * g⁻¹) * γ⁻¹ := by
    simp only [mul_inv_rev, mul_assoc]
  rw [he, Subgroup.mul_mem_cancel_right _ (inv_mem hγ), Subgroup.mul_mem_cancel_left _ hγ]

/-- Replacing `g` by `-g` does not change whether `Γ` contains `g (-Tʰ) g⁻¹`. -/
theorem conj_neg_T_pow_mem_neg_iff :
    -g * -(ModularGroup.T ^ h) * (-g)⁻¹ ∈ Γ ↔ g * -(ModularGroup.T ^ h) * g⁻¹ ∈ Γ := by
  have hinv : (-g)⁻¹ = -g⁻¹ := inv_eq_of_mul_eq_one_right (by rw [neg_mul_neg, mul_inv_cancel])
  rw [hinv, neg_mul, neg_mul, mul_neg, neg_neg]

/-- Replacing `g` by `g Tʲ` does not change whether `Γ` contains `g (-Tʰ) g⁻¹`. -/
theorem conj_neg_T_pow_mem_mul_T_zpow_iff (j : ℤ) :
    g * ModularGroup.T ^ j * -(ModularGroup.T ^ h) * (g * ModularGroup.T ^ j)⁻¹ ∈ Γ ↔
      g * -(ModularGroup.T ^ h) * g⁻¹ ∈ Γ := by
  have hc : ModularGroup.T ^ j * ModularGroup.T ^ (h : ℤ) * (ModularGroup.T ^ j)⁻¹ =
      ModularGroup.T ^ (h : ℤ) := by
    rw [← zpow_neg, ← zpow_add, ← zpow_add]
    congr 1
    ring
  rw [zpow_natCast] at hc
  have he : g * ModularGroup.T ^ j * -(ModularGroup.T ^ h) * (g * ModularGroup.T ^ j)⁻¹ =
      g * -(ModularGroup.T ^ j * ModularGroup.T ^ h * (ModularGroup.T ^ j)⁻¹) * g⁻¹ := by
    simp only [mul_inv_rev, mul_neg, neg_mul, mul_assoc]
  rw [he, hc]

/-! ### The translation law at the cusp -/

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
        rw [← mul_assoc, neg_one_zpow_mul_self, one_mul]
    _ = (-1 : ℂ) ^ k * (f ∣[k] g) τ := by rw [ht]

/-- If `Γ` contains `g (-Tʰ) g⁻¹`, the translate `f ∣[k] g` has period `2h`. -/
theorem periodic_slash_two_mul (hf : IsWeakForm Γ k f)
    (hΓ : g * -(ModularGroup.T ^ h) * g⁻¹ ∈ Γ) :
    Periodic ((f ∣[k] g) ∘ ofComplex) ((2 * (h : ℝ) : ℝ) : ℂ) := by
  rw [TauCeti.UpperHalfPlane.periodic_comp_ofComplex_iff]
  intro τ
  rw [two_mul, add_vadd, hf.slash_vadd_eq_of_conj_neg_T_pow_mem hΓ,
    hf.slash_vadd_eq_of_conj_neg_T_pow_mem hΓ, ← mul_assoc, neg_one_zpow_mul_self, one_mul]

/-- If `Γ` contains `g (-Tʰ) g⁻¹`, the cusp function of `f ∣[k] g` at period `2h` is meromorphic
at `0`. No finiteness of the index is needed. -/
theorem meromorphicAt_cuspFunction_slash_two_mul (hf : IsWeakForm Γ k f)
    (hΓ : g * -(ModularGroup.T ^ h) * g⁻¹ ∈ Γ) :
    MeromorphicAt (cuspFunction (2 * (h : ℝ)) (f ∣[k] g)) 0 := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · rw [Nat.cast_zero, mul_zero]
    exact TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_zero_period
  obtain ⟨C, hC⟩ := hf.exists_isBigO_exp g
  refine TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_of_isBigO_exp (by positivity)
    (hf.periodic_slash_two_mul hΓ) (.of_forall fun τ ↦ ?_) hC
  rw [SL_slash]
  exact hf.mdifferentiable.slash k _ τ

/-! ### Parity of Laurent coefficients and principal parts -/

/-- At a cusp where `Γ` contains `g (-Tʰ) g⁻¹`, the Laurent coefficients of `f ∣[k] g` in
`exp (2 π i τ / 2h)` satisfy `(-1)ⁿ aₙ = (-1)ᵏ aₙ`. -/
theorem neg_one_zpow_mul_laurentQExpansion_coeff_slash (hf : IsWeakForm Γ k f)
    (hΓ : g * -(ModularGroup.T ^ h) * g⁻¹ ∈ Γ) (n : ℤ) :
    (-1 : ℂ) ^ n * (laurentQExpansion (2 * (h : ℝ)) (f ∣[k] g)).coeff n =
      (-1 : ℂ) ^ k * (laurentQExpansion (2 * (h : ℝ)) (f ∣[k] g)).coeff n := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · -- `h = 0`: then `-1 ∈ Γ`, and at period `0` the expansion is a constant.
    have hneg : (-1 : SL(2, ℤ)) ∈ Γ := by simpa using hΓ
    rw [Nat.cast_zero, mul_zero, laurentQExpansion_of_nonpos le_rfl]
    rcases Int.even_or_odd k with hk | hk
    · rcases eq_or_ne n 0 with rfl | hn
      · simp [hk.neg_one_zpow]
      · simp [hk.neg_one_zpow, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hn]
    · rw [hf.eq_zero_of_neg_one_mem hneg hk]
      simp
  exact TauCeti.UpperHalfPlane.neg_one_zpow_mul_laurentQExpansion_coeff (by exact_mod_cast hh)
    (hf.periodic_slash_two_mul hΓ) (hf.meromorphicAt_cuspFunction_slash_two_mul hΓ)
    (hf.slash_vadd_eq_of_conj_neg_T_pow_mem hΓ) n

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

/-- At a cusp where `Γ` contains `g (-Tʰ) g⁻¹`, `principalSign` acts on the principal part of
`f ∣[k] g` at period `2h` by `(-1)ᵏ`. -/
theorem principalSign_principalPart_slash (hf : IsWeakForm Γ k f)
    (hΓ : g * -(ModularGroup.T ^ h) * g⁻¹ ∈ Γ) :
    principalSign (principalPart (2 * (h : ℝ)) (f ∣[k] g)) =
      (-1 : ℂ) ^ k • principalPart (2 * (h : ℝ)) (f ∣[k] g) := by
  ext n
  have H := hf.neg_one_zpow_mul_laurentQExpansion_coeff_slash hΓ (-(n : ℤ))
  rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg_one] at H
  simpa only [principalSign_apply, smul_apply, principalPart_apply, smul_eq_mul] using H

/-- The principal part at the doubled width lies in the `(-1)ᵏ`-eigenspace of `principalSign`. -/
theorem principalPart_slash_mem_eigenspace (hf : IsWeakForm Γ k f)
    (hΓ : g * -(ModularGroup.T ^ h) * g⁻¹ ∈ Γ) :
    principalPart (2 * (h : ℝ)) (f ∣[k] g) ∈ principalSign.eigenspace ((-1 : ℂ) ^ k) :=
  Module.End.mem_eigenspace_iff.mpr (hf.principalSign_principalPart_slash hΓ)

/-- The parity projection `½ (1 + (-1)ᵏ σ)` fixes the principal part at the doubled width. -/
theorem eigenProj_principalPart_slash (hf : IsWeakForm Γ k f)
    (hΓ : g * -(ModularGroup.T ^ h) * g⁻¹ ∈ Γ) :
    (Module.End.eigenProjOfInvolutive principalSign_involutive (neg_one_zpow_mul_self k)
      (principalPart (2 * (h : ℝ)) (f ∣[k] g)) : ℕ →₀ ℂ) =
      principalPart (2 * (h : ℝ)) (f ∣[k] g) :=
  congrArg Subtype.val (Module.End.eigenProjOfInvolutive_apply_of_mem _ _
    ⟨_, hf.principalPart_slash_mem_eigenspace hΓ⟩)

/-- The opposite parity projection `½ (1 - (-1)ᵏ σ)` kills the principal part at the doubled
width. -/
theorem eigenProj_neg_principalPart_slash (hf : IsWeakForm Γ k f)
    (hΓ : g * -(ModularGroup.T ^ h) * g⁻¹ ∈ Γ) :
    Module.End.eigenProjOfInvolutive principalSign_involutive (neg_neg_one_zpow_mul_self k)
      (principalPart (2 * (h : ℝ)) (f ∣[k] g)) = 0 :=
  Module.End.eigenProjOfInvolutive_apply_of_mem_neg _ _
    (by rw [neg_mul, neg_one_zpow_mul_self]) ⟨_, hf.principalPart_slash_mem_eigenspace hΓ⟩

/-! ### Change of cusp representative -/

/-- The principal part does not see a left factor from `Γ`. -/
theorem principalPart_slash_mul_left (hf : IsWeakForm Γ k f) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ)
    (p : ℝ) : principalPart p (f ∣[k] (γ * g)) = principalPart p (f ∣[k] g) := by
  rw [SlashAction.slash_mul, hf.slash_eq γ hγ]

/-- Replacing `g` by `-g` multiplies the principal part at the doubled width by `(-1)ᵏ`. -/
theorem principalPart_slash_neg (hf : IsWeakForm Γ k f)
    (hΓ : g * -(ModularGroup.T ^ h) * g⁻¹ ∈ Γ) :
    principalPart (2 * (h : ℝ)) (f ∣[k] (-g)) =
      (-1 : ℂ) ^ k • principalPart (2 * (h : ℝ)) (f ∣[k] g) := by
  ext n
  rw [ModularForm.SL_slash_neg, principalPart_apply,
    laurentQExpansion_smul (hf.meromorphicAt_cuspFunction_slash_two_mul hΓ),
    HahnSeries.coeff_smul, smul_apply, principalPart_apply]

/-- Replacing `g` by `g Tʲ` twists the principal part at the doubled width by `𝕢 (2h) j`. -/
theorem principalPart_slash_mul_T_zpow (hf : IsWeakForm Γ k f) (hh : 0 < h)
    (hΓ : g * -(ModularGroup.T ^ h) * g⁻¹ ∈ Γ) (j : ℤ) :
    principalPart (2 * (h : ℝ)) (f ∣[k] (g * ModularGroup.T ^ j)) =
      principalTwist (Units.mk0 (Periodic.qParam (2 * (h : ℝ)) (j : ℝ))
        (Periodic.qParam_ne_zero _)) (principalPart (2 * (h : ℝ)) (f ∣[k] g)) := by
  apply principalPart_eq_principalTwist_of_laurentQExpansion_eq_rescale
  have hfun : f ∣[k] (g * ModularGroup.T ^ j) = fun τ ↦ (f ∣[k] g) ((j : ℝ) +ᵥ τ) := by
    funext τ
    rw [SlashAction.slash_mul, ModularForm.slash_T_zpow_apply]
  rw [hfun]
  exact laurentQExpansion_vadd (by positivity) (hf.periodic_slash_two_mul hΓ)
    (hf.meromorphicAt_cuspFunction_slash_two_mul hΓ) j

/-- **Naturality of the parity projections.** The parity projection of the principal part at
`g Tʲ` is the twist of the parity projection at `g`. -/
theorem eigenProj_principalPart_slash_mul_T_zpow (hf : IsWeakForm Γ k f) (hh : 0 < h)
    (hΓ : g * -(ModularGroup.T ^ h) * g⁻¹ ∈ Γ) (j : ℤ) {μ : ℂ} (hμ : μ * μ = 1) :
    (Module.End.eigenProjOfInvolutive principalSign_involutive hμ
      (principalPart (2 * (h : ℝ)) (f ∣[k] (g * ModularGroup.T ^ j))) : ℕ →₀ ℂ) =
      principalTwist (Units.mk0 (Periodic.qParam (2 * (h : ℝ)) (j : ℝ))
        (Periodic.qParam_ne_zero _))
        (Module.End.eigenProjOfInvolutive principalSign_involutive hμ
          (principalPart (2 * (h : ℝ)) (f ∣[k] g))) := by
  rw [hf.principalPart_slash_mul_T_zpow hh hΓ, eigenProjOfInvolutive_principalTwist]

/-! ### Adjoining `-1` in even weight -/

/-- `±Γ` contains `g (-Tʰ) g⁻¹` as soon as `Γ` contains `g Tʰ g⁻¹`. -/
theorem _root_.TauCeti.conj_neg_T_pow_mem_adjoinNegOne
    (hΓ : g * ModularGroup.T ^ h * g⁻¹ ∈ Γ) :
    g * -(ModularGroup.T ^ h) * g⁻¹ ∈ Γ.adjoinNegOne := by
  rw [Subgroup.mem_adjoinNegOne_iff, mul_neg, neg_mul, neg_neg]
  exact Or.inr hΓ

/-- **Even weight.** If `Γ` contains `g Tʰ g⁻¹`, the principal part of an
even-weight weak form at `g`, read at the doubled width `2h`, is even: it is fixed by
`principalSign`. This goes through `±Γ`, which contains `g (-Tʰ) g⁻¹`. -/
theorem principalPart_slash_mem_eigenspace_one_of_even (hf : IsWeakForm Γ k f) (hk : Even k)
    (hΓ : g * ModularGroup.T ^ h * g⁻¹ ∈ Γ) :
    principalPart (2 * (h : ℝ)) (f ∣[k] g) ∈ principalSign.eigenspace 1 := by
  simpa only [hk.neg_one_zpow] using
    (hf.adjoinNegOne hk).principalPart_slash_mem_eigenspace
      (conj_neg_T_pow_mem_adjoinNegOne hΓ)

end IsWeakForm

/-! ### Range and kernel of the principal map at a negative translation -/

section PrincipalMap

variable (hW : ∀ F : weakFormCarrier Γ k, MeromorphicAt (cuspFunction (2 * (h : ℝ)) F) 0)

private theorem principalMap_mem_eigenspace (hΓ : -(ModularGroup.T ^ h) ∈ Γ)
    (F : weakFormCarrier Γ k) :
    principalMap (2 * (h : ℝ)) (weakFormCarrier Γ k) hW F ∈
      principalSign.eigenspace ((-1 : ℂ) ^ k) := by
  have h1 : (1 : SL(2, ℤ)) * -(ModularGroup.T ^ h) * 1⁻¹ ∈ Γ := by
    rwa [one_mul, inv_one, mul_one]
  have hF := ((mem_weakFormCarrier_iff _ _ _).mp F.property).principalPart_slash_mem_eigenspace
    h1
  rw [SlashAction.slash_one] at hF
  have he : principalMap (2 * (h : ℝ)) (weakFormCarrier Γ k) hW F =
      principalPart (2 * (h : ℝ)) F :=
    Finsupp.ext fun n ↦ by rw [principalMap_apply, principalPart_apply]
  rw [he]
  exact hF

/-- If `Γ` contains `-Tʰ`, the principal map of weak forms at period `2h` has range in the
`(-1)ᵏ`-eigenspace of `principalSign`. -/
theorem range_principalMap_le_eigenspace_of_neg_T_pow_mem
    (hΓ : -(ModularGroup.T ^ h) ∈ Γ) :
    LinearMap.range (principalMap (2 * (h : ℝ)) (weakFormCarrier Γ k) hW) ≤
      principalSign.eigenspace ((-1 : ℂ) ^ k) := by
  rintro _ ⟨F, rfl⟩
  exact principalMap_mem_eigenspace hW hΓ F

/-- If `Γ` contains `-Tʰ`, the opposite parity projection kills the principal map. -/
theorem eigenProj_neg_comp_principalMap_of_neg_T_pow_mem
    (hΓ : -(ModularGroup.T ^ h) ∈ Γ) :
    Module.End.eigenProjOfInvolutive principalSign_involutive (neg_neg_one_zpow_mul_self k) ∘ₗ
      principalMap (2 * (h : ℝ)) (weakFormCarrier Γ k) hW = 0 := by
  ext1 F
  exact Module.End.eigenProjOfInvolutive_apply_of_mem_neg _ _
    (by rw [neg_mul, neg_one_zpow_mul_self]) ⟨_, principalMap_mem_eigenspace hW hΓ F⟩

/-- If `Γ` contains `-Tʰ`, the parity projection does not change the principal map, so the two
have the same kernel. -/
theorem ker_eigenProj_comp_principalMap_of_neg_T_pow_mem
    (hΓ : -(ModularGroup.T ^ h) ∈ Γ) :
    LinearMap.ker (Module.End.eigenProjOfInvolutive principalSign_involutive
      (neg_one_zpow_mul_self k) ∘ₗ principalMap (2 * (h : ℝ)) (weakFormCarrier Γ k) hW) =
      LinearMap.ker (principalMap (2 * (h : ℝ)) (weakFormCarrier Γ k) hW) := by
  ext F
  simp only [LinearMap.mem_ker, LinearMap.comp_apply]
  rw [Module.End.eigenProjOfInvolutive_apply_of_mem _ _ ⟨_, principalMap_mem_eigenspace hW hΓ F⟩]
  exact Submodule.coe_eq_zero.symm.trans Iff.rfl

end PrincipalMap

end TauCeti
