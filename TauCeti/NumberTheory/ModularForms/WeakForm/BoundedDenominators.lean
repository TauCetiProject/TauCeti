/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic
public import TauCeti.RingTheory.LaurentSeries.CoeffSubfield
import Mathlib.FieldTheory.PrimeField
import TauCeti.NumberTheory.ModularForms.Integral.BoundedDenominators
import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion

/-!
# Weak forms on `Γ(N)` with rational coefficients have bounded denominators

Let `f` be a weak form of integral weight `k` on `Γ(N)`, so that `f` may have poles at the cusps. If
the Laurent expansion of `f` at `i∞` at period `N` has rational coefficients, then a single positive
integer clears all their denominators
(`TauCeti.IsWeakForm.hasBoundedDenominators_laurentQExpansion`). For `N ≥ 1` this is the expansion
in `exp (2 π i τ / N)`; at the degenerate period `N = 0` it is a constant series. The same holds for
a weak form on any congruence subgroup, at any natural number that is a period of it
(`TauCeti.IsWeakForm.hasBoundedDenominators_laurentQExpansion_of_isCongruenceSubgroup`), for example
at period `1` on `Γ₀(N)`. For modular forms on `Γ(N)` this is
`ModularForm.exists_nsmul_qExpansion_coeff_eq_intCast_of_Gamma_le`. The general case follows, since
`f Δᵐ` is a modular form for some `m` and the Laurent expansions of `Δᵐ` and `Δ⁻ᵐ` have integer
coefficients.

This is the easy direction in the unbounded denominators theorem of Calegari, Dimitrov and Tang,
which says that a weak form on a finite-index subgroup of `SL₂(ℤ)` with rational coefficients and
bounded denominators is a weak form on some congruence subgroup.

## References

* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math.
  Soc. 38 (2025), 627–702, Lemma 4.2.2, p. 655.
-/

public section

open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace TauCeti

variable {N : ℕ} {k : ℤ} {f : ℍ → ℂ}

/-- **Weak forms on `Γ(N)` with rational coefficients have bounded denominators.** If the Laurent
expansion at `i∞`, at period `N`, of a weak form on `Γ(N)` has coefficients in the prime subfield
`⊥ = ℚ` of `ℂ`, then one nonzero integer makes all of them integers. Poles at the cusps are allowed,
and the weight is arbitrary. For `N ≥ 1` the expansion is in `exp (2 π i τ / N)`; for `N = 0` it is
a constant series. -/
theorem IsWeakForm.hasBoundedDenominators_laurentQExpansion
    (hf : IsWeakForm (Gamma N) k f)
    (hrat : UpperHalfPlane.laurentQExpansion N f ∈ LaurentSeries.coeffSubfield ⊥) :
    (UpperHalfPlane.laurentQExpansion N f).HasBoundedDenominators ℤ := by
  -- at `N = 0` the expansion is a constant series
  rcases eq_or_ne N 0 with rfl | hN₀
  · rw [Nat.cast_zero, UpperHalfPlane.laurentQExpansion_of_nonpos le_rfl] at hrat ⊢
    exact HahnSeries.hasBoundedDenominators_single_of_mem_bot 0
      (LaurentSeries.C_mem_coeffSubfield.mp hrat)
  have : NeZero N := ⟨hN₀⟩
  obtain ⟨m, F, hF⟩ := isWeakForm_iff_exists_modularForm_coe_eq_mul_discriminant_pow.mp hf
  have hmer (n : ℤ) : MeromorphicAt
      (cuspFunction N fun τ ↦ ModularForm.discriminant τ ^ n) 0 :=
    ((isWeakForm_discriminant_zpow n).mono (le_top : Gamma N ≤ ⊤)).meromorphicAt_cuspFunction_level
  have hFan : AnalyticAt ℂ (cuspFunction N F) 0 := by
    simpa using ModularFormClass.analyticAt_cuspFunction_slash F 1
  -- the expansion of `F = f Δ ^ m` is rational, so it has bounded denominators
  have hFrat : (qExpansion N F : LaurentSeries ℂ) ∈ LaurentSeries.coeffSubfield ⊥ := by
    have hmul := UpperHalfPlane.laurentQExpansion_mul hf.meromorphicAt_cuspFunction_level (hmer m)
    have hΔ := ModularForm.laurentQExpansion_discriminant_zpow_mem_coeffSubring (N := N) m
      (⊥ : Subfield ℂ).toSubring
    simp only [zpow_natCast, ← Pi.pow_def] at hmul hΔ
    rw [← UpperHalfPlane.laurentQExpansion_of_analyticAt hFan, hF, hmul]
    exact mul_mem hrat (LaurentSeries.mem_coeffSubfield_iff_mem_coeffSubring.mpr hΔ)
  have hFbd : (qExpansion N F : LaurentSeries ℂ).HasBoundedDenominators ℤ := by
    obtain ⟨D, hD, h⟩ := ModularForm.exists_nsmul_qExpansion_coeff_eq_intCast_of_Gamma_le
      F le_rfl fun n ↦ by
        simpa only [Subfield.bot_eq_of_charZero, RingHom.mem_fieldRange, eq_ratCast, eq_comm]
          using LaurentSeries.coe_mem_coeffSubfield.mp hFrat n
    refine HahnSeries.hasBoundedDenominators_int_iff.mpr ⟨D, Nat.pos_of_ne_zero hD, fun n ↦ ?_⟩
    rw [PowerSeries.coeff_coe]
    split_ifs
    · exact ⟨0, by simp⟩
    · simpa using h n.natAbs
  -- divide by `Δ ^ m`, whose inverse has integral coefficients
  have hfF : f = ⇑F * fun τ ↦ ModularForm.discriminant τ ^ (-m : ℤ) := by
    funext τ
    simp [hF, ModularForm.discriminant_ne_zero τ]
  rw [hfF, UpperHalfPlane.laurentQExpansion_mul hFan.meromorphicAt (hmer _),
    UpperHalfPlane.laurentQExpansion_of_analyticAt hFan]
  exact hFbd.mul (.of_isInteger (LaurentSeries.mem_coeffSubring.mp
    (ModularForm.laurentQExpansion_discriminant_zpow_mem_coeffSubring (-m) (algebraMap ℤ ℂ).range)))

/-- **Weak forms on congruence subgroups with rational coefficients have bounded denominators**, at
every natural number `n` that is a period of the form. This is the case of `Γ(N)`, for `N` a
multiple of `n` with `Γ(N) ≤ Γ`, since bounded denominators do not depend on the period. -/
theorem IsWeakForm.hasBoundedDenominators_laurentQExpansion_of_isCongruenceSubgroup
    {Γ : Subgroup SL(2, ℤ)} (hf : IsWeakForm Γ k f) (hΓ : IsCongruenceSubgroup Γ) {n : ℕ}
    (hper : Function.Periodic (f ∘ ofComplex) n)
    (hrat : UpperHalfPlane.laurentQExpansion n f ∈ LaurentSeries.coeffSubfield ⊥) :
    (UpperHalfPlane.laurentQExpansion n f).HasBoundedDenominators ℤ := by
  obtain ⟨M, hM, hle⟩ := hΓ
  lift M to ℕ+ using Nat.pos_of_ne_zero hM
  have hf' : IsWeakForm (Gamma (M * n)) k f :=
    hf.mono ((Gamma_le_Gamma_of_dvd (dvd_mul_right _ _)).trans hle)
  have hmer' := hf'.meromorphicAt_cuspFunction_level
  have hbd := hf'.hasBoundedDenominators_laurentQExpansion
  rw [Nat.cast_mul] at hmer' hbd
  have hmer : MeromorphicAt (cuspFunction n f) 0 := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simpa using hmer'
    · exact UpperHalfPlane.meromorphicAt_cuspFunction_of_pnat_mul (Nat.cast_pos.mpr hn) hper
        hf.mdifferentiable M hmer'
  refine (UpperHalfPlane.hasBoundedDenominators_laurentQExpansion_pnat_mul_iff hper hmer M).mp
    (hbd ?_)
  rw [UpperHalfPlane.laurentQExpansion_pnat_mul hper hmer]
  exact LaurentSeries.mem_coeffSubfield_iff_mem_coeffSubring.mpr
    ((LaurentSeries.expand_mem_coeffSubring_iff M).mpr
      (LaurentSeries.mem_coeffSubfield_iff_mem_coeffSubring.mp hrat))

end TauCeti
