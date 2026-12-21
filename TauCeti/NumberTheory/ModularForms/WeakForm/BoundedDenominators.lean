/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic
public import TauCeti.RingTheory.HahnSeries.BoundedDenominators
public import TauCeti.RingTheory.LaurentSeries.CoeffSubfield
import TauCeti.Algebra.Field.Subfield.Basic
import TauCeti.NumberTheory.ModularForms.Integral.BoundedDenominators
import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion

/-!
# Weak forms on `Γ(N)` with rational coefficients have bounded denominators

Let `f` be a weak form of integral weight `k` on `Γ(N)`, so that `f` may have poles at the cusps. If
the Laurent expansion of `f` at `i∞` in `exp (2 π i τ / N)` has rational coefficients, then a single
positive integer clears all their denominators
(`TauCeti.IsWeakForm.hasBoundedDenominators_laurentQExpansion`). For modular forms this is
`ModularForm.exists_nsmul_qExpansion_coeff_eq_intCast_of_Gamma_le`. The general case follows, since
`f Δᵐ` is a modular form for some `m` and the Laurent expansions of `Δᵐ` and `Δ⁻ᵐ` have integer
coefficients.

This is the easy direction in the unbounded denominators theorem of Calegari, Dimitrov and Tang,
which says that among the weak forms on finite-index subgroups of `SL₂(ℤ)` with rational
coefficients, only those on congruence subgroups have bounded denominators.

## References

* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math.
  Soc. 38 (2025), 627–702, Lemma 4.2.2, p. 655.
-/

public section

open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace TauCeti

variable {N : ℕ} {k : ℤ} {f : ℍ → ℂ}

/-- A constant series with rational value has bounded denominators. -/
private theorem hasBoundedDenominators_C_of_mem_bot {c : ℂ} (hc : c ∈ (⊥ : Subfield ℂ)) :
    (HahnSeries.C c : LaurentSeries ℂ).HasBoundedDenominators ℤ := by
  obtain ⟨a, b, -, hb, h⟩ := Subfield.exists_isCoprime_of_mem_bot hc
  refine HahnSeries.hasBoundedDenominators_iff.mpr
    ⟨b, mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hb), fun n ↦ ?_⟩
  rw [HahnSeries.C_apply, HahnSeries.coeff_single]
  split_ifs
  · exact ⟨a, by simp [← h, mul_comm]⟩
  · exact ⟨0, by simp⟩

/-- **Weak forms on `Γ(N)` with rational coefficients have bounded denominators.** If the Laurent
expansion at `i∞`, in `exp (2 π i τ / N)`, of a weak form on `Γ(N)` has coefficients in the prime
subfield `⊥ = ℚ` of `ℂ`, then one nonzero integer makes all of them integers. Poles at the cusps are
allowed, and the weight is arbitrary. -/
theorem IsWeakForm.hasBoundedDenominators_laurentQExpansion
    (hf : IsWeakForm (Gamma N) k f)
    (hrat : UpperHalfPlane.laurentQExpansion N f ∈ LaurentSeries.coeffSubfield ⊥) :
    (UpperHalfPlane.laurentQExpansion N f).HasBoundedDenominators ℤ := by
  -- at `N = 0` the expansion is a constant series
  rcases eq_or_ne N 0 with rfl | hN₀
  · rw [Nat.cast_zero, UpperHalfPlane.laurentQExpansion_of_nonpos le_rfl] at hrat ⊢
    exact hasBoundedDenominators_C_of_mem_bot
      (by simpa using LaurentSeries.mem_coeffSubfield.mp hrat 0)
  have : NeZero N := ⟨hN₀⟩
  obtain ⟨m, F, hF⟩ := isWeakForm_iff_exists_modularForm_coe_eq_mul_discriminant_pow.mp hf
  have hΔ (n : ℤ) := ModularForm.laurentQExpansion_discriminant_zpow_mem_range (N := N) n
  have hmer (n : ℤ) : MeromorphicAt
      (cuspFunction N fun τ ↦ ModularForm.discriminant τ ^ n) 0 :=
    ((isWeakForm_discriminant_zpow n).mono (le_top : Gamma N ≤ ⊤)).meromorphicAt_cuspFunction_level
  have hFan : AnalyticAt ℂ (cuspFunction N F) 0 := by
    simpa using ModularFormClass.analyticAt_cuspFunction_slash F 1
  have hint (n : ℤ) (R : Subring ℂ) : UpperHalfPlane.laurentQExpansion N
      (fun τ ↦ ModularForm.discriminant τ ^ n) ∈ LaurentSeries.coeffSubring R := by
    obtain ⟨w, hw⟩ := hΔ n
    simp [← hw]
  -- the expansion of `F = f Δ ^ m` is rational, so it has bounded denominators
  have hFrat : (qExpansion N F : LaurentSeries ℂ) ∈ LaurentSeries.coeffSubfield ⊥ := by
    rw [← UpperHalfPlane.laurentQExpansion_of_analyticAt hFan, hF,
      show f * ModularForm.discriminant ^ m =
        f * fun τ ↦ ModularForm.discriminant τ ^ (m : ℤ) by ext; simp,
      UpperHalfPlane.laurentQExpansion_mul hf.meromorphicAt_cuspFunction_level (hmer m)]
    exact mul_mem hrat (LaurentSeries.mem_coeffSubfield_iff_mem_coeffSubring.mpr (hint m _))
  have hFbd : (qExpansion N F : LaurentSeries ℂ).HasBoundedDenominators ℤ := by
    obtain ⟨D, hD, h⟩ := ModularForm.exists_nsmul_qExpansion_coeff_eq_intCast_of_Gamma_le
      F le_rfl fun n ↦ by
        obtain ⟨a, b, -, hb, h⟩ := Subfield.exists_isCoprime_of_mem_bot
          (LaurentSeries.coe_mem_coeffSubfield.mp hFrat n)
        exact ⟨a / b, by push_cast; exact eq_div_of_mul_eq hb h⟩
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
  refine hFbd.mul (.of_isInteger fun n ↦ ?_)
  obtain ⟨w, hw⟩ := hΔ (-m)
  exact ⟨w.coeff n, by rw [← hw, HahnSeries.coeff_mapRingHom]; rfl⟩

end TauCeti
