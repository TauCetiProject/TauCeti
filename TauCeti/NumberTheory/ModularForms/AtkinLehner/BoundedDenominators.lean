/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.AtkinLehner.Gamma1
public import TauCeti.NumberTheory.ModularForms.Integral.BoundedDenominators

import TauCeti.NumberTheory.ModularForms.AtkinLehner.LevelRaise
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.GaloisConjugate
import TauCeti.NumberTheory.ModularForms.CuspComplementDescent
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Diagonal.QExpansion
import TauCeti.NumberTheory.ModularForms.QExpansion.Order

/-!
# Atkin–Lehner images of forms with algebraic coefficients

Let `Q` be a divisor of `N` and `W = !![Q a, b; N c, Q d]` an Atkin–Lehner matrix for `Q`. If a
modular form `f` on `Γ₁(N)` has algebraic `q`-expansion coefficients at `∞`, then so does its
Atkin–Lehner image `W_Q f = f ∣[k] W`, and consequently `W_Q f` has bounded denominators: a single
positive integer `D` makes every `D aₙ(W_Q f)` an algebraic integer. Nothing is assumed about the
primes dividing `D`, which may divide the level.

The matrix factors as `W = γ · diag(Q, 1)` with `γ = !![a, b; (N / Q) c, Q d] ∈ SL₂(ℤ)`
(`TauCeti.IsAtkinLehnerMatrix.exists_mem_Gamma0_mapGL_mul_scaleGL_eq_atkinLehnerGL`), so

`(W_Q f)(τ) = Q ^ (k - 1) (f ∣[k] γ)(Q τ)`.

If `f ∣[k] γ = ∑ bₙ e^{2πinτ/N}` is the expansion of the translate at the common width `N`, then
reading both sides at width `N` gives `aₘ(W_Q f) = Q ^ (k - 1) b_{(N / Q) m}`
(`TauCeti.qExpansion_coeff_eq_of_coe_eq_slash_scaleGL`). The coefficients `bₙ` of a translate are
algebraic when those of `f` are (`ModularForm.isAlgebraic_qExpansion_slash_coeff`, from the
Galois action on `q`-expansions), and bounded denominators then come from
`ModularForm.exists_integral_multiple_qExpansion_coeff`.

In Ribet's trace step removing a factor `Γ₀(ℓ)` from the level of a cusp form `f`, this file
bounds the denominators of `W_ℓ f` by an integer `D` depending only on `f` and `W`. The
Atkin–Lehner contribution `ℓ ^ (2 - w) χ(ℓ)⁻¹ U_ℓ(W_ℓ F)` to the trace of a weight-`w` form
`F = f g ^ i` then has denominators bounded independently of `i`, because
`W_ℓ F = ℓ ^ i (W_ℓ f) (W_ℓ g) ^ i` and `W_ℓ g` is divisible by `ℓ ^ a`, where `a` is the weight
of `g` (see `TauCeti/NumberTheory/ModularForms/Integral/Trace/Congruence.lean`).

## Main results

* `TauCeti.isAlgebraic_qExpansion_coeff_atkinLehnerOperatorGamma1`,
  `TauCeti.isAlgebraic_qExpansion_coeff_atkinLehnerOperatorGamma1Cusp`: algebraic coefficients
  are preserved by the Atkin–Lehner operators on `M_k(Γ₁(N))` and `S_k(Γ₁(N))`.
* `TauCeti.exists_integral_multiple_qExpansion_coeff_atkinLehnerOperatorGamma1`,
  `TauCeti.exists_integral_multiple_qExpansion_coeff_atkinLehnerOperatorGamma1Cusp`: the
  Atkin–Lehner image of a modular or cusp form with algebraic coefficients has bounded
  denominators.

## References

* K. A. Ribet, *Report on mod `ℓ` representations of `Gal(Qbar/Q)`*, in *Motives*, Proc. Sympos.
  Pure Math. 55, Part 2 (1994), proof of Theorem 2.1, Step 4.
* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  §6.2, for the Galois action on the expansions at the cusps.
-/

public section

open Matrix.SpecialLinearGroup CongruenceSubgroup UpperHalfPlane

open scoped MatrixGroups ModularForm

namespace TauCeti

variable {N Q : ℕ} [NeZero N] {M : Matrix (Fin 2) (Fin 2) ℤ} {k : ℤ}

/-- **The Atkin–Lehner operator preserves algebraic coefficients** on `M_k(Γ₁(N))`: if every
`q`-expansion coefficient of `f` at `∞` is algebraic, so is every coefficient of `W_Q f`. -/
theorem isAlgebraic_qExpansion_coeff_atkinLehnerOperatorGamma1 (hQ : 0 < Q) (hQN : Q ∣ N)
    (h : IsAtkinLehnerMatrix N Q M) (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k)
    (hf : ∀ n, IsAlgebraic ℚ ((qExpansion 1 f).coeff n)) (n : ℕ) :
    IsAlgebraic ℚ ((qExpansion 1 (atkinLehnerOperatorGamma1 hQ hQN h k f)).coeff n) := by
  have : NeZero Q := ⟨hQ.ne'⟩
  obtain ⟨R, hR⟩ := hQN
  obtain ⟨γ, -, -, hγ⟩ := h.exists_mem_Gamma0_mapGL_mul_scaleGL_eq_atkinLehnerGL hQ ⟨R, hR⟩
  have hΓ : (Gamma N : Subgroup (GL (Fin 2) ℝ)) ≤ (Gamma1 N).map (mapGL ℝ) :=
    Subgroup.map_mono (Gamma_le_Gamma1 N)
  -- the translate `f ∣[k] γ`, as a form on `Γ(N)`, and its expansion at width `N`
  set g := ModularForm.gammaSlashₗ γ (ModularForm.restrict hΓ f)
  have hNg : (N : ℝ) ∈ ((Gamma N).map (mapGL ℝ)).strictPeriods := by
    rw [strictPeriods_Gamma]
    exact AddSubgroup.mem_zmultiples _
  have : Fact (IsCusp OnePoint.infty ((Gamma N).map (mapGL ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods (Nat.cast_pos.mpr (NeZero.pos N)) hNg⟩
  have hcoe : ⇑(atkinLehnerOperatorGamma1 hQ ⟨R, hR⟩ h k f) = ⇑g ∣[k] scaleGL Q := by
    rw [coe_atkinLehnerOperatorGamma1, ← hγ, SlashAction.slash_mul, ModularForm.coe_gammaSlashₗ,
      ModularForm.coe_restrict]
  -- each coefficient of `W_Q f` is `Q ^ (k - 1)` times a coefficient of `f ∣[k] γ`
  rw [qExpansion_coeff_eq_of_coe_eq_slash_scaleGL (one_mem_strictPeriods_Gamma1_map N)
    (NeZero.pos N) hR.symm (SlashInvariantFormClass.periodic_comp_ofComplex g hNg)
    (ModularFormClass.holo g) (ModularFormClass.bdd_at_infty g) hcoe n]
  refine IsAlgebraic.mul ?_ ?_
  · rw [← map_natCast (algebraMap ℚ ℂ), ← map_zpow₀]
    exact isAlgebraic_algebraMap _
  · -- the coefficients of `f` at width `N` are those at width `1`, spread out
    have hfN (j : ℕ) : IsAlgebraic ℚ ((qExpansion N f).coeff j) := by
      rw [ModularFormClass.qExpansion_natCast_eq_expand f (one_mem_strictPeriods_Gamma1_map N),
        PowerSeries.coeff_expand]
      split_ifs
      · exact hf _
      · exact isAlgebraic_zero
    -- `SL_slash`: slashing by `γ` is slashing by its real image `mapGL ℝ γ`
    rw [ModularForm.coe_gammaSlashₗ, ModularForm.coe_restrict,
      show ⇑f ∣[k] mapGL ℝ γ = ⇑f ∣[k] γ from (ModularForm.SL_slash _ γ).symm]
    exact f.isAlgebraic_qExpansion_slash_coeff hΓ hfN γ (R * n)

/-- **The Atkin–Lehner operator preserves algebraic coefficients** on `S_k(Γ₁(N))`. -/
theorem isAlgebraic_qExpansion_coeff_atkinLehnerOperatorGamma1Cusp (hQ : 0 < Q) (hQN : Q ∣ N)
    (h : IsAtkinLehnerMatrix N Q M) (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k)
    (hf : ∀ n, IsAlgebraic ℚ ((qExpansion 1 f).coeff n)) (n : ℕ) :
    IsAlgebraic ℚ ((qExpansion 1 (atkinLehnerOperatorGamma1Cusp hQ hQN h k f)).coeff n) := by
  have := isAlgebraic_qExpansion_coeff_atkinLehnerOperatorGamma1 hQ hQN h
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k)
    (by simpa only [ModularFormClass.coe_modularForm] using hf) n
  rwa [atkinLehnerOperatorGamma1_coe_cuspForm, ModularFormClass.coe_modularForm] at this

/-- **Bounded denominators of an Atkin–Lehner image.** If a modular form `f` on `Γ₁(N)` has
algebraic coefficients, then one positive integer `D` makes every coefficient of `D • W_Q f` an
algebraic integer. -/
theorem exists_integral_multiple_qExpansion_coeff_atkinLehnerOperatorGamma1 (hQ : 0 < Q)
    (hQN : Q ∣ N) (h : IsAtkinLehnerMatrix N Q M) (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k)
    (hf : ∀ n, IsAlgebraic ℚ ((qExpansion 1 f).coeff n)) :
    ∃ D : ℕ, D ≠ 0 ∧ ∀ n,
      IsIntegral ℤ (D • (qExpansion 1 (atkinLehnerOperatorGamma1 hQ hQN h k f)).coeff n) :=
  ModularForm.exists_integral_multiple_qExpansion_coeff _
    (isAlgebraic_qExpansion_coeff_atkinLehnerOperatorGamma1 hQ hQN h f hf)

/-- **Bounded denominators of an Atkin–Lehner image**, for a cusp form `f` on `Γ₁(N)` with
algebraic coefficients. -/
theorem exists_integral_multiple_qExpansion_coeff_atkinLehnerOperatorGamma1Cusp (hQ : 0 < Q)
    (hQN : Q ∣ N) (h : IsAtkinLehnerMatrix N Q M) (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k)
    (hf : ∀ n, IsAlgebraic ℚ ((qExpansion 1 f).coeff n)) :
    ∃ D : ℕ, D ≠ 0 ∧ ∀ n,
      IsIntegral ℤ (D • (qExpansion 1 (atkinLehnerOperatorGamma1Cusp hQ hQN h k f)).coeff n) := by
  have := exists_integral_multiple_qExpansion_coeff_atkinLehnerOperatorGamma1 hQ hQN h
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k)
    (by simpa only [ModularFormClass.coe_modularForm] using hf)
  rwa [atkinLehnerOperatorGamma1_coe_cuspForm, ModularFormClass.coe_modularForm] at this

end TauCeti
