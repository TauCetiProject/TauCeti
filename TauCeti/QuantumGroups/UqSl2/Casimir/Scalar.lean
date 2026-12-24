/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.Casimir.Basic
public import TauCeti.QuantumGroups.UqSl2.LadderModule.Basic
public import TauCeti.QuantumGroups.UqSl2.Verma.Basic

import Mathlib.Tactic

/-!
# The Casimir scalar on Verma modules and on ladder modules

The quantum Casimir element `Ω = F E + (q K + q⁻¹ K⁻¹) / (q - q⁻¹)²` of `UqSl2 q` acts by a
scalar on the two standard families of highest-weight modules.

* On the Verma module `M(μ)` it acts by `casimirScalar q μ = (q μ + q⁻¹ μ⁻¹) / (q - q⁻¹)²`,
  for every complex `q` and `μ`: `Ω` acts by this scalar on the highest vector `v₀`, which
  generates `M(μ)`, and `Ω` is central.
* On the signed ladder module `L_m^ε` it acts by
  `casimirScalar q (ε q^m) = ε (q^(m+1) + q^(-(m+1))) / (q - q⁻¹)²`, for every nonzero `q`.
  This is a direct computation on the ladder basis, so it needs no genericity of `q`: on `v_j`,
  `F E` acts by `ε [m - j + 1]_q [j]_q` and the toral term by
  `ε (q^(m - 2j + 1) + q^(2j - m - 1)) / (q - q⁻¹)²`, and these add up to the scalar by
  `(a - a⁻¹)(b - b⁻¹) + a b⁻¹ + a⁻¹ b = a b + a⁻¹ b⁻¹` with `a = q^(m - j + 1)`, `b = q^j`.
  At `q = ±1` all three terms vanish, through Lean's `x / 0 = 0`.

## Main results

* `TauCeti.UqSl2.VermaModule.casimir_smul`: `Ω` acts on `M(μ)` by `casimirScalar q μ`.
* `TauCeti.UqSl2.LadderModule.casimir_smul_vec`: `Ω` acts on the ladder vector `v_j` of `L_m^ε`
  by `casimirScalar q (ε q^m)`.
* `TauCeti.UqSl2.LadderModule.casimir_smul`: `Ω` acts on `L_m^ε` by `casimirScalar q (ε q^m)`.

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Section VI.4, Proposition 4.4
  and Example 1, formula (4.3), p. 132; the modules `V_(ε,n)` of Section VI.3.
-/

public section

namespace TauCeti.UqSl2

variable {q : ℂ}

namespace VermaModule

/-- The Casimir element acts on the Verma module `M(μ)` by `casimirScalar q μ`. -/
theorem casimir_smul {μ : ℂ} (x : VermaModule q μ) :
    casimir q • x = casimirScalar q μ • x := by
  obtain ⟨a, rfl⟩ := mk_surjective x
  rw [mk_eq_smul_vec_zero]
  exact casimir_smul_smul_of_e_smul_eq_zero (mem_weightSpace_iff.mpr k_smul_vec_zero)
    e_smul_vec_zero a

end VermaModule

namespace LadderModule

/-- The scalar identity behind the action of the Casimir element on the ladder vector `v_j` of
`L_m^ε`: `ε [m - j + 1]_q [j]_q + ε (q q^(m - 2j) + q⁻¹ q^(2j - m)) / (q - q⁻¹)²` is
`ε (q^(m+1) + q^(-(m+1))) / (q - q⁻¹)²`. -/
private theorem casimir_scalar_identity (m : ℕ) (j : ℤ) (ε : ℂ) :
    ε * quantumInteger q (m - j + 1) * quantumInteger q j +
        ((q - q⁻¹) ^ 2)⁻¹ * (q * (ε * q ^ ((m : ℤ) - 2 * j)) + q⁻¹ * (ε * q ^ (2 * j - m))) =
      ε * (q ^ (m + 1) + q⁻¹ ^ (m + 1)) / (q - q⁻¹) ^ 2 := by
  rcases eq_or_ne (q - q⁻¹) 0 with hd | hd
  · simp [quantumInteger_def, hd]
  have hq := ne_zero_of_sub_inv_ne_zero hd
  have hb : q ^ j ≠ 0 := zpow_ne_zero j hq
  have hc : q ^ ((m : ℤ) + 1) ≠ 0 := zpow_ne_zero _ hq
  -- Write every power of `q` through `b = q^j` and `c = q^(m+1)`.
  have hcN : q ^ (m + 1) = q ^ ((m : ℤ) + 1) := by
    rw [← zpow_natCast]
    push_cast
    rfl
  have h1 : q ^ ((m : ℤ) - j + 1) = q ^ ((m : ℤ) + 1) * (q ^ j)⁻¹ := by
    rw [show (m : ℤ) - j + 1 = ((m : ℤ) + 1) - j by ring, zpow_sub₀ hq, div_eq_mul_inv]
  have h2 : q ^ (-((m : ℤ) - j + 1)) = (q ^ ((m : ℤ) + 1))⁻¹ * q ^ j := by
    rw [zpow_neg, h1, mul_inv, inv_inv]
  have h3 : q ^ ((m : ℤ) - 2 * j) = q ^ ((m : ℤ) + 1) * (q ^ j)⁻¹ * (q ^ j)⁻¹ * q⁻¹ := by
    rw [show (m : ℤ) - 2 * j = ((m : ℤ) + 1) - j - j - 1 by ring, zpow_sub₀ hq, zpow_sub₀ hq,
      zpow_sub₀ hq, zpow_one, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  have h4 : q ^ (2 * j - m) = q * q ^ j * q ^ j * (q ^ ((m : ℤ) + 1))⁻¹ := by
    rw [show 2 * j - (m : ℤ) = j + j - ((m : ℤ) + 1) + 1 by ring, zpow_add_one₀ hq,
      zpow_sub₀ hq, zpow_add₀ hq, div_eq_mul_inv]
    ring
  rw [quantumInteger_def, quantumInteger_def, h1, h2, zpow_neg, h3, h4, inv_pow, hcN]
  generalize q ^ j = b at hb ⊢
  generalize q ^ ((m : ℤ) + 1) = c at hc ⊢
  field_simp
  ring

variable {m : ℕ} {ε : ℤˣ} [Fact (q ≠ 0)]

/-- The Casimir element acts on the ladder vector `v_j` of `L_m^ε` by
`casimirScalar q (ε q^m) = ε (q^(m+1) + q^(-(m+1))) / (q - q⁻¹)²`. -/
theorem casimir_smul_vec (j : ℤ) :
    casimir q • vec q m ε j = casimirScalar q (ε * q ^ m) • vec q m ε j := by
  rw [casimir_def, add_smul, mul_smul, e_smul_vec, smul_comm, f_smul_vec, sub_add_cancel,
    smul_assoc, add_smul, smul_assoc, smul_assoc, k_smul_vec, kInv_smul_vec,
    casimirScalar_units_mul_pow]
  match_scalars
  linear_combination casimir_scalar_identity (q := q) m j ((ε : ℤ) : ℂ)

/-- The Casimir element acts on the ladder module `L_m^ε` by
`casimirScalar q (ε q^m) = ε (q^(m+1) + q^(-(m+1))) / (q - q⁻¹)²`. -/
theorem casimir_smul (x : LadderModule q m ε) :
    casimir q • x = casimirScalar q (ε * q ^ m) • x := by
  have h : rep q m ε (casimir q) = casimirScalar q (ε * q ^ m) • LinearMap.id :=
    (basis q m ε).ext fun i => by
      rw [LinearMap.smul_apply, LinearMap.id_apply, ← smul_def, ← vec_coe, casimir_smul_vec]
  rw [smul_def, h, LinearMap.smul_apply, LinearMap.id_apply]

end LadderModule

end TauCeti.UqSl2
