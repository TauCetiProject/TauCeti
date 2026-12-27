/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Distribution.Amice.AddChar
public import TauCeti.NumberTheory.Padics.Distribution.Mul.AddChar
import TauCeti.NumberTheory.Padics.AddChar.Basic

/-!
# The Amice transform of a character twist

Let `K` be a complete ultrametric normed `ℚ_p`-algebra and field, `t ∈ K` with `‖t‖ < 1`, and
`χ_t(x) = (1 + t) ^ x`. Twisting a locally analytic distribution `μ` on `ℤ_p` by `χ_t`
(`TauCeti.LocallyAnalyticDistribution.mulAddChar`) substitutes `(1 + t)(1 + T) - 1` into its
Amice transform:

`A_{χ_t μ}(T) = A_μ((1 + t)(1 + T) - 1)`.

The substituted series has constant term `t`, which need not vanish, so this is not a formal
substitution of power series. It holds in two forms.

* Coefficientwise, as a convergent series: since
  `((1 + t)(1 + T) - 1) ^ m = (t + (1 + t) T) ^ m` has coefficient
  `(m choose n) (1 + t) ^ n t ^ (m - n)` at `Tⁿ`, the `n`-th moment of `χ_t μ` is
  `∑ₘ bₘ (m choose n) (1 + t) ^ n t ^ (m - n)`, where `bₘ` are the moments of `μ`
  (`hasSum_coeff_amiceTransform_mulAddChar`). Indeed `μ` takes on every locally analytic function
  the value `∑ₘ bₘ aₘ`, where `aₘ` are its Mahler coefficients, and those of
  `x ↦ (x choose n) (1 + t) ^ x` are `(m choose n) (1 + t) ^ n t ^ (m - n)`
  (`PadicInt.mahlerEquiv_eq_choose_smul_of_coe_eq_mahler_smul`).
* By evaluation on the open unit disc: for `‖w‖ < 1`, the value of `A_{χ_t μ}` at `w` is that of
  `A_μ` at `(1 + t)(1 + w) - 1`, again a point of the open unit disc
  (`evalAt_amiceTransform_mulAddChar`). Both values are integrals of characters, and
  `χ_t χ_w = χ_{(1 + t)(1 + w) - 1}`.

## Main results

* `TauCeti.LocallyAnalyticDistribution.hasSum_coeff_amiceTransform_mulAddChar`: the moments of
  `χ_t μ` as convergent series in those of `μ`.
* `TauCeti.LocallyAnalyticDistribution.evalAt_amiceTransform_mulAddChar`:
  `A_{χ_t μ}(w) = A_μ((1 + t)(1 + w) - 1)` for `‖w‖ < 1`.

## References

* P. Colmez, *Fonctions d'une variable p-adique*, Astérisque 330 (2010), §II.4.
-/

public section

open Filter Topology

variable {p : ℕ} [hp : Fact p.Prime]

namespace TauCeti

namespace LocallyAnalyticDistribution

open AnalyticStage LocallyAnalytic

variable {K : Type*} [NontriviallyNormedField K] [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K]
  [Module ℚ_[p] K] [IsBoundedSMul ℚ_[p] K] [IsUltrametricDist K] [CompleteSpace K]

/-- **The moments of a character twist.** For `‖t‖ < 1`, the `n`-th moment of `χ_t μ` is the
convergent series `∑ₘ bₘ (m choose n) (1 + t) ^ n t ^ (m - n)` in the moments `bₘ` of `μ`: the
coefficient of `Tⁿ` in `A_μ((1 + t)(1 + T) - 1) = ∑ₘ bₘ (t + (1 + t) T) ^ m`. -/
theorem hasSum_coeff_amiceTransform_mulAddChar {t : K} (ht : ‖t‖ < 1)
    (μ : LocallyAnalyticDistribution p K) (n : ℕ) :
    HasSum (fun m ↦ (amiceTransform μ).coeff m * m.choose n • ((1 + t) ^ n * t ^ (m - n)))
      ((amiceTransform (mulAddChar t ht μ)).coeff n) := by
  rw [coeff_amiceTransform, coe_mulAddChar_apply]
  refine (hasSum_coeff_amiceTransform_smul_mahlerEquiv μ _).congr_fun fun m ↦ ?_
  rw [PadicInt.mahlerEquiv_eq_choose_smul_of_coe_eq_mahler_smul
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ht) n (fun x ↦ ?_) m, smul_eq_mul]
  rw [LocallyAnalytic.eval_mulAddChar, eval_mahlerTerm, PadicInt.mahlerTerm_apply,
    mul_smul_comm, mul_one]

/-- **The Amice transform of a character twist, on the open unit disc.** For `‖t‖, ‖w‖ < 1`, the
Amice transform of `χ_t μ` takes at `w` the value of the Amice transform of `μ` at
`(1 + t)(1 + w) - 1`. -/
theorem evalAt_amiceTransform_mulAddChar {t : K} (ht : ‖t‖ < 1)
    (μ : LocallyAnalyticDistribution p K) {w : K} (hw : ‖w‖ < 1) :
    (amiceTransform (mulAddChar t ht μ)).evalAt w =
      (amiceTransform μ).evalAt ((1 + t) * (1 + w) - 1) := by
  obtain ⟨k, hk⟩ := exists_lt_amiceRadius (p := p) hw
  have hu := norm_mul_sub_one_lt le_rfl (a := 1 + t) (b := 1 + w) (by simpa using ht)
    (by simpa using hw)
  have hrt := tendsto_pow_atTop_nhds_zero_of_norm_lt_one ht
  have hrw := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hw
  have hru := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hu
  rw [← stage_addCharExpansion _ hk, stage_apply, coe_mulAddChar_apply,
    apply_eq_evalAt_amiceTransform μ hru]
  -- The product `χ_t χ_w` is the character `χ_{(1 + t)(1 + w) - 1}`.
  ext x
  rw [LocallyAnalytic.eval_mulAddChar, eval_ofStage, eval_addCharExpansion K hk hrw,
    ← PadicInt.addChar_of_value_at_one_mul_addChar_of_value_at_one hrt hrw hru, mul_apply]

end LocallyAnalyticDistribution

end TauCeti
