/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.RadonNikodym
public import TauCeti.InformationTheory.Hellinger.Integral
import Mathlib.Probability.Kernel.Composition.RadonNikodym
import Mathlib.Probability.Kernel.Composition.WithDensity
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous

/-!
# The Hellinger integral of joint laws

Let `P` and `Q` be finite measures on `X` and let `κ`, `η` be finite kernels from `X` to `Y`. This
file computes the Hellinger integral `H_α` of the joint laws `P ⊗ₘ κ` and `Q ⊗ₘ η`.

The two joint laws differ in the first marginal and in the kernel. The effect of the marginals is
carried by one measure, the geometric mean `ρ = Q.withDensity ((dP/dQ)^α)` of `P` and `Q`, whose
mass is `H_α(P, Q)`: the joint laws `ρ ⊗ₘ κ` and `ρ ⊗ₘ η`, with the same first marginal, have the
Hellinger integral of `P ⊗ₘ κ` and `Q ⊗ₘ η`. No hypothesis is made on the measurable spaces. This is
the chain rule for the Rényi divergence before taking logarithms.

If `X` is countable or `Y` is countably generated, `H_α(κ x, η x)` is a measurable function of `x`,
and the Hellinger integral of the joint laws is its integral against `ρ`.

## Main statements

* `TauCeti.hellingerIntegral_withDensity_rnDeriv_rpow_compProd`:
  `H_α(ρ ⊗ₘ κ, ρ ⊗ₘ η) = H_α(P ⊗ₘ κ, Q ⊗ₘ η)` if `α < 1` or `P ≪ Q`, and if `H_α(P, Q) ≠ ∞`.
  `TauCeti.hellingerIntegral_smul_withDensity_rnDeriv_rpow_compProd` is the version for a multiple
  of `ρ`, such as the probability measure `(H_α(P, Q))⁻¹ • ρ`.
* `ProbabilityTheory.Kernel.measurable_hellingerIntegral`: measurability of `x ↦ H_α(κ x, η x)`.
* `TauCeti.hellingerIntegral_compProd_eq_lintegral`:
  `H_α(P ⊗ₘ κ, Q ⊗ₘ η) = ∫⁻ (dP/dQ)^α H_α(κ x, η x) dQ(x)` if `α < 1` or `P ≪ Q`.
* `TauCeti.hellingerIntegral_compProd_right`: `H_α(μ ⊗ₘ κ, μ ⊗ₘ η) = ∫⁻ H_α(κ x, η x) dμ(x)`.

The case of equal kernels, `H_α(P ⊗ₘ κ, Q ⊗ₘ κ) = H_α(P, Q)`, is
`TauCeti.hellingerIntegral_compProd_left`.

## Provenance

The reduction to the geometric mean follows the proof of the chain rule in Statlib
(https://github.com/stat-lib/statlib), commit `8c95743db43600d829d675bf3f8675be65e1ef10`,
Apache 2.0, Copyright (c) 2026 Rémy Degenne: file `Statlib/Divergence/Renyi/ChainRule.lean` by Rémy
Degenne, declaration `renyiDiv_compProd_eq_add_condRenyiDiv_of_isProbabilityMeasure`.

## References

* Yury Polyanskiy and Yihong Wu, *Information Theory: From Coding to Learning*, Cambridge
  University Press (2025), Section 7.12.
-/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

namespace TauCeti

variable {P Q : Measure X} {κ η : Kernel X Y} {α : ℝ}

/-- The Hellinger integral of two joint laws whose first marginals have finite densities `f` and
`g` relative to `ζ`: the densities of the marginals factor out. -/
private lemma hellingerIntegral_withDensity_compProd (ζ : Measure X) [IsFiniteMeasure ζ]
    [IsFiniteKernel κ] [IsFiniteKernel η] {f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hf' : ∫⁻ x, f x ∂ζ ≠ ∞) (hg' : ∫⁻ x, g x ∂ζ ≠ ∞) (α : ℝ) :
    hellingerIntegral α (ζ.withDensity f ⊗ₘ κ) (ζ.withDensity g ⊗ₘ η) =
      ∫⁻ z, f z.1 ^ α * g z.1 ^ (1 - α) *
        ((ζ ⊗ₘ κ).rnDeriv (ζ ⊗ₘ (κ + η)) z ^ α * (ζ ⊗ₘ η).rnDeriv (ζ ⊗ₘ (κ + η)) z ^ (1 - α))
          ∂(ζ ⊗ₘ (κ + η)) := by
  have := isFiniteMeasure_withDensity hf'
  have := isFiniteMeasure_withDensity hg'
  have hκ : ζ ⊗ₘ κ ≪ ζ ⊗ₘ (κ + η) := by
    rw [Measure.compProd_add_right]; exact Measure.absolutelyContinuous_self_add _ _
  have hη : ζ ⊗ₘ η ≪ ζ ⊗ₘ (κ + η) := by
    rw [Measure.compProd_add_right]; exact Measure.absolutelyContinuous_add_self _ _
  have key {ξ : Kernel X Y} [IsFiniteKernel ξ] (hξ : ζ ⊗ₘ ξ ≪ ζ ⊗ₘ (κ + η)) {u : X → ℝ≥0∞}
      (hu : Measurable u) : ζ.withDensity u ⊗ₘ ξ = (ζ ⊗ₘ (κ + η)).withDensity
        fun z ↦ (ζ ⊗ₘ ξ).rnDeriv (ζ ⊗ₘ (κ + η)) z * u z.1 := by
    rw [Measure.withDensity_compProd hu, ← Pi.mul_def,
      withDensity_mul _ (Measure.measurable_rnDeriv _ _) (by fun_prop),
      Measure.withDensity_rnDeriv_eq _ _ hξ]
  have hne {u : X → ℝ≥0∞} (hu : Measurable u) (hu' : ∫⁻ x, u x ∂ζ ≠ ∞) :
      ∀ᵐ z ∂(ζ ⊗ₘ (κ + η)), u z.1 ≠ ∞ :=
    Measure.ae_compProd_of_ae_fst _ (hu (measurableSet_singleton ∞)).compl
      ((ae_lt_top hu hu').mono fun _ h ↦ h.ne)
  rw [hellingerIntegral_eq_lintegral_of_eq_withDensity (key hκ hf) (key hη hg) (by fun_prop)
    (by fun_prop)]
  refine lintegral_congr_ae ?_
  filter_upwards [hne hf hf', hne hg hg', (ζ ⊗ₘ κ).rnDeriv_ne_top (ζ ⊗ₘ (κ + η)),
    (ζ ⊗ₘ η).rnDeriv_ne_top (ζ ⊗ₘ (κ + η))] with z hfz hgz hkz hhz
  rw [ENNReal.mul_rpow_of_ne_top hkz hfz, ENNReal.mul_rpow_of_ne_top hhz hgz]
  ring

/-- The Hellinger integral of two joint laws, in terms of the density of `P` with respect to `Q`. -/
private lemma hellingerIntegral_compProd_eq_lintegral_rnDeriv_rpow_mul [IsFiniteMeasure P]
    [IsFiniteMeasure Q] [IsFiniteKernel κ] [IsFiniteKernel η] (h : α < 1 ∨ P ≪ Q) :
    hellingerIntegral α (P ⊗ₘ κ) (Q ⊗ₘ η) =
      ∫⁻ z, P.rnDeriv Q z.1 ^ α *
        ((Q ⊗ₘ κ).rnDeriv (Q ⊗ₘ (κ + η)) z ^ α * (Q ⊗ₘ η).rnDeriv (Q ⊗ₘ (κ + η)) z ^ (1 - α))
          ∂(Q ⊗ₘ (κ + η)) := by
  -- Only the part of `P` that is absolutely continuous with respect to `Q` contributes.
  have hP : hellingerIntegral α (P ⊗ₘ κ) (Q ⊗ₘ η) =
      hellingerIntegral α (Q.withDensity (P.rnDeriv Q) ⊗ₘ κ) (Q.withDensity 1 ⊗ₘ η) := by
    rw [withDensity_one]
    rcases h with hα | hPQ
    · rw [hellingerIntegral_eq_lintegral_rnDeriv_rpow (.inl hα),
        hellingerIntegral_eq_lintegral_rnDeriv_rpow (.inl hα)]
      refine lintegral_congr_ae ?_
      filter_upwards [rnDeriv_compProd_withDensity_rnDeriv P Q κ η] with z hz
      rw [hz]
    · rw [Measure.withDensity_rnDeriv_eq _ _ hPQ]
  rw [hP, hellingerIntegral_withDensity_compProd Q (P.measurable_rnDeriv Q) measurable_one
    (Measure.lintegral_rnDeriv_lt_top P Q).ne (by simp)]
  simp only [Pi.one_apply, ENNReal.one_rpow, mul_one]

/-- **Change of the first marginals**, with a constant factor. If `α < 1` or `P ≪ Q`, and if the
Hellinger integral of `P` and `Q` is finite, then replacing `P` and `Q` in the joint laws
`P ⊗ₘ κ` and `Q ⊗ₘ η` by the same measure `c • Q.withDensity ((dP/dQ)^α)` multiplies the Hellinger
integral of order `α` by `c`. For `c⁻¹ = H_α(P, Q)` this measure is the normalized geometric mean
of `P` and `Q`. -/
theorem hellingerIntegral_smul_withDensity_rnDeriv_rpow_compProd [IsFiniteMeasure P]
    [IsFiniteMeasure Q] [IsFiniteKernel κ] [IsFiniteKernel η] (h : α < 1 ∨ P ≪ Q)
    (hH : hellingerIntegral α P Q ≠ ∞) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    hellingerIntegral α ((c • Q.withDensity fun x ↦ P.rnDeriv Q x ^ α) ⊗ₘ κ)
        ((c • Q.withDensity fun x ↦ P.rnDeriv Q x ^ α) ⊗ₘ η) =
      c * hellingerIntegral α (P ⊗ₘ κ) (Q ⊗ₘ η) := by
  have hr : Measurable fun x ↦ P.rnDeriv Q x ^ α := by fun_prop
  rw [hellingerIntegral_eq_lintegral_rnDeriv_rpow h] at hH
  have hcr : ∫⁻ x, (c • fun x ↦ P.rnDeriv Q x ^ α) x ∂Q ≠ ∞ := by
    simpa [lintegral_const_mul c hr] using ENNReal.mul_ne_top hc hH
  rw [hellingerIntegral_compProd_eq_lintegral_rnDeriv_rpow_mul h, ← withDensity_smul c hr,
    hellingerIntegral_withDensity_compProd Q (hr.const_smul c) (hr.const_smul c) hcr hcr,
    ← lintegral_const_mul' _ _ hc]
  refine lintegral_congr_ae ?_
  have hne : ∀ᵐ z ∂(Q ⊗ₘ (κ + η)), P.rnDeriv Q z.1 ^ α ≠ ∞ :=
    Measure.ae_compProd_of_ae_fst _ (hr (measurableSet_singleton ∞)).compl
      ((ae_lt_top hr hH).mono fun _ h ↦ h.ne)
  filter_upwards [hne] with z hz
  -- `u^α u^(1-α) = u` for `u = c (dP/dQ)^α`, which is finite.
  have hu : (c * P.rnDeriv Q z.1 ^ α) ^ α * (c * P.rnDeriv Q z.1 ^ α) ^ (1 - α) =
      c * P.rnDeriv Q z.1 ^ α := by
    rcases eq_or_ne (c * P.rnDeriv Q z.1 ^ α) 0 with h0 | h0
    · rw [h0, ENNReal.zero_rpow_mul_zero_rpow_one_sub]
    · rw [← ENNReal.rpow_add _ _ h0 (ENNReal.mul_ne_top hc hz), add_sub_cancel, ENNReal.rpow_one]
  simp only [Pi.smul_apply, smul_eq_mul, hu, mul_assoc]

/-- **Change of the first marginals.** If `α < 1` or `P ≪ Q`, and if the Hellinger integral of
`P` and `Q` is finite, then the Hellinger integral of order `α` of `P ⊗ₘ κ` and `Q ⊗ₘ η` does not
change when `P` and `Q` are both replaced by `Q.withDensity ((dP/dQ)^α)`, the geometric mean of `P`
and `Q` with weights `α` and `1 - α`. No hypothesis is made on the measurable spaces. -/
theorem hellingerIntegral_withDensity_rnDeriv_rpow_compProd [IsFiniteMeasure P]
    [IsFiniteMeasure Q] [IsFiniteKernel κ] [IsFiniteKernel η] (h : α < 1 ∨ P ≪ Q)
    (hH : hellingerIntegral α P Q ≠ ∞) :
    hellingerIntegral α ((Q.withDensity fun x ↦ P.rnDeriv Q x ^ α) ⊗ₘ κ)
        ((Q.withDensity fun x ↦ P.rnDeriv Q x ^ α) ⊗ₘ η) =
      hellingerIntegral α (P ⊗ₘ κ) (Q ⊗ₘ η) := by
  simpa using hellingerIntegral_smul_withDensity_rnDeriv_rpow_compProd (κ := κ) (η := η) h hH
    ENNReal.one_ne_top

section CountableOrCountablyGenerated

variable [MeasurableSpace.CountableOrCountablyGenerated X Y]

/-- The Hellinger integral of `κ x` and `η x` is computed by the densities of the kernels `κ` and
`η` relative to `κ + η`. -/
private lemma hellingerIntegral_apply_eq_lintegral (κ η : Kernel X Y) [IsFiniteKernel κ]
    [IsFiniteKernel η] (α : ℝ) (x : X) :
    hellingerIntegral α (κ x) (η x) =
      ∫⁻ y, κ.rnDeriv (κ + η) x y ^ α * η.rnDeriv (κ + η) x y ^ (1 - α) ∂((κ + η) x) := by
  rw [hellingerIntegral_def, ← add_apply]
  refine lintegral_congr_ae ?_
  filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := κ + η) (a := x),
    Kernel.rnDeriv_eq_rnDeriv_measure (κ := η) (η := κ + η) (a := x)] with y hκ hη
  rw [hκ, hη]

/-- The Hellinger integral `x ↦ H_α(κ x, η x)` of two finite kernels from `X` to `Y` is measurable,
if `X` is countable or `Y` is countably generated. -/
@[fun_prop]
theorem _root_.ProbabilityTheory.Kernel.measurable_hellingerIntegral (κ η : Kernel X Y)
    [IsFiniteKernel κ] [IsFiniteKernel η] (α : ℝ) :
    Measurable fun x ↦ hellingerIntegral α (κ x) (η x) := by
  simp only [hellingerIntegral_apply_eq_lintegral]
  exact Measurable.lintegral_kernel_prod_right (by fun_prop)

/-- **Disintegration of the Hellinger integral.** If `α < 1` or `P ≪ Q`, the Hellinger integral of
order `α` of `P ⊗ₘ κ` and `Q ⊗ₘ η` is `∫⁻ (dP/dQ)^α H_α(κ x, η x) dQ(x)`, if `X` is countable or `Y`
is countably generated. -/
theorem hellingerIntegral_compProd_eq_lintegral [IsFiniteMeasure P] [IsFiniteMeasure Q]
    [IsFiniteKernel κ] [IsFiniteKernel η] (h : α < 1 ∨ P ≪ Q) :
    hellingerIntegral α (P ⊗ₘ κ) (Q ⊗ₘ η) =
      ∫⁻ x, P.rnDeriv Q x ^ α * hellingerIntegral α (κ x) (η x) ∂Q := by
  calc hellingerIntegral α (P ⊗ₘ κ) (Q ⊗ₘ η)
      = ∫⁻ z, P.rnDeriv Q z.1 ^ α * (κ.rnDeriv (κ + η) z.1 z.2 ^ α *
          η.rnDeriv (κ + η) z.1 z.2 ^ (1 - α)) ∂(Q ⊗ₘ (κ + η)) := by
        rw [hellingerIntegral_compProd_eq_lintegral_rnDeriv_rpow_mul h]
        refine lintegral_congr_ae ?_
        filter_upwards [rnDeriv_measure_compProd_right Q κ (κ + η),
          rnDeriv_measure_compProd_right Q η (κ + η)] with z hκ hη
        rw [hκ, hη]
    _ = ∫⁻ x, P.rnDeriv Q x ^ α * hellingerIntegral α (κ x) (η x) ∂Q := by
        rw [Measure.lintegral_compProd (by fun_prop)]
        refine lintegral_congr fun x ↦ ?_
        rw [hellingerIntegral_apply_eq_lintegral, ← lintegral_const_mul _ (by fun_prop)]

/-- The Hellinger integral of `μ ⊗ₘ κ` and `μ ⊗ₘ η` is the average `∫⁻ H_α(κ x, η x) dμ(x)`, for
every order, if `X` is countable or `Y` is countably generated. -/
theorem hellingerIntegral_compProd_right (α : ℝ) (μ : Measure X) [IsFiniteMeasure μ]
    (κ η : Kernel X Y) [IsFiniteKernel κ] [IsFiniteKernel η] :
    hellingerIntegral α (μ ⊗ₘ κ) (μ ⊗ₘ η) = ∫⁻ x, hellingerIntegral α (κ x) (η x) ∂μ := by
  rw [hellingerIntegral_compProd_eq_lintegral (.inr .rfl)]
  refine lintegral_congr_ae ?_
  filter_upwards [μ.rnDeriv_self] with x hx
  rw [hx, ENNReal.one_rpow, one_mul]

end CountableOrCountablyGenerated

end TauCeti
