/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.RadonNikodym
public import TauCeti.InformationTheory.Hellinger.Integral
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.Composition.RadonNikodym
import TauCeti.InformationTheory.Hellinger.DataProcessing
import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous

/-!
# The Hellinger integral of composition-products

For finite measures `μ`, `ν` on `X` and finite kernels `κ`, `η` from `X` to `Y`, this file computes
the Hellinger integral of the joint laws `μ ⊗ₘ κ` and `ν ⊗ₘ η`. If `X` is countable or `Y` is
countably generated, it is
`∫⁻ x, (dμ/dξ)(x)^α (dν/dξ)(x)^(1-α) H_α(κ x, η x) dξ`
for every σ-finite measure `ξ` dominating `μ` and `ν` and every real `α`. For `ξ = μ + ν`, the joint
laws are dominated by `ξ ⊗ₘ (κ + η)`, and by `ProbabilityTheory.rnDeriv_measure_compProd` their
densities are the products of the densities of the measures and of the kernels. The general case
follows by `TauCeti.lintegral_rnDeriv_rpow_mul_rpow_mul`. The hypothesis on the spaces provides
jointly measurable densities of the kernels.

This formula fails without the hypothesis on the spaces. Let `μ = ν` be Lebesgue measure on
`X = [0, 1]`, let `Y` be `[0, 1]` with the σ-algebra of countable and co-countable sets, let `κ x`
be the Dirac mass at `x`, and let `η x` be the measure that is `0` on countable sets and `1` on
co-countable sets. Then `μ ⊗ₘ κ = μ ⊗ₘ η`, so the left side is `1`, but `κ x` and `η x` are
mutually singular for every `x`, so the right side is `0` for `0 < α < 1`.

For arbitrary spaces, two densities on `X × Y` depend on only countably many measurable subsets of
`Y`. So there is a measurable map `r` from `Y` to the Cantor space `ℕ → Bool`, which is countably
generated, such that replacing `κ` and `η` by their images under `r` does not change the Hellinger
integral of the joint laws.

## Main statements

* `ProbabilityTheory.Kernel.measurable_hellingerIntegral`: `x ↦ H_α(κ x, η x)` is measurable, if
  `X` is countable or `Y` is countably generated.
* `TauCeti.hellingerIntegral_compProd`: the formula above.
* `TauCeti.hellingerIntegral_compProd_right`: `H_α(μ ⊗ₘ κ, μ ⊗ₘ η) = ∫⁻ x, H_α(κ x, η x) dμ`, under
  the same hypothesis.
* `TauCeti.exists_measurable_hellingerIntegral_compProd_map_eq`: the reduction to kernels into the
  Cantor space, for arbitrary measurable spaces.

## References

* Ilya Mironov, *Rényi differential privacy*, CSF 2017, arXiv:1702.07476, version 3: the
  computation in the proof of Proposition 1, p. 4, where the same factorization is used for `α > 1`
  and probability laws with densities. The reduction to the Cantor space is not in the source.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

namespace ProbabilityTheory.Kernel

variable [MeasurableSpace.CountableOrCountablyGenerated X Y] (κ η : Kernel X Y) [IsFiniteKernel κ]
  [IsFiniteKernel η] (α : ℝ)

/-- For finite kernels `κ` and `η` from `X` to `Y`, with `X` countable or `Y` countably generated,
the Hellinger integral of `κ x` and `η x` is the integral of the jointly measurable kernel densities
with respect to `κ + η`. -/
theorem hellingerIntegral_eq_lintegral_rnDeriv_add (x : X) :
    TauCeti.hellingerIntegral α (κ x) (η x) =
      ∫⁻ y, κ.rnDeriv (κ + η) x y ^ α * η.rnDeriv (κ + η) x y ^ (1 - α) ∂(κ + η) x := by
  rw [TauCeti.hellingerIntegral_def, ← add_apply]
  refine lintegral_congr_ae ?_
  filter_upwards [rnDeriv_eq_rnDeriv_measure (κ := κ) (η := κ + η) (a := x),
    rnDeriv_eq_rnDeriv_measure (κ := η) (η := κ + η) (a := x)] with y hκ hη
  rw [hκ, hη]

/-- The Hellinger integral `x ↦ H_α(κ x, η x)` of two finite kernels from `X` to `Y` is measurable
when `X` is countable or `Y` is countably generated. -/
@[fun_prop]
theorem measurable_hellingerIntegral :
    Measurable fun x ↦ TauCeti.hellingerIntegral α (κ x) (η x) := by
  simp only [hellingerIntegral_eq_lintegral_rnDeriv_add κ η]
  exact Measurable.lintegral_kernel_prod_right (by fun_prop)

end ProbabilityTheory.Kernel

namespace TauCeti

section CountableOrCountablyGenerated

variable [MeasurableSpace.CountableOrCountablyGenerated X Y]

/-- The Hellinger integral of composition-products, disintegrated over the first factor: for finite
measures `μ`, `ν` dominated by a σ-finite measure `ξ`, finite kernels `κ`, `η` from `X` to `Y` and
every real `α`, if `X` is countable or `Y` is countably generated,
`H_α(μ ⊗ₘ κ, ν ⊗ₘ η) = ∫⁻ x, (dμ/dξ)(x)^α (dν/dξ)(x)^(1-α) H_α(κ x, η x) dξ`. -/
theorem hellingerIntegral_compProd (α : ℝ) {μ ν ξ : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] [SigmaFinite ξ] (hμ : μ ≪ ξ) (hν : ν ≪ ξ) (κ η : Kernel X Y)
    [IsFiniteKernel κ] [IsFiniteKernel η] :
    hellingerIntegral α (μ ⊗ₘ κ) (ν ⊗ₘ η) =
      ∫⁻ x, μ.rnDeriv ξ x ^ α * ν.rnDeriv ξ x ^ (1 - α) * hellingerIntegral α (κ x) (η x) ∂ξ := by
  -- It suffices to treat the finite dominating measure `ρ = μ + ν`.
  rw [← lintegral_rnDeriv_rpow_mul_rpow_mul hμ hν]
  have hμρ := Measure.absolutelyContinuous_self_add μ ν
  have hνρ := Measure.absolutelyContinuous_add_self μ ν
  set ρ := μ + ν
  have hκ (x : X) : κ x ≪ (κ + η) x := by
    rw [add_apply]
    exact Measure.absolutelyContinuous_self_add _ _
  have hη (x : X) : η x ≪ (κ + η) x := by
    rw [add_apply]
    exact Measure.absolutelyContinuous_add_self _ _
  rw [hellingerIntegral_eq_lintegral (hμρ.compProd (.of_forall hκ)) (hνρ.compProd (.of_forall hη))]
  calc ∫⁻ p, (μ ⊗ₘ κ).rnDeriv (ρ ⊗ₘ (κ + η)) p ^ α *
        (ν ⊗ₘ η).rnDeriv (ρ ⊗ₘ (κ + η)) p ^ (1 - α) ∂(ρ ⊗ₘ (κ + η))
      = ∫⁻ p, (μ.rnDeriv ρ p.1 * κ.rnDeriv (κ + η) p.1 p.2) ^ α *
          (ν.rnDeriv ρ p.1 * η.rnDeriv (κ + η) p.1 p.2) ^ (1 - α) ∂(ρ ⊗ₘ (κ + η)) := by
        refine lintegral_congr_ae ?_
        filter_upwards [rnDeriv_measure_compProd μ ρ κ (κ + η),
          rnDeriv_measure_compProd ν ρ η (κ + η)] with p hμκ hνη
        rw [hμκ, hνη]
    _ = ∫⁻ x, ∫⁻ y, (μ.rnDeriv ρ x * κ.rnDeriv (κ + η) x y) ^ α *
          (ν.rnDeriv ρ x * η.rnDeriv (κ + η) x y) ^ (1 - α) ∂(κ + η) x ∂ρ :=
        Measure.lintegral_compProd (by fun_prop)
    _ = ∫⁻ x, μ.rnDeriv ρ x ^ α * ν.rnDeriv ρ x ^ (1 - α) *
          hellingerIntegral α (κ x) (η x) ∂ρ := by
        refine lintegral_congr_ae ?_
        filter_upwards [μ.rnDeriv_lt_top ρ, ν.rnDeriv_lt_top ρ] with x hμx hνx
        rw [κ.hellingerIntegral_eq_lintegral_rnDeriv_add, ← lintegral_const_mul _ (by fun_prop)]
        refine lintegral_congr_ae ?_
        filter_upwards [κ.rnDeriv_lt_top (κ + η) (a := x), η.rnDeriv_lt_top (κ + η) (a := x)]
          with y hκy hηy
        rw [ENNReal.mul_rpow_of_ne_top hμx.ne hκy.ne, ENNReal.mul_rpow_of_ne_top hνx.ne hηy.ne,
          mul_mul_mul_comm]

/-- For joint laws with the same finite first marginal `μ`, the Hellinger integral is the average
of the Hellinger integrals of the kernels: `H_α(μ ⊗ₘ κ, μ ⊗ₘ η) = ∫⁻ x, H_α(κ x, η x) dμ` for finite
kernels `κ`, `η` from `X` to `Y` and every real `α`, if `X` is countable or `Y` is countably
generated. -/
theorem hellingerIntegral_compProd_right (α : ℝ) (μ : Measure X) [IsFiniteMeasure μ]
    (κ η : Kernel X Y) [IsFiniteKernel κ] [IsFiniteKernel η] :
    hellingerIntegral α (μ ⊗ₘ κ) (μ ⊗ₘ η) = ∫⁻ x, hellingerIntegral α (κ x) (η x) ∂μ := by
  rw [hellingerIntegral_compProd α .rfl .rfl]
  refine lintegral_congr_ae ?_
  filter_upwards [μ.rnDeriv_self] with x hx
  rw [hx, ENNReal.one_rpow, ENNReal.one_rpow, one_mul, one_mul]

end CountableOrCountablyGenerated

/-- For finite measures `μ`, `ν` on `X` and finite kernels `κ`, `η` from `X` to `Y`, there is a
measurable map `r` from `Y` to the Cantor space such that, for every real `α`, replacing `κ` and `η`
by their images under `r` does not change the Hellinger integral of `μ ⊗ₘ κ` and `ν ⊗ₘ η`. There is
no hypothesis on the measurable spaces `X` and `Y`. -/
theorem exists_measurable_hellingerIntegral_compProd_map_eq (μ ν : Measure X) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (κ η : Kernel X Y) [IsFiniteKernel κ] [IsFiniteKernel η] :
    ∃ r : Y → ℕ → Bool, Measurable r ∧ ∀ α, hellingerIntegral α (μ ⊗ₘ κ.map r) (ν ⊗ₘ η.map r) =
      hellingerIntegral α (μ ⊗ₘ κ) (ν ⊗ₘ η) := by
  set P := μ ⊗ₘ κ
  set Q := ν ⊗ₘ η
  obtain ⟨s, r, h, hs, hr, hh, hsr⟩ := ((P.measurable_rnDeriv (P + Q)).prodMk
    (Q.measurable_rnDeriv (P + Q))).exists_eq_measurable_comp_prodMap
  -- Only the second coordinate is replaced: the densities are functions of `(x, r y)`.
  obtain ⟨f, hf, hfr⟩ : ∃ f : X × (ℕ → Bool) → ℝ≥0∞ × ℝ≥0∞, Measurable f ∧
      (fun z ↦ (P.rnDeriv (P + Q) z, Q.rnDeriv (P + Q) z)) = f ∘ Prod.map id r :=
    ⟨h ∘ Prod.map s id, by fun_prop, by
      rw [hsr, Function.comp_assoc, Prod.map_comp_map, Function.comp_id, Function.id_comp]⟩
  have hP : P.rnDeriv (P + Q) = (Prod.fst ∘ f) ∘ Prod.map id r := by
    rw [Function.comp_assoc, ← hfr, Function.comp_def]
  have hQ : Q.rnDeriv (P + Q) = (Prod.snd ∘ f) ∘ Prod.map id r := by
    rw [Function.comp_assoc, ← hfr, Function.comp_def]
  refine ⟨r, hr, fun α ↦ ?_⟩
  rw [Measure.compProd_map hr, Measure.compProd_map hr]
  refine hellingerIntegral_map_of_eq_withDensity_comp (μ := P + Q) (by fun_prop) ?_ ?_
    (measurable_fst.comp hf).aemeasurable (measurable_snd.comp hf).aemeasurable α
  · rw [← hP, Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_self_add P Q)]
  · rw [← hQ, Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_add_self P Q)]

end TauCeti
