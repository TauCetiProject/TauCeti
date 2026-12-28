/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.RadonNikodym
public import TauCeti.InformationTheory.Hellinger.Integral
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.Probability.Kernel.Composition.WithDensity
import TauCeti.InformationTheory.Hellinger.DataProcessing
import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# The Hellinger integral of composition-products

For σ-finite measures `μ`, `ν` on `X` and finite kernels `κ`, `η` from `X` to `Y`, this file
computes the Hellinger integral of the joint laws `μ ⊗ₘ κ` and `ν ⊗ₘ η`. If `X` is countable or `Y`
is countably generated, it is
`∫⁻ x, (dμ/dξ)(x)^α (dν/dξ)(x)^(1-α) H_α(κ x, η x) dξ`
for every σ-finite measure `ξ` dominating `μ` and `ν` and every real `α`: the joint laws are
dominated by `ξ ⊗ₘ (κ + η)`, and their densities are the products of the densities of the measures
and of the kernels. The hypothesis on the spaces provides jointly measurable densities of the
kernels.

This formula fails without the hypothesis on the spaces. Let `μ = ν` be Lebesgue measure on
`X = [0, 1]`, let `Y` be `[0, 1]` with the σ-algebra of countable and co-countable sets, let `κ x`
be the Dirac mass at `x`, and let `η x` be the measure that is `0` on countable sets and `1` on
co-countable sets. Then `μ ⊗ₘ κ = μ ⊗ₘ η`, so the left side is `1`, but `κ x` and `η x` are
mutually singular for every `x`, so the right side is `0` for `0 < α < 1`.

For arbitrary spaces, two densities on `X × Y` depend on only countably many measurable subsets of
`Y`. So for σ-finite measures `P` and `Q` on `X × Y` there is a measurable map `r` from `Y` to the
Cantor space `ℕ → Bool`, which is countably generated, such that the images of `P` and `Q` under
`(x, y) ↦ (x, r y)` have the Hellinger integral of `P` and `Q`. For `P = μ ⊗ₘ κ` and `Q = ν ⊗ₘ η`
these images are the composition-products with the images of `κ` and `η` under `r`.

## Main statements

* `ProbabilityTheory.Kernel.measurable_hellingerIntegral`: `x ↦ H_α(κ x, η x)` is measurable, if
  `X` is countable or `Y` is countably generated.
* `MeasureTheory.Measure.exists_measurable_hellingerIntegral_map_prodMap_eq`: the reduction to the
  Cantor space for σ-finite measures on `X × Y`, for arbitrary measurable spaces.
* `MeasureTheory.Measure.exists_measurable_hellingerIntegral_compProd_map_eq`: the same reduction
  for the s-finite kernels of two σ-finite composition-products.
* `TauCeti.hellingerIntegral_compProd`: the formula above.
* `TauCeti.hellingerIntegral_compProd_right`: `H_α(μ ⊗ₘ κ, μ ⊗ₘ η) = ∫⁻ x, H_α(κ x, η x) dμ`, under
  the same hypothesis.
* `TauCeti.hellingerIntegral_compProd_ne_top`: for `0 ≤ α ≤ 1` and arbitrary measurable spaces,
  `H_α(μ ⊗ₘ κ, ν ⊗ₘ η)` is finite if `H_α(μ, ν)` is.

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

namespace MeasureTheory.Measure

/-- For σ-finite measures `P` and `Q` on `X × Y`, there is a measurable map `r` from `Y` to the
Cantor space such that, for every real `α`, the images of `P` and `Q` under `(x, y) ↦ (x, r y)` have
the Hellinger integral of `P` and `Q`. There is no hypothesis on the measurable spaces `X` and
`Y`. -/
theorem exists_measurable_hellingerIntegral_map_prodMap_eq (P Q : Measure (X × Y))
    [SigmaFinite P] [SigmaFinite Q] :
    ∃ r : Y → ℕ → Bool, Measurable r ∧ ∀ α, TauCeti.hellingerIntegral α (P.map (Prod.map id r))
      (Q.map (Prod.map id r)) = TauCeti.hellingerIntegral α P Q := by
  -- The image of a σ-finite dominating measure need not be σ-finite, so a finite one is taken.
  set ρ := (P + Q).toFinite
  obtain ⟨s, r, h, hs, hr, hh, hsr⟩ :=
    ((P.measurable_rnDeriv ρ).prodMk (Q.measurable_rnDeriv ρ)).exists_eq_measurable_comp_prodMap
  -- Only the second coordinate is replaced: the densities are functions of `(x, r y)`.
  obtain ⟨f, hf, hfr⟩ : ∃ f : X × (ℕ → Bool) → ℝ≥0∞ × ℝ≥0∞, Measurable f ∧
      (fun z ↦ (P.rnDeriv ρ z, Q.rnDeriv ρ z)) = f ∘ Prod.map id r :=
    ⟨h ∘ Prod.map s id, by fun_prop, by
      rw [hsr, Function.comp_assoc, Prod.map_comp_map, Function.comp_id, Function.id_comp]⟩
  have hP : P.rnDeriv ρ = (Prod.fst ∘ f) ∘ Prod.map id r := by
    rw [Function.comp_assoc, ← hfr, Function.comp_def]
  have hQ : Q.rnDeriv ρ = (Prod.snd ∘ f) ∘ Prod.map id r := by
    rw [Function.comp_assoc, ← hfr, Function.comp_def]
  have hg : Measurable (Prod.map id r : X × Y → X × (ℕ → Bool)) := by fun_prop
  -- The image of a measure with density `p ∘ Prod.map id r` has density `p`, and `p` is finite
  -- almost everywhere, so the image is σ-finite.
  have hd {R : Measure (X × Y)} [SigmaFinite R] {p : X × (ℕ → Bool) → ℝ≥0∞} (hR : R ≪ P + Q)
      (hpm : Measurable p) (hp : R.rnDeriv ρ = p ∘ Prod.map id r) :
      R = ρ.withDensity (p ∘ Prod.map id r) ∧ SigmaFinite (R.map (Prod.map id r)) := by
    have hRp : R = ρ.withDensity (p ∘ Prod.map id r) := by
      rw [← hp, withDensity_rnDeriv_eq _ _ (hR.trans (absolutelyContinuous_toFinite _))]
    refine ⟨hRp, ?_⟩
    rw [hRp, map_withDensity_comp hg.aemeasurable hpm.aemeasurable]
    refine .withDensity_of_ne_top ((ae_map_iff hg.aemeasurable
      (measurableSet_eq_fun hpm measurable_const).compl).mpr ?_)
    filter_upwards [R.rnDeriv_ne_top ρ] with z hz
    rwa [hp] at hz
  obtain ⟨hPd, _⟩ := hd (absolutelyContinuous_self_add P Q) (measurable_fst.comp hf) hP
  obtain ⟨hQd, _⟩ := hd (absolutelyContinuous_add_self P Q) (measurable_snd.comp hf) hQ
  exact ⟨r, hr, TauCeti.hellingerIntegral_map_of_eq_withDensity_comp hg.aemeasurable hPd hQd
    (measurable_fst.comp hf).aemeasurable (measurable_snd.comp hf).aemeasurable⟩

/-- For measures `μ`, `ν` on `X` and s-finite kernels `κ`, `η` from `X` to `Y` such that `μ ⊗ₘ κ`
and `ν ⊗ₘ η` are σ-finite, there is a measurable map `r` from `Y` to the Cantor space such that, for
every real `α`, replacing `κ` and `η` by their images under `r` does not change the Hellinger
integral of `μ ⊗ₘ κ` and `ν ⊗ₘ η`. There is no hypothesis on the measurable spaces `X` and `Y`. -/
theorem exists_measurable_hellingerIntegral_compProd_map_eq (μ ν : Measure X) (κ η : Kernel X Y)
    [IsSFiniteKernel κ] [IsSFiniteKernel η] [SigmaFinite (μ ⊗ₘ κ)] [SigmaFinite (ν ⊗ₘ η)] :
    ∃ r : Y → ℕ → Bool, Measurable r ∧ ∀ α, TauCeti.hellingerIntegral α (μ ⊗ₘ κ.map r)
      (ν ⊗ₘ η.map r) = TauCeti.hellingerIntegral α (μ ⊗ₘ κ) (ν ⊗ₘ η) := by
  obtain ⟨r, hr, h⟩ := (μ ⊗ₘ κ).exists_measurable_hellingerIntegral_map_prodMap_eq (ν ⊗ₘ η)
  have hmap (ρ : Measure X) (θ : Kernel X Y) [IsSFiniteKernel θ] :
      ρ ⊗ₘ θ.map r = (ρ ⊗ₘ θ).map (Prod.map id r) := by
    simpa only [Kernel.comap_id] using compProd_comap_map ρ θ measurable_id hr
  exact ⟨r, hr, fun α ↦ by rw [hmap, hmap, h]⟩

end MeasureTheory.Measure

namespace TauCeti

section CountableOrCountablyGenerated

variable [MeasurableSpace.CountableOrCountablyGenerated X Y]

/-- The Hellinger integral of composition-products, disintegrated over the first factor: for
σ-finite measures `μ`, `ν` dominated by a σ-finite measure `ξ`, finite kernels `κ`, `η` from `X` to
`Y` and every real `α`, if `X` is countable or `Y` is countably generated,
`H_α(μ ⊗ₘ κ, ν ⊗ₘ η) = ∫⁻ x, (dμ/dξ)(x)^α (dν/dξ)(x)^(1-α) H_α(κ x, η x) dξ`. -/
theorem hellingerIntegral_compProd (α : ℝ) {μ ν ξ : Measure X} [SigmaFinite μ] [SigmaFinite ν]
    [SigmaFinite ξ] (hμ : μ ≪ ξ) (hν : ν ≪ ξ) (κ η : Kernel X Y) [IsFiniteKernel κ]
    [IsFiniteKernel η] :
    hellingerIntegral α (μ ⊗ₘ κ) (ν ⊗ₘ η) =
      ∫⁻ x, μ.rnDeriv ξ x ^ α * ν.rnDeriv ξ x ^ (1 - α) * hellingerIntegral α (κ x) (η x) ∂ξ := by
  -- The density of a joint law with respect to `ξ ⊗ₘ (κ + η)` is the product of the densities.
  have hd {ρ : Measure X} [SigmaFinite ρ] (hρ : ρ ≪ ξ) {θ : Kernel X Y} [IsFiniteKernel θ]
      (hθ : ∀ x, θ x ≪ (κ + η) x) : ρ ⊗ₘ θ = (ξ ⊗ₘ (κ + η)).withDensity
        fun p ↦ ρ.rnDeriv ξ p.1 * θ.rnDeriv (κ + η) p.1 p.2 := by
    have h : (κ + η).withDensity (θ.rnDeriv (κ + η)) = θ :=
      Kernel.ext fun x ↦ Kernel.withDensity_rnDeriv_eq (hθ x)
    rw [← Measure.withDensity_compProd_withDensity (ρ.measurable_rnDeriv ξ)
      (θ.measurable_rnDeriv (κ + η)), h, Measure.withDensity_rnDeriv_eq _ _ hρ]
  rw [hellingerIntegral_eq_lintegral_of_eq_withDensity
      (hd hμ fun x ↦ by rw [add_apply]; exact Measure.absolutelyContinuous_self_add _ _)
      (hd hν fun x ↦ by rw [add_apply]; exact Measure.absolutelyContinuous_add_self _ _)
      (by fun_prop) (by fun_prop), Measure.lintegral_compProd (by fun_prop)]
  refine lintegral_congr_ae ?_
  filter_upwards [μ.rnDeriv_lt_top ξ, ν.rnDeriv_lt_top ξ] with x hμx hνx
  rw [κ.hellingerIntegral_eq_lintegral_rnDeriv_add, ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr_ae ?_
  filter_upwards [κ.rnDeriv_lt_top (κ + η) (a := x), η.rnDeriv_lt_top (κ + η) (a := x)]
    with y hκy hηy
  rw [ENNReal.mul_rpow_of_ne_top hμx.ne hκy.ne, ENNReal.mul_rpow_of_ne_top hνx.ne hηy.ne,
    mul_mul_mul_comm]

/-- For composition-products with a common σ-finite base measure `μ`, the Hellinger integral is the
integral against `μ` of the Hellinger integrals of the kernels:
`H_α(μ ⊗ₘ κ, μ ⊗ₘ η) = ∫⁻ x, H_α(κ x, η x) dμ` for finite kernels `κ`, `η` from `X` to `Y` and every
real `α`, if `X` is countable or `Y` is countably generated. -/
theorem hellingerIntegral_compProd_right (α : ℝ) (μ : Measure X) [SigmaFinite μ]
    (κ η : Kernel X Y) [IsFiniteKernel κ] [IsFiniteKernel η] :
    hellingerIntegral α (μ ⊗ₘ κ) (μ ⊗ₘ η) = ∫⁻ x, hellingerIntegral α (κ x) (η x) ∂μ := by
  rw [hellingerIntegral_compProd α .rfl .rfl]
  refine lintegral_congr_ae ?_
  filter_upwards [μ.rnDeriv_self] with x hx
  rw [hx, ENNReal.one_rpow, ENNReal.one_rpow, one_mul, one_mul]

end CountableOrCountablyGenerated

/-- For `0 ≤ α ≤ 1`, σ-finite measures `μ`, `ν` on `X` and finite kernels `κ`, `η` from `X` to `Y`,
the Hellinger integral of `μ ⊗ₘ κ` and `ν ⊗ₘ η` is finite if that of `μ` and `ν` is. There is no
hypothesis on the measurable spaces `X` and `Y`. -/
theorem hellingerIntegral_compProd_ne_top {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {μ ν : Measure X}
    [SigmaFinite μ] [SigmaFinite ν] (κ η : Kernel X Y) [IsFiniteKernel κ] [IsFiniteKernel η]
    (h : hellingerIntegral α μ ν ≠ ∞) : hellingerIntegral α (μ ⊗ₘ κ) (ν ⊗ₘ η) ≠ ∞ := by
  obtain ⟨r, -, hr⟩ := μ.exists_measurable_hellingerIntegral_compProd_map_eq ν κ η
  have hle (x : X) : hellingerIntegral α (κ.map r x) (η.map r x) ≤
      ENNReal.ofReal α * (κ.map r).bound + ENNReal.ofReal (1 - α) * (η.map r).bound := by
    grw [hellingerIntegral_le_mul_add_mul hα0 hα1, Kernel.measure_le_bound, Kernel.measure_le_bound]
  rw [← hr, hellingerIntegral_compProd α (Measure.absolutelyContinuous_self_add μ ν)
    (Measure.absolutelyContinuous_add_self μ ν)]
  refine ne_top_of_le_ne_top ?_ (lintegral_mono fun x ↦ mul_le_mul_right (hle x) _)
  rw [lintegral_mul_const _ (by fun_prop), ← hellingerIntegral_def]
  exact ENNReal.mul_ne_top h (by finiteness [(κ.map r).bound_ne_top, (η.map r).bound_ne_top])

end TauCeti
