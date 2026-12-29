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
import Mathlib.Probability.Kernel.Composition.RadonNikodym
import Mathlib.Probability.Kernel.Composition.WithDensity
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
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

Two joint laws `P ⊗ₘ κ` and `Q ⊗ₘ η` differ in the first marginal and in the kernel. For finite `P`
and `Q`, the effect of the marginals is carried by one measure, the geometric mean
`ρ = Q.withDensity ((dP/dQ)^α)` of `P` and `Q`, whose mass is `H_α(P, Q)`: the joint laws `ρ ⊗ₘ κ`
and `ρ ⊗ₘ η`, with the same first marginal, have the Hellinger integral of `P ⊗ₘ κ` and `Q ⊗ₘ η`. No
hypothesis is made on the measurable spaces. This is the chain rule for the Rényi divergence before
taking logarithms.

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
* `TauCeti.hellingerIntegral_withDensity_rnDeriv_rpow_compProd`:
  `H_α(ρ ⊗ₘ κ, ρ ⊗ₘ η) = H_α(P ⊗ₘ κ, Q ⊗ₘ η)` if `α < 1` or `P ≪ Q`, and if `H_α(P, Q) ≠ ∞`.
  `TauCeti.hellingerIntegral_smul_withDensity_rnDeriv_rpow_compProd` is the version for a multiple
  of `ρ`, such as the probability measure `(H_α(P, Q))⁻¹ • ρ`.
* `TauCeti.hellingerIntegral_compProd_eq_lintegral`:
  `H_α(P ⊗ₘ κ, Q ⊗ₘ η) = ∫⁻ x, (dP/dQ)(x)^α H_α(κ x, η x) dQ` if `α < 1` or `P ≪ Q`, and if `X` is
  countable or `Y` is countably generated.

## Provenance

The reduction to the geometric mean follows the proof of the chain rule in Statlib
(https://github.com/stat-lib/statlib), commit `8c95743db43600d829d675bf3f8675be65e1ef10`,
Apache 2.0, Copyright (c) 2026 Rémy Degenne: file `Statlib/Divergence/Renyi/ChainRule.lean` by Rémy
Degenne, declaration `renyiDiv_compProd_eq_add_condRenyiDiv_of_isProbabilityMeasure`.

## References

* Ilya Mironov, *Rényi differential privacy*, CSF 2017, arXiv:1702.07476, version 3: the
  computation in the proof of Proposition 1, p. 4, where the same factorization is used for `α > 1`
  and probability laws with densities. The reduction to the Cantor space is not in the source.
* Yury Polyanskiy and Yihong Wu, *Information Theory: From Coding to Learning*, Cambridge
  University Press (2025), Section 7.12.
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

section ChangeOfMarginals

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

/-- **Disintegration of the Hellinger integral.** If `α < 1` or `P ≪ Q`, the Hellinger integral of
order `α` of `P ⊗ₘ κ` and `Q ⊗ₘ η` is `∫⁻ (dP/dQ)^α H_α(κ x, η x) dQ(x)`, if `X` is countable or `Y`
is countably generated. -/
theorem hellingerIntegral_compProd_eq_lintegral
    [MeasurableSpace.CountableOrCountablyGenerated X Y] [IsFiniteMeasure P] [IsFiniteMeasure Q]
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
        rw [Kernel.hellingerIntegral_eq_lintegral_rnDeriv_add,
          ← lintegral_const_mul _ (by fun_prop)]

end ChangeOfMarginals

end TauCeti
