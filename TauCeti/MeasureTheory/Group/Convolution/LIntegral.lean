/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Group.MeasurableEquiv

/-!
# Integration and commutation lemmas for measure convolution

Noncommutative Lebesgue integral, total-mass, set-measure, and commutation lemmas for
multiplicative measure convolution (`MeasureTheory.Measure.mconv`), together with their
`@[to_additive]` counterparts:

* `MeasureTheory.Measure.mconv_eq_zero_of_not_sfinite_right`,
  `MeasureTheory.Measure.dirac_one_mconv_of_measurableSet_singleton`, and
  `MeasureTheory.Measure.mconv_apply_univ`: zero-on-non-s-finite, left-unit without measurable
  multiplication, and total-mass formulas.
* `MeasureTheory.Measure.mconv_ne_zero`: a convolution of nonzero measures whose right factor is
  s-finite is nonzero.
* `MeasureTheory.Measure.lintegral_mconv_dirac`, `MeasureTheory.Measure.lintegral_dirac_mconv`,
  `MeasureTheory.Measure.lintegral_mconv_symm`, `MeasureTheory.Measure.mconv_apply_eq_lintegral`,
  and `MeasureTheory.Measure.mconv_apply_eq_lintegral_left`: noncommutative integration and
  set-measure formulas for `μ ∗ₘ ν`.
* `MeasureTheory.Measure.apply_mul_apply_le_mconv`: the mass of `s * t` under `μ ∗ₘ ν` is at least
  `μ s * ν t`, for arbitrary sets `s` and `t`; the case of points is
  `MeasureTheory.Measure.apply_singleton_mul_apply_singleton_le_mconv`.
* `MeasureTheory.Measure.lintegral_addMonoidHom_conv`: under the convolution of two probability
  measures, the lower integrals of a measurable additive observable in `[0, ∞]` add.
* `MeasureTheory.Measure.lintegral_mconv_le_of_le_add`: for a measurable subadditive observable in
  `[0, ∞]`, the lower integral under `μ ∗ₘ ν` is at most the sum of the lower integrals under the
  factors, each weighted by the total mass of the other factor.
* `MeasureTheory.Measure.mconv_comm_of_ae_dirac_comm`: if `dirac s` commutes with `ν` for
  `μ`-a.e. `s`, then `μ ∗ₘ ν = ν ∗ₘ μ`.
* `MeasureTheory.Measure.lintegral_eq_of_dirac_mconv_eq`: in a measurable group,
  `dirac s ∗ₘ μ = μ ∗ₘ dirac t` implies invariance of `∫⁻ · ∂μ` under `x ↦ s⁻¹ * x * t`.

## References

* `https://github.com/lsernau/grh-lean` (`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0,
  Copyright 2026 Anthropic, PBC), `grh/src/Lib/DiscreteSeries/Bruhat/FloorMeasures.lean`.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal MeasureTheory Pointwise

namespace MeasureTheory.Measure

/-- Convolution with a non-s-finite measure on the right is zero. -/
@[to_additive /-- Convolution with a non-s-finite measure on the right is zero. -/]
theorem mconv_eq_zero_of_not_sfinite_right {M : Type*} [Monoid M] [MeasurableSpace M]
    (μ : Measure M) {ν : Measure M} (hν : ¬ SFinite ν) : μ ∗ₘ ν = 0 := by
  rw [mconv, prod_eq_zero_of_not_sfinite hν, Measure.map_zero]

/-- `dirac 1 ∗ₘ μ = μ` as soon as `{1}` is measurable, with no measurability assumption on the
multiplication. -/
@[to_additive
  /-- `dirac 0 ∗ μ = μ` as soon as `{0}` is measurable, with no measurability assumption on the
  addition. -/]
theorem dirac_one_mconv_of_measurableSet_singleton {M : Type*} [Monoid M]
    [MeasurableSpace M] (h1 : MeasurableSet ({1} : Set M)) (μ : Measure M) [SFinite μ] :
    dirac 1 ∗ₘ μ = μ := by
  have h : (fun x : M × M ↦ x.1 * x.2) =ᵐ[(dirac 1).prod μ] Prod.snd := by
    have : ∀ᵐ x ∂(dirac (1 : M)).prod μ, x.1 = 1 := by
      rw [dirac_prod]
      exact (ae_map_iff measurable_prodMk_left.aemeasurable (measurable_fst h1)).2
        (.of_forall fun _ ↦ rfl)
    filter_upwards [this] with x hx
    rw [hx, one_mul]
  unfold mconv
  rw [map_congr h, dirac_prod, map_map measurable_snd measurable_prodMk_left]
  exact map_id

section Convolution
variable {M : Type*} [Monoid M] [MeasurableSpace M] [MeasurableMul₂ M]

/-- The total mass of `μ ∗ₘ ν` is the product of the total masses of `μ` and `ν`. -/
@[to_additive /-- The total mass of `μ ∗ ν` is the product of the total masses of `μ` and `ν`. -/]
theorem mconv_apply_univ (μ ν : Measure M) [SFinite ν] :
    (μ ∗ₘ ν) Set.univ = μ Set.univ * ν Set.univ := by
  rw [mconv, map_apply measurable_mul .univ, Set.preimage_univ, ← Set.univ_prod_univ, prod_prod]

/-- If `μ` and `ν` are nonzero and `ν` is s-finite, then `μ ∗ₘ ν` is nonzero. -/
@[to_additive /-- If `μ` and `ν` are nonzero and `ν` is s-finite, then `μ ∗ ν` is nonzero. -/]
theorem mconv_ne_zero {μ ν : Measure M} [SFinite ν] (hμ : μ ≠ 0) (hν : ν ≠ 0) : μ ∗ₘ ν ≠ 0 := by
  rw [← measure_univ_ne_zero, mconv_apply_univ]
  exact mul_ne_zero (measure_univ_ne_zero.2 hμ) (measure_univ_ne_zero.2 hν)

/-- Integrating against `μ ∗ₘ dirac s` shifts the argument on the right by `s`. -/
@[to_additive /-- Integrating against `μ ∗ dirac s` shifts the argument on the right by `s`. -/]
theorem lintegral_mconv_dirac {μ : Measure M} {f : M → ℝ≥0∞} (hf : Measurable f) (s : M) :
    ∫⁻ x, f x ∂(μ ∗ₘ dirac s) = ∫⁻ x, f (x * s) ∂μ :=
  (lintegral_mconv hf).trans <|
    lintegral_congr fun x ↦ lintegral_dirac' s (hf.comp (measurable_const_mul x))

/-- Integrating against `dirac s ∗ₘ μ` shifts the argument on the left by `s`. -/
@[to_additive /-- Integrating against `dirac s ∗ μ` shifts the argument on the left by `s`. -/]
theorem lintegral_dirac_mconv {μ : Measure M} [SFinite μ] (s : M) {f : M → ℝ≥0∞}
    (hf : AEMeasurable f (dirac s ∗ₘ μ)) : ∫⁻ x, f x ∂(dirac s ∗ₘ μ) = ∫⁻ x, f (s * x) ∂μ := by
  rw [dirac_mconv] at hf ⊢; exact lintegral_map' hf (measurable_const_mul s).aemeasurable

/-- Iterated-integral formula for `μ ∗ₘ ν` with the right factor outside. -/
@[to_additive /-- Iterated-integral formula for `μ ∗ ν` with the right factor outside. -/]
theorem lintegral_mconv_symm {μ ν : Measure M} [SFinite μ] [SFinite ν] {f : M → ℝ≥0∞}
    (hf : AEMeasurable f (μ ∗ₘ ν)) : ∫⁻ z, f z ∂(μ ∗ₘ ν) = ∫⁻ y, ∫⁻ x, f (x * y) ∂μ ∂ν :=
  (lintegral_map' hf measurable_mul.aemeasurable).trans
    (lintegral_prod_symm _ (hf.comp_measurable measurable_mul))

/-- The mass of a measurable set `s` under `μ ∗ₘ ν` is `∫⁻ y, μ {x | x * y ∈ s} ∂ν`. -/
@[to_additive /-- The mass of `s` under `μ ∗ ν` is `∫⁻ y, μ {x | x + y ∈ s} ∂ν`. -/]
theorem mconv_apply_eq_lintegral {μ ν : Measure M} [SFinite μ] [SFinite ν] {s : Set M}
    (hs : MeasurableSet s) : (μ ∗ₘ ν) s = ∫⁻ y, μ {x | x * y ∈ s} ∂ν :=
  (map_apply measurable_mul hs).trans (prod_apply_symm (measurable_mul hs))

/-- The mass of a measurable set `s` under `μ ∗ₘ ν` is `∫⁻ x, ν {y | x * y ∈ s} ∂μ`, integrating
over the left factor. -/
@[to_additive /-- The mass of `s` under `μ ∗ ν` is `∫⁻ x, ν {y | x + y ∈ s} ∂μ`, integrating over
the left factor. -/]
theorem mconv_apply_eq_lintegral_left {μ ν : Measure M} [SFinite ν] {s : Set M}
    (hs : MeasurableSet s) : (μ ∗ₘ ν) s = ∫⁻ x, ν {y | x * y ∈ s} ∂μ :=
  (map_apply measurable_mul hs).trans (prod_apply (measurable_mul hs))

/-- The mass of a product set `s * t` under a multiplicative convolution is at least the product of
the masses of `s` and `t`. The sets need not be measurable. -/
@[to_additive apply_mul_apply_le_conv
  /-- The mass of a sumset `s + t` under a convolution is at least the product of the masses of `s`
  and `t`. The sets need not be measurable. -/]
theorem apply_mul_apply_le_mconv (μ ν : Measure M) [SFinite ν] (s t : Set M) :
    μ s * ν t ≤ (μ ∗ₘ ν) (s * t) := by
  rw [← prod_prod, mconv]
  refine (measure_mono ?_).trans (le_map_apply measurable_mul.aemeasurable _)
  exact fun _ h ↦ Set.mul_mem_mul h.1 h.2

/-- The mass of a product `x * y` under a multiplicative convolution is at least the product of the
masses of the points `x` and `y`. -/
@[to_additive apply_singleton_mul_apply_singleton_le_conv
  /-- The mass of a sum `x + y` under a convolution is at least the product of the masses of the
  points `x` and `y`. -/]
theorem apply_singleton_mul_apply_singleton_le_mconv (μ ν : Measure M) [SFinite ν] (x y : M) :
    μ {x} * ν {y} ≤ (μ ∗ₘ ν) {x * y} := by
  simpa only [Set.singleton_mul_singleton] using apply_mul_apply_le_mconv μ ν {x} {y}

/-- If `dirac s` commutes with `ν` for `μ`-a.e. `s`, then `μ ∗ₘ ν = ν ∗ₘ μ`. -/
@[to_additive /-- If `dirac s` commutes with `ν` for `μ`-a.e. `s`, then `μ ∗ ν = ν ∗ μ`. -/]
theorem mconv_comm_of_ae_dirac_comm {μ ν : Measure M} [SFinite μ] [SFinite ν]
    (h : ∀ᵐ s ∂μ, dirac s ∗ₘ ν = ν ∗ₘ dirac s) : μ ∗ₘ ν = ν ∗ₘ μ := by
  refine ext_of_lintegral _ fun f hf ↦ ?_
  calc ∫⁻ x, f x ∂(μ ∗ₘ ν) = ∫⁻ s, ∫⁻ y, f (s * y) ∂ν ∂μ := lintegral_mconv hf
    _ = ∫⁻ s, ∫⁻ y, f (y * s) ∂ν ∂μ := lintegral_congr_ae <| h.mono fun s hs ↦ by
        dsimp only; rw [← lintegral_dirac_mconv s hf.aemeasurable, hs, lintegral_mconv_dirac hf]
    _ = ∫⁻ x, f x ∂(ν ∗ₘ μ) := (lintegral_mconv_symm hf.aemeasurable).symm
end Convolution

/-- The lower integral of a measurable additive observable with values in `[0, ∞]` under the
convolution of two probability measures is the sum of its lower integrals under the factors. -/
theorem lintegral_addMonoidHom_conv {α : Type*} [AddMonoid α] [MeasurableSpace α]
    [MeasurableAdd₂ α] (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : α →+ ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f x ∂(μ ∗ ν) = ∫⁻ x, f x ∂μ + ∫⁻ x, f x ∂ν := by
  have hx (x : α) : ∫⁻ y, f (x + y) ∂ν = f x + ∫⁻ y, f y ∂ν := by
    simp only [map_add]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  simp only [lintegral_conv hf, hx]
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

/-- If `dirac s ∗ₘ μ = μ ∗ₘ dirac t` in a measurable group, `x ↦ s⁻¹ * x * t` fixes `∫⁻ · ∂μ`. -/
@[to_additive /-- If `dirac s ∗ μ = μ ∗ dirac t`, `x ↦ -s + x + t` fixes `∫⁻ · ∂μ`. -/]
theorem lintegral_eq_of_dirac_mconv_eq {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] {μ : Measure G} {f : G → ℝ≥0∞} {s t : G}
    (h : dirac s ∗ₘ μ = μ ∗ₘ dirac t) : ∫⁻ x, f x ∂μ = ∫⁻ x, f (s⁻¹ * x * t) ∂μ := by
  by_cases hμ : SFinite μ
  · have h' := congrArg (fun ρ ↦ ∫⁻ x, f (s⁻¹ * x) ∂ρ) h
    rw [dirac_mconv, mconv_dirac] at h'
    have hL := lintegral_map_equiv (fun x ↦ f (s⁻¹ * x)) (MeasurableEquiv.mulLeft s) (μ := μ)
    have hR := lintegral_map_equiv (fun x ↦ f (s⁻¹ * x)) (MeasurableEquiv.mulRight t) (μ := μ)
    simpa only [MeasurableEquiv.coe_mulLeft, MeasurableEquiv.coe_mulRight, inv_mul_cancel_left,
      mul_assoc] using hL.symm.trans (h'.trans hR)
  · have h1 := congrArg (· Set.univ) h
    rw [mconv_eq_zero_of_not_sfinite_right _ hμ, mconv_apply_univ] at h1
    have hμ0 : μ = 0 := by simpa using h1.symm
    exact (hμ (by rw [hμ0]; infer_instance)).elim

/-- The lower integral of a measurable subadditive observable `f` with values in `[0, ∞]`, so that
`f (x * y) ≤ f x + f y`, under `μ ∗ₘ ν` is at most `∫⁻ f ∂μ * ν univ + ∫⁻ f ∂ν * μ univ`. For
probability measures this is the subadditivity `∫⁻ f ∂(μ ∗ₘ ν) ≤ ∫⁻ f ∂μ + ∫⁻ f ∂ν`. -/
@[to_additive
  /-- The lower integral of a measurable subadditive observable `f` with values in `[0, ∞]`, so
  that `f (x + y) ≤ f x + f y`, under `μ ∗ ν` is at most `∫⁻ f ∂μ * ν univ + ∫⁻ f ∂ν * μ univ`. -/]
theorem lintegral_mconv_le_of_le_add {M : Type*} [Monoid M] [MeasurableSpace M]
    [MeasurableMul₂ M] {μ ν : Measure M} [SFinite ν] {f : M → ℝ≥0∞} (hf : Measurable f)
    (hfa : ∀ x y, f (x * y) ≤ f x + f y) :
    ∫⁻ x, f x ∂(μ ∗ₘ ν) ≤ (∫⁻ x, f x ∂μ) * ν Set.univ + (∫⁻ x, f x ∂ν) * μ Set.univ := by
  have hx (x : M) : ∫⁻ y, f (x * y) ∂ν ≤ f x * ν Set.univ + ∫⁻ y, f y ∂ν := by
    rw [← lintegral_const, ← lintegral_add_left measurable_const]
    exact lintegral_mono fun y ↦ hfa x y
  rw [lintegral_mconv hf]
  refine (lintegral_mono hx).trans_eq ?_
  rw [lintegral_add_right _ measurable_const, lintegral_mul_const _ hf, lintegral_const]

end MeasureTheory.Measure
