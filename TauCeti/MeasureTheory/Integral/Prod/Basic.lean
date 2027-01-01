/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.ConditionalProbability
public import TauCeti.MeasureTheory.Integral.PiSystem
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import Mathlib.Probability.HasLaw
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Domination
import TauCeti.MeasureTheory.Integral.Prod.Marginal
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.Prod.AESection

/-!
# Product-measure helpers

Small pieces of product-measure theory with no `L²` or inner-product content.

* `MeasureTheory.lintegral_prod_mul_le` bounds the lower integral of a separated product
  of finite-valued nonnegative factors without assuming measurability.
* `MeasureTheory.setLIntegral_prod_Icc_ofReal_le` bounds the lower integral over `S × [a, b]` of a
  function that is integrable and nonnegative on `T × [a, b)`, for `S ⊆ T`, by a bound on its
  integral there.
* `MeasureTheory.lintegral_prod_mul_of_ne_top_right` factors the lower integral of a separated
  product when the right factor is a.e. measurable with finite lower integral.
* `MeasureTheory.integral_mul_integral_le_integral_mul_integral`: a pointwise bound
  `f x * f' y ≤ g x * g' y` between separated products gives `(∫ f) * ∫ f' ≤ (∫ g) * ∫ g'`.
* `TauCeti.ae_of_ae_fst` / `TauCeti.ae_of_ae_snd` transfer an a.e. statement about one factor to the
  product measure, along `Measure.quasiMeasurePreserving_fst` / `_snd`.
* `MeasureTheory.setLIntegral_eq_mul_lintegral_of_measurePreserving`: averaging an invariant
  test over a probability measure acting by measure-preserving maps, its integral over a set
  that almost every orbit meets in the same proportion `q` is `q` times its full integral.
* `TauCeti.integral_integral_eq_integral_prod` is Fubini's theorem `∫ x, ∫ y, F (x, y) ∂ν ∂μ =
  ∫ z, F z ∂μ.prod ν` for `F` integrable for `μ.prod ν` when only `ν` is s-finite.
* `TauCeti.integral_prod_smul_of_sFinite_right` factors the integral of `f x • g y` for the same
  measures without assuming integrability.
* `TauCeti.ae_eq_zero_of_ae_lintegral_eq_zero`: when only `ν` is s-finite, an almost everywhere
  measurable `g : α × β → ℝ≥0∞` vanishes `μ.prod ν`-almost everywhere if almost every section of
  `g` has zero lower integral.
* `TauCeti.integrable_left_of_mul_prod_of_ae_ne_zero`: integrability of a separated product whose
  right factor is nonzero almost everywhere implies integrability of its left factor.
* `TauCeti.exists_ae_eq_const_of_ae_prod_eq`: if `f x = g y` for almost every `(x, y)` in a product
  of nonzero measures, then `f` and `g` are almost everywhere the same constant. This is the
  uniqueness of a function of the form `f(x) + g(y)` up to one additive constant.
* `TauCeti.exists_ae_eq_const_of_ae_prod_mul_eq`: if `f x * g y` is almost everywhere constant on a
  product and `f` is not almost everywhere zero, then `g` is almost everywhere constant.
* `TauCeti.measurable_setLIntegral_of_measurableSet` proves measurability of a set integral whose
  truncating relation is jointly measurable, and
  `TauCeti.aestronglyMeasurable_setIntegral_of_measurableSet` is its Bochner form for a jointly
  measurable integrand, such as the retarded Duhamel integral `t ↦ ∫_{s < t} K t s ds`.
* `TauCeti.measurable_setLIntegral_closedBall`: for a measurable `g` on `X × X`, the integral of
  `g (x, ·)` over `closedBall x t` is measurable in `x`.
* `MeasureTheory.Integrable.integral_norm_mul_mul_prod_le`: the integrated norm of a separated
  product `k z.1 * g z.2` times an a.e. bounded weight is at most the weight bound times the
  product of the integrated norms of the factors.
* `MeasureTheory.norm_integral_integral_sub_le` and
  `MeasureTheory.AEStronglyMeasurable.norm_integral_integral_sub_le`: the iterated integrals of two
  functions which differ by at most `ε` almost everywhere differ by at most `ε` times the masses of
  the two finite measures. `MeasureTheory.norm_integral_integral_sub_le_of_continuous` is the form
  for bounded functions which are continuous in each variable.
* `TauCeti.lintegral_mul_setLIntegral_eq` exchanges a weighted integral of set integrals over an
  arbitrary parameter measure with the corresponding integral over the sections of the truncating
  relation.
* `MeasureTheory.Measure.lintegral_prod_three` writes the lower integral over a product with two
  s-finite factors as three successive lower integrals.
* `TauCeti.lintegral_lintegral_lintegral_rotate` moves the innermost of three iterated integrals
  outermost.
* `TauCeti.lintegral_cond_prod_le` bounds a lower Lebesgue integral over a product of two
  conditional laws by any bound the integrand satisfies on the rectangle conditioned on. Use it to
  estimate an integral against two independently conditioned coordinates when the integrand is
  controlled only on the pair of sets being conditioned on.
* `TauCeti.norm_integral_prod_sub_integral_prod_le_of_ae`: if the integrals over the second factor
  differ by at most `C` almost everywhere, the product integrals differ by at most `C` times the
  mass of the common finite first factor.
* `TauCeti.integrable_prod_restrict_of_continuous`: a continuous function on `α × β` vanishing on
  `(α \ K) × D` for compact `K` and `D` is integrable for `μ × ν|_D`, the integrability needed to
  apply Fubini's theorem to a compactly supported integrand over a compact parameter set.
* `TauCeti.setIntegral_prod_eq_integral_prod_restrict`: the integral over `K ×ˢ D` of a function
  vanishing on `(α \ K) × D` is its integral for `μ × ν|_D`.
* `TauCeti.integrable_prod_restrict_Ioi`: a function on `ℝ × ℝ` continuous on a closed half-plane
  `a ≤ t` and vanishing off a compact set is integrable on the open half-plane `a < t`.
* `TauCeti.integrable_uncurry_mul_of_norm_le`: a kernel `P x y` bounded on `s ×ˢ t`, with
  `μ s < ∞`, times a function `h y` integrable on `t` is integrable for `μ|_s × ν|_t`, the
  domination needed to apply Fubini's theorem to `∫_s ∫_t P x y * h y dy dx`.
* `TauCeti.setIntegral_eq_zero_of_forall_prod` is the binary-product specialization of the Dynkin
  (π-λ) step for Bochner integrals: a function whose integral vanishes on every measurable rectangle
  has vanishing integral on every measurable set. Rectangles are a π-system generating the product
  σ-algebra (`MeasureTheory.isPiSystem_prod`, `MeasureTheory.generateFrom_prod`), so this is the
  general `TauCeti.setIntegral_eq_zero_of_isPiSystem` instantiated at that π-system; the only work
  left here is extracting the whole-space hypothesis from the rectangle `univ ×ˢ univ`.
* `MeasureTheory.Measure.ae_eq_zero_of_marginal_right_eq_zero` transfers zeros of an
  a.e. nonnegative, a.e.-strongly measurable function's marginal to the function itself,
  assuming a.e. integrable sections.
* `MeasureTheory.Measure.ae_nonneg_integral_prod_right` preserves a.e. nonnegativity in the
  second marginal.
* `MeasureTheory.Measure.integrable_mul_comp_snd_of_integrable_marginal_mul` derives integrability
  of an a.e. nonnegative, a.e.-strongly measurable function times an arbitrary second-factor
  weight from integrability of its weighted marginal, assuming a.e. integrable sections.
* `TauCeti.enorm_integral_setIntegral_le_lintegral_lintegral` bounds an iterated integral
  truncated to a region `s ∈ S t` (such as `s < t`) by the iterated integral of the norm, as used
  to pass from bilinear to retarded estimates.
* `TauCeti.integral_setIntegral_Iio_eq_setIntegral` writes the iterated integral
  `∫ ∫_{s < t} f(s, t) ds dt` as the integral of `f` over the region `{(s, t) | s < t}`.
* `TauCeti.continuous_integral_of_hasCompactSupport_uncurry` and
  `TauCeti.hasCompactSupport_integral_of_hasCompactSupport_uncurry`: integrating a continuous
  compactly supported function of `(x, y)` in `y` gives a continuous compactly supported function
  of `x`.
* `TauCeti.integrable_and_integral_prod_le` deduces product-measure integrability and an integral
  bound for an a.e.-nonnegative kernel from a.e. slice integrability and an integrable slice
  majorant.
* `TauCeti.mul_integral_le_integral_prod_of_forall` integrates a slicewise lower bound
  `c F x ≤ ∫ g (x, y) dy` over the first factor: `c ∫ F ≤ ∫ g` over the product measure.
* `TauCeti.ae_eq_zero_prod_of_forall_integral_mul_eq_zero`: completeness passes from a countable
  complete system in the first variable of a product to the whole product, slice by slice.
* `TauCeti.integral_Ioi_integral_Ioi_pow_smul`: Fubini on the region `t < s < τ` of a half-line,
  `∫_t^∞ ∫_s^∞ (τ - s)^j g(τ) dτ ds = (j + 1)⁻¹ ∫_t^∞ (τ - t)^(j + 1) g(τ) dτ`, with the
  integrability of the integrand on `(t, ∞)²` (`TauCeti.integrable_indicator_lt_pow_smul`). This
  is Cauchy's formula for repeated integration from `+∞`.
* `MeasureTheory.MeasurePreserving.integral_integral_comp`: Fubini's theorem along a
  measure-preserving map `T : W × Z → Y` carrying `ν.prod μ` to `ρ` (for s-finite `μ`, `ν`).
* `MeasureTheory.integrable_integral_skew_product` and
  `MeasureTheory.integral_integral_skew_product`: integrability and Fubini identity for a
  skew-product substitution `(k, g) ↦ (S k, T k g)` between product measure spaces where `S`
  preserves `ν → ν'` and `μ.map (T k) = μ'` for `ν`-a.e. `k`.
* `MeasureTheory.integral_eq_of_probability_mean`: averaging a `μ`-integrable function over a
  probability space of `ν`-a.e. `μ`-preserving transformations leaves its Bochner integral
  unchanged.
* `TauCeti.norm_integral_mul_le_of_mean`: if `m` is the mean of a family `W θ` over a probability
  space, a bound `‖∫ h, G h * W θ h ∂μ‖ ≤ M` for almost every `θ` passes to `‖∫ h, G h * m h ∂μ‖`.
* `MeasureTheory.integral_indicator_prodMk`: integrating `s.indicator f` along a vertical line
  integrates `f` over the vertical slice of `s`.
* `MeasureTheory.setIntegral_eq_integral_setIntegral_prodMk_left` is Fubini's theorem on a
  measurable subset `s` of a product, integrating over the vertical slices `Prod.mk x ⁻¹' s`, and
  `MeasureTheory.IntegrableOn.integrable_setIntegral_prodMk_left` is the integrability of the slice
  integrals; `MeasureTheory.integral_measureReal_prodMk_left` integrates the measures of the slices
  of a set of finite measure to its measure.
* `MeasureTheory.Measure.integrable_measure_prodMk_right` and
  `MeasureTheory.integral_measureReal_prodMk_right` are the counterparts for the horizontal slices
  `(·, y) ⁻¹' s`.
* `MeasureTheory.mul_measureReal_le_measureReal_prod_left` is the Markov inequality for slices: if
  the vertical slices over the points of a set `t` have measure at least `r`, then
  `r * μ.real t ≤ (μ.prod ν).real s`; `MeasureTheory.mul_measureReal_le_measureReal_prod_right` is
  the counterpart for horizontal slices. With the integrals of the slice measures, these are the
  double-counting steps for a measurable bipartite graph `s ⊆ α × β`, whose slices are the
  neighbourhoods of its vertices.
* `MeasureTheory.Integrable.mul_setIntegral_Iic`: the product of an integrable function on the line
  with the cumulative integral `x ↦ ∫ y in Iic x, g y ∂ν` of an integrable `g` is integrable.

## References

* `MeasureTheory.MeasurePreserving.integral_integral_comp`,
  `MeasureTheory.integrable_integral_skew_product`, and
  `MeasureTheory.integral_integral_skew_product` are adapted from
  `grh/src/Lib/General/Measure/IdempotentKernel.lean`
  (https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/General/Measure/IdempotentKernel.lean)
  of `grh-lean` (Apache 2.0, Copyright 2026 Anthropic, PBC), generalized to substitutions between
  distinct product measure spaces and `∀ᵐ k ∂ν, μ.map (T k) = μ'`.
* `MeasureTheory.integral_eq_of_probability_mean` generalizes `New.integral_eq_of_circle_mean` in
  `src/Lib/DiscreteSeries/Holomorphic/HighestVectorExtension.lean` of `grh-lean`
  (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC)
  from the Haar measure on `UnitAddCircle` to an arbitrary probability measure.
* `TauCeti.norm_integral_mul_le_of_mean` generalizes the averaging step of
  `norm_integral_mul_holMinorsPi_mul_le` in
  `grh/src/New/OneLift/ComparisonOperator/ThetaKernelEstimates.lean` of `grh-lean`
  (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC)
  from the circle `UnitAddCircle` to an arbitrary probability space.

-/

public section

namespace MeasureTheory

open scoped ENNReal NNReal

/-- The lower integral of a separated product of two `ℝ≥0`-valued factors is at most
 the product of their lower integrals, without assuming the factors are measurable. -/
theorem lintegral_prod_mul_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν] (f : X → ℝ≥0) (g : Y → ℝ≥0) :
    ∫⁻ z, (f z.1 : ℝ≥0∞) * (g z.2 : ℝ≥0∞) ∂μ.prod ν ≤
      (∫⁻ x, (f x : ℝ≥0∞) ∂μ) * ∫⁻ y, (g y : ℝ≥0∞) ∂ν := by
  by_cases hf : (∫⁻ x, (f x : ℝ≥0∞) ∂μ) = 0
  · rw [← lintegral_prod_swap (fun z : X × Y => (f z.1 : ℝ≥0∞) * (g z.2 : ℝ≥0∞)),
      hf, zero_mul]
    refine (lintegral_prod_le _).trans ?_
    simp only [Prod.swap_prod_mk, lintegral_mul_const' _ (fun x => (f x : ℝ≥0∞))
      ENNReal.coe_ne_top, hf, zero_mul, lintegral_zero, le_refl]
  · by_cases hg : (∫⁻ y, (g y : ℝ≥0∞) ∂ν) = ∞
    · simp [hg, hf]
    · refine (lintegral_prod_le _).trans ?_
      rw [← lintegral_mul_const' _ _ hg]
      exact lintegral_mono fun x =>
        (lintegral_const_mul' (f x) (fun y => (g y : ℝ≥0∞)) ENNReal.coe_ne_top).le

/-- The lower integral of `f` over a closed band `S × [a, b]` is at most any bound on the integral
of `f` over `T × [a, b)`, if `S ⊆ T` and `f` is integrable and almost everywhere nonnegative on
`T × [a, b)`. The second measure must not charge points. -/
theorem setLIntegral_prod_Icc_ofReal_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [PartialOrder Y] {μ : Measure X} {ν : Measure Y} [NullSingletonClass ν] {f : X × Y → ℝ}
    {S T : Set X} {a b : Y} (hST : S ⊆ T) (hf : IntegrableOn f (T ×ˢ Set.Ico a b) (μ.prod ν))
    (hf₀ : 0 ≤ᵐ[(μ.prod ν).restrict (T ×ˢ Set.Ico a b)] f) {C : ℝ}
    (hC : ∫ z in T ×ˢ Set.Ico a b, f z ∂μ.prod ν ≤ C) :
    ∫⁻ z in S ×ˢ Set.Icc a b, ENNReal.ofReal (f z) ∂μ.prod ν ≤ ENNReal.ofReal C := by
  rw [setLIntegral_congr (Measure.set_prod_ae_eq Filter.EventuallyEqSet.rfl Ico_ae_eq_Icc.symm)]
  refine (lintegral_mono_set (Set.prod_mono_left hST)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hf hf₀]
  exact ENNReal.ofReal_le_ofReal hC

/-- The lower integral of a separated product is the product of the lower integrals if the
right factor is a.e. measurable with finite lower integral. The left factor is arbitrary. -/
theorem lintegral_prod_mul_of_ne_top_right {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    [SFinite ν] {f : X → ℝ≥0∞} {k : Y → ℝ≥0∞}
    (hk : AEMeasurable k ν) (hfin : (∫⁻ y, k y ∂ν) ≠ ⊤) :
    (∫⁻ z, f z.1 * k z.2 ∂μ.prod ν) = (∫⁻ x, f x ∂μ) * ∫⁻ y, k y ∂ν := by
  refine le_antisymm ((lintegral_prod_le _).trans ?_) ?_
  · simp_rw [lintegral_const_mul'' _ hk]
    exact (lintegral_mul_const' _ f hfin).le
  · obtain ⟨f', hf', hle, heq⟩ := exists_measurable_le_lintegral_eq μ f
    rw [heq, ← lintegral_prod_mul hf'.aemeasurable hk]
    refine lintegral_mono fun z ↦ ?_
    gcongr
    exact hle z.1

/-- Averaging a nonnegative test over a family of maps leaves its integral unchanged if the maps
are measure preserving for almost every parameter under the averaging probability measure. -/
theorem lintegral_eq_lintegral_lintegral_of_measurePreserving {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} [SFinite μ]
    {ν : Measure Y} [IsProbabilityMeasure ν] {T : X × Y → X} (hT : AEMeasurable T (μ.prod ν))
    (hpres : ∀ᵐ y ∂ν, MeasurePreserving (fun x ↦ T (x, y)) μ μ)
    {f : X → ℝ≥0∞} (hf : AEMeasurable f μ) :
    (∫⁻ x, f x ∂μ) = ∫⁻ x, ∫⁻ y, f (T (x, y)) ∂ν ∂μ := by
  have hq : QuasiMeasurePreserving T (μ.prod ν) μ :=
    .prod_of_left hT (hpres.mono fun _ hy ↦ hy.quasiMeasurePreserving)
  rw [lintegral_lintegral_swap (f := fun x y ↦ f (T (x, y))) (hf.comp_quasiMeasurePreserving hq)]
  calc
    _ = ∫⁻ _ : Y, (∫⁻ x, f x ∂μ) ∂ν := by simp
    _ = _ := lintegral_congr_ae (hpres.mono fun _ hy ↦ (hy.lintegral_comp' hf).symm)

/-- **Averaging over measure-preserving maps.** Let a probability measure `ν` act on `μ` by maps
`T (·, y)` that preserve `μ` for almost every `y`, and let `f` be invariant under each of them. If
almost every point is carried into `P` by a `ν`-proportion `q` of the maps, then the integral of
`f` over `P` is `q` times its full integral. -/
theorem setLIntegral_eq_mul_lintegral_of_measurePreserving {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} [SFinite μ]
    {ν : Measure Y} [IsProbabilityMeasure ν] {T : X × Y → X} (hT : Measurable T)
    (hpres : ∀ᵐ y ∂ν, MeasurePreserving (fun x ↦ T (x, y)) μ μ) {P : Set X}
    (hP : MeasurableSet P) {q : ℝ≥0∞} (hq : ∀ᵐ x ∂μ, ν {y | T (x, y) ∈ P} = q) {f : X → ℝ≥0∞}
    (hf : Measurable f) (hinv : ∀ x y, f (T (x, y)) = f x) :
    ∫⁻ x in P, f x ∂μ = q * ∫⁻ x, f x ∂μ := by
  rw [← lintegral_indicator hP, lintegral_eq_lintegral_lintegral_of_measurePreserving
    hT.aemeasurable hpres (hf.indicator hP).aemeasurable, ← lintegral_const_mul _ hf]
  refine lintegral_congr_ae (hq.mono fun x hx ↦ ?_)
  -- On the orbit of `x` the test is constant, so only the proportion of maps into `P` counts.
  have heq : (fun y ↦ P.indicator f (T (x, y))) = {y | T (x, y) ∈ P}.indicator fun _ ↦ f x := by
    funext y
    rw [← Set.indicator_comp_right fun y ↦ T (x, y),
      show f ∘ (fun y ↦ T (x, y)) = fun _ ↦ f x from funext (hinv x)]
    rfl
  have hpre : MeasurableSet {y | T (x, y) ∈ P} := hP.preimage (hT.comp measurable_prodMk_left)
  dsimp only
  rw [heq, lintegral_indicator_const hpre, hx, mul_comm]

/-- Integrating a function of the first coordinate against a difference between the two
coordinates subtracts the product of their separate means. -/
theorem integral_mul_sub_comp_prod_eq_sub {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [SFinite μ] [IsProbabilityMeasure ν] {f u : α → ℝ}
    (hf : Integrable f μ) (hu : Integrable u ν) (hfu : Integrable (fun x ↦ f x * u x) μ) :
    ∫ p : α × α, f p.1 * (u p.1 - u p.2) ∂μ.prod ν =
      (∫ x, f x * u x ∂μ) - (∫ x, f x ∂μ) * ∫ x, u x ∂ν := by
  have hfst : ∫ p : α × α, f p.1 * u p.1 ∂μ.prod ν = ∫ x, f x * u x ∂μ := by
    simpa only [mul_one, integral_const, probReal_univ, smul_eq_mul, one_mul] using
      (integral_prod_mul (μ := μ) (ν := ν) (fun x ↦ f x * u x) (fun _ ↦ (1 : ℝ)))
  simp_rw [mul_sub]
  rw [integral_sub (hfu.comp_fst ν) (hf.mul_prod hu), hfst, integral_prod_mul]

/-- **Comparing products of integrals.** If `f x * f' y ≤ g x * g' y` for all `x` and `y`, then
`(∫ f) * ∫ f' ≤ (∫ g) * ∫ g'` for integrable functions. No sign condition is needed. -/
theorem integral_mul_integral_le_integral_mul_integral {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} {f g : X → ℝ} {f' g' : Y → ℝ}
    (hf : Integrable f μ) (hf' : Integrable f' ν) (hg : Integrable g μ) (hg' : Integrable g' ν)
    (h : ∀ x y, f x * f' y ≤ g x * g' y) :
    (∫ x, f x ∂μ) * ∫ y, f' y ∂ν ≤ (∫ x, g x ∂μ) * ∫ y, g' y ∂ν := by
  rw [← integral_mul_const, ← integral_mul_const]
  refine integral_mono (hf.mul_const _) (hg.mul_const _) fun x ↦ ?_
  simp only [← integral_const_mul]
  exact integral_mono (hf'.const_mul _) (hg'.const_mul _) (h x)

/-- Integrating the restriction of `f` to a measurable set `s` along the vertical line through `x`
integrates `f` over the vertical slice `Prod.mk x ⁻¹' s`. This is the Bochner form of
`MeasureTheory.lintegral_indicator_prodMk`. -/
theorem integral_indicator_prodMk {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : Measure β} {f : α × β → E} {s : Set (α × β)}
    (hs : MeasurableSet s) (x : α) :
    ∫ y, s.indicator f (x, y) ∂ν = ∫ y in Prod.mk x ⁻¹' s, f (x, y) ∂ν := by
  rw [← integral_indicator (measurable_prodMk_left hs)]
  exact integral_congr_ae (ae_of_all _ fun y ↦ (Set.indicator_comp_right (Prod.mk x)).symm)

end MeasureTheory

namespace MeasureTheory.Measure

open scoped ENNReal

/-- The lower integral over a product of a measure and two s-finite measures is the corresponding
three successive lower integrals for a measurable integrand. -/
theorem lintegral_prod_three {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) (κ : Measure γ)
    [MeasureTheory.SFinite ν] [MeasureTheory.SFinite κ]
    {f : α × β × γ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p : α × β × γ, f p ∂(μ.prod (ν.prod κ)) =
      ∫⁻ a : α, ∫⁻ b : β, ∫⁻ c : γ, f (a, b, c) ∂κ ∂ν ∂μ := by
  rw [lintegral_prod _ hf.aemeasurable]
  refine lintegral_congr fun a ↦ ?_
  have ha : Measurable fun p : β × γ ↦ f (a, p) :=
    hf.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ ha.aemeasurable]

end MeasureTheory.Measure

namespace TauCeti

open _root_.MeasureTheory _root_.MeasureTheory.Measure Set
open scoped ENNReal ProbabilityTheory

variable {α β γ E : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {mγ : MeasurableSpace γ} {μ : Measure α} {ν : Measure β} {κ : Measure γ}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Moves the innermost of three iterated integrals outermost. -/
theorem lintegral_lintegral_lintegral_rotate [SFinite μ] [SFinite ν] [SFinite κ]
    {k : α → β × γ → ℝ≥0∞}
    (hk : Measurable fun p : α × (β × γ) ↦ k p.1 p.2) :
    (∫⁻ b, ∫⁻ c, ∫⁻ a, k a (b, c) ∂μ ∂κ ∂ν) =
      ∫⁻ a, ∫⁻ b, ∫⁻ c, k a (b, c) ∂κ ∂ν ∂μ := by
  have hInner (b : β) : Measurable fun p : γ × α ↦ k p.2 (b, p.1) :=
    hk.comp (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))
  have hOuter : Measurable fun p : (α × β) × γ ↦ k p.1.1 (p.1.2, p.2) :=
    hk.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hSections : Measurable fun p : α × β ↦ ∫⁻ c, k p.1 (p.2, c) ∂κ :=
    hOuter.lintegral_prod_right'
  have hSwap : Measurable fun p : β × α ↦ ∫⁻ c, k p.2 (p.1, c) ∂κ :=
    hSections.comp measurable_swap
  calc
    _ = ∫⁻ b, ∫⁻ a, ∫⁻ c, k a (b, c) ∂κ ∂μ ∂ν := by
      refine lintegral_congr fun b ↦ ?_
      exact lintegral_lintegral_swap (μ := κ) (ν := μ) (hInner b).aemeasurable
    _ = ∫⁻ a, ∫⁻ b, ∫⁻ c, k a (b, c) ∂κ ∂ν ∂μ :=
      lintegral_lintegral_swap (μ := ν) (ν := μ) hSwap.aemeasurable

/-- The truncated integral `t ↦ ∫⁻ x in {x | R t x}, g x ∂μ` of an a.e.-measurable integrand is
measurable when the truncating relation is jointly measurable. -/
theorem measurable_setLIntegral_of_measurableSet [SFinite μ] {g : α → ℝ≥0∞}
    {R : γ → α → Prop} (hR : MeasurableSet {z : γ × α | R z.1 z.2})
    (hg : AEMeasurable g μ) :
    Measurable fun t => ∫⁻ x in {x | R t x}, g x ∂μ := by
  let g' := hg.mk g
  have hRx : ∀ t : γ, MeasurableSet {x | R t x} := fun t => measurable_prodMk_left hR
  have heq : (fun t => ∫⁻ x in {x | R t x}, g x ∂μ) =
      fun t => ∫⁻ x in {x | R t x}, g' x ∂μ := by
    funext t
    exact lintegral_congr_ae (ae_restrict_of_ae hg.ae_eq_mk)
  rw [heq]
  have hind : ∀ t : γ, ∫⁻ x in {x | R t x}, g' x ∂μ =
      ∫⁻ x, {z : γ × α | R z.1 z.2}.indicator (fun z => g' z.2) (t, x) ∂μ := by
    intro t
    rw [← lintegral_indicator (hRx t)]
    rfl
  simp_rw [hind]
  exact ((hg.measurable_mk.comp measurable_snd).indicator hR).lintegral_prod_right'

/-- The truncated integral `t ↦ ∫ x in {x | R t x}, K t x ∂μ` of an integrand that is almost
everywhere strongly measurable for `κ.prod μ` is almost everywhere strongly measurable when the
truncating relation is jointly measurable. With `R t s := s < t` this is the retarded integral
`t ↦ ∫_{s < t} K t s ds`. Where the integral does not exist it takes the value `0`. -/
theorem aestronglyMeasurable_setIntegral_of_measurableSet [SFinite μ] {K : γ → α → E}
    (hK : AEStronglyMeasurable (Function.uncurry K) (κ.prod μ))
    {R : γ → α → Prop} (hR : MeasurableSet {z : γ × α | R z.1 z.2}) :
    AEStronglyMeasurable (fun t ↦ ∫ x in {x | R t x}, K t x ∂μ) κ := by
  refine (hK.indicator hR).integral_prod_right'.congr (ae_of_all _ fun t ↦ ?_)
  exact integral_indicator_prodMk hR t

/-- **Tonelli for a weighted integral of truncated integrals.** For a jointly measurable
truncating relation `R` and a.e.-measurable integrand and weight, integrating first in `x` and then
against the parameter measure gives the same value as integrating the weight over each parameter
section and then in `x`. -/
theorem lintegral_mul_setLIntegral_eq [SFinite μ] [SFinite κ] {g : α → ℝ≥0∞} {w : γ → ℝ≥0∞}
    {R : γ → α → Prop} (hR : MeasurableSet {z : γ × α | R z.1 z.2})
    (hg : AEMeasurable g μ) (hw : AEMeasurable w κ) :
    ∫⁻ t, w t * ∫⁻ x in {x | R t x}, g x ∂μ ∂κ =
      ∫⁻ x, (∫⁻ t, {t : γ | R t x}.indicator w t ∂κ) * g x ∂μ := by
  let g' := hg.mk g
  let w' := hw.mk w
  have hRx : ∀ t : γ, MeasurableSet {x | R t x} := fun t => measurable_prodMk_left hR
  have hRt : ∀ x : α, MeasurableSet {t : γ | R t x} := fun x => measurable_prodMk_right hR
  set G : γ × α → ℝ≥0∞ :=
    {z : γ × α | R z.1 z.2}.indicator (fun z => w' z.1 * g' z.2) with hG
  have hGmeas : Measurable G :=
    ((hw.measurable_mk.comp measurable_fst).mul
      (hg.measurable_mk.comp measurable_snd)).indicator hR
  -- The same cut-off reads as a condition on `x` for a fixed `t`, or as one on `t` for a fixed `x`;
  -- each `show` names the set whose indicator is being unfolded, which a bare `hx` leaves open.
  have hGx : ∀ (t : γ) (x : α), G (t, x) = w' t * {x | R t x}.indicator g' x := by
    intro t x
    by_cases hx : R t x
    · rw [hG, Set.indicator_of_mem (show (t, x) ∈ {z : γ × α | R z.1 z.2} from hx),
        Set.indicator_of_mem (show x ∈ {x | R t x} from hx)]
    · rw [hG, Set.indicator_of_notMem (show (t, x) ∉ {z : γ × α | R z.1 z.2} from hx),
        Set.indicator_of_notMem (show x ∉ {x | R t x} from hx), mul_zero]
  have hGt : ∀ (t : γ) (x : α), G (t, x) = {t : γ | R t x}.indicator w' t * g' x := by
    intro t x
    by_cases hx : R t x
    · rw [hG, Set.indicator_of_mem (show (t, x) ∈ {z : γ × α | R z.1 z.2} from hx),
        Set.indicator_of_mem (show t ∈ {t : γ | R t x} from hx)]
    · rw [hG, Set.indicator_of_notMem (show (t, x) ∉ {z : γ × α | R z.1 z.2} from hx),
        Set.indicator_of_notMem (show t ∉ {t : γ | R t x} from hx), zero_mul]
  have hslice : ∀ t : γ, ∫⁻ x, G (t, x) ∂μ = w' t * ∫⁻ x in {x | R t x}, g' x ∂μ := by
    intro t
    rw [← lintegral_indicator (hRx t),
      ← lintegral_const_mul _ (hg.measurable_mk.indicator (hRx t))]
    exact lintegral_congr fun x => hGx t x
  have hinner : ∀ x : α, (∫⁻ t, G (t, x) ∂κ) =
      (∫⁻ t, {t : γ | R t x}.indicator w' t ∂κ) * g' x := by
    intro x
    rw [← lintegral_mul_const _ (hw.measurable_mk.indicator (hRt x))]
    exact lintegral_congr fun t => hGt t x
  calc
    ∫⁻ t, w t * ∫⁻ x in {x | R t x}, g x ∂μ ∂κ =
        ∫⁻ t, w' t * ∫⁻ x in {x | R t x}, g' x ∂μ ∂κ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hw.ae_eq_mk] with t ht
      exact congrArg₂ (fun a b : ℝ≥0∞ => a * b) ht
        (lintegral_congr_ae (ae_restrict_of_ae hg.ae_eq_mk))
    _ = ∫⁻ t, ∫⁻ x, G (t, x) ∂μ ∂κ := lintegral_congr fun t => (hslice t).symm
    _ = ∫⁻ x, ∫⁻ t, G (t, x) ∂κ ∂μ :=
      lintegral_lintegral_swap (μ := κ) (ν := μ) (f := fun t x => G (t, x))
        hGmeas.aemeasurable
    _ = ∫⁻ x, (∫⁻ t, {t : γ | R t x}.indicator w' t ∂κ) * g' x ∂μ :=
      lintegral_congr hinner
    _ = ∫⁻ x, (∫⁻ t, {t : γ | R t x}.indicator w t ∂κ) * g x ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hg.ae_eq_mk] with x hx
      exact congrArg₂ (fun a b : ℝ≥0∞ => a * b)
        (lintegral_congr_ae (hw.ae_eq_mk.mono fun t ht => by
          by_cases htx : R t x <;> simp [htx, ht, w'])).symm hx.symm

/-- An a.e. statement on the first factor transfers to the product measure. -/
theorem ae_of_ae_fst {p : α → Prop} (hp : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ q : α × β ∂(μ.prod ν), p q.1 :=
  Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hp

/-- An a.e. statement on the second factor transfers to the product measure. -/
theorem ae_of_ae_snd {p : β → Prop} (hp : ∀ᵐ y ∂ν, p y) :
    ∀ᵐ q : α × β ∂(μ.prod ν), p q.2 :=
  Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hp

/-- A function on `α × β`, almost everywhere measurable for `μ.prod ν` with `ν` s-finite and `μ`
arbitrary, vanishes almost everywhere if almost every section has zero lower integral. -/
theorem ae_eq_zero_of_ae_lintegral_eq_zero [SFinite ν] {g : α × β → ℝ≥0∞}
    (hg : AEMeasurable g (μ.prod ν)) (h : ∀ᵐ x ∂μ, ∫⁻ y, g (x, y) ∂ν = 0) : g =ᵐ[μ.prod ν] 0 :=
  (lintegral_eq_zero_iff' hg).1 <| by rw [lintegral_prod _ hg, lintegral_congr_ae h, lintegral_zero]

/-- **Fubini's theorem** with only the second measure s-finite: for `F` integrable for `μ.prod ν`,
the iterated Bochner integral is the integral against the product measure. Mathlib's
`MeasureTheory.integral_prod` assumes both measures are s-finite. -/
theorem integral_integral_eq_integral_prod [SFinite ν] {F : α × β → E}
    (hF : Integrable F (μ.prod ν)) : ∫ x, ∫ y, F (x, y) ∂ν ∂μ = ∫ z, F z ∂μ.prod ν := by
  obtain ⟨hsec, hnorm⟩ := (integrable_prod_iff hF.aestronglyMeasurable).1 hF
  -- The sections have zero norm integral off a set `t` on which `μ` is σ-finite.
  have hg := hnorm.aefinStronglyMeasurable
  have ht : MeasurableSet hg.sigmaFiniteSet := hg.measurableSet
  have hprod := restrict_prod_eq_prod_univ_of_measurableSet μ ν ht
  -- Hence `F` vanishes almost everywhere off `t ×ˢ univ`.
  have hF0 : ∀ᵐ z ∂μ.prod ν, z ∉ hg.sigmaFiniteSet ×ˢ univ → F z = 0 := by
    have hc := restrict_prod_eq_prod_univ_of_measurableSet μ ν ht.compl
    have h0 : (‖F ·‖ₑ) =ᵐ[(μ.restrict hg.sigmaFiniteSetᶜ).prod ν] 0 := by
      refine ae_eq_zero_of_ae_lintegral_eq_zero (hc ▸ hF.aestronglyMeasurable.restrict.eNorm) ?_
      filter_upwards [ae_restrict_of_ae hsec, hg.ae_eq_zero_compl] with x hx hx0
      rw [← ofReal_integral_norm_eq_lintegral_eNorm hx]
      simp [hx0]
    rw [hc, Filter.EventuallyEq, ae_restrict_iff' (ht.compl.prod .univ)] at h0
    filter_upwards [h0] with z hz hzt
    simpa using hz (by simpa using hzt)
  calc ∫ x, ∫ y, F (x, y) ∂ν ∂μ = ∫ x in hg.sigmaFiniteSet, ∫ y, F (x, y) ∂ν ∂μ :=
        (setIntegral_eq_integral_of_ae_compl_eq_zero <| (ae_restrict_iff' ht.compl).1
          (hg.ae_eq_zero_compl.mono fun x hx ↦ norm_le_zero_iff.1 <|
            (norm_integral_le_integral_norm _).trans_eq hx)).symm
    _ = ∫ z, F z ∂(μ.restrict hg.sigmaFiniteSet).prod ν :=
        (integral_prod _ (hprod ▸ hF.restrict)).symm
    _ = ∫ z, F z ∂μ.prod ν := by rw [hprod, setIntegral_eq_integral_of_ae_compl_eq_zero hF0]

/-- The integral of a separated scalar product factors when only the second measure is
s-finite. Neither factor needs to be integrable. -/
theorem integral_prod_smul_of_sFinite_right [SFinite ν] {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E]
    (f : α → 𝕜) (g : β → E) :
    ∫ z, f z.1 • g z.2 ∂μ.prod ν = (∫ x, f x ∂μ) • ∫ y, g y ∂ν := by
  -- Adapted from Mathlib's `MeasureTheory.integral_prod_smul`. Using one-sided Fubini
  -- (`integral_integral_eq_integral_prod`) in the integrable case leaves `μ` arbitrary.
  by_cases hE : CompleteSpace E
  · by_cases hi : Integrable (fun z ↦ f z.1 • g z.2) (μ.prod ν)
    · rw [← integral_integral_eq_integral_prod hi]
      simp_rw [integral_smul, integral_smul_const]
    have h : ¬Integrable f μ ∨ ¬Integrable g ν :=
      not_and_or.mp fun h ↦ hi (h.1.smul_prod h.2)
    rcases h with hf | hg
    · rw [integral_undef hi, integral_undef hf, zero_smul]
    · rw [integral_undef hi, integral_undef hg, smul_zero]
  simp [integral_of_not_completeSpace hE]

/-- If a separated product `f x * g y` is integrable and `g` is nonzero almost everywhere
under a nonzero s-finite measure, then `f` is integrable. -/
theorem integrable_left_of_mul_prod_of_ae_ne_zero [SFinite μ] [SFinite ν] [NeZero ν]
    {L : Type*} [NormedDivisionRing L] {f : α → L} {g : β → L}
    (hfg : Integrable (fun z ↦ f z.1 * g z.2) (μ.prod ν))
    (hg : ∀ᵐ y ∂ν, g y ≠ 0) : Integrable f μ := by
  obtain ⟨y, hgy, hy⟩ := (hg.and hfg.prod_left_ae).exists
  exact (integrable_mul_const_iff (isUnit_iff_ne_zero.2 hgy) f).1 hy

/-- If `f x = g y` for `μ.prod ν`-almost every `(x, y)`, with both measures nonzero, then `f` and
`g` are almost everywhere equal to one and the same constant. -/
theorem exists_ae_eq_const_of_ae_prod_eq [SFinite ν] {δ : Type*} {f : α → δ} {g : β → δ}
    (hμ : μ ≠ 0) (hν : ν ≠ 0) (h : ∀ᵐ z ∂μ.prod ν, f z.1 = g z.2) :
    ∃ c, f =ᵐ[μ] (fun _ ↦ c) ∧ g =ᵐ[ν] (fun _ ↦ c) := by
  have h' := Measure.ae_ae_of_ae_prod h
  have : (ae μ).NeBot := ae_neBot.2 hμ
  have : (ae ν).NeBot := ae_neBot.2 hν
  obtain ⟨x₀, hx₀⟩ := h'.exists
  refine ⟨f x₀, ?_, hx₀.mono fun _ hy ↦ hy.symm⟩
  filter_upwards [h'] with x hx
  obtain ⟨y, hxy, hx₀y⟩ := (hx.and hx₀).exists
  rw [hxy, hx₀y]

/-- If a separated product `f x * g y` is `μ.prod ν`-almost everywhere constant and `f` is not
`μ`-almost everywhere zero, then `g` is `ν`-almost everywhere constant. -/
theorem exists_ae_eq_const_of_ae_prod_mul_eq [SFinite ν] {G₀ : Type*} [GroupWithZero G₀]
    {f : α → G₀} {g : β → G₀} {c : G₀} (hf : ¬ ∀ᵐ x ∂μ, f x = 0)
    (h : ∀ᵐ z ∂μ.prod ν, f z.1 * g z.2 = c) : ∃ d, g =ᵐ[ν] fun _ ↦ d := by
  obtain ⟨x, hx, hxc⟩ :=
    ((Filter.not_eventually.1 hf).and_eventually (Measure.ae_ae_of_ae_prod h)).exists
  exact ⟨(f x)⁻¹ * c, hxc.mono fun y hy ↦ by rw [← hy, inv_mul_cancel_left₀ hx]⟩

/-- **A rectangle bound for an integral against a product of conditional laws.** If `f` is bounded
by `b` on `s ×ˢ t`, then its lower Lebesgue integral against the product of the laws of `μ` and `ν`
conditioned on `s` and on `t` is at most `b`. The sets need not be measurable, and their measures
may be zero or infinite: either case makes the corresponding conditional measure zero. Arbitrary
conditioning sets need not carry full conditional measure in the almost-everywhere sense, so the
bound is on the lower integral and not an almost-everywhere bound for `f` itself. -/
theorem lintegral_cond_prod_le {s : Set α} {t : Set β} {f : α × β → ℝ≥0∞} {b : ℝ≥0∞}
    (hf : ∀ x ∈ s, ∀ y ∈ t, f (x, y) ≤ b) :
    ∫⁻ z, f z ∂((μ[|s]).prod (ν[|t])) ≤ b := by
  rcases eq_zero_or_isProbabilityMeasure (μ := μ[|s]) with hμ | hμ
  · simp [hμ]
  rcases eq_zero_or_isProbabilityMeasure (μ := ν[|t]) with hν | hν
  · simp [hν]
  -- Pass to a measurable minorant `g ≤ f` with the same integral: the set `{b < g}` is measurable,
  -- and each of its sections at a point of `s` misses `t`, hence is null for the conditional law
  -- of `ν`, so the set is null for the product.
  obtain ⟨g, hgm, hgf, hg⟩ := exists_measurable_le_lintegral_eq (μ := (μ[|s]).prod (ν[|t])) f
  rw [hg]
  refine lintegral_le_const ?_
  have hA : MeasurableSet {z : α × β | b < g z} := measurableSet_lt measurable_const hgm
  have hsec : ∀ x ∈ s, ν[|t] (Prod.mk x ⁻¹' {z : α × β | b < g z}) = 0 := fun x hx => by
    have hm : MeasurableSet (Prod.mk x ⁻¹' {z : α × β | b < g z}) := measurable_prodMk_left hA
    rw [ProbabilityTheory.cond, smul_apply, Measure.restrict_apply hm]
    have : Prod.mk x ⁻¹' {z : α × β | b < g z} ∩ t = ∅ := Set.eq_empty_of_forall_notMem fun y hy =>
      absurd (hy.1.trans_le ((hgf _).trans (hf x hx y hy.2))) (lt_irrefl _)
    rw [this]
    simp
  have hφ : Measurable fun x => ν[|t] (Prod.mk x ⁻¹' {z : α × β | b < g z}) :=
    measurable_measure_prodMk_left hA
  have hB : MeasurableSet {x | ν[|t] (Prod.mk x ⁻¹' {z : α × β | b < g z}) ≠ 0} :=
    hφ (measurableSet_singleton (0 : ℝ≥0∞)).compl
  have hnull : (μ[|s]) {x | ν[|t] (Prod.mk x ⁻¹' {z : α × β | b < g z}) ≠ 0} = 0 := by
    rw [ProbabilityTheory.cond, smul_apply, Measure.restrict_apply hB]
    have : {x | ν[|t] (Prod.mk x ⁻¹' {z : α × β | b < g z}) ≠ 0} ∩ s = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx => hx.1 (hsec x hx.2)
    rw [this]
    simp
  have hprod : ((μ[|s]).prod (ν[|t])) {z : α × β | b < g z} = 0 :=
    (Measure.measure_prod_null hA).2 hnull
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hprod] with z hz using not_lt.1 hz

/-- **The Dynkin (π-λ) step for Bochner integrals on a product space.** A function whose integral
vanishes on every measurable rectangle has vanishing integral on every measurable set.

This is `TauCeti.setIntegral_eq_zero_of_isPiSystem` at the π-system of measurable rectangles. -/
theorem setIntegral_eq_zero_of_forall_prod {ρ : Measure (α × β)} {f : α × β → E}
    (hf : Integrable f ρ)
    (hrect : ∀ s, MeasurableSet s → ∀ t, MeasurableSet t → ∫ p in s ×ˢ t, f p ∂ρ = 0) :
    ∀ u, MeasurableSet u → ∫ p in u, f p ∂ρ = 0 := by
  have huniv : ∫ p, f p ∂ρ = 0 := by
    have h := hrect Set.univ MeasurableSet.univ Set.univ MeasurableSet.univ
    rwa [Set.univ_prod_univ, setIntegral_univ] at h
  exact setIntegral_eq_zero_of_isPiSystem le_rfl generateFrom_prod.symm isPiSystem_prod hf huniv
    fun _ ⟨s, hs, t, ht, h⟩ => h ▸ hrect s hs t ht

/-- An a.e. nonnegative, a.e. strongly measurable function with a.e. integrable sections vanishes
almost everywhere where its second marginal vanishes. -/
theorem _root_.MeasureTheory.Measure.ae_eq_zero_of_marginal_right_eq_zero
    (μ : Measure α) (ν : Measure β)
    [SFinite μ] [SFinite ν] {g : α × β → ℝ}
    (hnonneg : 0 ≤ᵐ[μ.prod ν] g) (hg : AEStronglyMeasurable g (μ.prod ν))
    (hsections : ∀ᵐ y ∂ν, Integrable (fun x ↦ g (x, y)) μ) :
    ∀ᵐ p ∂μ.prod ν, (∫ x, g (x, p.2) ∂μ) = 0 → g p = 0 := by
  have h := hg.prod_swap.aemeasurable.ae_eq_zero_of_ae_eq_zero_section
  have hsec := (Measure.ae_ae_snd_of_ae_prod μ ν hnonneg).and hsections
  filter_upwards [measurePreserving_swap.quasiMeasurePreserving.ae h,
    quasiMeasurePreserving_snd.ae hsec] with p hp hs hz
  exact hp ((integral_eq_zero_iff_of_nonneg_ae hs.1 hs.2).mp hz)

/-- The second marginal of an a.e. nonnegative product function is a.e. nonnegative. -/
theorem _root_.MeasureTheory.Measure.ae_nonneg_integral_prod_right
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν] {g : α × β → ℝ}
    (hnonneg : 0 ≤ᵐ[μ.prod ν] g) :
    0 ≤ᵐ[ν] fun y ↦ ∫ x, g (x, y) ∂μ := by
  filter_upwards [Measure.ae_ae_snd_of_ae_prod μ ν hnonneg] with _ hy
  exact integral_nonneg_of_ae hy

/-- An a.e. nonnegative, a.e. strongly measurable product function with a.e. integrable sections
becomes integrable when multiplied by an arbitrary (not necessarily measurable) second-factor
weight if its weighted second marginal is integrable. -/
theorem _root_.MeasureTheory.Measure.integrable_mul_comp_snd_of_integrable_marginal_mul
    (μ : Measure α) (ν : Measure β)
    [SFinite μ] [SFinite ν] {g : α × β → ℝ} {w : β → ℝ}
    (hnonneg : 0 ≤ᵐ[μ.prod ν] g) (hg : AEStronglyMeasurable g (μ.prod ν))
    (hsections : ∀ᵐ y ∂ν, Integrable (fun x ↦ g (x, y)) μ)
    (hmarg : Integrable (fun y ↦ (∫ x, g (x, y) ∂μ) * w y) ν) :
    Integrable (fun p ↦ g p * w p.2) (μ.prod ν) := by
  apply integrable_swap_iff.mp
  refine hg.prod_swap.integrable_uncurry_smul_of_integrable_integral_smul
    (K := fun y x ↦ g (x, y)) (f := w) (hsections.mono fun _ h _ ↦ h) ?_ hmarg
  filter_upwards [Measure.ae_ae_snd_of_ae_prod μ ν hnonneg, hsections] with y hy hs _
  exact (abs_integral_eq_integral_abs_iff hs).mpr (.inl hy)

/-- If two integrals over the second factor differ by at most `C` almost everywhere under the
finite first-factor measure, then the product integrals differ by at most `C` times its mass. -/
theorem norm_integral_prod_sub_integral_prod_le_of_ae {ρ : Measure α} [IsFiniteMeasure ρ]
    {κ₁ κ₂ : Measure β} [SFinite κ₁] [SFinite κ₂] {F : α × β → E} {C : ℝ}
    (h₁ : Integrable F (ρ.prod κ₁)) (h₂ : Integrable F (ρ.prod κ₂))
    (h : ∀ᵐ t ∂ρ, ‖(∫ w, F (t, w) ∂κ₁) - ∫ w, F (t, w) ∂κ₂‖ ≤ C) :
    ‖(∫ p, F p ∂(ρ.prod κ₁)) - ∫ p, F p ∂(ρ.prod κ₂)‖ ≤ C * ρ.real Set.univ := by
  rw [integral_prod _ h₁, integral_prod _ h₂,
    ← integral_sub h₁.integral_prod_left h₂.integral_prod_left]
  exact norm_integral_le_of_norm_le_const h

omit [NormedSpace ℝ E] in
/-- A continuous function on `α × β` that vanishes on `(α \ K) × D`, for compact sets `K` and
`D`, is integrable for `μ × ν|_D`. -/
theorem integrable_prod_restrict_of_continuous [TopologicalSpace α] [TopologicalSpace β]
    [T2Space α] [T2Space β] [OpensMeasurableSpace β] [OpensMeasurableSpace (α × β)]
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν] [SFinite μ] [SFinite ν]
    {G : α × β → E} (hG : Continuous G) {K : Set α} {D : Set β} (hK : IsCompact K)
    (hD : IsCompact D)
    (hGK : ∀ x y, y ∈ D → x ∉ K → G (x, y) = 0) : Integrable G (μ.prod (ν.restrict D)) := by
  rw [← Measure.restrict_univ (μ := μ), Measure.prod_restrict]
  refine IntegrableOn.of_forall_sdiff_eq_zero (hG.continuousOn.integrableOn_compact (hK.prod hD))
    (MeasurableSet.univ.prod hD.measurableSet) fun q hq ↦ ?_
  exact hGK q.1 q.2 hq.1.2 fun h ↦ hq.2 ⟨h, hq.1.2⟩

/-- The integral over `K ×ˢ D` of a function on `α × β` that vanishes on `(α \ K) × D` is its
integral for `μ × ν|_D`. Only `ν` needs to be s-finite. -/
theorem setIntegral_prod_eq_integral_prod_restrict [SFinite ν] {G : α × β → E} {K : Set α}
    {D : Set β} (hD : MeasurableSet D) (hGK : ∀ x y, y ∈ D → x ∉ K → G (x, y) = 0) :
    ∫ p in K ×ˢ D, G p ∂(μ.prod ν) = ∫ p, G p ∂(μ.prod (ν.restrict D)) := by
  have hprod : μ.prod (ν.restrict D) = (μ.prod ν).restrict (Set.univ ×ˢ D) := by
    ext s hs
    rw [Measure.restrict_apply hs, Measure.prod_apply hs,
      Measure.prod_apply (hs.inter (MeasurableSet.univ.prod hD))]
    refine lintegral_congr fun x ↦ ?_
    rw [Measure.restrict_apply (measurable_prodMk_left hs)]
    congr 1
    ext y
    simp
  rw [hprod, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (MeasurableSet.univ.prod hD)
    (Set.prod_mono_left (Set.subset_univ K)) fun p hp ↦
      hGK p.1 p.2 hp.1.2 fun h ↦ hp.2 ⟨h, hp.1.2⟩]

omit [NormedSpace ℝ E] in
/-- A function on `ℝ × ℝ` that is continuous on the closed half-plane `a ≤ t` and vanishes off a
compact set is integrable on the open half-plane `a < t`. -/
theorem integrable_prod_restrict_Ioi {g : ℝ × ℝ → E} {K : Set (ℝ × ℝ)} {a : ℝ}
    (hK : IsCompact K) (hg : ContinuousOn g {z | a ≤ z.1}) (hgK : ∀ z ∉ K, g z = 0) :
    Integrable g ((volume.restrict (Ioi a)).prod volume) := by
  have hH : IsClosed {z : ℝ × ℝ | a ≤ z.1} := isClosed_le continuous_const continuous_fst
  have h : IntegrableOn g {z : ℝ × ℝ | a ≤ z.1} (volume.prod volume) :=
    ((hg.mono inter_subset_right).integrableOn_compact (hK.inter_right hH)).of_forall_sdiff_eq_zero
      hH.measurableSet fun z hz ↦ hgK z fun hzK ↦ hz.2 ⟨hzK, hz.1⟩
  have hμ : (volume.restrict (Ioi a)).prod (volume : Measure ℝ) =
      (volume.prod volume).restrict (Ioi a ×ˢ univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [hμ]
  exact h.mono_set fun z hz ↦ le_of_lt hz.1

/-- If `P` is a.e.-strongly measurable and bounded in norm by `C` on `s ×ˢ t`, `μ s` is finite, and
`h` is integrable on `t`, then `(x, y) ↦ P x y * h y` is integrable for `μ|_s × ν|_t`. This is the
domination used to exchange the order of integration in `∫_s ∫_t P x y * h y dy dx`. -/
theorem integrable_uncurry_mul_of_norm_le [SFinite ν] {𝕜 : Type*} [NormedRing 𝕜]
    {P : α → β → 𝕜} {h : β → 𝕜} {s : Set α} {t : Set β} {C : ℝ} (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hμs : μ s ≠ ∞)
    (hP : AEStronglyMeasurable (Function.uncurry P) ((μ.restrict s).prod (ν.restrict t)))
    (hP_le : ∀ x ∈ s, ∀ y ∈ t, ‖P x y‖ ≤ C) (hh : IntegrableOn h t ν) :
    Integrable (Function.uncurry fun x y ↦ P x y * h y) ((μ.restrict s).prod (ν.restrict t)) := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.mpr hμs
  have hb : ∀ᵐ p ∂(μ.restrict s).prod (ν.restrict t), ‖Function.uncurry P p‖ ≤ C := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hs),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem ht)] with p h₁ h₂
    exact hP_le p.1 h₁ p.2 h₂
  exact (hh.comp_snd (μ.restrict s)).bdd_mul hP hb

/-- If an almost everywhere nonnegative measurable function `G : α × β → ℝ` has integrable
`ν`-slices bounded above by an integrable majorant `H : α → ℝ` for `μ`-almost every `x`, then `G`
is integrable on `μ.prod ν` and its product integral is at most `∫ x, H x ∂μ`. -/
theorem integrable_and_integral_prod_le [SFinite μ] [SFinite ν] {G : α × β → ℝ}
    (hG_meas : AEStronglyMeasurable G (μ.prod ν)) (hG_nn : 0 ≤ᵐ[μ.prod ν] G)
    {H : α → ℝ} (hH_int : Integrable H μ)
    (hslice : ∀ᵐ x ∂μ, Integrable (fun y ↦ G (x, y)) ν ∧ ∫ y, G (x, y) ∂ν ≤ H x) :
    Integrable G (μ.prod ν) ∧ ∫ p, G p ∂(μ.prod ν) ≤ ∫ x, H x ∂μ := by
  have hG_int : Integrable G (μ.prod ν) := by
    rw [integrable_prod_iff hG_meas]
    refine ⟨hslice.mono fun _ h ↦ h.1, hH_int.mono' hG_meas.norm.integral_prod_right' ?_⟩
    filter_upwards [Measure.ae_ae_of_ae_prod hG_nn, hslice] with x hx h
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
      integral_congr_ae (hx.mono fun _ hy ↦ Real.norm_of_nonneg hy)]
    exact h.2
  exact ⟨hG_int, (integral_prod G hG_int).trans_le
    (integral_mono_ae hG_int.integral_prod_left hH_int (hslice.mono fun _ h ↦ h.2))⟩

/-- Integrating a slicewise lower bound `c F x ≤ ∫ g (x, y) dy` over the first factor gives
`c ∫ F ≤ ∫ g` over the product measure. -/
theorem mul_integral_le_integral_prod_of_forall [SFinite μ] [SFinite ν] {F : α → ℝ}
    {g : α × β → ℝ} {c : ℝ} (hF : Integrable F μ) (hg : Integrable g (μ.prod ν))
    (h : ∀ x, c * F x ≤ ∫ y, g (x, y) ∂ν) :
    c * ∫ x, F x ∂μ ≤ ∫ p, g p ∂μ.prod ν := by
  rw [integral_prod _ hg, ← integral_const_mul]
  exact integral_mono (hF.const_mul c) hg.integral_prod_left h

/-- The integral of `f s t` over a region `{(s, t) | s ∈ S t}` is bounded by the iterated
integral of `‖f s t‖`: `|∫ ∫_{s ∈ S t} f s t ds dt| ≤ ∫∫ |f s t| ds dt`.

With `f s t` a Duhamel pairing and `S = Iio`, this passes from a bilinear estimate to retarded
estimates. -/
theorem enorm_integral_setIntegral_le_lintegral_lintegral {S : α → Set β} {ρ : Measure β}
    (f : β → α → E) :
    ‖∫ t, ∫ s in S t, f s t ∂ρ ∂μ‖ₑ ≤ ∫⁻ t, ∫⁻ s, ‖f s t‖ₑ ∂ρ ∂μ :=
  calc _ ≤ ∫⁻ t, ‖∫ s in S t, f s t ∂ρ‖ₑ ∂μ := eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ t, ∫⁻ s in S t, ‖f s t‖ₑ ∂ρ ∂μ :=
        lintegral_mono fun _ ↦ eNorm_integral_le_lintegral_eNorm _
    _ ≤ _ := lintegral_mono fun _ ↦ setLIntegral_le_lintegral _ _

/-- The iterated integral `∫ ∫_{s < t} f(s, t) ds dt` of a function integrable on the region
`{(s, t) | s < t}` is its integral over that region. -/
theorem integral_setIntegral_Iio_eq_setIntegral {μ ν : Measure ℝ} [SFinite μ] [SFinite ν]
    {f : ℝ × ℝ → E} (hf : IntegrableOn f {z : ℝ × ℝ | z.1 < z.2} (μ.prod ν)) :
    ∫ t, ∫ s in Iio t, f (s, t) ∂μ ∂ν = ∫ z in {z : ℝ × ℝ | z.1 < z.2}, f z ∂(μ.prod ν) := by
  have hmeas : MeasurableSet {z : ℝ × ℝ | z.1 < z.2} :=
    measurableSet_lt measurable_fst measurable_snd
  rw [← integral_indicator hmeas, integral_prod_symm _ ((integrable_indicator_iff hmeas).2 hf)]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [← integral_indicator measurableSet_Iio]
  exact integral_congr_ae (.of_forall fun s ↦ by simp [Set.indicator_apply])

/-- The product of an integrable function with the primitive `x ↦ ∫_{-∞}^x g dν` of a function `g`
integrable for an s-finite measure `ν` is integrable. -/
theorem _root_.MeasureTheory.Integrable.mul_setIntegral_Iic {𝕜 : Type*} [RCLike 𝕜]
    {μ ν : Measure ℝ} [SFinite ν] {f g : ℝ → 𝕜} (hf : Integrable f μ) (hg : Integrable g ν) :
    Integrable (fun x ↦ f x * ∫ y in Iic x, g y ∂ν) μ := by
  refine ((hf.mul_prod hg).indicator (measurableSet_le measurable_snd
    measurable_fst)).integral_prod_left.congr (.of_forall fun x ↦ ?_)
  simp only [← integral_const_mul, ← integral_indicator measurableSet_Iic, Set.indicator_apply,
    Set.mem_ofPred_eq, Set.mem_Iic, mul_ite, mul_zero]

/-- **Completeness in the first variable of a product.** Let `e k`, `k ∈ ι` countable, be a
complete system for `μ`: an integrable function orthogonal to every `e k` vanishes almost
everywhere. If `G` is integrable on `μ × ν` and for every `k` the coefficient
`y ↦ ∫ G (t, y) e k t dμ(t)` vanishes for almost every `y`, then `G` vanishes almost everywhere.
For almost every `y` the slice `G (·, y)` is integrable and orthogonal to every `e k`, so it
vanishes, and Tonelli concludes. This is how completeness passes from a system on an interval to
the separated systems on a product of intervals. -/
theorem ae_eq_zero_prod_of_forall_integral_mul_eq_zero {ι : Type*} [Countable ι] [SFinite μ]
    [SFinite ν] {e : ι → α → ℝ}
    (he : ∀ g : α → ℝ, Integrable g μ → (∀ k, ∫ t, g t * e k t ∂μ = 0) → g =ᵐ[μ] 0)
    {G : α × β → ℝ} (hG : Integrable G (μ.prod ν))
    (h : ∀ k, (fun y => ∫ t, G (t, y) * e k t ∂μ) =ᵐ[ν] 0) :
    G =ᵐ[μ.prod ν] 0 := by
  have hslice : ∀ᵐ y ∂ν, (fun t => G (t, y)) =ᵐ[μ] 0 := by
    filter_upwards [ae_all_iff.2 h, hG.prod_left_ae] with y hy hyi
    exact he _ hyi hy
  have hlin : ∫⁻ z, ‖G z‖ₑ ∂μ.prod ν = 0 := by
    rw [lintegral_prod_symm _ hG.aestronglyMeasurable.eNorm]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hslice] with y hy
    exact lintegral_eq_zero_of_ae_eq_zero (by filter_upwards [hy] with t ht; simp [ht])
  filter_upwards [(lintegral_eq_zero_iff' hG.aestronglyMeasurable.eNorm).1 hlin] with z hz
  simpa using hz

section ClosedBall

variable {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [OpensMeasurableSpace X]

/-- For a measurable `g` on `X × X` and an s-finite measure `μ`, the integral of `g (x, ·)` over
`closedBall x t` is measurable in `x`. -/
theorem measurable_setLIntegral_closedBall {μ : Measure X} [SFinite μ] {g : X × X → ℝ≥0∞}
    (hg : Measurable g) (t : ℝ) :
    Measurable fun x => ∫⁻ w in Metric.closedBall x t, g (x, w) ∂μ := by
  have hm : Measurable fun q : X × X => {q : X × X | dist q.2 q.1 ≤ t}.indicator g q :=
    hg.indicator (measurableSet_le (measurable_snd.dist measurable_fst) measurable_const)
  convert hm.lintegral_prod_right' (ν := μ) using 1
  funext x
  exact (lintegral_indicator measurableSet_closedBall _).symm

end ClosedBall

section CompactSupport

variable [TopologicalSpace α] [TopologicalSpace β] {f : β → α → E}

/-- Integrating a compactly supported function of `(x, y)` in `y` gives a compactly supported
function of `x`. -/
theorem hasCompactSupport_integral_of_hasCompactSupport_uncurry [R1Space β]
    (hf : HasCompactSupport (Function.uncurry f)) : HasCompactSupport fun x ↦ ∫ y, f x y ∂μ := by
  refine HasCompactSupport.intro (hf.image continuous_fst) fun x hx ↦ ?_
  have h (y : α) : f x y = 0 :=
    image_eq_zero_of_notMem_tsupport (f := Function.uncurry f) fun h ↦ hx ⟨(x, y), h, rfl⟩
  simp [h]

/-- **Parametric integrals of compactly supported functions are continuous.** Integrating a
continuous compactly supported function of `(x, y)` in `y`, against a locally finite measure,
gives a continuous function of `x`. -/
theorem continuous_integral_of_hasCompactSupport_uncurry [OpensMeasurableSpace α]
    [FirstCountableTopology β] [LocallyCompactSpace β] [SecondCountableTopologyEither α E]
    [IsLocallyFiniteMeasure μ] (hf : Continuous (Function.uncurry f))
    (hfc : HasCompactSupport (Function.uncurry f)) : Continuous fun x ↦ ∫ y, f x y ∂μ := by
  -- Each slice vanishes off the compact projection of the support to the second factor.
  have hset (x : β) : ∫ y in Prod.snd '' tsupport (Function.uncurry f), f x y ∂μ = ∫ y, f x y ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦
      image_eq_zero_of_notMem_tsupport (f := Function.uncurry f) fun h ↦ hy ⟨(x, y), h, rfl⟩
  simp_rw [← hset]
  exact continuous_parametric_integral_of_continuous hf (hfc.image continuous_snd)

end CompactSupport

end TauCeti

section HalfLineFubini

namespace TauCeti

open _root_.MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `∫_t^τ (τ - s)^j ds = (τ - t)^(j + 1) / (j + 1)`, written over `(t, ∞)`. -/
theorem integral_Ioi_indicator_Iio_pow {t τ : ℝ} (h : t < τ) (j : ℕ) :
    ∫ s in Ioi t, (Iio τ).indicator (fun s ↦ (τ - s) ^ j) s = (τ - t) ^ (j + 1) / (j + 1) := by
  rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    Iio_inter_Ioi, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h.le,
    intervalIntegral.integral_comp_sub_left (fun s ↦ s ^ j), sub_self, integral_pow]
  simp

/-- If `(τ - t)^j g(τ)` is integrable on `(t, ∞)`, then `g` is a.e. strongly measurable on
`(t, ∞)`. -/
theorem aestronglyMeasurable_of_integrableOn_pow_smul {g : ℝ → E} {t : ℝ} {j : ℕ}
    (hg : IntegrableOn (fun τ ↦ (τ - t) ^ j • g τ) (Ioi t)) :
    AEStronglyMeasurable g (volume.restrict (Ioi t)) := by
  refine (aestronglyMeasurable_fun_smul_iff₀
    ((measurable_id.sub_const t).pow_const j).aestronglyMeasurable ?_).1 hg.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : t < τ)
  exact pow_ne_zero j (sub_pos.mpr hτ).ne'

/-- The integrand `1_{s < τ} (τ - s)^j g(τ)` of `TauCeti.integral_Ioi_integral_Ioi_pow_smul` is
integrable on `(t, ∞)²` when `(τ - t)^(j + 1) g(τ)` is integrable on `(t, ∞)`. -/
theorem integrable_indicator_lt_pow_smul {g : ℝ → E} {t : ℝ} {j : ℕ}
    (hg : IntegrableOn (fun τ ↦ (τ - t) ^ (j + 1) • g τ) (Ioi t)) :
    Integrable ({q : ℝ × ℝ | q.1 < q.2}.indicator fun q ↦ (q.2 - q.1) ^ j • g q.2)
      ((volume.restrict (Ioi t)).prod (volume.restrict (Ioi t))) := by
  set F : ℝ × ℝ → E := {q : ℝ × ℝ | q.1 < q.2}.indicator fun q ↦ (q.2 - q.1) ^ j • g q.2 with hF
  have hFm : AEStronglyMeasurable F ((volume.restrict (Ioi t)).prod (volume.restrict (Ioi t))) :=
    (((continuous_snd.sub continuous_fst).pow j).aestronglyMeasurable.smul
      (aestronglyMeasurable_of_integrableOn_pow_smul hg).comp_snd).indicator
      (measurableSet_lt measurable_fst measurable_snd)
  have hsec (τ : ℝ) : (fun s ↦ F (s, τ)) = (Iio τ).indicator fun s ↦ (τ - s) ^ j • g τ := by
    ext s
    simp only [hF, indicator, mem_Iio]
    rfl
  refine (integrable_prod_iff' hFm).2 ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ _
    rw [hsec]
    refine (integrable_indicator_iff measurableSet_Iio).2 ?_
    rw [IntegrableOn, Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi]
    exact (((continuous_const.sub continuous_id).pow j).smul
      continuous_const).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  · -- the integral of the norm of a section is `(j + 1)⁻¹ ‖(τ - t)^(j + 1) g(τ)‖`
    refine (hg.norm.const_mul ((j : ℝ) + 1)⁻¹).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : t < τ)
    have h : (fun s ↦ ‖F (s, τ)‖) = fun s ↦ (Iio τ).indicator (fun s ↦ (τ - s) ^ j) s * ‖g τ‖ := by
      ext s
      rw [congrFun (hsec τ) s]
      by_cases hs : s < τ
      · simp [indicator, hs, norm_smul, abs_of_pos (sub_pos.mpr hs)]
      · simp [indicator, hs]
    rw [h, integral_mul_const, integral_Ioi_indicator_Iio_pow hτ j, norm_smul, norm_pow,
      Real.norm_of_nonneg (sub_pos.mpr hτ).le]
    ring

/-- Fubini on the region `t < s < τ`: if `(τ - t)^(j + 1) g(τ)` is integrable on `(t, ∞)`, then
`s ↦ ∫_s^∞ (τ - s)^j g(τ) dτ` is integrable on `(t, ∞)`, with integral
`(j + 1)⁻¹ ∫_t^∞ (τ - t)^(j + 1) g(τ) dτ`. -/
theorem integral_Ioi_integral_Ioi_pow_smul {g : ℝ → E} {t : ℝ} {j : ℕ}
    (hg : IntegrableOn (fun τ ↦ (τ - t) ^ (j + 1) • g τ) (Ioi t)) :
    IntegrableOn (fun s ↦ ∫ τ in Ioi s, (τ - s) ^ j • g τ) (Ioi t) ∧
      ∫ s in Ioi t, ∫ τ in Ioi s, (τ - s) ^ j • g τ =
        ((j : ℝ) + 1)⁻¹ • ∫ τ in Ioi t, (τ - t) ^ (j + 1) • g τ := by
  by_cases hE : CompleteSpace E
  swap
  · simp [integral_of_not_completeSpace hE]
  set ν := volume.restrict (Ioi t)
  set F : ℝ × ℝ → E := {q : ℝ × ℝ | q.1 < q.2}.indicator fun q ↦ (q.2 - q.1) ^ j • g q.2 with hF
  have hFi : Integrable F (ν.prod ν) := integrable_indicator_lt_pow_smul hg
  -- the inner integrals in `τ` and in `s`
  have hleft : ∀ᵐ s ∂ν, ∫ τ, F (s, τ) ∂ν = ∫ τ in Ioi s, (τ - s) ^ j • g τ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : t < s)
    have hsec : (fun τ ↦ F (s, τ)) = (Ioi s).indicator fun τ ↦ (τ - s) ^ j • g τ := by
      ext τ
      simp only [hF, indicator, mem_Ioi]
      rfl
    rw [hsec, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi hs.le)]
  have hright (τ : ℝ) (hτ : t < τ) :
      ∫ s, F (s, τ) ∂ν = ((τ - t) ^ (j + 1) / (j + 1)) • g τ := by
    rw [← integral_Ioi_indicator_Iio_pow hτ j, ← integral_smul_const]
    congr 1
    ext s
    by_cases hs : s < τ <;> simp [hF, indicator, hs]
  refine ⟨hFi.integral_prod_left.congr hleft, ?_⟩
  rw [← integral_congr_ae hleft, integral_integral_swap (f := fun s τ ↦ F (s, τ)) hFi,
    ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : t < τ)
  rw [hright τ hτ, smul_smul, div_eq_inv_mul]

end TauCeti

end HalfLineFubini

section SkewProduct

namespace MeasureTheory

variable {Z W X : Type*} [MeasurableSpace Z] [MeasurableSpace W]
  {μ : Measure Z} {ν : Measure W} [SFinite μ] [SFinite ν]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Fubini's theorem along a measure-preserving map out of a product.** If `μ` and `ν` are
s-finite, `T : W × Z → Y` carries `ν.prod μ` to `ρ`, and `f : Y → X` is `ρ`-integrable, then
`∫ k, ∫ g, f (T (k, g)) ∂μ ∂ν = ∫ y, f y ∂ρ`. -/
theorem MeasurePreserving.integral_integral_comp {Y : Type*} [MeasurableSpace Y] {ρ : Measure Y}
    {T : W × Z → Y} {f : Y → X} (hT : MeasurePreserving T (ν.prod μ) ρ) (hf : Integrable f ρ) :
    ∫ k : W, ∫ g : Z, f (T (k, g)) ∂μ ∂ν = ∫ y : Y, f y ∂ρ :=
  calc ∫ k : W, ∫ g : Z, f (T (k, g)) ∂μ ∂ν
      = ∫ z : W × Z, f (T z) ∂(ν.prod μ) :=
        (integral_prod (f ∘ T) (hT.integrable_comp_of_integrable hf)).symm
    _ = ∫ y : Y, f y ∂ρ :=
        hT.hasLaw.integral_comp hf.aestronglyMeasurable

/-- **Integrability of a skew-product partial integral.** Let `μ` and `ν` be s-finite,
`S : W → W'` carry `ν` to `ν'`, `T : W → Z → Z'` be jointly measurable with `μ.map (T k) = μ'`
for `ν`-a.e. `k`, and `f` be integrable for `ν'.prod μ'`. Then `g ↦ ∫ k, f (S k, T k g) ∂ν` is
`μ`-integrable. -/
theorem integrable_integral_skew_product {Z' W' : Type*} [MeasurableSpace Z'] [MeasurableSpace W']
    {μ' : Measure Z'} {ν' : Measure W'}
    {S : W → W'} (hS : MeasurePreserving S ν ν') {T : W → Z → Z'}
    (hT_map : ∀ᵐ k ∂ν, μ.map (T k) = μ') {f : W' × Z' → X} (hf : Integrable f (ν'.prod μ'))
    (hT : Measurable T.uncurry := by fun_prop) :
    Integrable (fun g : Z ↦ ∫ k : W, f (S k, T k g) ∂ν) μ := by
  have h_preserving :
      MeasurePreserving (fun p : W × Z ↦ (S p.1, T p.1 p.2)) (ν.prod μ) (ν'.prod μ') :=
    hS.skew_product hT hT_map
  exact (h_preserving.integrable_comp_of_integrable hf).integral_prod_right

/-- **Fubini's theorem for a skew-product substitution.** Let `μ`, `μ'`, `ν`, `ν'` be s-finite,
`S : W → W'` carry `ν` to `ν'`, `T : W → Z → Z'` be jointly measurable with `μ.map (T k) = μ'`
for `ν`-a.e. `k`, and `f` be integrable for `ν'.prod μ'`. Then
`∫ g, ∫ k, f (S k, T k g) ∂ν ∂μ = ∫ k, ∫ g, f (k, g) ∂μ' ∂ν'`. -/
theorem integral_integral_skew_product {Z' W' : Type*} [MeasurableSpace Z'] [MeasurableSpace W']
    {μ' : Measure Z'} {ν' : Measure W'} [SFinite μ'] [SFinite ν']
    {S : W → W'} (hS : MeasurePreserving S ν ν') {T : W → Z → Z'}
    (hT_map : ∀ᵐ k ∂ν, μ.map (T k) = μ') {f : W' × Z' → X} (hf : Integrable f (ν'.prod μ'))
    (hT : Measurable T.uncurry := by fun_prop) :
    ∫ g : Z, ∫ k : W, f (S k, T k g) ∂ν ∂μ = ∫ k : W', ∫ g : Z', f (k, g) ∂μ' ∂ν' := by
  have h_preserving :
      MeasurePreserving (fun p : W × Z ↦ (S p.1, T p.1 p.2)) (ν.prod μ) (ν'.prod μ') :=
    hS.skew_product hT hT_map
  calc ∫ g : Z, ∫ k : W, f (S k, T k g) ∂ν ∂μ
      = ∫ p : W × Z, f (S p.1, T p.1 p.2) ∂(ν.prod μ) :=
        (integral_prod_symm (fun p : W × Z ↦ f (S p.1, T p.1 p.2))
          (h_preserving.integrable_comp_of_integrable hf)).symm
    _ = ∫ p : W' × Z', f p ∂(ν'.prod μ') :=
        h_preserving.hasLaw.integral_comp hf.aestronglyMeasurable
    _ = ∫ k : W', ∫ g : Z', f (k, g) ∂μ' ∂ν' := integral_prod f hf

/-- **Invariance of a Bochner integral under a probability average of measure-preserving maps.**
If `μ` is s-finite, `ν` is a probability measure, `T : W → Z → Z` is jointly measurable with
`μ.map (T k) = μ` for `ν`-a.e. `k`, and `f : Z → X` is `μ`-integrable with
`∫ k, f (T k x) ∂ν = g x` for `μ`-a.e. `x`, then `∫ x, f x ∂μ = ∫ x, g x ∂μ`. -/
theorem integral_eq_of_probability_mean [IsProbabilityMeasure ν] {f g : Z → X} {T : W → Z → Z}
    (hT_meas : Measurable T.uncurry) (hT : ∀ᵐ k ∂ν, μ.map (T k) = μ)
    (hf : Integrable f μ) (hmean : ∀ᵐ x ∂μ, ∫ k : W, f (T k x) ∂ν = g x) :
    ∫ x : Z, f x ∂μ = ∫ x : Z, g x ∂μ := by
  by_cases hX : CompleteSpace X
  · calc ∫ x : Z, f x ∂μ = ∫ _ : W, (∫ x : Z, f x ∂μ) ∂ν := by
          rw [integral_const, probReal_univ, one_smul]
      _ = ∫ x : Z, (∫ k : W, f (T k x) ∂ν) ∂μ :=
          (integral_integral_skew_product (MeasurePreserving.id ν) hT (hf.comp_snd ν) hT_meas).symm
      _ = ∫ x : Z, g x ∂μ := integral_congr_ae hmean
  · simp [integral_of_not_completeSpace hX]

end MeasureTheory

end SkewProduct

section ProbabilityMean

namespace TauCeti

open _root_.MeasureTheory

variable {Θ H 𝕜 : Type*} [MeasurableSpace Θ] [MeasurableSpace H]
  {ρ : Measure Θ} [IsProbabilityMeasure ρ] {μ : Measure H} [SFinite μ]
  [NormedDivisionRing 𝕜] [NormedAlgebra ℝ 𝕜]

/-- **Fubini probability-mean bound.** Let `ρ` be a probability measure and `μ` an s-finite
measure. If `∫ θ, W θ h ∂ρ = m h` for `μ`-a.e. `h`, `G h * W θ h` is jointly integrable for
`ρ.prod μ`, and `‖∫ h, G h * W θ h ∂μ‖ ≤ M` for `ρ`-a.e. `θ`, then `‖∫ h, G h * m h ∂μ‖ ≤ M`. -/
theorem norm_integral_mul_le_of_mean {G m : H → 𝕜} {W : Θ → H → 𝕜} {M : ℝ}
    (hW_mean : ∀ᵐ h ∂μ, ∫ θ : Θ, W θ h ∂ρ = m h)
    (hprod : Integrable (Function.uncurry fun θ h ↦ G h * W θ h) (ρ.prod μ))
    (hslice : ∀ᵐ θ ∂ρ, ‖∫ h : H, G h * W θ h ∂μ‖ ≤ M) :
    ‖∫ h : H, G h * m h ∂μ‖ ≤ M := by
  have hswap : ∫ h : H, G h * m h ∂μ = ∫ θ : Θ, ∫ h : H, G h * W θ h ∂μ ∂ρ := by
    refine (integral_congr_ae (hW_mean.mono fun h hh ↦ ?_)).trans
      (integral_integral_swap hprod.swap)
    simpa only [smul_eq_mul, hh] using (integral_smul (μ := ρ) (G h) (fun θ : Θ ↦ W θ h)).symm
  rw [hswap]
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hslice

end TauCeti

end ProbabilityMean

namespace MeasureTheory

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [NormedAddCommGroup E] {μ : Measure α} {ν : Measure β} {f : α × β → E}

/-- Almost-everywhere equality on a product gives almost-everywhere equality of slice
integrals. -/
theorem _root_.Filter.EventuallyEq.integral_prod_left [SFinite ν] [NormedSpace ℝ E]
    {g : α × β → E} (h : f =ᵐ[μ.prod ν] g) :
    (fun x ↦ ∫ y, f (x, y) ∂ν) =ᵐ[μ] fun x ↦ ∫ y, g (x, y) ∂ν :=
  (Measure.ae_ae_eq_curry_of_prod h).mono fun _ h' ↦ integral_congr_ae h'

/-- **Fubini's theorem on a measurable set**: the integral over a measurable subset `s` of a product
is the integral of the integrals over its vertical slices `Prod.mk x ⁻¹' s`. -/
theorem setIntegral_eq_integral_setIntegral_prodMk_left [SFinite μ] [SFinite ν] [NormedSpace ℝ E]
    (f : α × β → E) {s : Set (α × β)} (hs : MeasurableSet s) (hf : IntegrableOn f s (μ.prod ν)) :
    ∫ z in s, f z ∂μ.prod ν = ∫ x, ∫ y in Prod.mk x ⁻¹' s, f (x, y) ∂ν ∂μ := by
  rw [← integral_indicator hs, integral_prod _ ((integrable_indicator_iff hs).mpr hf)]
  simp_rw [integral_indicator_prodMk hs]

/-- The integrals of an integrable function over the vertical slices `Prod.mk x ⁻¹' s` of a
measurable subset of a product form an integrable function of `x`. -/
theorem IntegrableOn.integrable_setIntegral_prodMk_left [SFinite ν] [NormedSpace ℝ E]
    {s : Set (α × β)} (hf : IntegrableOn f s (μ.prod ν)) (hs : MeasurableSet s) :
    Integrable (fun x ↦ ∫ y in Prod.mk x ⁻¹' s, f (x, y) ∂ν) μ := by
  simpa only [integral_indicator_prodMk hs] using
    ((integrable_indicator_iff hs).mpr hf).integral_prod_left

/-- **Cavalieri's principle**: the measures of the vertical slices `Prod.mk x ⁻¹' s` of a
measurable set of finite measure in a product integrate to its measure. -/
theorem integral_measureReal_prodMk_left [SFinite ν] {s : Set (α × β)} (hs : MeasurableSet s)
    (h2s : μ.prod ν s ≠ ⊤) : ∫ x, ν.real (Prod.mk x ⁻¹' s) ∂μ = (μ.prod ν).real s := by
  simp only [measureReal_def]
  rw [integral_toReal (measurable_measure_prodMk_left hs).aemeasurable
    (Measure.ae_measure_lt_top hs h2s), Measure.prod_apply hs]

/-- The measures of the horizontal slices `(·, y) ⁻¹' s` of a measurable set of finite measure in a
product form an integrable function of `y`. -/
theorem Measure.integrable_measure_prodMk_right [SFinite μ] [SFinite ν] {s : Set (α × β)}
    (hs : MeasurableSet s) (h2s : μ.prod ν s ≠ ⊤) :
    Integrable (fun y ↦ μ.real ((·, y) ⁻¹' s)) ν :=
  integrable_measure_prodMk_left (s := Prod.swap ⁻¹' s) (measurable_swap hs)
    (by rwa [measurePreserving_swap.measure_preimage hs.nullMeasurableSet])

/-- **Cavalieri's principle** for horizontal slices: the measures of the slices `(·, y) ⁻¹' s` of a
measurable set of finite measure in a product integrate to its measure. -/
theorem integral_measureReal_prodMk_right [SFinite μ] [SFinite ν] {s : Set (α × β)}
    (hs : MeasurableSet s) (h2s : μ.prod ν s ≠ ⊤) :
    ∫ y, μ.real ((·, y) ⁻¹' s) ∂ν = (μ.prod ν).real s :=
  (integral_measureReal_prodMk_left (s := Prod.swap ⁻¹' s) (measurable_swap hs)
    (by rwa [Measure.measurePreserving_swap.measure_preimage hs.nullMeasurableSet])).trans
      (Measure.measurePreserving_swap.measureReal_preimage hs.nullMeasurableSet)

/-- **Markov's inequality for slices**: if the vertical slices of a measurable set `s` of finite
measure in a product over the points of `t` have measure at least `r`, then `s` has measure at
least `r * μ.real t`. The set `t` need not be measurable. -/
theorem mul_measureReal_le_measureReal_prod_left [SFinite ν] {s : Set (α × β)}
    (hs : MeasurableSet s) (h2s : μ.prod ν s ≠ ⊤) {t : Set α} {r : ℝ}
    (h : ∀ x ∈ t, r ≤ ν.real (Prod.mk x ⁻¹' s)) :
    r * μ.real t ≤ (μ.prod ν).real s := by
  rcases le_or_gt r 0 with hr | hr
  · exact (mul_nonpos_of_nonpos_of_nonneg hr measureReal_nonneg).trans measureReal_nonneg
  have hi := Measure.integrable_measure_prodMk_left hs h2s
  rw [← integral_measureReal_prodMk_left hs h2s]
  exact (mul_le_mul_of_nonneg_left
    (measureReal_mono (fun x hx ↦ h x hx) (hi.measure_ge_lt_top hr).ne) hr.le).trans
    (mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ measureReal_nonneg) hi r)

/-- **Markov's inequality for horizontal slices**: if the slices `(·, y) ⁻¹' s` of a measurable set
`s` of finite measure in a product over the points `y` of `t` have measure at least `r`, then `s`
has measure at least `r * ν.real t`. The set `t` need not be measurable. -/
theorem mul_measureReal_le_measureReal_prod_right [SFinite μ] [SFinite ν] {s : Set (α × β)}
    (hs : MeasurableSet s) (h2s : μ.prod ν s ≠ ⊤) {t : Set β} {r : ℝ}
    (h : ∀ y ∈ t, r ≤ μ.real ((·, y) ⁻¹' s)) :
    r * ν.real t ≤ (μ.prod ν).real s :=
  (mul_measureReal_le_measureReal_prod_left (s := Prod.swap ⁻¹' s) (measurable_swap hs)
    (by rwa [Measure.measurePreserving_swap.measure_preimage hs.nullMeasurableSet]) h).trans_eq
      (Measure.measurePreserving_swap.measureReal_preimage hs.nullMeasurableSet)

end MeasureTheory

section WeightedProduct

namespace MeasureTheory

open scoped NNReal

/-- The integrated norm of a separated product times an a.e. bounded weight is at most the weight
bound times the product of the integrated norms of the factors. Adapted from
TauCetiProject/TauCeti#50485 by sqrt-of-2 and from the product-integration step of
`New.Exchange.norm_poincare_period_sub_le` in
[grh-lean](https://github.com/lsernau/grh-lean) (revision `72fead1`, Apache 2.0, Copyright 2026
Anthropic, PBC). -/
theorem Integrable.integral_norm_mul_mul_prod_le {𝕜 X Y : Type*} [NonUnitalNormedRing 𝕜]
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    {k : X → 𝕜} (hk : Integrable k μ) {g : Y → 𝕜}
    (hg : Integrable g ν) {F : X × Y → 𝕜} {B : ℝ≥0}
    (hB : ∀ᵐ z ∂μ.prod ν, ‖F z‖ ≤ (B : ℝ)) :
    (∫ z, ‖F z * (k z.1 * g z.2)‖ ∂μ.prod ν) ≤
      (B : ℝ) * (∫ x, ‖k x‖ ∂μ) * ∫ y, ‖g y‖ ∂ν := by
  by_cases hν : SFinite ν
  swap
  · rw [Measure.prod_eq_zero_of_not_sfinite hν, integral_zero_measure]
    positivity
  have hP := hk.norm.mul_prod hg.norm
  have hM := hP.const_mul (B : ℝ)
  have hprod : (∫ z, ‖k z.1‖ * ‖g z.2‖ ∂μ.prod ν) =
      (∫ x, ‖k x‖ ∂μ) * ∫ y, ‖g y‖ ∂ν := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun z ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) hP.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ norm_nonneg (k x))
        hk.norm.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y ↦ norm_nonneg (g y))
        hg.norm.aestronglyMeasurable]
    simp_rw [ENNReal.ofReal_mul (norm_nonneg _)]
    rw [lintegral_prod_mul hk.norm.aemeasurable.ennreal_ofReal hg.norm.aemeasurable.ennreal_ofReal,
      ENNReal.toReal_mul]
  have hdom : ∀ᵐ z ∂μ.prod ν, ‖F z * (k z.1 * g z.2)‖ ≤ (B : ℝ) * (‖k z.1‖ * ‖g z.2‖) := by
    filter_upwards [hB] with z hz
    exact (norm_mul_le _ _).trans (mul_le_mul hz (norm_mul_le _ _) (norm_nonneg _) B.coe_nonneg)
  calc
    _ ≤ ∫ z, (B : ℝ) * (‖k z.1‖ * ‖g z.2‖) ∂μ.prod ν :=
      integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hM hdom
    _ = _ := by rw [integral_const_mul, hprod, mul_assoc]

/-- **Iterated integrals of two functions which differ by at most `ε`** almost everywhere, at two
finite measures, differ by at most `ε` times the masses of the measures. The functions need only be
measurable in the second variable, and their integrals over it in the first; for functions which are
measurable for the product measure see
`MeasureTheory.AEStronglyMeasurable.norm_integral_integral_sub_le`. -/
theorem norm_integral_integral_sub_le {X Y F : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k l : X → Y → F} {μ : Measure X} {ν : Measure Y}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hk : ∀ᵐ x ∂μ, AEStronglyMeasurable (k x) ν)
    (hl : ∀ᵐ x ∂μ, AEStronglyMeasurable (l x) ν)
    (hk' : AEStronglyMeasurable (fun x ↦ ∫ y, k x y ∂ν) μ)
    (hl' : AEStronglyMeasurable (fun x ↦ ∫ y, l x y ∂ν) μ) {ε : ℝ}
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, ‖k x y - l x y‖ ≤ ε) :
    ‖∫ x, ∫ y, k x y ∂ν ∂μ - ∫ x, ∫ y, l x y ∂ν ∂μ‖ ≤
      ε * ν.real Set.univ * μ.real Set.univ := by
  refine (hk'.norm_integral_sub_integral_le_of_norm_sub_le hl'
    (integrable_const (ε * ν.real Set.univ)) ?_).trans_eq
    (by rw [integral_const, smul_eq_mul, mul_comm])
  filter_upwards [hk, hl, h] with x hkx hlx hx
  exact (hkx.norm_integral_sub_integral_le_of_norm_sub_le hlx (integrable_const ε) hx).trans_eq
    (by rw [integral_const, smul_eq_mul, mul_comm])

/-- The iterated integrals of two bounded functions, continuous in each variable, which differ by at
most `ε` almost everywhere, at two finite measures, differ by at most `ε` times the masses of the
measures. The functions need not be measurable for the product measure. -/
theorem norm_integral_integral_sub_le_of_continuous {X Y F : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [SecondCountableTopologyEither X F] [SecondCountableTopologyEither Y F] {k l : X → Y → F}
    {C C' ε : ℝ} (hk : ∀ x, Continuous (k x)) (hk' : ∀ y, Continuous fun x ↦ k x y)
    (hkC : ∀ x y, ‖k x y‖ ≤ C) (hl : ∀ x, Continuous (l x)) (hl' : ∀ y, Continuous fun x ↦ l x y)
    (hlC : ∀ x y, ‖l x y‖ ≤ C') {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, ‖k x y - l x y‖ ≤ ε) :
    ‖∫ x, ∫ y, k x y ∂ν ∂μ - ∫ x, ∫ y, l x y ∂ν ∂μ‖ ≤
      ε * ν.real Set.univ * μ.real Set.univ :=
  -- The integral over the second variable is continuous in the first.
  norm_integral_integral_sub_le (.of_forall fun x ↦ (hk x).aestronglyMeasurable)
    (.of_forall fun x ↦ (hl x).aestronglyMeasurable)
    (continuous_of_dominated (fun x ↦ (hk x).aestronglyMeasurable) (fun x ↦ .of_forall (hkC x))
      (integrable_const C) (.of_forall hk')).aestronglyMeasurable
    (continuous_of_dominated (fun x ↦ (hl x).aestronglyMeasurable) (fun x ↦ .of_forall (hlC x))
      (integrable_const C') (.of_forall hl')).aestronglyMeasurable h

/-- The iterated integrals of two functions which are measurable for the product of two finite
measures and differ by at most `ε` almost everywhere differ by at most `ε` times the masses of the
measures. -/
theorem AEStronglyMeasurable.norm_integral_integral_sub_le {X Y F : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [NormedAddCommGroup F] [NormedSpace ℝ F] {k l : X → Y → F} {μ : Measure X}
    {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hk : AEStronglyMeasurable (Function.uncurry k) (μ.prod ν))
    (hl : AEStronglyMeasurable (Function.uncurry l) (μ.prod ν)) {ε : ℝ}
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, ‖k x y - l x y‖ ≤ ε) :
    ‖∫ x, ∫ y, k x y ∂ν ∂μ - ∫ x, ∫ y, l x y ∂ν ∂μ‖ ≤
      ε * ν.real Set.univ * μ.real Set.univ :=
  MeasureTheory.norm_integral_integral_sub_le hk.prodMk_left hl.prodMk_left hk.integral_prod_right'
    hl.integral_prod_right' h

end MeasureTheory

end WeightedProduct

namespace MeasureTheory.AEStronglyMeasurable

open Set

variable {X E : Type*} [MeasurableSpace X] {ν : Measure X} [SFinite ν]
  [NormedAddCommGroup E] {B : ℝ}

/-- Almost every slice of an essentially bounded measurable function on a product is
locally integrable in the second variable for a locally finite measure. -/
theorem ae_locallyIntegrable_prodMk_left [TopologicalSpace X] [IsLocallyFiniteMeasure ν]
    {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {v : Y → X → E}
    (hv : AEStronglyMeasurable (Function.uncurry v) (μ.prod ν))
    (hB : ∀ᵐ z ∂μ.prod ν, ‖v z.1 z.2‖ ≤ B) :
    ∀ᵐ t ∂μ, LocallyIntegrable (v t) ν := by
  filter_upwards [hv.prodMk_left, Measure.ae_ae_of_ae_prod hB] with t h1 h2
  exact (locallyIntegrable_const B).mono h1 (h2.mono fun x hx ↦ hx.trans (le_abs_self B))

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ] {v : Y → X → E}
  (hv : AEStronglyMeasurable (Function.uncurry v) (μ.prod ν))
  (hB : ∀ᵐ z ∂μ.prod ν, ‖v z.1 z.2‖ ≤ B)

include hv hB

omit [SFinite ν] in
/-- For a finite first measure, weighting an essentially bounded function by an integrable
function of the second variable gives an integrable function on the product. -/
theorem integrable_smul_prod {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    {ψ : X → 𝕜} (hψ : Integrable ψ ν) :
    Integrable (fun p : Y × X ↦ ψ p.2 • v p.1 p.2) (μ.prod ν) := by
  have hi : Integrable (fun p : Y × X ↦ ψ p.2) (μ.prod ν) := by
    simpa only [one_mul] using (integrable_const (μ := μ) (1 : 𝕜)).mul_prod hψ
  exact hi.smul_bdd B hv hB

/-- Almost every slice of an essentially bounded measurable function is integrable
in the first variable when the first measure is finite. -/
theorem ae_integrable_prodMk_right : ∀ᵐ x ∂ν, Integrable (fun y ↦ v y x) μ := by
  filter_upwards [hv.prodMk_right, Measure.ae_ae_snd_of_ae_prod _ _ hB] with x h1 h2
  exact .of_bound h1 B h2

end MeasureTheory.AEStronglyMeasurable
