/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Algebra.Polynomial.Roots
import TauCeti.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Order.Interval.Set.Pi
import TauCeti.Analysis.Normed.Module.Basic

/-!
# Additional lemmas for the Bochner integral

This file records general-purpose lemmas for Bochner integrals, including bridges between
real-valued Bochner integrals and extended-nonnegative Lebesgue integrals, as well as inequalities
for set and probability integrals.

## Continuous additive maps

* `AddMonoidHom.integral_comp_comm` commutes integration with a continuous additive map
  between real Banach spaces.
* `MeasureTheory.integral_comp_comm_of_addMonoidHomClass` is the same statement for a bundled
  continuous additive homomorphism of any class.

## Bounded multipliers

* `MeasureTheory.norm_integral_smul_le_of_support_subset`: a multiplier `g` bounded by `K` on a
  set containing the support of an integrable `f` gives `‖∫ g • f‖ ≤ K ∫ ‖f‖`.
* `TauCeti.integral_norm_pow_add_two_le`: under a probability measure, a function bounded by `K`
  in norm with `∫ ‖Y‖ ^ 2 ≤ v` has `∫ ‖Y‖ ^ (m + 2) ≤ K ^ m * min v (K ^ 2)`: the factor
  `‖Y‖ ^ m` acts as a multiplier bounded by `K ^ m`. No measurability of `Y` is assumed.
* `TauCeti.integral_norm_smul_sq_le`: a scalar factor of norm at most one almost everywhere does
  not increase the squared `L²` norm, `∫ ‖f • ξ‖² ≤ ∫ ‖ξ‖²`. Applied to a restricted measure, this
  bounds the squared `L²` norm of a cut-off function `χ ξ` on a set by that of `ξ`.

## Differences of integrals

* `TauCeti.MeasureTheory.enorm_integral_sub_integral_le_lintegral_enorm_sub` bounds the difference
  of two integrals by the integral of the norm of the difference, with no integrability
  assumption.
* `TauCeti.MeasureTheory.norm_integral_le_of_eLpNorm_one_le` bounds the norm of an integral by any
  real bound on the `L¹` norm of the integrand.
* `MeasureTheory.abs_integral_map_sub_le_of_lipschitz` bounds the difference of pushforward
  integrals of a bounded Lipschitz function in terms of the deviation probability
  `μ.real {ω | δ ≤ dist (Y ω) (X ω)}`.

## Finite averages and weighted double sums

* `MeasureTheory.integrable_expect` and `MeasureTheory.integral_expect`: a finite average of
  integrable functions is integrable, and its integral is the average of the integrals.
* `MeasureTheory.integral_sum_smul_sum` and `MeasureTheory.integral_sum_mul_sum`: commute Bochner
  integration with a weighted finite sum of finite sums of integrable functions.

## Counting measures of multisets

* `Multiset.integrable_sum_map_dirac` and `Multiset.integral_sum_map_dirac`: every function is
  integrable against the counting measure `∑_{x ∈ s} δₓ` of a multiset `s`, with integral the sum
  of its values over `s`. Its measure-level facts are in `TauCeti.MeasureTheory.Measure.Dirac`.
* `Multiset.integral_sum_map_dirac_eq_zero_of_forall_mem`: a function vanishing on `s` has
  integral zero against that counting measure, with no measurability assumption on singletons.

## Measures carried by the roots of a polynomial

* `measure_compl_roots_eq_zero_of_integral_norm_eval_sq_eq_zero`: a measure against which the
  integrable function `|p|²` has integral zero is carried by the roots of the nonzero
  polynomial `p`.
* `Polynomial.integral_norm_eval_sq_sum_roots_eq_zero`: the root counting measure of a polynomial
  `p` gives integral zero to `|p|²`.

## Positive parts

* `ofReal_integral_le_lintegral_ofReal` bounds the positive part of a real-valued
  function's integral by the integral of its pointwise positive part.
* `integrable_and_integral_le_of_lintegral_ofReal_le`: an almost everywhere nonnegative and
  strongly measurable real-valued function whose lower integral is at most `E` is integrable, with
  integral at most `E`.
* `setIntegral_le_of_lintegral_ofReal_le` bounds every set integral of a real-valued function
  by a bound `E` on the integral of its pointwise positive part over the whole space.
* `ofReal_le_withDensity_of_le_setIntegral` and `le_setIntegral_of_ofReal_le_withDensity` compare
  the integral of `f` over a part of a set `S` with the measure `(μ.restrict S).withDensity` of
  density `ofReal ∘ f`, in both directions; `le_withDensity_of_le_setLIntegral` is the lower bound
  for a lower integral and an `ℝ≥0∞`-valued density.
* `ofReal_integral_sq_div_le_lintegral_enorm` bounds `∫ h² / C` by the `L¹` norm `∫⁻ ‖h‖ₑ` of
  a real-valued function `h` with `|h| ≤ C` almost everywhere.
* `lintegral_ofReal_eq_one` gives a probability density (almost everywhere nonnegative, with
  integral one) total extended mass one.
* `ofReal_integral_add_ofReal_integral_le` adds the positive parts of two integrals `∫ F` and
  `∫ G` whose integrands satisfy `0 ≤ F ≤ N` and `F + G ≤ N` almost everywhere, for an
  integrable function `N`.
* `integral_min_le_left` and `integral_le_integral_max` compare the integral of an integrable
  function with that of its pointwise minimum or maximum with another integrable function.
* `integral_mono_of_integral_nonneg` gives `∫ g ≤ ∫ h` for `g ≤ h` almost everywhere,
  with `h` integrable and `∫ h ≥ 0`, without assuming `g` integrable.
* `ofReal_setIntegral_norm_sq_eq` reads the set integral of `‖f‖²` in `ℝ≥0∞` as the lower
  integral of `‖f‖ₑ ^ 2`.
* `toReal_lintegral_coe_eq_integral` identifies `(∫⁻ ω, (f ω : ℝ≥0∞) ∂μ).toReal` with
  `∫ ω, (f ω : ℝ) ∂μ` for any almost-everywhere measurable `f : Ω → ℝ≥0`.

## Exponentials

* `integrable_exp_neg_of_ae_nonneg` shows that the negative exponential of an almost-everywhere
  nonnegative function is integrable on a finite measure space, and
  `integral_exp_neg_le_one_of_ae_nonneg` that its integral against a probability measure is at
  most `1`.

## Set and probability integrals

* `TauCeti.integral_norm_sq_le_of_ae_bound`: on a finite measure space, an a.e. norm bound
  `C` bounds the second moment by `C²` times the total mass, without a measurability assumption.
* `TauCeti.setIntegral_Icc_update_add_setIntegral_Icc_update` splits a Bochner set integral over
  `Set.Icc a b` in `ι → ℝ` along a coordinate cut `t ∈ Set.Icc (a k) (b k)`.
* `nonpos_nonneg_of_mem_Icc_of_integral_eq_zero`: a mean zero random variable with values in
  `[a, b]` has `a ≤ 0 ≤ b`.
* `setIntegral_norm_add_sq_le` integrates the pointwise bound
  `‖g + h‖² ≤ 2 ‖g‖² + 2 ‖h‖²` over a set.
* `setIntegral_norm_sub_sq_le_add_of_le` transfers a square-mean decay estimate from `K` on a
  pair of sets `s ⊆ S` to any `f` close to `K` in square mean on `S`.
* `measureReal_inter_lt_le_setIntegral_max_sub_sq_div` is Chebyshev's inequality for truncations:
  the level set `{l < g}` in `s` has measure at most `∫_s ((g - k)⁺)² / (l - k)²`.
* `ae_le_of_setIntegral_max_sub_sq_eq_zero` gives `g ≤ k` almost everywhere on `s` when the
  squared truncation `((g - k)⁺)²` has zero integral over `s`.
* `integral_sq_le_two_mul_integral_sq_add` and `sqrt_integral_sq_le_of_ae_abs_sub_le`: if `u²` is
  integrable and `|u - g| ≤ W` almost everywhere for a finite measure `ν`, then
  `∫ g² ≤ 2 ∫ u² + 2 W² ν(univ)` and `√∫ g² ≤ √2 √∫ u² + √2 W √(ν univ)`.
* `measure_eq_zero_of_integral_eq_zero_of_ae_pos`: a measure against which an integrable, almost
  everywhere positive function has integral zero is zero.
* `setIntegral_rpow_le_rpow_mul_setIntegral_rpow` interpolates `L^q` between `L^∞` and `Lᵖ`:
  `∫_s w^q ≤ F^{q-p} ∫_t wᵖ` for `0 ≤ F`, `p ≤ q`, `q ≠ 0`, `wᵖ` integrable on `t`, `0 ≤ w`
  almost everywhere on `t` and `w ≤ F` almost everywhere on `s ⊆ t`.
* `setIntegral_le_setIntegral_sq_mul_of_ae_sq_eq_one` compares an integral over a set with a
  weighted integral over a larger set, for a weight with `|ψ| ≤ 1` almost everywhere on the larger
  set whose square is one almost everywhere on the smaller set.
* `integral_max_sub_sq_le_mul_measureReal` bounds the integral of the squared truncation
  `((f - l)⁺)²` of a function `f ≤ M` by `(M - l)²` times the measure of `{l ≤ f}`, which is
  assumed to be finite.
* `exists_mem_sub_div_lt_of_sub_lt_integral`: if `f ≤ M` on a probability space has integral
  within `δ` of `M`, then every set `B` of positive mass contains a point where `f` exceeds
  `M - δ / μ B`.
* `TauCeti.aestronglyMeasurable_of_integrableOn_sub_pow_smul`: recovers
  `AEStronglyMeasurable f (μ.restrict (Set.Ioi y))` from integrability of
  `t ↦ (t - y) ^ m • f t` on `(y, ∞)`.

## Uniformly bounded centers

* `TauCeti.exists_forall_norm_le_of_integral_norm_sub_le`: a family with a common almost
  everywhere envelope and uniformly bounded `L¹` deviations has bounded centers, for any nonzero
  measure. The envelope need not be measurable or integrable.

## `L¹` convergence

`L¹` convergence is often produced in the Bochner form `∫ ω, ‖f i ω - g ω‖ ∂μ → 0` but consumed
in the seminorm form `eLpNorm (f i - g) 1 μ → 0` (for instance by
`MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm`).

* `tendsto_eLpNorm_one_of_tendsto_integral_norm_sub` converts the former into the latter.
* `tendsto_lintegral_enorm_of_tendsto_integral_norm` converts the vanishing of the
  integrals of `‖f j‖` over sets `B j`, for `f j` eventually integrable on `B j`, into that
  of the lower Lebesgue integrals of `‖f j‖ₑ`.

The conversion is `MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm`, whose home is
`Mathlib.MeasureTheory.Integral.Bochner.Basic`, plus continuity of `ENNReal.ofReal` at `0`.

* `tendsto_integral_smul_of_tendsto_lintegral_enorm_sub` turns `L¹(s)` convergence into
  convergence of integrals against an almost everywhere bounded scalar multiplier vanishing
  almost everywhere outside `s`.
* `TendstoUniformlyOn.tendsto_setLIntegral_enorm_sub`: uniform convergence on a set of finite
  measure sends the lower integrals `∫⁻_s ‖f i - g‖ₑ` to `0`, which is `L¹` convergence on that set
  when the differences are almost everywhere strongly measurable.
* `TendstoUniformly.tendsto_integral_smul_of_integrable`: integrals against a fixed integrable
  weight `w` converge along any filter when scalar multipliers, in a space acting boundedly on the
  codomain of `w`, converge uniformly to `f`, with `f • w` integrable and the products `fs i • w`
  eventually almost everywhere strongly measurable.
* `tendsto_integral_smul_of_tendstoUniformlyOn`: integrals against a compactly supported weight,
  continuous on its support, pass to limits of maps, eventually continuous on the support of the
  weight, that converge uniformly on that support.
* `TendstoUniformlyOn.tendsto_setIntegral_of_continuousOn`: integrals over a compact measurable
  set pass to uniform limits of maps eventually continuous on that set.
* `norm_integral_smul_sub_integral_smul_le` and `norm_integral_smul_sub_le` bound the change of
  such an integral when the weight is perturbed uniformly on a finite-measure or compact set.

## Integrals against measures of small mass

* `tendsto_integral_of_tendsto_measureReal_univ`: integrals of functions eventually bounded by a
  common constant on a set `s` against finite measures carried by `s`, with total mass tending
  to zero, tend to zero.
* `tendsto_integral_of_tendsto_measureReal_univ_of_tendstoUniformlyOn`: the same for functions
  converging uniformly on a compact set `K` to a function continuous on `K`, against measures
  carried by `K`.

## Tail lower bounds

A function on the real line whose norm stays above a positive constant on a set of infinite
measure cannot be integrable there.

* `not_integrableOn_Ioi_of_eventually_le_norm` is the half-line form, and
  `not_integrable_of_eventually_le_atTop` is its real-valued Lebesgue-integrability consequence.
* `not_memLp_of_tendsto_norm_atTop` and `not_memLp_of_tendsto_norm_atBot`: a function whose norm
  tends to infinity at one end of the line lies in no `Lᵖ` with `0 < p ≤ ∞`.

## Reflection across the origin

* `integrable_comp_abs` extends integrability on the positive half-line to an even function on the
  whole real line by reflection.

## Kernel averages on the real line

* `integral_kernel_mem_Icc_of_antitoneOn` squeezes the average of a function against a probability
  density supported in `[-ε, 0]` between the function's values at `t + ε` and `t`, given only
  antitonicity on the sampled interval `[t, t + ε]`.

## Almost-everywhere disjoint finite unions

Mathlib's `MeasureTheory.integral_biUnion_finset` splits an integral over a finite union into a
sum, but asks for genuinely measurable and genuinely disjoint pieces. A family of translates of
a fundamental domain need satisfy neither: they overlap on a null set, and
`MeasureTheory.IsFundamentalDomain` records its pieces as `MeasureTheory.NullMeasurableSet`,
pairwise `MeasureTheory.AEDisjoint`, rather than as disjoint measurable sets.

* `integral_biUnion_finset₀` is the almost-everywhere form, in the `₀` convention of
  `MeasureTheory.lintegral_biUnion_finset₀`.

Adapted from the AINTLIB `LeanModularForms` project,
<https://github.com/CBirkbeck/AINTLIB/tree/main/projects/LeanModularForms>, commit
`6d87d596a5372d5b122c47b7082d4c3afa9b7c3b`, Apache-2.0 —
`HeckeRIngs/GL2/AdjointTheory/SummandAdjoint.lean`, `setIntegral_biUnion_finset_ae`, where it is
stated for the same purpose. The name here follows the Mathlib lemma it weakens rather than that
source's.
-/

public section

open MeasureTheory Filter

open scoped ENNReal NNReal Function Topology

/-- Integration commutes with a continuous additive map between real Banach spaces. -/
theorem AddMonoidHom.integral_comp_comm {X E F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {μ : Measure X} (T : E →+ F) (hT : Continuous T) {f : X → E} (hf : Integrable f μ) :
    ∫ x, T (f x) ∂μ = T (∫ x, f x ∂μ) := by
  simpa only [AddMonoidHom.coe_toRealLinearMap] using
    (T.toRealLinearMap hT).integral_comp_comm hf

/-- Integration commutes with a continuous additive map between real Banach spaces, for any bundled
homomorphism class: this is `AddMonoidHom.integral_comp_comm` without the coercion to a bare
additive homomorphism and the separate continuity argument. -/
theorem MeasureTheory.integral_comp_comm_of_addMonoidHomClass {G X E F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [FunLike G E F] [AddMonoidHomClass G E F] [ContinuousMapClass G E F]
    {μ : Measure X} (T : G) {f : X → E} (hf : Integrable f μ) :
    ∫ x, T (f x) ∂μ = T (∫ x, f x ∂μ) :=
  AddMonoidHom.integral_comp_comm (T : E →+ F) (map_continuous T) hf

/-- The integral of `g • f`, for a multiplier bounded by `K` on a set containing the support of
the integrable function `f`, is at most `K ∫ ‖f‖`. -/
theorem MeasureTheory.norm_integral_smul_le_of_support_subset {α 𝕜 E : Type*}
    [SeminormedAddGroup 𝕜] [NormedAddCommGroup E] [SMulZeroClass 𝕜 E] [IsBoundedSMul 𝕜 E]
    [NormedSpace ℝ E] [MeasurableSpace α]
    {μ : Measure α} {f : α → E} {g : α → 𝕜} {s : Set α} {K : ℝ} (hf : Integrable f μ)
    (hsupp : Function.support f ⊆ s) (hK : ∀ x ∈ s, ‖g x‖ ≤ K) :
    ‖∫ x, g x • f x ∂μ‖ ≤ K * ∫ x, ‖f x‖ ∂μ := by
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le (hf.norm.const_mul K)
    (ae_of_all _ (TauCeti.norm_smul_le_mul_norm_of_support_subset hsupp hK))

namespace MeasureTheory

/-- An almost-everywhere real upper bound for a nonnegative extended-valued function plus an
integrable real function also bounds the sum of their integrals under a probability measure. -/
theorem lintegral_add_integral_le_of_ae {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {e : Ω → ℝ≥0∞} {F : Ω → ℝ} {c : ℝ}
    (hF : Integrable F μ) (h : ∀ᵐ x ∂μ, (e x : EReal) + (F x : EReal) ≤ c) :
    ((∫⁻ x, e x ∂μ) : EReal) + (∫ x, F x ∂μ : ℝ) ≤ c := by
  have hsub : ∀ᵐ x ∂μ, (e x : EReal) ≤ ((c - F x : ℝ) : EReal) := h.mono fun x hx ↦ by
    apply (EReal.addLECancellable_coe (F x)).add_le_add_iff_right.1
    rwa [← EReal.coe_add, sub_add_cancel]
  have hnn : 0 ≤ᵐ[μ] fun x ↦ c - F x := hsub.mono fun x hx ↦
    EReal.coe_nonneg.1 ((EReal.coe_ennreal_nonneg _).trans hx)
  have hdiff : Integrable (fun x ↦ c - F x) μ := (integrable_const c).sub hF
  have hle : ∫⁻ x, e x ∂μ ≤ ENNReal.ofReal (c - ∫ x, F x ∂μ) := by
    have hm := lintegral_mono_ae (hsub.mono fun _ hx ↦ EReal.toENNReal_le_toENNReal hx)
    simp only [EReal.toENNReal_coe, EReal.real_coe_toENNReal] at hm
    rw [← ofReal_integral_eq_lintegral_ofReal hdiff hnn,
      integral_sub (integrable_const c) hF, integral_const, probReal_univ, one_smul] at hm
    exact hm
  have hc : 0 ≤ c - ∫ x, F x ∂μ := by
    have hpos := integral_nonneg_of_ae hnn
    rwa [integral_sub (integrable_const c) hF, integral_const, probReal_univ, one_smul] at hpos
  have he := EReal.coe_ennreal_le_coe_ennreal_iff.2 hle
  rw [EReal.coe_ennreal_ofReal, max_eq_left hc] at he
  simpa only [← EReal.coe_add, sub_add_cancel] using
    add_le_add he (le_refl ((∫ x, F x ∂μ : ℝ) : EReal))

end MeasureTheory

namespace Multiset

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]

/-- A function vanishing at every point of a multiset `s` has integral zero against the counting
measure `∑_{x ∈ s} δₓ`. Neither singletons nor the function need be measurable. -/
theorem integral_sum_map_dirac_eq_zero_of_forall_mem [NormedSpace ℝ E] {s : Multiset X}
    {g : X → E} (hg : ∀ x ∈ s, g x = 0) : ∫ x, g x ∂(s.map Measure.dirac).sum = 0 := by
  by_cases hint : Integrable g (s.map Measure.dirac).sum
  swap
  · exact integral_undef hint
  -- Pass to a strongly measurable representative `h`. It agrees with `g` at each point of `s`,
  -- as each point is an atom of the measure, so it vanishes off a measurable null set.
  obtain ⟨h, hhm, hgh⟩ := hint.aestronglyMeasurable
  exact integral_eq_zero_of_ae (hgh.trans (ae_iff.2 (sum_map_dirac_apply_eq_zero
    (hhm.measurableSet_eq_fun stronglyMeasurable_const).compl fun x hx hne ↦
      hne ((Filter.eventually_pure.1 (pure_le_ae_sum_map_dirac hx hgh)).symm.trans (hg x hx)))))

variable [MeasurableSingletonClass X]

/-- Every function is integrable against the counting measure `∑_{x ∈ s} δₓ` of a multiset. -/
theorem integrable_sum_map_dirac (s : Multiset X) (g : X → E) :
    Integrable g (s.map Measure.dirac).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simpa only [map_cons, sum_cons] using (integrable_dirac eNorm_lt_top).add_measure ih

/-- The integral against the counting measure of a multiset is the sum over the multiset. -/
@[simp]
theorem integral_sum_map_dirac [NormedSpace ℝ E] [CompleteSpace E] (s : Multiset X) (g : X → E) :
    ∫ x, g x ∂(s.map Measure.dirac).sum = (s.map g).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [map_cons, sum_cons]
    rw [integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_sum_map_dirac s g),
      integral_dirac, ih]

end Multiset

namespace TauCeti

/-- On a finite measure space, an a.e. norm bound bounds the second moment by the squared
bound times the total mass. No measurability assumption is needed for this upper bound. -/
theorem integral_norm_sq_le_of_ae_bound {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [SeminormedAddGroup E] {f : Ω → E} {C : ℝ}
    (hb : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ C) : ∫ ω, ‖f ω‖ ^ 2 ∂μ ≤ C ^ 2 * μ.real Set.univ := by
  calc
    _ ≤ ‖∫ ω, ‖f ω‖ ^ 2 ∂μ‖ := Real.le_norm_self _
    _ ≤ _ := norm_integral_le_of_norm_le_const (hb.mono fun ω hω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) hω 2)

/-- A family bounded in norm almost everywhere by a common real function, with uniformly bounded
`L¹` deviations from given centers, has uniformly bounded centers under any nonzero measure.
Only the norms of the deviations need to be integrable, and no measurability or integrability of
the envelope is required. -/
theorem exists_forall_norm_le_of_integral_norm_sub_le {ι Ω E : Type*}
    [MeasurableSpace Ω] [SeminormedAddGroup E] {μ : Measure Ω} (hμ : μ ≠ 0)
    {f : Ω → ℝ} {g : ι → Ω → E} {m : ι → E} {D : ℝ}
    (hgf : ∀ n, ∀ᵐ x ∂μ, ‖g n x‖ ≤ f x)
    (hint : ∀ n, Integrable (fun x ↦ ‖g n x - m n‖) μ)
    (hD : ∀ n, ∫ x, ‖g n x - m n‖ ∂μ ≤ D) : ∃ B, ∀ n, ‖m n‖ ≤ B := by
  -- Some sublevel set of the envelope has positive outer measure.
  obtain ⟨N, hN⟩ : ∃ N : ℕ, μ {x | f x ≤ N} ≠ 0 := by
    by_contra! H
    have hU : (⋃ N : ℕ, {x | f x ≤ N}) = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 (exists_nat_ge (f x))
    exact hμ (Measure.measure_univ_eq_zero.1 (by simpa [hU] using measure_iUnion_null_iff.2 H))
  -- Truncating the mass, rather than the measure, also handles infinite measures.
  let p := min (μ {x | f x ≤ N}) 1
  have hp0 : p ≠ 0 := ne_of_gt (lt_min (pos_iff_ne_zero.2 hN) zero_lt_one)
  have hp_top : p ≠ ∞ := ne_of_lt ((min_le_right _ _).trans_lt ENNReal.one_lt_top)
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  refine ⟨N + D / p.toReal, fun n ↦ ?_⟩
  have hD0 : 0 ≤ D := (integral_nonneg fun x ↦ norm_nonneg (g n x - m n)).trans (hD n)
  by_cases hm : ‖m n‖ ≤ N
  · exact hm.trans (le_add_of_nonneg_right (div_nonneg hD0 hp.le))
  have ht : 0 < ‖m n‖ - N := by linarith
  -- Markov's inequality does not require the envelope's sublevel set to be measurable.
  have hle : p ≤ μ {x | ‖m n‖ - N ≤ ‖g n x - m n‖} := by
    refine (min_le_left _ _).trans (measure_mono_ae ?_)
    filter_upwards [hgf n] with x hx hxf
    have : f x ≤ N := hxf
    have hnorm := norm_le_norm_add_norm_sub (g n x) (m n)
    linarith
  have hfin : μ {x | ‖m n‖ - N ≤ ‖g n x - m n‖} ≠ ∞ := by
    simpa only [Real.norm_of_nonneg (norm_nonneg _)] using
      ((hint n).measure_norm_ge_lt_top ht).ne
  have hpμ : p.toReal ≤ μ.real {x | ‖m n‖ - N ≤ ‖g n x - m n‖} := by
    rw [measureReal_def]
    exact ENNReal.toReal_mono hfin hle
  have hreal : (‖m n‖ - N) * p.toReal ≤ D :=
    (mul_le_mul_of_nonneg_left hpμ ht.le).trans <|
      (mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
        (hint n) (‖m n‖ - N)).trans (hD n)
  have : ‖m n‖ - N ≤ D / p.toReal := (le_div_iff₀ hp).2 hreal
  linarith

/-- Splitting a closed box `Set.Icc a b` in `ι → ℝ` along coordinate `k` at
`t ∈ Set.Icc (a k) (b k)` splits the Bochner set integral of any integrable function. -/
theorem setIntegral_Icc_update_add_setIntegral_Icc_update {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ι → ℝ} (k : ι) {t : ℝ}
    (ht : t ∈ Set.Icc (a k) (b k)) {f : (ι → ℝ) → E} (hf : IntegrableOn f (Set.Icc a b)) :
    (∫ x in Set.Icc a (Function.update b k t), f x) +
        ∫ x in Set.Icc (Function.update a k t) b, f x =
      ∫ x in Set.Icc a b, f x := by
  have hunion := Set.Icc_update_union_Icc_update a b k ht
  have hf₁ : IntegrableOn f (Set.Icc a (Function.update b k t)) :=
    hf.mono_set (hunion ▸ Set.subset_union_left)
  have hf₂ : IntegrableOn f (Set.Icc (Function.update a k t) b) :=
    hf.mono_set (hunion ▸ Set.subset_union_right)
  rw [← setIntegral_union₀ (aeDisjoint_Icc_update a b k t)
    measurableSet_Icc.nullMeasurableSet hf₁ hf₂, hunion]

/-- On a probability space, a variable bounded by `K` almost everywhere, with second absolute
moment at most `v`, has absolute moment of order `m + 2` at most `K ^ m * min v (K ^ 2)`. -/
theorem integral_norm_pow_add_two_le {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [SeminormedAddGroup E] {Y : Ω → E} {K v : ℝ}
    (hK : ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ K) (hv : ∫ ω, ‖Y ω‖ ^ 2 ∂μ ≤ v) (m : ℕ) :
    ∫ ω, ‖Y ω‖ ^ (m + 2) ∂μ ≤ K ^ m * min v (K ^ 2) := by
  have hK₀ : 0 ≤ K := hK.exists.elim fun _ h ↦ (norm_nonneg _).trans h
  have hv₀ : 0 ≤ v := (integral_nonneg fun _ ↦ by positivity).trans hv
  by_cases hm : Integrable (fun ω ↦ ‖Y ω‖ ^ (m + 2)) μ
  swap
  · rw [integral_undef hm]
    positivity
  -- The norm of `Y` is measurable, as the `(m + 2)`-th root of an integrable function.
  have hY : AEStronglyMeasurable (fun ω ↦ ‖Y ω‖) μ := by
    refine ((hm.aemeasurable.pow_const ((m + 2 : ℕ) : ℝ)⁻¹).congr
      (.of_forall fun ω ↦ ?_)).aestronglyMeasurable
    exact_mod_cast Real.pow_rpow_inv_natCast (norm_nonneg (Y ω)) (by omega : m + 2 ≠ 0)
  have h2 : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) μ := by
    simpa only [Real.norm_eq_abs, abs_norm] using (MemLp.of_bound (p := (2 : ℕ)) hY K
      (by simpa only [Real.norm_eq_abs, abs_norm] using hK)).integrable_norm_pow two_ne_zero
  have hK2 : ∫ ω, ‖Y ω‖ ^ 2 ∂μ ≤ K ^ 2 := (Real.le_norm_self _).trans (by
    simpa using norm_integral_le_of_norm_le_const (f := fun ω ↦ ‖Y ω‖ ^ 2)
      (hK.mono fun ω hω ↦ by simpa using pow_le_pow_left₀ (norm_nonneg _) hω 2))
  calc _ ≤ ∫ ω, K ^ m * ‖Y ω‖ ^ 2 ∂μ :=
        integral_mono_ae hm (h2.const_mul _) (hK.mono fun ω hω ↦ by
          dsimp only
          rw [pow_add]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hω m)
            (sq_nonneg _))
    _ = K ^ m * ∫ ω, ‖Y ω‖ ^ 2 ∂μ := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_min hv hK2) (pow_nonneg hK₀ m)

/-- A scalar factor of norm at most one almost everywhere does not increase the squared `L²`
norm: `∫ ‖f • ξ‖² ≤ ∫ ‖ξ‖²` whenever `‖ξ‖²` is integrable. -/
theorem integral_norm_smul_sq_le {α 𝕜 E : Type*} [MeasurableSpace α] {μ : Measure α}
    [SeminormedAddGroup 𝕜] [SeminormedAddGroup E] [SMulZeroClass 𝕜 E] [IsBoundedSMul 𝕜 E]
    {f : α → 𝕜} {ξ : α → E} (hf : ∀ᵐ x ∂μ, ‖f x‖ ≤ 1) (hξ : Integrable (fun x ↦ ‖ξ x‖ ^ 2) μ) :
    ∫ x, ‖f x • ξ x‖ ^ 2 ∂μ ≤ ∫ x, ‖ξ x‖ ^ 2 ∂μ :=
  integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) hξ (hf.mono fun _ hx ↦
    pow_le_pow_left₀ (norm_nonneg _)
      ((norm_smul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hx)) 2)

namespace MeasureTheory

/-- For integrable `f` and `g`, the integral of the norm of their sum is bounded by the sum of
the integrals of their norms. -/
theorem _root_.MeasureTheory.Integrable.integral_norm_add_le {Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {μ : Measure Ω} {f g : Ω → E}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ x, ‖f x + g x‖ ∂μ) ≤ (∫ x, ‖f x‖ ∂μ) + (∫ x, ‖g x‖ ∂μ) := by
  have hnorm {u : Ω → E} (hu : Integrable u μ) : Integrable (fun x ↦ ‖u x‖) μ :=
    hu.congr'_eNorm hu.aestronglyMeasurable.norm (.of_forall fun x ↦ (eNorm_norm (u x)).symm)
  calc
    _ ≤ ∫ x, ‖f x‖ + ‖g x‖ ∂μ :=
      integral_mono (hnorm (hf.add hg)) ((hnorm hf).add (hnorm hg)) (fun x ↦ norm_add_le _ _)
    _ = _ := integral_add (hnorm hf) (hnorm hg)

section Expect

open scoped BigOperators

variable {ι Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [Module ℚ≥0 E] {s : Finset ι} {f : ι → Ω → E}

/-- A finite average of integrable functions is integrable. -/
theorem _root_.MeasureTheory.integrable_expect (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ 𝔼 i ∈ s, f i x) μ := by
  simp only [Finset.expect, ← NNRat.cast_smul_eq_nnqsmul ℝ]
  exact (integrable_finsetSum s hf).smul (((s.card : ℚ≥0)⁻¹ : ℚ≥0) : ℝ)

/-- The integral of a finite average of integrable functions is the average of their
integrals. -/
theorem _root_.MeasureTheory.integral_expect (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, 𝔼 i ∈ s, f i x ∂μ = 𝔼 i ∈ s, ∫ x, f i x ∂μ := by
  simp only [Finset.expect, ← NNRat.cast_smul_eq_nnqsmul ℝ, integral_smul,
    integral_finsetSum s hf]

end Expect

/-- Commute Bochner integration with a weighted finite sum of finite sums of integrable
functions. -/
theorem _root_.MeasureTheory.integral_sum_smul_sum {α ι 𝕜 E : Type*} {κ : ι → Type*}
    [MeasurableSpace α] {μ : Measure α} [NormedRing 𝕜] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    (s : Finset ι) (t : ∀ i, Finset (κ i)) (w : ι → 𝕜) (g : ∀ i, κ i → α → E)
    (hg : ∀ i ∈ s, ∀ k ∈ t i, Integrable (g i k) μ) :
    ∫ y, (∑ i ∈ s, w i • ∑ k ∈ t i, g i k y) ∂μ =
      ∑ i ∈ s, w i • ∑ k ∈ t i, ∫ y, g i k y ∂μ := by
  -- Each `c • ·` is continuous and additive, hence `ℝ`-linear.
  have : SMulCommClass ℝ 𝕜 E := ⟨fun r c x ↦
    (map_real_smul (DistribSMul.toAddMonoidHom E c) (continuous_const_smul c) r x).symm⟩
  rw [integral_finsetSum (f := fun i y ↦ w i • ∑ k ∈ t i, g i k y) s fun i hi ↦
    (integrable_finsetSum (t i) fun k hk ↦ hg i hi k hk).smul _]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [(integrable_finsetSum (t i) fun k hk ↦ hg i hi k hk).integral_smul,
    integral_finsetSum (t i) fun k hk ↦ hg i hi k hk]

/-- Multiplication form of `MeasureTheory.integral_sum_smul_sum`, for functions valued in a normed
ring that is a real normed space. -/
theorem _root_.MeasureTheory.integral_sum_mul_sum {α ι 𝕜 : Type*} {κ : ι → Type*}
    [MeasurableSpace α] {μ : Measure α} [NormedRing 𝕜] [NormedSpace ℝ 𝕜]
    (s : Finset ι) (t : ∀ i, Finset (κ i)) (w : ι → 𝕜) (g : ∀ i, κ i → α → 𝕜)
    (hg : ∀ i ∈ s, ∀ k ∈ t i, Integrable (g i k) μ) :
    ∫ y, (∑ i ∈ s, w i * ∑ k ∈ t i, g i k y) ∂μ =
      ∑ i ∈ s, w i * ∑ k ∈ t i, ∫ y, g i k y ∂μ :=
  _root_.MeasureTheory.integral_sum_smul_sum s t w g hg

/-- The negative exponential of an almost-everywhere nonnegative, almost-everywhere measurable
function is integrable on a finite measure space. -/
theorem integrable_exp_neg_of_ae_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : AEMeasurable f μ) (hf0 : 0 ≤ᵐ[μ] f) :
    Integrable (fun x ↦ Real.exp (-f x)) μ :=
  (integrable_const 1).mono' hf.neg.exp.aestronglyMeasurable <| by
    filter_upwards [hf0] with x hx
    simpa [Real.abs_exp] using hx

/-- The integral of the negative exponential of an almost-everywhere nonnegative function against
a probability measure is at most `1`. No measurability is needed: a non-integrable integrand has
integral `0`. -/
theorem integral_exp_neg_le_one_of_ae_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf0 : 0 ≤ᵐ[μ] f) :
    ∫ x, Real.exp (-f x) ∂μ ≤ 1 :=
  (integral_mono_of_nonneg (ae_of_all _ fun x ↦ (Real.exp_pos _).le) (integrable_const 1)
    (hf0.mono fun x hx ↦ Real.exp_le_one_iff.2 (neg_nonpos.2 hx))).trans_eq (by simp)

/-- The difference of the integrals of two almost everywhere strongly measurable functions is at
most the integral of the norm of their difference. No integrability is assumed: when `u - v` is
integrable, `u` and `v` are either both integrable or both not, and in the latter case both
integrals vanish. -/
theorem enorm_integral_sub_integral_le_lintegral_enorm_sub {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : α → E}
    (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ) :
    ‖∫ x, u x ∂μ - ∫ x, v x ∂μ‖ₑ ≤ ∫⁻ x, ‖u x - v x‖ₑ ∂μ := by
  rcases eq_or_ne (∫⁻ x, ‖u x - v x‖ₑ ∂μ) ∞ with h | h
  · simp [h]
  have huv : Integrable (fun x => u x - v x) μ := ⟨hu.sub hv, lt_top_iff_ne_top.2 h⟩
  by_cases hvi : Integrable v μ
  · rw [← integral_sub ((huv.add hvi).congr (.of_forall fun x => by simp)) hvi]
    exact eNorm_integral_le_lintegral_eNorm _
  · have hui : ¬Integrable u μ := fun hui =>
      hvi ((hui.sub huv).congr (.of_forall fun x => by simp))
    simp [integral_undef hui, integral_undef hvi]

/-- An integral is bounded in norm by any real bound on the `L¹` norm of the integrand. -/
theorem norm_integral_le_of_eLpNorm_one_le {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : α → E} {ε : ℝ} (hε : 0 ≤ ε)
    (h : eLpNorm f 1 μ ≤ ENNReal.ofReal ε) : ‖∫ x, f x ∂μ‖ ≤ ε := by
  have h1 := eNorm_integral_le_lintegral_eNorm (μ := μ) f
  rw [← ofReal_norm] at h1
  exact (ENNReal.ofReal_le_ofReal_iff hε).1 (h1.trans (lintegral_eNorm_le_eLpNorm_one.trans h))

/-- For a bounded `L`-Lipschitz function `F : E → ℝ` and a finite measure `μ`, the difference of
integrals `|∫ x, F x ∂(μ.map Y) - ∫ x, F x ∂(μ.map X)|` is bounded by
`L * δ * μ.real Set.univ + M * μ.real {ω | δ ≤ dist (Y ω) (X ω)}` without assuming measurability
of `dist (Y ·) (X ·)`.

Adapted from the integral-difference step of Mathlib's
`MeasureTheory.tendstoInDistribution_of_tendstoInMeasure_sub`
(`Mathlib/MeasureTheory/Function/ConvergenceInDistribution.lean`). -/
theorem _root_.MeasureTheory.abs_integral_map_sub_le_of_lipschitz
    {E Ω : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y : Ω → E} (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    {F : E → ℝ} {M : ℝ} (hF_bd : ∀ x y, dist (F x) (F y) ≤ M)
    {L : NNReal} (hF_lip : LipschitzWith L F) {δ : ℝ} (hδ : 0 < δ) :
    |∫ x, F x ∂(μ.map Y) - ∫ x, F x ∂(μ.map X)| ≤
      (L : ℝ) * δ * μ.real Set.univ + M * μ.real {ω | δ ≤ dist (Y ω) (X ω)} := by
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨ω₀⟩⟩
  · simp [Measure.eq_zero_of_isEmpty μ]
  have hM_nonneg : 0 ≤ M := dist_nonneg.trans (hF_bd (X ω₀) (X ω₀))
  have hF_meas : Measurable F := hF_lip.continuous.measurable
  have h_int (Z : Ω → E) (hZ : AEMeasurable Z μ) : Integrable (fun ω ↦ F (Z ω)) μ := by
    refine Integrable.of_bound (hF_meas.comp_aemeasurable hZ).aestronglyMeasurable
      (‖F (X ω₀)‖ + M) (ae_of_all _ fun ω ↦ ?_)
    calc ‖F (Z ω)‖ = ‖(F (Z ω) - F (X ω₀)) + F (X ω₀)‖ := by congr 1; ring
      _ ≤ ‖F (Z ω) - F (X ω₀)‖ + ‖F (X ω₀)‖ := norm_add_le _ _
      _ ≤ M + ‖F (X ω₀)‖ := by
          simpa only [Real.norm_eq_abs, ← Real.dist_eq] using
            add_le_add (hF_bd (Z ω) (X ω₀)) le_rfl
      _ = ‖F (X ω₀)‖ + M := add_comm _ _
  have h_int_Y : Integrable (fun ω ↦ F (Y ω)) μ := h_int Y hY
  have h_int_X : Integrable (fun ω ↦ F (X ω)) μ := h_int X hX
  rw [integral_map hY hF_meas.stronglyMeasurable.aestronglyMeasurable,
    integral_map hX hF_meas.stronglyMeasurable.aestronglyMeasurable,
    ← integral_sub h_int_Y h_int_X, ← Real.norm_eq_abs]
  -- Split `Ω` along the measurable threshold `L * δ < ‖F (Y ω) - F (X ω)‖`.
  let S : Set Ω := {ω | (L : ℝ) * δ < ‖F (Y ω) - F (X ω)‖}
  have hS : NullMeasurableSet S μ :=
    nullMeasurableSet_lt aemeasurable_const
      (h_int_Y.sub h_int_X).aestronglyMeasurable.norm.aemeasurable
  have hS_sub : S ⊆ {ω | δ ≤ dist (Y ω) (X ω)} := by
    intro ω hω
    have hlip := hF_lip.dist_le_mul (Y ω) (X ω)
    rw [Real.dist_eq, ← Real.norm_eq_abs] at hlip
    exact (lt_of_mul_lt_mul_left ((Set.mem_ofPred_eq.mp hω).trans_le hlip) L.coe_nonneg).le
  -- Bound the integral separately on `S` (by `M`) and `Sᶜ` (by `L * δ`).
  calc ‖∫ ω, F (Y ω) - F (X ω) ∂μ‖
      = ‖∫ ω in S, F (Y ω) - F (X ω) ∂μ + ∫ ω in Sᶜ, F (Y ω) - F (X ω) ∂μ‖ :=
        congrArg norm (integral_add_compl₀ (f := fun ω ↦ F (Y ω) - F (X ω))
          hS (h_int_Y.sub h_int_X)).symm
    _ ≤ ‖∫ ω in S, F (Y ω) - F (X ω) ∂μ‖ + ‖∫ ω in Sᶜ, F (Y ω) - F (X ω) ∂μ‖ :=
        norm_add_le _ _
    _ ≤ M * μ.real S + (L : ℝ) * δ * μ.real Sᶜ :=
        add_le_add
          (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun ω _ ↦ by
            simpa only [Real.norm_eq_abs, ← Real.dist_eq] using hF_bd (Y ω) (X ω))
          (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun ω hω ↦ not_lt.1 hω)
    _ ≤ M * μ.real {ω | δ ≤ dist (Y ω) (X ω)} + (L : ℝ) * δ * μ.real Set.univ :=
        add_le_add (mul_le_mul_of_nonneg_left (measureReal_mono hS_sub) hM_nonneg)
          (mul_le_mul_of_nonneg_left (measureReal_mono (Set.subset_univ _)) (by positivity))
    _ = (L : ℝ) * δ * μ.real Set.univ + M * μ.real {ω | δ ≤ dist (Y ω) (X ω)} := by ring

/-- An even function obtained by composing with absolute value is integrable on the whole real
line whenever the original function is integrable on the positive half-line, for any
reflection-invariant measure that is finite on compact sets, such as Lebesgue measure. -/
theorem integrable_comp_abs {E : Type*} [NormedAddCommGroup E] {μ : Measure ℝ}
    [μ.IsNegInvariant] [IsFiniteMeasureOnCompacts μ] {f : ℝ → E}
    (hf : IntegrableOn f (Set.Ioi 0) μ) : Integrable (fun x : ℝ => f |x|) μ := by
  have hIoi : IntegrableOn (fun x : ℝ => f |x|) (Set.Ioi 0) μ :=
    hf.congr_fun (fun x hx => by rw [abs_of_pos hx]) measurableSet_Ioi
  have hIic : IntegrableOn (fun x : ℝ => f |x|) (Set.Iic 0) μ := by
    have hIoi' : IntegrableOn (fun x : ℝ => f |x|) (Set.Ioi (-(0 : ℝ))) μ := by
      simpa only [neg_zero] using hIoi
    have hIio : IntegrableOn (fun x : ℝ => f |-x|) (Set.Iio 0) μ := hIoi'.comp_neg_Iio (c := 0)
    rw [integrableOn_Iic_iff_integrableOn_Iio'
      (hb := isCompact_singleton.measure_lt_top.ne)]
    simpa only [abs_neg] using hIio
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

/-- A function whose norm is eventually at least a positive constant at `atTop` is not integrable
on any right half-line: it is bounded below in norm on a set of infinite measure. -/
theorem not_integrableOn_Ioi_of_eventually_le_norm {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {ε : ℝ} (hε : 0 < ε) (c : ℝ) (hf : ∀ᶠ x in atTop, ε ≤ ‖f x‖) :
    ¬ IntegrableOn f (Set.Ioi c) := by
  intro hint
  obtain ⟨a, ha⟩ := eventually_atTop.mp hf
  have htail : IntegrableOn f (Set.Ioi (max a c)) :=
    hint.mono_set (Set.Ioi_subset_Ioi (le_max_right a c))
  have hconst : IntegrableOn (fun _ : ℝ => ε) (Set.Ioi (max a c)) volume := by
    refine Integrable.mono' htail.norm (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simpa only [Real.norm_eq_abs, abs_of_pos hε] using ha x ((le_max_left a c).trans hx.le)
  rw [integrableOn_const_iff] at hconst
  simp [Real.volume_Ioi, hε.ne'] at hconst

/-- A real function that is eventually at least a positive constant at `atTop` is not Lebesgue
integrable. -/
theorem not_integrable_of_eventually_le_atTop {f : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hf : ∀ᶠ x in atTop, ε ≤ f x) : ¬ Integrable f volume := fun hint =>
  not_integrableOn_Ioi_of_eventually_le_norm hε 0
    (hf.mono fun x hx => by rw [Real.norm_eq_abs]; exact hx.trans (le_abs_self _))
    hint.integrableOn

/-- A function on the real line whose norm tends to infinity at `+∞` lies in no `Lᵖ` with
`0 < p ≤ ∞`: for `p < ∞` the integrand `‖f‖ ^ p` is eventually at least `1`, and for `p = ∞`
the function would be essentially bounded. -/
theorem not_memLp_of_tendsto_norm_atTop {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hf : Tendsto (fun x => ‖f x‖) atTop atTop) :
    ¬ MemLp f p volume := fun hmem => by
  by_cases hp : p = ∞
  · subst hp
    obtain ⟨a, ha⟩ := eventually_atTop.mp (hf.eventually_gt_atTop (lpNorm f ∞ volume))
    have hnull : volume {x | ¬ ‖f x‖ ≤ lpNorm f ∞ volume} = 0 :=
      ae_iff.mp (ae_le_lpNorm_exponent_top hmem)
    have hsub : Set.Ici a ⊆ {x | ¬ ‖f x‖ ≤ lpNorm f ∞ volume} := fun x hx => not_le.mpr (ha x hx)
    have := measure_mono_null hsub hnull
    simp at this
  · exact not_integrableOn_Ioi_of_eventually_le_norm one_pos 0
      ((hf.eventually_ge_atTop 1).mono fun x hx => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact Real.one_le_rpow hx ENNReal.toReal_nonneg)
      (hmem.integrable_norm_rpow hp0 hp).integrableOn

/-- A function on the real line whose norm tends to infinity at `-∞` lies in no `Lᵖ` with
`0 < p ≤ ∞`. -/
theorem not_memLp_of_tendsto_norm_atBot {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hf : Tendsto (fun x => ‖f x‖) atBot atTop) :
    ¬ MemLp f p volume := fun hmem =>
  not_memLp_of_tendsto_norm_atTop hp0 (hf.comp tendsto_neg_atTop_atBot)
    (hmem.comp_measurePreserving (Measure.measurePreserving_neg volume))

/-- Integrating `‖g + h‖² ≤ 2 ‖g‖² + 2 ‖h‖²` over a set: if `‖g‖²` and `‖h‖²` are integrable on
`s`, then `∫_s ‖g + h‖² ≤ 2 ∫_s ‖g‖² + 2 ∫_s ‖h‖²`. -/
theorem setIntegral_norm_add_sq_le {X F : Type*} [MeasurableSpace X] {μ : Measure X}
    [SeminormedAddGroup F] {g h : X → F} {s : Set X}
    (hg : IntegrableOn (fun x => ‖g x‖ ^ 2) s μ) (hh : IntegrableOn (fun x => ‖h x‖ ^ 2) s μ) :
    ∫ x in s, ‖g x + h x‖ ^ 2 ∂μ ≤ 2 * ∫ x in s, ‖g x‖ ^ 2 ∂μ + 2 * ∫ x in s, ‖h x‖ ^ 2 ∂μ := by
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hg.const_mul 2) (hh.const_mul 2)]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _)
    ((hg.const_mul 2).add (hh.const_mul 2)) (ae_of_all _ fun x => ?_)
  have := (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (g x) (h x)) 2).trans add_sq_le
  simpa only [Pi.add_apply, mul_add] using this

/-- **Transferring a square-mean decay estimate.** Let `s ⊆ S`, and suppose that `K` satisfies the
decay estimate `∫_s ‖K - k‖² ≤ D q ∫_S ‖K - c‖²` with `0 ≤ D` and `0 ≤ q ≤ 1`, and that the
constant `b` approximates `f` on `s` at least as well as `k` does. Then `f` inherits the decay of
`K` up to the distance between them:
`∫_s ‖f - b‖² ≤ 4 D q ∫_S ‖f - c‖² + (4 D + 2) ∫_S ‖f - K‖²`.
This is the comparison step of Campanato's method, with `K` a harmonic replacement of `f` and
`b`, `k` the best constants of `f`, `K` on `s`. -/
theorem setIntegral_norm_sub_sq_le_add_of_le {X F : Type*} [MeasurableSpace X] {μ : Measure X}
    [SeminormedAddCommGroup F] {f K : X → F} {s S : Set X} {b k c : F} {D q : ℝ}
    (hsS : s ⊆ S) (hD : 0 ≤ D) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hfc : IntegrableOn (fun x => ‖f x - c‖ ^ 2) S μ)
    (hKk : IntegrableOn (fun x => ‖K x - k‖ ^ 2) s μ)
    (hfK : IntegrableOn (fun x => ‖f x - K x‖ ^ 2) S μ)
    (hbest : ∫ x in s, ‖f x - b‖ ^ 2 ∂μ ≤ ∫ x in s, ‖f x - k‖ ^ 2 ∂μ)
    (hdecay : ∫ x in s, ‖K x - k‖ ^ 2 ∂μ ≤ D * q * ∫ x in S, ‖K x - c‖ ^ 2 ∂μ) :
    ∫ x in s, ‖f x - b‖ ^ 2 ∂μ ≤
      4 * D * q * (∫ x in S, ‖f x - c‖ ^ 2 ∂μ) + (4 * D + 2) * ∫ x in S, ‖f x - K x‖ ^ 2 ∂μ := by
  -- On `s`, split `f - k` into `K - k` and `f - K`.
  have h1 : ∫ x in s, ‖f x - k‖ ^ 2 ∂μ ≤
      2 * (∫ x in s, ‖K x - k‖ ^ 2 ∂μ) + 2 * ∫ x in s, ‖f x - K x‖ ^ 2 ∂μ := by
    simpa only [sub_add_sub_cancel'] using setIntegral_norm_add_sq_le hKk (hfK.mono_set hsS)
  -- On `S`, split `K - c` into `f - c` and `K - f`.
  have h2 : ∫ x in S, ‖K x - c‖ ^ 2 ∂μ ≤
      2 * (∫ x in S, ‖f x - c‖ ^ 2 ∂μ) + 2 * ∫ x in S, ‖f x - K x‖ ^ 2 ∂μ := by
    have hKf : IntegrableOn (fun x => ‖K x - f x‖ ^ 2) S μ := by
      simpa only [norm_sub_rev (f _)] using hfK
    simpa only [sub_add_sub_cancel', norm_sub_rev (K _) (f _)] using
      setIntegral_norm_add_sq_le hfc hKf
  have h3 : ∫ x in s, ‖f x - K x‖ ^ 2 ∂μ ≤ ∫ x in S, ‖f x - K x‖ ^ 2 ∂μ :=
    setIntegral_mono_set hfK (ae_of_all _ fun _ => by positivity) hsS.eventuallySubset
  have hE0 : 0 ≤ ∫ x in S, ‖f x - K x‖ ^ 2 ∂μ :=
    setIntegral_nonneg_of_ae_restrict (ae_of_all _ fun _ => by positivity)
  have h4 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hD hq0)
  have h5 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hE0 hq1) hD
  linarith

/-- A weight `ψ` with `|ψ| ≤ 1` almost everywhere on `s` whose square equals one almost everywhere
on a subset `t ⊆ s` bounds the integral over `t` of a function nonnegative almost everywhere on `s`
by its `ψ²`-weighted integral over `s`. Only `ψ ^ 2` enters, so it need only be a.e. strongly
measurable. -/
theorem setIntegral_le_setIntegral_sq_mul_of_ae_sq_eq_one {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s t : Set X} {f ψ : X → ℝ} (hf : IntegrableOn f s μ)
    (hf0 : 0 ≤ᵐ[μ.restrict s] f) (hψ : AEStronglyMeasurable (fun x => ψ x ^ 2) (μ.restrict s))
    (hψ01 : ∀ᵐ x ∂μ.restrict s, |ψ x| ≤ 1)
    (hψ1 : ∀ᵐ x ∂μ.restrict t, ψ x ^ 2 = 1) (hts : t ⊆ s) :
    ∫ x in t, f x ∂μ ≤ ∫ x in s, ψ x ^ 2 * f x ∂μ := by
  have hint : IntegrableOn (fun x => ψ x ^ 2 * f x) s μ :=
    hf.bdd_mul hψ (c := 1) (by
      filter_upwards [hψ01] with x hx
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) hx)
  calc ∫ x in t, f x ∂μ = ∫ x in t, ψ x ^ 2 * f x ∂μ :=
        integral_congr_ae (hψ1.mono fun x hx => by simp [hx])
    _ ≤ ∫ x in s, ψ x ^ 2 * f x ∂μ :=
      setIntegral_mono_set hint
        (hf0.mono fun x hx => mul_nonneg (sq_nonneg _) hx) hts.eventuallySubset

/-- Where `f ≤ M` almost everywhere and the upper level set `{l ≤ f}` has finite measure, the
integral of the squared truncation `((f - l)⁺)²` is at most `(M - l)²` times the measure of
`{l ≤ f}`. In De Giorgi's method this turns a measure estimate for upper level sets into an `L²`
estimate for truncations. No measurability of `f` is needed. -/
theorem integral_max_sub_sq_le_mul_measureReal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {l M : ℝ} (hfin : μ {x | l ≤ f x} ≠ ∞) (hM : ∀ᵐ x ∂μ, f x ≤ M) :
    ∫ x, max (f x - l) 0 ^ 2 ∂μ ≤ (M - l) ^ 2 * μ.real {x | l ≤ f x} := by
  have hT : MeasurableSet (toMeasurable μ {x | l ≤ f x}) := measurableSet_toMeasurable _ _
  have hTfin : μ (toMeasurable μ {x | l ≤ f x}) ≠ ∞ := by rwa [measure_toMeasurable]
  have hST : μ.real {x | l ≤ f x} = μ.real (toMeasurable μ {x | l ≤ f x}) := by
    simp only [measureReal_def, measure_toMeasurable]
  rw [hST]
  calc ∫ x, max (f x - l) 0 ^ 2 ∂μ
      ≤ ∫ x, (toMeasurable μ {x | l ≤ f x}).indicator (fun _ => (M - l) ^ 2) x ∂μ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity)
          ((integrable_indicator_iff hT).2 (integrableOn_const hTfin)) ?_
        filter_upwards [hM] with x hx
        by_cases hlx : l ≤ f x
        · rw [Set.indicator_of_mem (subset_toMeasurable μ _ hlx)]
          exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) (by linarith)) 2
        · rw [max_eq_right (by linarith)]
          simpa using Set.indicator_nonneg (fun _ _ => sq_nonneg (M - l)) x
    _ = (M - l) ^ 2 * μ.real (toMeasurable μ {x | l ≤ f x}) := by
        rw [integral_indicator_const _ hT, smul_eq_mul, mul_comm]

/-- On a probability space, let `f ≤ M` almost everywhere have integral within `δ` of `M`. Then
every set `B` of positive mass contains a point `x` with `M - δ / μ B < f x`. Only this lower bound
is stated: the point may lie in the null set where `f > M`. -/
theorem exists_mem_sub_div_lt_of_sub_lt_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} {M δ : ℝ} (hf : Integrable f μ)
    (hfM : ∀ᵐ x ∂μ, f x ≤ M) (hδ : M - δ < ∫ x, f x ∂μ) {B : Set Ω}
    (hpB : 0 < μ.real B) : ∃ x ∈ B, M - δ / μ.real B < f x := by
  -- the case of a measurable set
  have key : ∀ {B : Set Ω}, MeasurableSet B → 0 < μ.real B → ∃ x ∈ B, M - δ / μ.real B < f x := by
    intro B hB hpB
    by_contra! hcon
    have hle : ∫ x, f x ∂μ ≤ ∫ x, (M - B.indicator (fun _ ↦ δ / μ.real B) x) ∂μ := by
      refine integral_mono_ae hf ((integrable_const M).sub
        ((integrable_const _).indicator hB)) ?_
      filter_upwards [hfM] with x hx
      by_cases hxB : x ∈ B
      · simpa [hxB, sub_div' hpB.ne'] using hcon x hxB
      · simpa [hxB] using hx
    rw [integral_sub (integrable_const M) ((integrable_const _).indicator hB), integral_const,
      integral_indicator_const _ hB, smul_eq_mul, smul_eq_mul, probReal_univ, one_mul,
      mul_div_cancel₀ _ hpB.ne'] at hle
    linarith
  -- a non-measurable `B` is handled through a measurable subset of `{f ≤ M - δ / μ B}`
  by_contra! hcon
  have hδ0 : 0 ≤ δ := by
    have := integral_mono_ae hf (integrable_const M) hfM
    simp only [integral_const, smul_eq_mul, probReal_univ, one_mul] at this
    linarith
  have hL : NullMeasurableSet {x | f x ≤ M - δ / μ.real B} μ :=
    hf.aemeasurable.nullMeasurable measurableSet_Iic
  obtain ⟨L, hLsub, hLmeas, hLae⟩ := hL.exists_measurable_subset_ae_eq
  have hBL : B ⊆ {x | f x ≤ M - δ / μ.real B} := fun x hx => hcon x hx
  have hLB : μ.real B ≤ μ.real L :=
    (measureReal_mono hBL (measure_ne_top _ _)).trans_eq (measureReal_congr hLae.symm)
  obtain ⟨x, hxL, hx⟩ := key hLmeas (hpB.trans_le hLB)
  have hxf : f x ≤ M - δ / μ.real B := hLsub hxL
  have hdiv : δ / μ.real L ≤ δ / μ.real B := div_le_div_of_nonneg_left hδ0 hpB hLB
  linarith

/-- The positive part of the integral of a real-valued function is at most the integral of its
pointwise positive part. No integrability or pointwise sign assumption on `f` is needed. -/
theorem ofReal_integral_le_lintegral_ofReal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases hf : Integrable f μ
  · calc
      ENNReal.ofReal (∫ x, f x ∂μ) ≤ ENNReal.ofReal (∫ x, max (f x) 0 ∂μ) :=
        ENNReal.ofReal_mono <| integral_mono hf hf.pos_part fun x ↦ le_max_left _ _
      _ = ∫⁻ x, ENNReal.ofReal (max (f x) 0) ∂μ :=
        ofReal_integral_eq_lintegral_ofReal hf.pos_part <|
          Filter.Eventually.of_forall fun x ↦ le_max_right (f x) 0
      _ = ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by simp
  · rw [integral_undef hf]
    simp

/-- An almost everywhere nonnegative and strongly measurable real-valued function whose lower
integral is at most `E` is integrable, with integral at most `E`. -/
theorem integrable_and_integral_le_of_lintegral_ofReal_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) (hf0 : 0 ≤ᵐ[μ] f) {E : ℝ≥0}
    (hE : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ E) : Integrable f μ ∧ ∫ x, f x ∂μ ≤ E := by
  refine ⟨⟨hf, (hasFiniteIntegral_iff_ofReal hf0).2 (hE.trans_lt ENNReal.coe_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hf0 hf]
  exact ENNReal.toReal_le_of_le_ofReal E.coe_nonneg (hE.trans_eq ENNReal.ofReal_coe_nnreal.symm)

/-- A set integral of a real function is at most `E` once the integral of its positive part over
the whole space is. No integrability or sign assumption on `f` is needed. -/
theorem setIntegral_le_of_lintegral_ofReal_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} {E : ℝ≥0} (hE : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ E) (s : Set α) :
    ∫ x in s, f x ∂μ ≤ E :=
  (ENNReal.ofReal_le_ofReal_iff E.coe_nonneg).1 (ofReal_integral_le_lintegral_ofReal.trans
    ((setLIntegral_le_lintegral _ _).trans (hE.trans_eq ENNReal.ofReal_coe_nnreal.symm)))

/-- Lower integral at least `δ` over a measurable part `s` of `S ∩ N` makes the measure of `N`
with density `f` on `S` at least `δ`. -/
theorem le_withDensity_of_le_setLIntegral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ≥0∞} {S s N : Set Ω} {δ : ℝ≥0∞} (hs : MeasurableSet s) (hsS : s ⊆ S)
    (hsN : s ⊆ N) (h : δ ≤ ∫⁻ y in s, f y ∂μ) : δ ≤ (μ.restrict S).withDensity f N :=
  calc δ ≤ ∫⁻ y in s, f y ∂μ := h
    _ = _ := by rw [withDensity_apply _ hs, Measure.restrict_restrict hs, Set.inter_eq_left.2 hsS]
    _ ≤ _ := measure_mono hsN

/-- Integral at least `δ` over a measurable part `s` of `S ∩ N` makes the measure of `N` with
density `ofReal ∘ f` on `S` at least `δ`. No integrability or sign assumption on `f` is needed. -/
theorem ofReal_le_withDensity_of_le_setIntegral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} {S s N : Set Ω} {δ : ℝ} (hs : MeasurableSet s) (hsS : s ⊆ S)
    (hsN : s ⊆ N) (h : δ ≤ ∫ y in s, f y ∂μ) :
    ENNReal.ofReal δ ≤ (μ.restrict S).withDensity (fun y ↦ ENNReal.ofReal (f y)) N :=
  le_withDensity_of_le_setLIntegral hs hsS hsN
    ((ENNReal.ofReal_le_ofReal h).trans ofReal_integral_le_lintegral_ofReal)

/-- The measure of a measurable set `N` with density `ofReal ∘ f` on a measurable set `S`, if at
least `δ`, makes the integral of `f` over `N ∩ S` at least `δ`, for `f` integrable and nonnegative
on `N ∩ S`. -/
theorem le_setIntegral_of_ofReal_le_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} {S N : Set Ω} {δ : ℝ} (hN : MeasurableSet N)
    (hS : MeasurableSet S) (hint : IntegrableOn f (N ∩ S) μ) (h0 : ∀ y ∈ N ∩ S, 0 ≤ f y)
    (h : ENNReal.ofReal δ ≤ (μ.restrict S).withDensity (fun y ↦ ENNReal.ofReal (f y)) N) :
    δ ≤ ∫ y in N ∩ S, f y ∂μ := by
  have hs := hN.inter hS
  rw [withDensity_apply _ hN, Measure.restrict_restrict hN,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem hs h0)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg hs h0)).1 h

/-- For a real-valued function bounded by `C` almost everywhere, the integral of its square
divided by `C` is at most its `L¹` norm. No integrability, measurability or sign assumption is
needed: for `C ≤ 0` the left-hand side vanishes. -/
theorem ofReal_integral_sq_div_le_lintegral_enorm {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {h : Ω → ℝ} {C : ℝ} (hb : ∀ᵐ x ∂μ, |h x| ≤ C) :
    ENNReal.ofReal ((∫ x, h x ^ 2 ∂μ) / C) ≤ ∫⁻ x, ‖h x‖ₑ ∂μ := by
  rcases le_or_gt C 0 with hC | hC
  · rw [ENNReal.ofReal_of_nonpos
      (div_nonpos_of_nonneg_of_nonpos (integral_nonneg fun x => sq_nonneg _) hC)]
    exact zero_le
  rw [← integral_div]
  refine ofReal_integral_le_lintegral_ofReal.trans (lintegral_mono_ae ?_)
  filter_upwards [hb] with x hx
  rw [Real.eNorm_eq_ofReal_abs]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ hC, ← sq_abs]
  nlinarith [abs_nonneg (h x)]

/-- The integral of the pointwise minimum of two integrable functions is at most the integral of
the first one. -/
theorem integral_min_le_left {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : ∫ x, min (f x) (g x) ∂μ ≤ ∫ x, f x ∂μ :=
  integral_mono (hf.inf hg) hf fun _ ↦ min_le_left _ _

/-- The integral of the first of two integrable functions is at most the integral of their
pointwise maximum. -/
theorem integral_le_integral_max {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : ∫ x, f x ∂μ ≤ ∫ x, max (f x) (g x) ∂μ :=
  integral_mono hf (hf.sup hg) fun _ ↦ le_max_left _ _

/-- `∫ g ≤ ∫ h` when `g ≤ h` almost everywhere, `h` is integrable and `∫ h ≥ 0`, also when `g` is
not integrable, since then `∫ g = 0`. -/
theorem integral_mono_of_integral_nonneg {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g h : α → ℝ} (hgh : g ≤ᵐ[μ] h) (hh : Integrable h μ)
    (h0 : 0 ≤ ∫ x, h x ∂μ) : ∫ x, g x ∂μ ≤ ∫ x, h x ∂μ := by
  by_cases hg : Integrable g μ
  · exact integral_mono_ae hg hh hgh
  · rwa [integral_undef hg]

/-- A probability density `ρ`, almost everywhere nonnegative with `∫ ρ = 1`, has total extended
mass one: `∫⁻ ofReal (ρ t) dμ = 1`. -/
theorem lintegral_ofReal_eq_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ρ : α → ℝ} (hρ0 : 0 ≤ᵐ[μ] ρ) (hρ1 : ∫ t, ρ t ∂μ = 1) :
    ∫⁻ t, ENNReal.ofReal (ρ t) ∂μ = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one hρ1) hρ0, hρ1,
    ENNReal.ofReal_one]

/-- Positive parts of integrals add up under an almost-everywhere bound: for `N` integrable and
`F`, `G` with `0 ≤ F ≤ N` and `F + G ≤ N` almost everywhere, the positive parts of `∫ F` and `∫ G`
sum to at most the positive part of `∫ N`. The function `G` may take negative values, in which
case `∫ G` may be negative and its positive part is `0`. -/
theorem ofReal_integral_add_ofReal_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F G N : Ω → ℝ} (hN : Integrable N μ)
    (hF0 : 0 ≤ᵐ[μ] F) (hFN : F ≤ᵐ[μ] N) (hFG : ∀ᵐ x ∂μ, F x + G x ≤ N x) :
    ENNReal.ofReal (∫ x, F x ∂μ) + ENNReal.ofReal (∫ x, G x ∂μ) ≤
      ENNReal.ofReal (∫ x, N x ∂μ) := by
  by_cases hF : Integrable F μ
  · by_cases hG : Integrable G μ
    · rcases le_total 0 (∫ x, G x ∂μ) with hG0 | hG0
      · rw [← ENNReal.ofReal_add (integral_nonneg_of_ae hF0) hG0, ← integral_add hF hG]
        exact ENNReal.ofReal_le_ofReal (integral_mono_ae (hF.add hG) hN hFG)
      · rw [ENNReal.ofReal_of_nonpos hG0, add_zero]
        exact ENNReal.ofReal_le_ofReal (integral_mono_ae hF hN hFN)
    · rw [integral_undef hG]
      simpa using ENNReal.ofReal_le_ofReal (integral_mono_ae hF hN hFN)
  · rw [integral_undef hF, ENNReal.ofReal_zero, zero_add]
    by_cases hG : Integrable G μ
    · refine ENNReal.ofReal_le_ofReal (integral_mono_ae hG hN ?_)
      filter_upwards [hF0, hFG] with x h0 h1 using by simp only [Pi.zero_apply] at h0; linarith
    · rw [integral_undef hG]
      simp

/-- The set integral of `‖f‖²`, read in `ℝ≥0∞`, is the lower integral of `‖f‖ₑ ^ 2`. -/
theorem ofReal_setIntegral_norm_sq_eq {X V : Type*} [MeasurableSpace X] {μ : Measure X}
    [SeminormedAddGroup V] {f : X → V} {S : Set X}
    (hf : IntegrableOn (fun x => ‖f x‖ ^ 2) S μ) :
    ENNReal.ofReal (∫ x in S, ‖f x‖ ^ 2 ∂μ) = ∫⁻ x in S, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
  rw [ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ fun _ => sq_nonneg _)]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.rpow_two, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

/-- The real value of the extended Lebesgue integral of an almost-everywhere measurable
`ℝ≥0`-valued function equals its Bochner integral. Neither finiteness of the measure nor
integrability is required: when the function is not integrable, both sides vanish. -/
theorem toReal_lintegral_coe_eq_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ≥0} (hf : AEMeasurable f μ) :
    (∫⁻ ω, (f ω : ℝ≥0∞) ∂μ).toReal = ∫ ω, (f ω : ℝ) ∂μ := by
  simpa using (integral_toReal hf.coe_nnreal_ennreal (.of_forall fun _ ↦ ENNReal.coe_lt_top)).symm

/-- **`L¹` convergence in Bochner form is `eLpNorm _ 1` convergence.** If `∫ ‖f i - g‖ → 0` along
`l` and the differences `f i - g` are eventually integrable, then `eLpNorm (f i - g) 1 μ → 0`. -/
theorem tendsto_eLpNorm_one_of_tendsto_integral_norm_sub {Ω E ι : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} {l : Filter ι} {f : ι → Ω → E} {g : Ω → E}
    (hf : ∀ᶠ i in l, Integrable (f i - g) μ)
    (h : Tendsto (fun i => ∫ ω, ‖f i ω - g ω‖ ∂μ) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (f i - g) 1 μ) l (𝓝 0) := by
  refine Tendsto.congr' ?_ (by
    simpa only [ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp h)
  filter_upwards [hf] with i hi
  rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hi]
  simp only [Function.comp_apply, Pi.sub_apply]

/-- If the integrals of `‖f j‖` over the sets `B j` tend to zero, and `f j` is eventually
integrable on `B j`, then the lower Lebesgue integrals of `‖f j‖ₑ` over `B j` tend to zero. -/
theorem tendsto_lintegral_enorm_of_tendsto_integral_norm {α E ι : Type*} {m : MeasurableSpace α}
    [NormedAddCommGroup E] {μ : Measure α} {l : Filter ι} {f : ι → α → E} {B : ι → Set α}
    (hf : ∀ᶠ j in l, IntegrableOn (f j) (B j) μ)
    (h : Tendsto (fun j ↦ ∫ x in B j, ‖f j x‖ ∂μ) l (𝓝 0)) :
    Tendsto (fun j ↦ ∫⁻ x in B j, ‖f j x‖ₑ ∂μ) l (𝓝 0) := by
  refine (ENNReal.tendsto_ofReal h).congr' ?_ |>.trans ?_
  · filter_upwards [hf] with j hj
    exact ofReal_integral_norm_eq_lintegral_eNorm hj
  · rw [ENNReal.ofReal_zero]

/-- Integrals against measures `ν i` carried by a set `s`, whose masses tend to zero, of functions
eventually bounded on `s` by a common constant tend to zero. -/
theorem tendsto_integral_of_tendsto_measureReal_univ {α G ι : Type*} [MeasurableSpace α]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {L : Filter ι} {s : Set α} {ν : ι → Measure α}
    [∀ i, IsFiniteMeasure (ν i)] (hνs : ∀ i, ν i sᶜ = 0)
    (hν : Tendsto (fun i => (ν i).real Set.univ) L (𝓝 0)) {f : ι → α → G} {C : ℝ}
    (hf : ∀ᶠ i in L, ∀ w ∈ s, ‖f i w‖ ≤ C) :
    Tendsto (fun i => ∫ w, f i w ∂ν i) L (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (by simpa using hν.const_mul C)
  filter_upwards [hf] with i hi
  have hνae : ∀ᵐ w ∂ν i, w ∈ s := mem_ae_iff.2 (hνs i)
  exact norm_integral_le_of_norm_le_const (hνae.mono hi)

/-- Integrals of functions converging uniformly on a compact set `K` to a function continuous on
`K`, against measures carried by `K` with total mass tending to zero, tend to zero. -/
theorem tendsto_integral_of_tendsto_measureReal_univ_of_tendstoUniformlyOn {E G ι : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {L : Filter ι} {K : Set E} (hK : IsCompact K)
    {ν : ι → Measure E} [∀ i, IsFiniteMeasure (ν i)]
    (hνK : ∀ i, ν i Kᶜ = 0) (hν : Tendsto (fun i => (ν i).real Set.univ) L (𝓝 0))
    {f : ι → E → G} {g : E → G} (hg : ContinuousOn g K) (hfg : TendstoUniformlyOn f g L K) :
    Tendsto (fun i => ∫ w, f i w ∂ν i) L (𝓝 0) := by
  obtain ⟨Cg, hCg⟩ := hK.exists_bound_of_continuousOn hg
  refine tendsto_integral_of_tendsto_measureReal_univ (s := K) hνK hν (C := Cg + 1) ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hfg 1 one_pos] with i hi w hw
  have h1 := hi w hw
  rw [dist_comm, dist_eq_norm] at h1
  linarith [norm_le_norm_add_norm_sub' (f i w) (g w), hCg w hw]

/-- If `a i → b` in `L¹(s)`, then the integrals `∫ x, c x • a i x ∂μ` converge to
`∫ x, c x • b x ∂μ` for an almost everywhere bounded scalar multiplier `c` vanishing
almost everywhere outside `s`.
The approximating pairings need only be eventually integrable, and the limiting pairing
needs only to be almost everywhere strongly measurable. -/
theorem tendsto_integral_smul_of_tendsto_lintegral_enorm_sub {α 𝕜 F ι : Type*}
    [MeasurableSpace α] [SeminormedRing 𝕜] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Module 𝕜 F] [IsBoundedSMul 𝕜 F] {μ : Measure α} {s : Set α} {l : Filter ι}
    {c : α → 𝕜} {K : ℝ}
    (hK : ∀ᵐ x ∂μ, ‖c x‖ ≤ K) (hcsupp : ∀ᵐ x ∂μ, x ∉ s → c x = 0)
    {a : ι → α → F} {b : α → F} (ha : ∀ᶠ i in l, Integrable (fun x => c x • a i x) μ)
    (hb : AEStronglyMeasurable (fun x => c x • b x) μ)
    (hab : Tendsto (fun i => ∫⁻ x in s, ‖a i x - b x‖ₑ ∂μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, c x • a i x ∂μ) l (𝓝 (∫ x, c x • b x ∂μ)) := by
  refine tendsto_integral_of_L1 (fun x => c x • b x) hb ha ?_
  have hlim : Tendsto (fun i => ENNReal.ofReal K * ∫⁻ x in s, ‖a i x - b x‖ₑ ∂μ) l
      (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal K) hab
      (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) fun i => ?_
  calc ∫⁻ x, ‖c x • a i x - c x • b x‖ₑ ∂μ
      ≤ ∫⁻ x, s.indicator (fun x => ENNReal.ofReal K * ‖a i x - b x‖ₑ) x ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hK, hcsupp] with x hxK hxsupp
        rw [← smul_sub]
        by_cases hxs : x ∈ s
        · rw [Set.indicator_of_mem hxs]
          refine eNorm_smul_le.trans ?_
          gcongr
          simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal hxK
        · simp [Set.indicator_of_notMem hxs, hxsupp hxs]
    _ ≤ ∫⁻ x in s, ENNReal.ofReal K * ‖a i x - b x‖ₑ ∂μ :=
        lintegral_indicator_le _ _
    _ = ENNReal.ofReal K * ∫⁻ x in s, ‖a i x - b x‖ₑ ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- **Uniform convergence on a set of finite measure sends the lower integrals of the differences
to `0`.** If `f i → g` uniformly on a set `s` with `μ s ≠ ∞`, then
`∫⁻ x in s, ‖f i x - g x‖ₑ ∂μ → 0`. This is `L¹` convergence on `s` when the differences
`f i - g` are almost everywhere strongly measurable; neither the set nor the functions need be
measurable. -/
theorem _root_.TendstoUniformlyOn.tendsto_setLIntegral_enorm_sub {α E ι : Type*}
    [MeasurableSpace α] [SeminormedAddCommGroup E] {μ : Measure α} {s : Set α} {l : Filter ι}
    {f : ι → α → E} {g : α → E} (h : TendstoUniformlyOn f g l s) (hμs : μ s ≠ ∞) :
    Tendsto (fun i => ∫⁻ x in s, ‖f i x - g x‖ₑ ∂μ) l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨η, hη, hηε⟩ := ENNReal.exists_nnreal_pos_mul_lt hμs hε.ne'
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h η (by exact_mod_cast hη)] with i hi
  calc ∫⁻ x in s, ‖f i x - g x‖ₑ ∂μ ≤ ∫⁻ _ in s, (η : ℝ≥0∞) ∂μ := by
        refine setLIntegral_mono measurable_const fun x hx => ?_
        rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (by simpa [dist_eq_norm'] using (hi x hx).le)
    _ = η * μ s := setLIntegral_const _ _
    _ ≤ ε := hηε.le

/-- **Integrals against a compactly supported weight pass to uniform limits.** Let `a` be a
weight, with values in a normed ring acting boundedly on `F`, with compact support that is
continuous on its support (it may jump at the boundary of the support). If maps `f i`, eventually
continuous on the support of `a`, converge to a map `g` uniformly on the support of `a`, then
`∫ x, a x • f i x ∂μ → ∫ x, a x • g x ∂μ`. -/
theorem tendsto_integral_smul_of_tendstoUniformlyOn {X 𝕜 F ι : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [NormedRing 𝕜] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Module 𝕜 F] [IsBoundedSMul 𝕜 F]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {l : Filter ι}
    {f : ι → X → F} {g : X → F} {a : X → 𝕜} (ha : ContinuousOn a (tsupport a))
    (hac : HasCompactSupport a)
    (hf : ∀ᶠ i in l, ContinuousOn (f i) (tsupport a))
    (hlim : TendstoUniformlyOn f g l (tsupport a)) :
    Tendsto (fun i ↦ ∫ x, a x • f i x ∂μ) l (𝓝 (∫ x, a x • g x ∂μ)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hint : ∀ {h : X → F}, ContinuousOn h (tsupport a) → Integrable (fun x ↦ a x • h x) μ := by
    intro h hh
    exact (hh.integrableOn_compact' hac (isClosed_tsupport a).measurableSet
      ).locallyIntegrableOn.integrable_smul_left_of_hasCompactSupport ha hac subset_rfl
  -- `a` is bounded on its compact support and vanishes off it.
  obtain ⟨B, hB⟩ := hac.isCompact.exists_bound_of_continuousOn ha
  have hB' (x : X) : ‖a x‖ ≤ max B 0 := by
    by_cases hx : x ∈ tsupport a
    · exact (hB x hx).trans (le_max_left _ _)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  exact tendsto_integral_smul_of_tendsto_lintegral_enorm_sub
    (Eventually.of_forall hB') (Eventually.of_forall fun x hx ↦ image_eq_zero_of_notMem_tsupport hx)
    (hf.mono fun i hi ↦ hint hi) (hint (hlim.continuousOn hf.frequently)).aestronglyMeasurable
    (hlim.tendsto_setLIntegral_enorm_sub hac.measure_lt_top.ne)

/-- **Set integrals of uniformly convergent continuous functions converge.** If maps `f i`,
eventually continuous on a compact measurable set `s`, converge uniformly on `s` to `g`, then their
integrals over `s` converge to the integral of `g` over `s`, for any measure finite on compact
sets. This is the set-integral analogue of Mathlib's
`TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn`. -/
theorem _root_.TendstoUniformlyOn.tendsto_setIntegral_of_continuousOn {X F ι : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {l : Filter ι}
    {f : ι → X → F} {g : X → F} {s : Set X} (hs : IsCompact s) (hs' : MeasurableSet s)
    (hf : ∀ᶠ i in l, ContinuousOn (f i) s) (hlim : TendstoUniformlyOn f g l s) :
    Tendsto (fun i ↦ ∫ x in s, f i x ∂μ) l (𝓝 (∫ x in s, g x ∂μ)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  exact tendsto_integral_of_L1 (μ := μ.restrict s) g
    ((hlim.continuousOn hf.frequently).integrableOn_compact' hs hs').aestronglyMeasurable
    (hf.mono fun i hi ↦ hi.integrableOn_compact' hs hs')
    (hlim.tendsto_setLIntegral_enorm_sub hs.measure_lt_top.ne)

/-- If functions `fᵢ` with values in a space `𝕜` acting boundedly on the codomain `G` of `w`
converge uniformly to `f` along any filter, then `∫ fᵢ w → ∫ f w` for every integrable `w` such
that `f w` is integrable and `fun x => fᵢ x • w x` is eventually almost everywhere strongly
measurable along the filter. -/
theorem _root_.TendstoUniformly.tendsto_integral_smul_of_integrable {α ι 𝕜 G : Type*}
    [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [PseudoMetricSpace 𝕜] [Zero 𝕜] [SMul 𝕜 G] [IsBoundedSMul 𝕜 G] {l : Filter ι}
    {fs : ι → α → 𝕜} {f : α → 𝕜} {w : α → G} (hu : TendstoUniformly fs f l)
    (hmeas : ∀ᶠ i in l, AEStronglyMeasurable (fun x => fs i x • w x) μ) (hw : Integrable w μ)
    (hfw : Integrable (fun x => f x • w x) μ) :
    Tendsto (fun i => ∫ x, fs i x • w x ∂μ) l (𝓝 (∫ x, f x • w x ∂μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set I : ℝ := ∫ x, ‖w x‖ ∂μ
  have hδ0 : 0 < ε / (I + 1) := by positivity
  filter_upwards [Metric.tendstoUniformly_iff.1 hu (ε / (I + 1)) hδ0, hmeas] with i hi hmi
  have hbound : ∀ x, ‖f x • w x - fs i x • w x‖ ≤ ε / (I + 1) * ‖w x‖ := fun x => by
    rw [← dist_eq_norm]
    have h := dist_pair_smul (f x) (fs i x) (w x)
    rw [dist_zero_right] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hi x).le (norm_nonneg _))
  have hint : Integrable (fun x => fs i x • w x) μ :=
    integrable_of_norm_sub_le hmi hfw (hw.norm.const_mul _) (Eventually.of_forall hbound)
  rw [dist_eq_norm, ← integral_sub hint hfw]
  calc ‖∫ x, (fs i x • w x - f x • w x) ∂μ‖
      ≤ ∫ x, ε / (I + 1) * ‖w x‖ ∂μ :=
        norm_integral_le_of_norm_le (hw.norm.const_mul _) (Eventually.of_forall fun x => by
          rw [norm_sub_rev]
          exact hbound x)
    _ = ε / (I + 1) * I := integral_const_mul _ _
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith

/-- **Perturbing the weight of an integral.** Replacing the weight `a` by `b`, with values in a
normed ring acting boundedly on `F`, where the two agree off a set `K` of finite measure,
`‖b - a‖ ≤ η` on `K`, and `h` is bounded by `B` on `K`, changes the integral against `h` by at
most `η B μ(K)`. All pointwise hypotheses hold almost everywhere. -/
theorem norm_integral_smul_sub_integral_smul_le {X 𝕜 F : Type*} [MeasurableSpace X]
    [SeminormedRing 𝕜] [NormedAddCommGroup F] [NormedSpace ℝ F] [Module 𝕜 F] [IsBoundedSMul 𝕜 F]
    {μ : Measure X} {K : Set X} (hK : μ K < ∞)
    {a b : X → 𝕜} {h : X → F} {η B : ℝ} (ha : Integrable (fun x ↦ a x • h x) μ)
    (hb : Integrable (fun x ↦ b x • h x) μ) (habK : ∀ᵐ x ∂μ, x ∉ K → a x = b x)
    (hab : ∀ᵐ x ∂μ, x ∈ K → ‖b x - a x‖ ≤ η) (hB : ∀ᵐ x ∂μ, x ∈ K → ‖h x‖ ≤ B) :
    ‖∫ x, a x • h x ∂μ - ∫ x, b x • h x ∂μ‖ ≤ η * B * μ.real K := by
  rw [← integral_sub ha hb, ← setIntegral_eq_integral_of_ae_compl_eq_zero
    (habK.mono fun x hx hxK ↦ by simp [hx hxK])]
  refine norm_setIntegral_le_of_norm_le_const_ae' hK ?_
  filter_upwards [hab, hB] with x hx hxB hxK
  rw [← sub_smul]
  exact (norm_smul_le _ _).trans (mul_le_mul ((norm_sub_rev _ _).trans_le (hx hxK)) (hxB hxK)
    (norm_nonneg _) ((norm_nonneg _).trans (hx hxK)))

/-- Uniformly close multipliers continuous on their topological supports inside a compact set `K`
have close Bochner integrals against a map integrable on `K`. -/
theorem norm_integral_smul_sub_le {X 𝕜 F : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [NormedRing 𝕜] [NormedAddCommGroup F] [Module 𝕜 F]
    [IsBoundedSMul 𝕜 F] [NormedSpace ℝ F] {μ : Measure X} {w : X → F} {K : Set X}
    (hK : IsCompact K) (hw : IntegrableOn w K μ) {f g : X → 𝕜}
    (hf : ContinuousOn f (tsupport f)) (hg : ContinuousOn g (tsupport g))
    (hfK : tsupport f ⊆ K) (hgK : tsupport g ⊆ K) {ε : ℝ} (hfg : ∀ x ∈ K, dist (f x) (g x) ≤ ε) :
    ‖(∫ x, f x • w x ∂μ) - ∫ x, g x • w x ∂μ‖ ≤ ε * ∫ x in K, ‖w x‖ ∂μ := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · have hf0 : ∀ x, f x = 0 := fun x => image_eq_zero_of_notMem_tsupport (hfK ·)
    have hg0 : ∀ x, g x = 0 := fun x => image_eq_zero_of_notMem_tsupport (hgK ·)
    simp [hf0, hg0]
  have hε : 0 ≤ ε := dist_nonneg.trans (hfg x₀ hx₀)
  have hint : ∀ {a : X → 𝕜}, ContinuousOn a (tsupport a) → tsupport a ⊆ K →
      Integrable (fun x => a x • w x) μ := fun ha haK =>
    hw.locallyIntegrableOn.integrable_smul_left_of_hasCompactSupport ha
      (hK.of_isClosed_subset (isClosed_tsupport _) haK) haK
  have hvan : ∀ x ∉ K, (f x - g x) • w x = 0 := fun x hx => by
    simp [image_eq_zero_of_notMem_tsupport (hx <| hfK ·),
      image_eq_zero_of_notMem_tsupport (hx <| hgK ·)]
  rw [← integral_sub (hint hf hfK) (hint hg hgK), funext fun x => (sub_smul (f x) (g x) (w x)).symm,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hvan, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hw.norm.const_mul ε) (ae_of_all _ fun x => ?_)
  by_cases hxK : x ∈ K
  · exact (norm_smul_le (f x - g x) (w x)).trans
      (mul_le_mul_of_nonneg_right (by simpa only [dist_eq_norm] using hfg x hxK) (norm_nonneg _))
  · rw [hvan x hxK, norm_zero]; positivity

/-- `integral_kernel_mem_Icc_of_antitoneOn` for a kernel that is nonnegative and supported in
`[-ε, 0]` everywhere. -/
private theorem integral_kernel_mem_Icc_of_antitoneOn_of_forall {μ : Measure ℝ} {ψ F : ℝ → ℝ}
    {ε t : ℝ} (hFanti : AntitoneOn F (Set.Icc t (t + ε))) (hψ0 : ∀ s, 0 ≤ ψ s)
    (hψint : ∫ s, ψ s ∂μ = 1)
    (hsupp : ∀ s : ℝ, ψ s ≠ 0 → s ∈ Set.Icc (-ε) 0) :
    (∫ s, ψ s * F (t - s) ∂μ) ∈ Set.Icc (F (t + ε)) (F t) := by
  have hψi : Integrable ψ μ := integrable_of_integral_eq_one hψint
  have hε : 0 ≤ ε := by
    obtain ⟨s, hs⟩ := exists_ne_zero_of_integral_ne_zero (hψint ▸ one_ne_zero)
    have := hsupp s hs
    linarith [this.1, this.2]
  have hmass : ∀ c : ℝ, ∫ s, ψ s * c ∂μ = c := by
    intro c
    rw [integral_mul_const, hψint, one_mul]
  have hsample : ∀ s : ℝ, -ε ≤ s → s ≤ 0 → t - s ∈ Set.Icc t (t + ε) := fun s h1 h2 =>
    ⟨by linarith, by linarith⟩
  have hlo : t ∈ Set.Icc t (t + ε) := ⟨le_rfl, by linarith⟩
  have hhi : t + ε ∈ Set.Icc t (t + ε) := ⟨by linarith, le_rfl⟩
  have hbounds (s : ℝ) : ψ s * F (t + ε) ≤ ψ s * F (t - s) ∧
      ψ s * F (t - s) ≤ ψ s * F t := by
    by_cases hs : ψ s = 0
    · simp [hs]
    obtain ⟨hs1, hs2⟩ := hsupp s hs
    exact ⟨mul_le_mul_of_nonneg_left
      (hFanti (hsample s hs1 hs2) hhi (by linarith)) (hψ0 s),
      mul_le_mul_of_nonneg_left (hFanti hlo (hsample s hs1 hs2) (by linarith)) (hψ0 s)⟩
  -- Monotonicity gives measurability on the sampled interval. Cutting off outside it
  -- does not change the weighted integrand, which lies between two integrable functions.
  have hmono : MonotoneOn (fun s => F (t - s)) (Set.Icc (-ε) 0) := by
    intro x hx y hy hxy
    exact hFanti (hsample y hy.1 hy.2) (hsample x hx.1 hx.2) (by linarith)
  have hmeas :=
    (aemeasurable_restrict_of_monotoneOn (μ := μ) measurableSet_Icc hmono).aestronglyMeasurable
  have hprod : AEStronglyMeasurable (fun s => ψ s * F (t - s)) μ := by
    refine (hψi.aestronglyMeasurable.mul
      ((aestronglyMeasurable_indicator_iff measurableSet_Icc).2 hmeas)).congr
        (ae_of_all μ fun s => ?_)
    by_cases hs : ψ s = 0
    · simp [hs]
    · simp only [Pi.mul_apply, Set.indicator_of_mem (hsupp s hs)]
  have hintF := integrable_of_le_of_le hprod (ae_of_all μ fun s => (hbounds s).1)
    (ae_of_all μ fun s => (hbounds s).2) (hψi.mul_const _) (hψi.mul_const _)
  constructor
  · rw [← hmass (F (t + ε))]
    exact integral_mono (hψi.mul_const _) hintF fun s => (hbounds s).1
  · rw [← hmass (F t)]
    exact integral_mono hintF (hψi.mul_const _) fun s => (hbounds s).2

/-- **Averaging against a kernel supported in `[-ε, 0]` samples only `[t, t + ε]`.** If `ψ` is a
probability density with respect to `μ`, nonnegative and vanishing outside `[-ε, 0]` almost
everywhere, and `F` is antitone on `[t, t + ε]`, then the average `∫ s, ψ s * F (t - s) ∂μ` lies
between `F (t + ε)` and `F t`.

Use this to bound a mollification of a monotone function by two of its values. No separate
integrability or measurability hypotheses, and no sign assumption on `ε`, are needed. -/
theorem integral_kernel_mem_Icc_of_antitoneOn {μ : Measure ℝ} {ψ F : ℝ → ℝ} {ε t : ℝ}
    (hFanti : AntitoneOn F (Set.Icc t (t + ε))) (hψ0 : 0 ≤ᵐ[μ] ψ)
    (hψint : ∫ s, ψ s ∂μ = 1)
    (hsupp : ∀ᵐ s ∂μ, ψ s ≠ 0 → s ∈ Set.Icc (-ε) 0) :
    (∫ s, ψ s * F (t - s) ∂μ) ∈ Set.Icc (F (t + ε)) (F t) := by
  -- Cut `ψ` off where a hypothesis fails: this changes it only on a null set.
  set S := {s | 0 ≤ ψ s ∧ (ψ s ≠ 0 → s ∈ Set.Icc (-ε) 0)}
  have hS : ∀ᵐ s ∂μ, s ∈ S := hψ0.and hsupp
  have hψ' : S.indicator ψ =ᵐ[μ] ψ := hS.mono fun s hs ↦ Set.indicator_of_mem hs ψ
  have key := integral_kernel_mem_Icc_of_antitoneOn_of_forall (μ := μ) hFanti
    (Set.indicator_nonneg fun _ (hs : _ ∈ S) ↦ hs.1) ((integral_congr_ae hψ').trans hψint)
    fun s hs ↦ by
      have hsS : s ∈ S := Set.mem_of_indicator_ne_zero hs
      rw [Set.indicator_of_mem hsS] at hs
      exact hsS.2 hs
  rwa [integral_congr_ae (hψ'.mono fun s hs ↦ by rw [hs])] at key

/-- **A Bochner integral over a finite almost-everywhere disjoint union splits as a sum.**

The almost-everywhere counterpart of `MeasureTheory.integral_biUnion_finset`, which asks for
genuinely measurable and genuinely disjoint pieces: here the pieces need only be
`MeasureTheory.NullMeasurableSet` and pairwise `MeasureTheory.AEDisjoint`, which is what
`MeasureTheory.IsFundamentalDomain` supplies for a family of translates of a fundamental domain.

Integrability is asked for once, on the union, rather than on each piece. The two are equivalent
— `MeasureTheory.integrableOn_finset_iUnion` — and the union is the form
`MeasureTheory.integral_iUnion_ae` consumes. -/
theorem integral_biUnion_finset₀ {X E ι : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure X} {f : X → E} (s : Finset ι) {t : ι → Set X}
    (hd : Set.Pairwise (↑s) (AEDisjoint μ on t)) (hm : ∀ i ∈ s, NullMeasurableSet (t i) μ)
    (hf : IntegrableOn f (⋃ i ∈ s, t i) μ) :
    ∫ x in ⋃ i ∈ s, t i, f x ∂μ = ∑ i ∈ s, ∫ x in t i, f x ∂μ := by
  have hcoe : (⋃ i ∈ s, t i) = ⋃ i : (↑s : Set ι), t (i : ι) := by
    simp only [← Finset.mem_coe, Set.biUnion_eq_iUnion]
  rw [hcoe] at hf ⊢
  rw [integral_iUnion_ae (s := fun i : (↑s : Set ι) ↦ t (i : ι))
    (fun i ↦ hm (i : ι) i.property) (hd.subtype _ _) hf]
  exact Finset.tsum_subtype' s fun i ↦ ∫ x in t i, f x ∂μ

open Polynomial in
/-- A measure against which the integrable function `|p|²` has integral zero is carried by the
roots of the nonzero polynomial `p`. -/
theorem measure_compl_roots_eq_zero_of_integral_norm_eval_sq_eq_zero {R : Type*}
    [NormedCommRing R] [IsDomain R] [DecidableEq R] [MeasurableSpace R] {ρ : Measure R} {p : R[X]}
    (hp : p ≠ 0)
    (hint : Integrable (fun w ↦ ‖p.eval w‖ ^ 2) ρ) (h : ∫ w, ‖p.eval w‖ ^ 2 ∂ρ = 0) :
    ρ (↑p.roots.toFinset)ᶜ = 0 := by
  have hae := (integral_eq_zero_iff_of_nonneg (fun w ↦ by positivity) hint).1 h
  refine measure_mono_null (fun w hw ↦ ?_) (ae_iff.1 hae)
  have hw' : p.eval w ≠ 0 := fun h0 ↦ hw (by simp [mem_roots hp, h0])
  simpa using hw'

open Polynomial in
/-- The root counting measure of a polynomial `p` gives integral zero to `|p|²`, for any
measurable structure on the coefficients. -/
theorem _root_.Polynomial.integral_norm_eval_sq_sum_roots_eq_zero {R : Type*} [NormedCommRing R]
    [IsDomain R] [MeasurableSpace R] (p : R[X]) :
    ∫ w, ‖p.eval w‖ ^ 2 ∂(p.roots.map Measure.dirac).sum = 0 :=
  Multiset.integral_sum_map_dirac_eq_zero_of_forall_mem fun r hr ↦ by
    simp [(mem_roots'.1 hr).2.eq_zero]

/-- **Chebyshev's inequality for truncations.** For `k < l`, the level set `{l < g}` in a
set `s` has measure at most `∫_s ((g - k)⁺)² / (l - k)²`, when `((g - k)⁺)²` is
integrable on `s`. -/
theorem measureReal_inter_lt_le_setIntegral_max_sub_sq_div {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {g : X → ℝ} {s : Set X}
    {k l : ℝ} (hkl : k < l) (hint : IntegrableOn (fun x => max (g x - k) 0 ^ 2) s ν) :
    ν.real (s ∩ {x | l < g x}) ≤ (∫ x in s, max (g x - k) 0 ^ 2 ∂ν) / (l - k) ^ 2 := by
  have hlk : 0 < (l - k) ^ 2 := by nlinarith
  rw [le_div_iff₀ hlk, mul_comm]
  refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun x => by positivity) hint ((l - k) ^ 2))
  have hfin : (ν.restrict s) {x | (l - k) ^ 2 ≤ max (g x - k) 0 ^ 2} ≠ ∞ := by
    exact (hint.measure_ge_lt_top hlk).ne
  simp only [measureReal_def]
  refine mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hfin
    ((measure_mono fun x hx => ?_).trans (Measure.le_restrict_apply s _))) hlk.le
  obtain ⟨hxs, hx⟩ := hx
  refine ⟨?_, hxs⟩
  simp only [Set.mem_ofPred_eq] at hx ⊢
  rw [max_eq_left (by linarith)]
  exact pow_le_pow_left₀ (by linarith) (by linarith) 2

/-- If the squared truncation `((g - k)⁺)²` is integrable on `s` with integral zero, then `g ≤ k`
almost everywhere on `s`. -/
theorem ae_le_of_setIntegral_max_sub_sq_eq_zero {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {g : X → ℝ} {s : Set X} {k : ℝ} (hint : IntegrableOn (fun x => max (g x - k) 0 ^ 2) s ν)
    (hzero : ∫ x in s, max (g x - k) 0 ^ 2 ∂ν = 0) : ∀ᵐ x ∂ν.restrict s, g x ≤ k := by
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun x => by positivity) hint).1 hzero
  filter_upwards [hae] with x hx
  have hmax : max (g x - k) 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1 hx
  linarith [le_max_left (g x - k) 0]

/-- **Interpolation of `L^q` between `L^∞` and `Lᵖ`.** If `0 ≤ F`, `w ≥ 0` almost everywhere on
`t`, `w ≤ F` almost everywhere on `s ⊆ t`, `wᵖ` is integrable on `t`, `p ≤ q` and `q ≠ 0`, then
`∫_s w^q ≤ F^{q-p} ∫_t wᵖ`. -/
theorem setIntegral_rpow_le_rpow_mul_setIntegral_rpow {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {w : X → ℝ} {s t : Set X} {F p q : ℝ} (hF : 0 ≤ F) (hst : s ⊆ t)
    (hpq : p ≤ q) (hq : q ≠ 0) (hw0 : ∀ᵐ x ∂ν.restrict t, 0 ≤ w x)
    (hintp : IntegrableOn (fun x => w x ^ p) t ν) (hwF : ∀ᵐ x ∂ν.restrict s, w x ≤ F) :
    ∫ x in s, w x ^ q ∂ν ≤ F ^ (q - p) * ∫ x in t, w x ^ p ∂ν := by
  have hw0s : ∀ᵐ x ∂ν.restrict s, 0 ≤ w x := ae_restrict_of_ae_restrict_of_subset hst hw0
  calc ∫ x in s, w x ^ q ∂ν
      ≤ ∫ x in s, F ^ (q - p) * w x ^ p ∂ν := by
        refine integral_mono_of_nonneg (hw0s.mono fun x hx => Real.rpow_nonneg hx q)
          ((hintp.mono_set hst).const_mul _) ?_
        filter_upwards [hw0s, hwF] with x h0 hx
        have hqp : w x ^ q = w x ^ (q - p) * w x ^ p := by
          rw [← Real.rpow_add' h0 (by simpa using hq), sub_add_cancel]
        rw [hqp]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow h0 hx (by linarith : (0 : ℝ) ≤ q - p))
          (Real.rpow_nonneg h0 p)
    _ = F ^ (q - p) * ∫ x in s, w x ^ p ∂ν := integral_const_mul _ _
    _ ≤ F ^ (q - p) * ∫ x in t, w x ^ p ∂ν := by
        exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hintp
          (hw0.mono fun x hx => Real.rpow_nonneg hx p) hst.eventuallySubset)
          (Real.rpow_nonneg hF _)

/-- A measure against which an integrable, almost everywhere positive function has integral zero
is zero. -/
theorem measure_eq_zero_of_integral_eq_zero_of_ae_pos {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {g : α → ℝ} (hg : ∀ᵐ x ∂ν, 0 < g x) (hgi : Integrable g ν)
    (h0 : ∫ x, g x ∂ν = 0) : ν = 0 := by
  have h1 := (integral_eq_zero_iff_of_nonneg_ae (hg.mono fun x hx => hx.le) hgi).1 h0
  rw [← ae_eq_bot]
  exact Filter.eventually_false_iff_eq_bot.1 ((h1.and hg).mono fun x hx => hx.2.ne' hx.1)

/-- A mean zero random variable with values in `[a, b]` on a nonzero measure space has
`a ≤ 0 ≤ b`. -/
theorem nonpos_nonneg_of_mem_Icc_of_integral_eq_zero {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [NeZero μ] {X : Ω → ℝ}
    {a b : ℝ} (hX : Integrable X μ) (hbound : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc a b)
    (hmean : ∫ ω, X ω ∂μ = 0) : a ≤ 0 ∧ 0 ≤ b := by
  constructor
  · by_contra! ha
    exact NeZero.ne μ (measure_eq_zero_of_integral_eq_zero_of_ae_pos
      (hbound.mono fun ω h => ha.trans_le h.1) hX hmean)
  · by_contra! hb
    exact NeZero.ne μ (measure_eq_zero_of_integral_eq_zero_of_ae_pos
      (g := fun ω => -X ω) (hbound.mono fun ω h => by linarith [h.2]) hX.neg
      (by rw [integral_neg, hmean, neg_zero]))

/-- If `|u - g| ≤ W` almost everywhere for a finite measure `ν`, then
`∫ g² ≤ 2 ∫ u² + 2 W² ν(univ)`, since `g² ≤ 2 u² + 2 (u - g)²`. -/
theorem integral_sq_le_two_mul_integral_sq_add {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {u g : α → ℝ} {W : ℝ} (hu : Integrable (fun x => u x ^ 2) ν)
    (h : ∀ᵐ x ∂ν, |u x - g x| ≤ W) :
    ∫ x, g x ^ 2 ∂ν ≤ 2 * ∫ x, u x ^ 2 ∂ν + 2 * W ^ 2 * ν.real Set.univ := by
  have hrhs : ∫ x, (2 * u x ^ 2 + 2 * W ^ 2) ∂ν =
      2 * ∫ x, u x ^ 2 ∂ν + 2 * W ^ 2 * ν.real Set.univ := by
    rw [integral_add (hu.const_mul 2) (integrable_const _), integral_const_mul, integral_const,
      smul_eq_mul]
    ring
  rw [← hrhs]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    ((hu.const_mul 2).add (integrable_const _)) ?_
  filter_upwards [h] with x hx
  have habs : |u x - g x| ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at habs
  nlinarith [sq_nonneg (u x + (u x - g x))]

/-- If `|u - g| ≤ W` almost everywhere for a finite measure `ν`, then
`√∫ g² ≤ √2 √∫ u² + √2 W √(ν univ)`. -/
theorem sqrt_integral_sq_le_of_ae_abs_sub_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {u g : α → ℝ} {W : ℝ}
    (hu : Integrable (fun x => u x ^ 2) ν) (h : ∀ᵐ x ∂ν, |u x - g x| ≤ W) :
    √(∫ x, g x ^ 2 ∂ν) ≤ √2 * √(∫ x, u x ^ 2 ∂ν) + √2 * W * √(ν.real Set.univ) := by
  rcases lt_or_ge W 0 with hW | hW
  · -- the hypothesis forces `ν = 0`
    have hν : ν = 0 := by
      rw [← ae_eq_bot, ← Filter.eventually_false_iff_eq_bot]
      filter_upwards [h] with x hx using by linarith [abs_nonneg (u x - g x)]
    subst hν
    simp
  calc √(∫ x, g x ^ 2 ∂ν)
      ≤ √(2 * ∫ x, u x ^ 2 ∂ν + 2 * W ^ 2 * ν.real Set.univ) :=
        Real.sqrt_le_sqrt (integral_sq_le_two_mul_integral_sq_add hu h)
    _ ≤ √(2 * ∫ x, u x ^ 2 ∂ν) + √(2 * W ^ 2 * ν.real Set.univ) :=
        Real.sqrt_add_le_add_sqrt _ _
    _ = _ := by
        rw [Real.sqrt_mul zero_le_two, Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two,
          Real.sqrt_sq hW]

end MeasureTheory

/-- Recover `AEStronglyMeasurable f` on `(y, ∞)` from integrability of `(t - y) ^ m • f t`
with respect to any measure `μ : Measure ℝ`. -/
theorem aestronglyMeasurable_of_integrableOn_sub_pow_smul {E : Type*} [SeminormedAddCommGroup E]
    [MulAction ℝ E] [ContinuousSMul ℝ E] {μ : Measure ℝ} {f : ℝ → E} {y : ℝ} {m : ℕ}
    (hf : IntegrableOn (fun t : ℝ ↦ (t - y) ^ m • f t) (Set.Ioi y) μ) :
    AEStronglyMeasurable f (μ.restrict (Set.Ioi y)) :=
  (aestronglyMeasurable_fun_smul_iff₀
    (by fun_prop : Continuous fun t : ℝ ↦ (t - y) ^ m).aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : y < t)
        exact pow_ne_zero _ (sub_pos.mpr ht).ne')).mp hf.aestronglyMeasurable

end TauCeti
