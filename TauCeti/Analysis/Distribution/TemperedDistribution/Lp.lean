/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Function.Holder
public import TauCeti.MeasureTheory.Function.Lp.BoundedContinuous
public import TauCeti.MeasureTheory.Function.Lp.One
public import TauCeti.MeasureTheory.Measure.TemperateGrowth
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.Distribution.SchwartzSpace.Lp
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.SpecificLimits.DyadicSum
import TauCeti.MeasureTheory.Function.Holder

/-!
# `Lᵖ` functions as tempered distributions

An `Lᵖ` function `u` defines the tempered distribution `φ ↦ ∫ φ • u`
(`MeasureTheory.Lp.toTemperedDistribution`). This file records facts about that embedding which
are needed to read off a pointwise representative from an identity of tempered distributions,
and a criterion for an operator into tempered distributions to take values in `Lᵖ`.

* An `Lᵖ` function is determined almost everywhere by its pairings with Schwartz functions,
  even when it is compared with a locally integrable function that need not lie in the same
  `Lᵖ` space. Mathlib's `MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot` is the case of
  two functions in one `Lᵖ` space.
  For `1 < p ≤ ∞` countably many Schwartz functions suffice, since the conjugate space `L^q`,
  `q < ∞`, is separable, so the comparison can be made at almost every value of a parameter.
* The distributional Fourier transform and inverse Fourier transform of an integrable function
  `v` are the bounded continuous functions `𝓕 v` and `𝓕⁻ v`, given by the absolutely convergent
  Fourier integrals. This is the multiplication formula `∫ (𝓕⁻ φ) • v = ∫ φ • 𝓕⁻ v`, and its
  analogue for `𝓕`, of `VectorFourier.integral_bilin_fourierIntegral_eq_flip`, read through the
  definition `𝓕⁻ T (φ) = T (𝓕⁻ φ)` of the inverse Fourier transform on `𝓢'`.

Together they turn the statement "the Fourier transform of `u ∈ Lᵖ` is an `L¹` function `v`" into
the continuous representative `𝓕⁻ v` of `u` (`MeasureTheory.Lp.ae_eq_fourierInv_of_fourier_eq`);
this is how the Sobolev embedding `H^s(ℝⁿ) ⊆ C₀(ℝⁿ)`, `s > n / 2`, is derived from
`TemperedDistribution.MemSobolev.fourier_memL1`. Multiplying the tempered distribution of an `Lᵖ`
function by a function of temperate growth multiplies the function pointwise
(`MeasureTheory.Lp.smulLeftCLM_toTemperedDistribution_apply`).

* A continuous linear map `T : Lᵖ → 𝓢'`, `p < ∞`, that is given on Schwartz functions by an
  operator bounded in the `Lᵖ` norm takes values in `Lᵖ`, with the same bound. Schwartz functions
  are dense in `Lᵖ`, so the bounded operator extends, and the extension agrees with `T` because
  `𝓢'` is Hausdorff. This is how `Lᵖ` bounds for Fourier multipliers and multiplication operators,
  proved on Schwartz functions, pass to all of `Lᵖ` or of a Sobolev space.

## Main declarations

* `MeasureTheory.Lp.toTemperedDistribution_add`, `MeasureTheory.Lp.toTemperedDistribution_smul`
  and their companions: the embedding `Lᵖ → 𝓢'` is linear, stated on the coercion.
* `MeasureTheory.MemLp.toTemperedDistribution_toLp`: the `Lᵖ` class of a function of temperate
  growth is its tempered distribution `Function.HasTemperateGrowth.toTemperedDistribution`.
* `MeasureTheory.Lp.toTemperedDistribution_one`: the constant one of `L^∞` is integration
  against `μ`.
* `MeasureTheory.Lp.toTemperedDistribution_apply_eq_integral_inner`: for complex `u`, the pairing
  `∫ φ • u` is `∫ ⟪conj φ, u⟫` in the inner product of `ℂ`.
* `MeasureTheory.Lp.toTemperedDistribution_apply_eq_inner`: for `u ∈ L²`, the pairing `∫ φ • u`
  is the `L²` inner product `⟪conj φ, u⟫`.
* `SchwartzMap.inner_toLp_postcompCLM_toSpanSingleton`: the `L²` inner product of `x ↦ ψ x • v` with
  `g` is the inner product of `v` with the value of the distribution `g` at `conj ψ`.
* `MeasureTheory.Lp.toTemperedDistribution_injective`: an `Lᵖ` function is determined by its
  tempered distribution.
* `MeasureTheory.Lp.exists_seq_forall_eq_zero_of_forall_toTemperedDistribution_apply_eq_zero`:
  for `1 < p ≤ ∞`, countably many Schwartz functions suffice, and
  `MeasureTheory.Lp.ae_eq_of_forall_ae_toTemperedDistribution_apply_eq`: a family of `Lᵖ`
  functions depending on a parameter is determined almost everywhere by its pairings, each known
  for almost every value of the parameter.
* `MeasureTheory.Lp.norm_toTemperedDistribution_apply_le`: Hölder's inequality
  `‖∫ φ • u‖ ≤ ‖u‖_p ‖φ‖_q` for the pairing with a Schwartz function, `q` the conjugate exponent.
* `MeasureTheory.Lp.tendsto_toTemperedDistribution_of_tendsto_eLpNorm_sub`: functions `uᵢ ∈ Lᵖ`
  with `‖U - uᵢ‖_r → 0` for some `U ∈ Lʳ`, where `r` may differ from `p`, converge to `U` in the
  tempered distributions.
* `exists_ae_eq_toTemperedDistribution_and_eLpNorm_le_comp_measurePreserving`, in the
  `MeasureTheory.Lp` namespace: if the distributions `T b` are `Lᵖ` functions for almost every `b`,
  with a mixed-norm bound, then so are the `T (g a)` for a measure-preserving `g`, for instance a
  reflection or translation of time.
* `MeasureTheory.Lp.toTemperedDistribution_eq_toTemperedDistribution_iff`,
  `MeasureTheory.Lp.toTemperedDistribution_add_toTemperedDistribution_eq_iff`: functions in `Lᵖ`
  spaces for different exponents have the same tempered distribution, or tempered distributions
  adding up, exactly when the same holds almost everywhere.
* `MeasureTheory.Lp.exists_toTemperedDistribution_eq_and_norm_le_of_subsingleton`: on a
  subsingleton space every `Lᵖ` function is an `L^∞` function, with a bound on the norm.
* `MeasureTheory.Lp.toTemperedDistribution_smul_eq_smul_of_ae_eq`: products of almost everywhere
  equal factors have the same tempered distribution, for any two Hölder triples of exponents.
* `MeasureTheory.Lp.ae_eq_of_toTemperedDistribution_apply_eq`: an `Lᵖ` function whose pairings
  with Schwartz functions agree with those of a locally integrable `g` is almost everywhere
  equal to `g`.
* `MeasureTheory.Lp.toTemperedDistribution_compLp_apply`: applying a continuous linear map to the
  values of an `Lᵖ` function applies it to its tempered distribution.
* `MeasureTheory.Lp.toTemperedDistribution_ofRealCLM_compLp_apply`: the complex tempered
  distribution of a real `Lᵖ` function `u` is integration against `u`.
* `MeasureTheory.Lp.toTemperedDistribution_ofRealCLM_compLp_apply_postcompCLM`: on a real
  Schwartz function it is a real integral.
* `SchwartzMap.toTemperedDistributionCLM_postcompCLM_apply`: the same for the values of a
  Schwartz function.
* `MeasureTheory.Lp.fourier_toTemperedDistribution_apply`: the Fourier transform of the tempered
  distribution of an `Lᵖ` function `v` with an integrable representative `f` pairs with `φ` as
  `∫ φ • 𝓕 f`.
* `MeasureTheory.Lp.fourierInv_toTemperedDistribution_apply`: the same for the inverse Fourier
  transform, which pairs with `φ` as `∫ φ • 𝓕⁻ f`.
* `MeasureTheory.Lp.ae_eq_fourierInv_of_fourier_eq`: an `Lᵖ` function whose Fourier transform is
  an `L¹` function `v` agrees almost everywhere with `𝓕⁻ v`.
* `MeasureTheory.Lp.eq_fourierInv_of_ae_eq`: every continuous representative of such a function
  is `𝓕⁻ v`.
* `MeasureTheory.Lp.toTemperedDistribution_eq_fourierInv`: conversely, the tempered distribution of
  an `Lᵖ` function that agrees almost everywhere with `𝓕⁻ h`, `h` integrable, is the inverse
  Fourier transform of that of `h`.
* `MeasureTheory.Lp.fourierMultiplierCLM_apply_of_ae_eq_fourierInv`: a Fourier multiplier with
  symbol `σ`, applied to such a function, pairs with `φ` as `∫ (σ * 𝓕⁻ φ) • h`.
* `MeasureTheory.Lp.smulLeftCLM_toTemperedDistribution_apply`: the product of the tempered
  distribution of an `Lᵖ` function `u` with a function `g` of temperate growth pairs with `φ` as
  `∫ φ • (g • u)`.
* `MeasureTheory.Lp.exists_smulLeftCLM_toTemperedDistribution_eq_and_norm_le`: the product with
  a function `g` bounded by `G` almost everywhere is an `Lᵖ` function of norm at most `G ‖u‖_p`.
* `MeasureTheory.Lp.toTemperedDistribution_eq_smulLeftCLM_iff`: an `Lᵖ` function `w` is the
  product of the tempered distribution of `u` with a function `g` of temperate growth exactly
  when `w = g • u` almost everywhere, even for unbounded `g`.
* `ContinuousLinearMap.exists_apply_eq_toTemperedDistribution_and_norm_le`: an operator
  `Lᵖ → 𝓢'` bounded on Schwartz functions takes values in `Lᵖ`.
* `BoundedContinuousFunction.toTemperedDistribution_toLpTop_injective`: for a measure positive on
  open sets, a bounded continuous function is determined by its tempered distribution, which is
  integration against it (`BoundedContinuousFunction.toTemperedDistribution_toLpTop_apply`).
* `TemperedDistribution.exists_eq_smul_and_norm_le_of_exists_eq_and_mul_norm_le`: a comparison of
  the weighted norms of two families of `Lᵖ` functions, given as tempered distributions, is a
  comparison of the norms of the weighted families.
* `TemperedDistribution.exists_eq_and_two_rpow_mul_norm_le_of_eq_sum_Ico`: maps `Tⱼ`, `j ∈ ℤ`,
  bounded on `Lᵖ` with norm at most `C 2^{jt}`, applied to a tempered distribution `u` with
  `Tⱼ u = ∑_{j - L ≤ k < j + L} Tⱼ fₖ` for `Lᵖ` functions `fₖ`, give `Lᵖ` functions whose weighted
  norms are bounded by window sums of those of the `fₖ`.
* `lp.ext_toTemperedDistribution` and `lp.toTemperedDistributionPi`: an element of `ℓ^q(ι, Lᵖ)` is
  determined by the tempered distributions of its entries, which form an injective linear map
  into sequences of tempered distributions.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., §2.3 (functions as tempered distributions
  and the Fourier transform on `𝓢'`).
-/

public section

noncomputable section

namespace MeasureTheory.Lp

open SchwartzMap
open scoped ContDiff FourierTransform

variable {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

section Linear

variable [NormedSpace ℝ E] {μ : Measure E} [μ.HasTemperateGrowth] {p : ENNReal} [Fact (1 ≤ p)]

@[simp]
theorem toTemperedDistribution_zero : ((0 : Lp F p μ) : 𝓢'(E, F)) = 0 :=
  map_zero (toTemperedDistributionCLM F μ p)

@[simp]
theorem toTemperedDistribution_add (f g : Lp F p μ) :
    ((f + g : Lp F p μ) : 𝓢'(E, F)) = (f : 𝓢'(E, F)) + (g : 𝓢'(E, F)) :=
  map_add (toTemperedDistributionCLM F μ p) f g

@[simp]
theorem toTemperedDistribution_neg (f : Lp F p μ) :
    ((-f : Lp F p μ) : 𝓢'(E, F)) = -(f : 𝓢'(E, F)) :=
  map_neg (toTemperedDistributionCLM F μ p) f

@[simp]
theorem toTemperedDistribution_sub (f g : Lp F p μ) :
    ((f - g : Lp F p μ) : 𝓢'(E, F)) = (f : 𝓢'(E, F)) - (g : 𝓢'(E, F)) :=
  map_sub (toTemperedDistributionCLM F μ p) f g

@[simp]
theorem toTemperedDistribution_smul (c : ℂ) (f : Lp F p μ) :
    ((c • f : Lp F p μ) : 𝓢'(E, F)) = c • (f : 𝓢'(E, F)) :=
  map_smul (toTemperedDistributionCLM F μ p) c f

@[simp]
theorem toTemperedDistribution_sum {ι : Type*} (t : Finset ι) (f : ι → Lp F p μ) :
    ((∑ i ∈ t, f i : Lp F p μ) : 𝓢'(E, F)) = ∑ i ∈ t, (f i : 𝓢'(E, F)) :=
  map_sum (toTemperedDistributionCLM F μ p) f t

open scoped InnerProductSpace in
/-- The tempered distribution of a complex `Lᵖ` function `u` applied to a Schwartz function `φ` is
the pairing `∫ ⟪conj φ(x), u(x)⟫ dμ` in the inner product of `ℂ`. -/
theorem toTemperedDistribution_apply_eq_integral_inner (u : Lp ℂ p μ) (φ : 𝓢(E, ℂ)) :
    (u : 𝓢'(E, ℂ)) φ = ∫ x, ⟪conjCLM φ x, u x⟫_ℂ ∂μ := by
  rw [Lp.toTemperedDistribution_apply]
  congr 1 with x
  rw [conjCLM_apply, RCLike.inner_apply', RCLike.conj_conj, smul_eq_mul]

open scoped InnerProductSpace in
/-- The tempered distribution of a complex `L²` function `u` applied to a Schwartz function `φ` is
the `L²` inner product `⟪conj φ, u⟫` of `u` with the conjugate of `φ`. -/
theorem toTemperedDistribution_apply_eq_inner (u : Lp ℂ 2 μ) (φ : 𝓢(E, ℂ)) :
    (u : 𝓢'(E, ℂ)) φ = ⟪(conjCLM φ).toLp 2 μ, u⟫_ℂ := by
  rw [toTemperedDistribution_apply_eq_integral_inner, SchwartzMap.integral_inner_eq_inner_toLp]

open scoped InnerProductSpace in
/-- The `L²` inner product of the Schwartz function `x ↦ ψ x • v` with `g ∈ L²` is the inner product
of `v` with the value of the distribution `g` at `conj ψ`. -/
theorem _root_.SchwartzMap.inner_toLp_postcompCLM_toSpanSingleton {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SecondCountableTopology E]
    {μ : Measure E} [μ.HasTemperateGrowth] (ψ : 𝓢(E, ℂ)) (v : H) (g : Lp H 2 μ) :
    ⟪(ψ.postcompCLM (.toSpanSingleton ℂ v)).toLp 2 μ, g⟫_ℂ =
      ⟪v, (g : 𝓢'(E, H)) (conjCLM ψ)⟫_ℂ := by
  have hint : Integrable (fun x ↦ conjCLM ψ x • g x) μ :=
    memLp_one_iff_integrable.1 (((conjCLM ψ).memLp 2 two_ne_zero μ).smul (Lp.memLp g))
  rw [Lp.toTemperedDistribution_apply, ← integral_inner hint, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(ψ.postcompCLM (.toSpanSingleton ℂ v)).coeFn_toLp two_ne_zero μ] with x hx
  rw [hx]
  simp [inner_smul_left, inner_smul_right, conjCLM_apply]

/-- The `Lᵖ` class of a function `f` is, as a tempered distribution, integration against `f`. -/
@[simp high]
theorem _root_.MeasureTheory.MemLp.toTemperedDistribution_toLp_apply {f : E → F}
    (hf : MemLp f p μ) (φ : 𝓢(E, ℂ)) :
    ((hf.toLp f : Lp F p μ) : 𝓢'(E, F)) φ = ∫ x, φ x • f x ∂μ := by
  rw [Lp.toTemperedDistribution_apply]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun x hx ↦ by simp only [hx])

/-- The `Lᵖ` class of a function `f` of temperate growth is, as a tempered distribution,
integration against `f`. -/
theorem _root_.MeasureTheory.MemLp.toTemperedDistribution_toLp [SecondCountableTopology E]
    {f : E → F} (hmem : MemLp f p μ) (hf : f.HasTemperateGrowth) :
    ((hmem.toLp f : Lp F p μ) : 𝓢'(E, F)) = hf.toTemperedDistribution μ := by
  ext g
  exact hmem.toTemperedDistribution_toLp_apply g

/-- As a tempered distribution, the `Lᵖ` class of the indicator function of a set `s` is integration
against the restriction of `μ` to `s`. -/
theorem _root_.MeasureTheory.MemLp.toTemperedDistribution_toLp_indicator_one
    [SecondCountableTopology E] {s : Set E} (hs : MemLp (s.indicator fun _ ↦ (1 : ℂ)) p μ) :
    ((hs.toLp _ : Lp ℂ p μ) : 𝓢'(E, ℂ)) = (μ.restrict s).toTemperedDistribution := by
  have hs' : NullMeasurableSet s μ :=
    (aemeasurable_indicator_const_iff (1 : ℂ)).1 hs.aestronglyMeasurable.aemeasurable
  ext φ
  simp only [hs.toTemperedDistribution_toLp_apply, Measure.toTemperedDistribution_apply,
    ← integral_indicator₀ hs']
  congr 1 with x
  by_cases hx : x ∈ s <;> simp [hx]

/-- As a tempered distribution, the constant one of `L^∞` is integration against `μ`. -/
@[simp]
theorem toTemperedDistribution_one [SecondCountableTopology E] :
    ((1 : Lp ℂ ⊤ μ) : 𝓢'(E, ℂ)) = μ.toTemperedDistribution := by
  rw [one_def, MemLp.toTemperedDistribution_toLp _ (Function.HasTemperateGrowth.const 1)]
  ext g
  simp

end Linear

section NormedSpace

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- An `Lᵖ` function is almost everywhere equal to any locally integrable function with the same
pairings against Schwartz functions. The two functions need not lie in the same `Lᵖ` space. -/
theorem ae_eq_of_toTemperedDistribution_apply_eq {μ : Measure E} [μ.HasTemperateGrowth]
    {p : ENNReal} [hp : Fact (1 ≤ p)] (u : Lp F p μ) {g : E → F}
    (hg : LocallyIntegrable g μ)
    (h : ∀ φ : 𝓢(E, ℂ), (u : 𝓢'(E, F)) φ = ∫ x, φ x • g x ∂μ) :
    u =ᵐ[μ] g := by
  have := Measure.HasTemperateGrowth.isFiniteMeasureOnCompacts μ
  refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp u).locallyIntegrable hp.out) hg
    fun ψ hψ hψc => ?_
  -- A smooth compactly supported real function is a complex Schwartz function.
  have hψ₁ : HasCompactSupport (Complex.ofRealCLM ∘ ψ) := hψc.comp_left rfl
  have hψ₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ ψ) := by fun_prop
  simpa [Lp.toTemperedDistribution_apply] using h (hψ₁.toSchwartzMap hψ₂)

/-- An `Lᵖ` function is determined by its tempered distribution. -/
theorem toTemperedDistribution_injective {μ : Measure E} [μ.HasTemperateGrowth] {p : ENNReal}
    [Fact (1 ≤ p)] : Function.Injective fun f : Lp F p μ ↦ (f : 𝓢'(E, F)) := fun f g h ↦ by
  have := Measure.HasTemperateGrowth.isFiniteMeasureOnCompacts μ
  refine LinearMap.ker_eq_bot.1 ker_toTemperedDistributionCLM_eq_bot ?_
  simpa only [ContinuousLinearMap.coe_coe, toTemperedDistributionCLM_apply] using h

omit [FiniteDimensional ℝ E] [CompleteSpace F] in
/-- The pairing of a Schwartz function with an `Lᵖ` function is an absolutely convergent
integral. -/
theorem integrable_schwartzMap_smul {μ : Measure E} [μ.HasTemperateGrowth] {p : ENNReal}
    [hp : Fact (1 ≤ p)] (φ : 𝓢(E, ℂ)) (u : Lp F p μ) : Integrable (fun x ↦ φ x • u x) μ :=
  have : (1 - p⁻¹)⁻¹.HolderConjugate p := (ENNReal.HolderConjugate.inv_one_sub_inv' hp.out).symm
  memLp_one_iff_integrable.1
    ((φ.memLp (1 - p⁻¹)⁻¹ (ENNReal.HolderConjugate.ne_zero _ p) μ).smul (Lp.memLp u))

omit [FiniteDimensional ℝ E] in
/-- **Hölder's inequality for the pairing of an `Lᵖ` function with a Schwartz function.** For a
Hölder conjugate exponent `q` of `p`, `‖∫ φ • u‖ ≤ ‖u‖_p ‖φ‖_q`. -/
theorem norm_toTemperedDistribution_apply_le {μ : Measure E} [μ.HasTemperateGrowth]
    {p q : ENNReal} [Fact (1 ≤ p)] (hpq : q.HolderConjugate p) (u : Lp F p μ) (φ : 𝓢(E, ℂ)) :
    ‖(u : 𝓢'(E, F)) φ‖ ≤ ‖u‖ * ‖φ.toLp q μ‖ := by
  rw [Lp.toTemperedDistribution_apply, mul_comm, SchwartzMap.norm_toLp, Lp.norm_def,
    ← ENNReal.toReal_mul, ← toReal_eNorm]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top
    (φ.memLp q (ENNReal.HolderConjugate.ne_zero q p) μ).eLpNorm_ne_top
    (Lp.memLp _).eLpNorm_ne_top) (TauCeti.enorm_integral_smul_le (p := q) (q := p))

omit [FiniteDimensional ℝ E] in
open Filter Topology in
/-- **Limits in `Lʳ` of functions of `Lᵖ` are limits of distributions.** If `uᵢ ∈ Lᵖ` and `U ∈ Lʳ`
with `‖U - uᵢ‖_r → 0`, then `uᵢ → U` in the tempered distributions, by Hölder's inequality. -/
theorem tendsto_toTemperedDistribution_of_tendsto_eLpNorm_sub {μ : Measure E}
    [μ.HasTemperateGrowth] {ι : Type*} {l : Filter ι} {p r : ENNReal} [Fact (1 ≤ p)]
    [Fact (1 ≤ r)] {u : ι → Lp F p μ} {U : Lp F r μ}
    (h : Tendsto (fun i ↦ eLpNorm (⇑U - ⇑(u i)) r μ) l (𝓝 0)) :
    Tendsto (fun i ↦ (u i : 𝓢'(E, F))) l (𝓝 (U : 𝓢'(E, F))) := by
  refine PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.2 fun ψ ↦ ?_
  have := (ENNReal.HolderConjugate.conjExponent (Fact.out : (1 : ENNReal) ≤ r)).symm
  have hψ := ψ.memLp (ENNReal.conjExponent r) (ENNReal.HolderConjugate.ne_zero _ r) μ
  have hlim := ENNReal.Tendsto.const_mul h (.inr hψ.eLpNorm_ne_top)
  rw [mul_zero] at hlim
  rw [tendsto_iff_edist_tendsto_0]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
    fun i ↦ ?_
  rw [edist_comm, eDist_eq_eNorm_sub, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply, ← integral_sub (Lp.integrable_schwartzMap_smul ψ U)
      (Lp.integrable_schwartzMap_smul ψ (u i))]
  simp_rw [← smul_sub]
  exact TauCeti.enorm_integral_smul_le (p := ENNReal.conjExponent r) (q := r)

/-- Two functions of `Lᵖ` and of `L^q`, for possibly different exponents, have the same tempered
distribution exactly when they agree almost everywhere. -/
theorem toTemperedDistribution_eq_toTemperedDistribution_iff {μ : Measure E}
    [μ.HasTemperateGrowth] {p q : ENNReal} [Fact (1 ≤ p)] [hq : Fact (1 ≤ q)] {u : Lp F p μ}
    {v : Lp F q μ} : (u : 𝓢'(E, F)) = (v : 𝓢'(E, F)) ↔ u =ᵐ[μ] v := by
  have := Measure.HasTemperateGrowth.isFiniteMeasureOnCompacts μ
  refine ⟨fun h ↦ ae_eq_of_toTemperedDistribution_apply_eq u
    ((Lp.memLp v).locallyIntegrable hq.out) fun φ ↦ by rw [h, toTemperedDistribution_apply],
    fun h ↦ ?_⟩
  ext φ
  simp only [toTemperedDistribution_apply]
  exact integral_congr_ae (h.mono fun x hx ↦ congrArg (φ x • ·) hx)

/-- On a subsingleton space every `Lᵖ` function is a constant `L^∞` function `g ≡ u 0`, with
`‖g‖_∞ ≤ C ‖u‖_p` for a nonnegative constant `C` independent of `u`. -/
theorem exists_toTemperedDistribution_eq_and_norm_le_of_subsingleton [Subsingleton E]
    {μ : Measure E} [μ.HasTemperateGrowth] {p : ENNReal} [hp : Fact (1 ≤ p)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Lp F p μ, ∃ g : Lp F ⊤ μ, (f : 𝓢'(E, F)) = g ∧ ‖g‖ ≤ C * ‖f‖ := by
  have := Measure.HasTemperateGrowth.isFiniteMeasureOnCompacts μ
  have : CompactSpace E := Finite.compactSpace
  refine ⟨(μ Set.univ ^ (1 / p.toReal)).toReal⁻¹, inv_nonneg.2 ENNReal.toReal_nonneg,
    fun f ↦ ?_⟩
  have hmem : MemLp (f : E → F) ⊤ μ :=
    memLp_top_of_bound (Lp.aestronglyMeasurable f) ‖(f : E → F) 0‖
      (ae_of_all _ fun x ↦ by rw [Subsingleton.elim x 0])
  refine ⟨hmem.toLp _, toTemperedDistribution_eq_toTemperedDistribution_iff.2
    hmem.coeFn_toLp.symm, ?_⟩
  rcases eq_zero_or_neZero μ with rfl | hμ
  · simp [Lp.norm_def]
  have hm : 0 < (μ Set.univ ^ (1 / p.toReal)).toReal := ENNReal.toReal_pos
    (ENNReal.rpow_pos (Measure.measure_univ_pos.2 hμ.out) (measure_ne_top _ _)).ne'
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _))
  have hf : (f : E → F) = fun _ ↦ f 0 := funext fun x ↦ by rw [Subsingleton.elim x 0]
  -- Both norms are multiples of the constant value `‖f 0‖`.
  have hfn : ‖f‖ = (μ Set.univ ^ (1 / p.toReal)).toReal * ‖(f : E → F) 0‖ := by
    rw [Lp.norm_def, hf]
    simp [eLpNorm_const _ (zero_lt_one.trans_le hp.out).ne' hμ.out, mul_comm]
  have hgn : ‖hmem.toLp _‖ = ‖(f : E → F) 0‖ := by
    rw [Lp.norm_toLp, hf]
    simp [eLpNormEssSup_const _ hμ.out]
  rw [hfn, hgn, inv_mul_cancel_left₀ hm.ne']

/-- Products of `Lᵖ` functions whose factors agree almost everywhere define the same tempered
distribution, also when the factors and the products lie in different Lebesgue spaces. -/
theorem toTemperedDistribution_smul_eq_smul_of_ae_eq {μ : Measure E} [μ.HasTemperateGrowth]
    {p q r p' q' r' : ENNReal} [p.HolderTriple q r] [p'.HolderTriple q' r'] [Fact (1 ≤ r)]
    [Fact (1 ≤ r')] {f : Lp ℂ p μ} {g : Lp F q μ} {f' : Lp ℂ p' μ} {g' : Lp F q' μ}
    (hf : f =ᵐ[μ] f') (hg : g =ᵐ[μ] g') :
    ((f • g : Lp F r μ) : 𝓢'(E, F)) = ((f' • g' : Lp F r' μ) : 𝓢'(E, F)) :=
  toTemperedDistribution_eq_toTemperedDistribution_iff.2 (smul_ae_eq_smul_of_ae_eq hf hg)

/-- For functions `u ∈ Lᵖ`, `v ∈ L^q` and `w ∈ L^r`, possibly for three different exponents, the
tempered distributions satisfy `u + v = w` exactly when `u + v = w` almost everywhere. -/
theorem toTemperedDistribution_add_toTemperedDistribution_eq_iff {μ : Measure E}
    [μ.HasTemperateGrowth] {p q r : ENNReal} [hp : Fact (1 ≤ p)] [hq : Fact (1 ≤ q)]
    [Fact (1 ≤ r)] {u : Lp F p μ} {v : Lp F q μ} {w : Lp F r μ} :
    (u : 𝓢'(E, F)) + (v : 𝓢'(E, F)) = (w : 𝓢'(E, F)) ↔ ⇑u + ⇑v =ᵐ[μ] w := by
  have := Measure.HasTemperateGrowth.isFiniteMeasureOnCompacts μ
  have hpair (φ : 𝓢(E, ℂ)) :
      ((u : 𝓢'(E, F)) + (v : 𝓢'(E, F))) φ = ∫ x, φ x • (⇑u + ⇑v) x ∂μ := by
    simp only [add_apply, toTemperedDistribution_apply, Pi.add_apply,
      smul_add, integral_add (integrable_schwartzMap_smul φ u) (integrable_schwartzMap_smul φ v)]
  refine ⟨fun h ↦ (ae_eq_of_toTemperedDistribution_apply_eq w
    (((Lp.memLp u).locallyIntegrable hp.out).add ((Lp.memLp v).locallyIntegrable hq.out))
    fun φ ↦ by rw [← h, hpair]).symm, fun h ↦ ?_⟩
  ext φ
  rw [hpair, toTemperedDistribution_apply]
  exact integral_congr_ae (h.mono fun x hx ↦ congrArg (φ x • ·) hx)

/-- **Countably many Schwartz functions determine an `Lᵖ` function**, for `1 < p ≤ ∞`: some
sequence `φₙ` of Schwartz functions has the property that every `u ∈ Lᵖ` whose pairings
`∫ φₙ • u` all vanish is zero. -/
theorem exists_seq_forall_eq_zero_of_forall_toTemperedDistribution_apply_eq_zero
    {μ : Measure E} [μ.HasTemperateGrowth] {p : ENNReal} [hp : Fact (1 ≤ p)] (hp1 : p ≠ 1) :
    ∃ φ : ℕ → 𝓢(E, ℂ), ∀ u : Lp F p μ, (∀ n, (u : 𝓢'(E, F)) (φ n) = 0) → u = 0 := by
  have := Measure.HasTemperateGrowth.isFiniteMeasureOnCompacts μ
  -- The conjugate exponent `q` is finite, so `L^q(μ)` is separable.
  set q : ENNReal := (1 - p⁻¹)⁻¹
  have hpq : q.HolderConjugate p := (ENNReal.HolderConjugate.inv_one_sub_inv' hp.out).symm
  have : Fact (1 ≤ q) := ⟨hpq.one_le⟩
  have : Fact (q ≠ ⊤) := ⟨by
    simp only [q, ne_eq, ENNReal.inv_eq_top, tsub_eq_zero_iff_le, ENNReal.one_le_inv]
    exact fun h ↦ hp1 (le_antisymm h hp.out)⟩
  -- A sequence of Schwartz functions dense among all of them in `L^q`.
  set S : Set (Lp ℂ q μ) := Set.range fun φ : 𝓢(E, ℂ) ↦ φ.toLp q μ
  have : TopologicalSpace.SeparableSpace S :=
    (TopologicalSpace.IsSeparable.of_separableSpace S).separableSpace
  have : Nonempty S := ⟨⟨_, Set.mem_range_self 0⟩⟩
  obtain ⟨x, hx⟩ := TopologicalSpace.exists_dense_seq S
  choose φ hφ using fun n ↦ (x n).property
  refine ⟨φ, fun u hu ↦ toTemperedDistribution_injective (μ := μ) ?_⟩
  ext ψ
  simp only [toTemperedDistribution_zero, zero_apply]
  -- `‖∫ ψ • u‖ ≤ ‖u‖_p ‖ψ - φₙ‖_q` for every `n`, and the right side is as small as we like.
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  obtain ⟨n, hn⟩ := Metric.denseRange_iff.1 hx ⟨ψ.toLp q μ, ψ, rfl⟩ (ε / (‖u‖ + 1))
    (by positivity)
  have hsub : (ψ - φ n).toLp q μ = ψ.toLp q μ - (φ n).toLp q μ := by
    simpa using map_sub (toLpCLM ℂ ℂ q μ) ψ (φ n)
  have h := norm_toTemperedDistribution_apply_le hpq u (ψ - φ n)
  rw [map_sub, hu n, sub_zero, hsub] at h
  rw [Subtype.dist_eq, ← hφ n, dist_eq_norm] at hn
  calc ‖(u : 𝓢'(E, F)) ψ‖ ≤ ‖u‖ * (ε / (‖u‖ + 1)) :=
        h.trans (by gcongr; rw [norm_sub_rev]; simpa [sub_eq_neg_add] using hn.le)
    _ ≤ 0 + ε := by
      rw [zero_add, mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg u]

/-- **Families of `Lᵖ` functions are determined almost everywhere by their pairings**, for
`1 < p ≤ ∞`: if for every Schwartz function `φ` the pairings `∫ φ • u(a)` and `∫ φ • v(a)` agree
for almost every value `a` of the parameter, then `u(a) = v(a)` for almost every `a`. The
exceptional set may depend on `φ`; countably many `φ` suffice
(`MeasureTheory.Lp.exists_seq_forall_eq_zero_of_forall_toTemperedDistribution_apply_eq_zero`).
-/
theorem ae_eq_of_forall_ae_toTemperedDistribution_apply_eq {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {μ : Measure E} [μ.HasTemperateGrowth] {p : ENNReal} [Fact (1 ≤ p)]
    (hp1 : p ≠ 1) {u v : α → Lp F p μ}
    (h : ∀ φ : 𝓢(E, ℂ), ∀ᵐ a ∂ν, (u a : 𝓢'(E, F)) φ = (v a : 𝓢'(E, F)) φ) : u =ᵐ[ν] v := by
  obtain ⟨φ, hφ⟩ :=
    exists_seq_forall_eq_zero_of_forall_toTemperedDistribution_apply_eq_zero (F := F) (μ := μ) hp1
  filter_upwards [ae_all_iff.2 fun n ↦ h (φ n)] with a ha
  exact sub_eq_zero.1 (hφ _ fun n ↦ by rw [toTemperedDistribution_sub, sub_apply, ha n, sub_self])

omit [FiniteDimensional ℝ E] in
/-- **Mixed-norm bounds under a measure-preserving change of parameter.** Let `T b`, `b ∈ β`, be
tempered distributions which for almost every `b` are functions `U b ∈ Lᵖ`, with
`‖U‖_{L^q_b L^p_x} ≤ B`. If `g : α → β` preserves measure, the distributions `T (g a)` have the same
property, with the same bound. For `g t = -t` on `ℝ` this turns a bound for an evolution forward in
time into one for the backward evolution. -/
theorem exists_ae_eq_toTemperedDistribution_and_eLpNorm_le_comp_measurePreserving
    {μ : Measure E} [μ.HasTemperateGrowth] {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure α} {ν' : Measure β} {p q B : ENNReal} [Fact (1 ≤ p)] {T : β → 𝓢'(E, F)}
    (h : ∃ U : β → Lp F p μ,
      (∀ᵐ b ∂ν', T b = U b) ∧ eLpNorm (fun b ↦ ‖U b‖ₑ) q ν' ≤ B)
    {g : α → β} (hg : MeasurePreserving g ν ν') :
    ∃ U : α → Lp F p μ,
      (∀ᵐ a ∂ν, T (g a) = U a) ∧ eLpNorm (fun a ↦ ‖U a‖ₑ) q ν ≤ B := by
  obtain ⟨U, hU, hle⟩ := h
  refine ⟨fun a ↦ U (g a), hg.quasiMeasurePreserving.ae hU, ?_⟩
  by_cases hm : AEStronglyMeasurable (fun b ↦ ‖U b‖ₑ) ν'
  · exact (eLpNorm_comp_measurePreserving hm hg).trans_le hle
  · exact le_top.trans ((eLpNorm_of_not_aestronglyMeasurable hm).symm.trans_le hle)

omit [FiniteDimensional ℝ E] in
/-- Multiplying the tempered distribution of an `Lᵖ` function `u` by a function `g` of temperate
growth gives the distribution `φ ↦ ∫ φ • (g • u)`. -/
theorem smulLeftCLM_toTemperedDistribution_apply {μ : Measure E} [μ.HasTemperateGrowth]
    {p : ENNReal} [Fact (1 ≤ p)] {g : E → ℂ} (hg : g.HasTemperateGrowth) (u : Lp F p μ)
    (φ : 𝓢(E, ℂ)) :
    TemperedDistribution.smulLeftCLM F g (u : 𝓢'(E, F)) φ = ∫ x, φ x • g x • u x ∂μ := by
  rw [TemperedDistribution.smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply]
  simp only [SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul, mul_comm (g _), mul_smul]

omit [FiniteDimensional ℝ E] in
/-- Multiplying the tempered distribution of an `Lᵖ` function `u` by a function `g` bounded by `G`
almost everywhere gives an `Lᵖ` function of norm at most `G ‖u‖_p`. If `g` does not have temperate
growth, the product is the junk value `0`. -/
theorem exists_smulLeftCLM_toTemperedDistribution_eq_and_norm_le {μ : Measure E}
    [μ.HasTemperateGrowth] {p : ENNReal} [Fact (1 ≤ p)] {g : E → ℂ} {G : ℝ}
    (hG : ∀ᵐ x ∂μ, ‖g x‖ ≤ G) (u : Lp F p μ) :
    ∃ v : Lp F p μ, TemperedDistribution.smulLeftCLM F g (u : 𝓢'(E, F)) = v ∧ ‖v‖ ≤ G * ‖u‖ := by
  rcases eq_zero_or_neZero μ with rfl | _
  · -- For the zero measure, `u` has norm `0` and tempered distribution `0`.
    refine ⟨0, ?_, by simp [Lp.norm_def]⟩
    ext φ
    simp [Lp.toTemperedDistribution_apply]
  have hG0 : 0 ≤ G := (norm_nonneg _).trans hG.exists.choose_spec
  by_cases hg : g.HasTemperateGrowth
  · have hmem : MemLp g ⊤ μ := memLp_top_of_bound hg.1.continuous.aestronglyMeasurable G hG
    refine ⟨hmem.toLp g • u, (Lp.toTemperedDistribution_smul_eq hg hmem u).symm,
      (Lp.norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
    exact Lp.norm_le_of_ae_bound_top hG0 (hmem.coeFn_toLp.mp (hG.mono fun x hx hx' ↦ hx' ▸ hx))
  · refine ⟨0, ?_, by simpa using mul_nonneg hG0 (norm_nonneg u)⟩
    simp [TemperedDistribution.smulLeftCLM_eq_zero_of_not_hasTemperateGrowth hg]

/-- The tempered distribution of an `Lᵖ` function `w` is the product of the tempered distribution
of an `L^q` function `u` with a function `g` of temperate growth exactly when `w = g • u` almost
everywhere. The product `g • u` need not lie in any `Lᵖ` space a priori. -/
theorem toTemperedDistribution_eq_smulLeftCLM_iff {μ : Measure E} [μ.HasTemperateGrowth]
    {p q : ENNReal} [Fact (1 ≤ p)] [hq : Fact (1 ≤ q)] {g : E → ℂ} (hg : g.HasTemperateGrowth)
    (w : Lp F p μ) (u : Lp F q μ) :
    (w : 𝓢'(E, F)) = TemperedDistribution.smulLeftCLM F g (u : 𝓢'(E, F)) ↔
      w =ᵐ[μ] fun x ↦ g x • u x := by
  have := Measure.HasTemperateGrowth.isFiniteMeasureOnCompacts μ
  refine ⟨fun h ↦ ae_eq_of_toTemperedDistribution_apply_eq w
    (((Lp.memLp u).locallyIntegrable hq.out).continuous_smul hg.1.continuous) fun φ ↦ ?_,
    fun h ↦ ?_⟩
  · rw [h, smulLeftCLM_toTemperedDistribution_apply hg]
  · ext φ
    rw [smulLeftCLM_toTemperedDistribution_apply hg, Lp.toTemperedDistribution_apply]
    exact integral_congr_ae (h.mono fun x hx ↦ by simp only [hx])

omit [FiniteDimensional ℝ E] in
/-- Applying a continuous linear map `L` to the values of an `Lᵖ` function `u` applies `L` to the
pairings of its tempered distribution. -/
theorem toTemperedDistribution_compLp_apply {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [CompleteSpace G] {μ : Measure E} [μ.HasTemperateGrowth] {p : ENNReal} [Fact (1 ≤ p)]
    (L : F →L[ℂ] G) (u : Lp F p μ) (φ : 𝓢(E, ℂ)) :
    ((L.compLp u : Lp G p μ) : 𝓢'(E, G)) φ = L ((u : 𝓢'(E, F)) φ) := by
  rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply,
    ← L.integral_comp_comm (integrable_schwartzMap_smul φ u)]
  refine integral_congr_ae ((L.coeFn_compLp u).mono fun x hx ↦ ?_)
  simp only [hx, map_smul]

omit [FiniteDimensional ℝ E] in
/-- The complex tempered distribution of a real `Lᵖ` function `u` is integration against `u`. -/
theorem toTemperedDistribution_ofRealCLM_compLp_apply {μ : Measure E} [μ.HasTemperateGrowth]
    {p : ENNReal} [Fact (1 ≤ p)] (u : Lp ℝ p μ) (φ : 𝓢(E, ℂ)) :
    ((Complex.ofRealCLM.compLp u : Lp ℂ p μ) : 𝓢'(E, ℂ)) φ = ∫ x, φ x * (u x : ℂ) ∂μ := by
  rw [Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ((Complex.ofRealCLM.coeFn_compLp u).mono fun x hx ↦ ?_)
  simp only [hx, smul_eq_mul, Complex.ofRealCLM_apply]

omit [FiniteDimensional ℝ E] in
/-- On a real Schwartz function `φ`, the complex tempered distribution of a real `Lᵖ` function `u`
is the real integral of `φ u`. -/
theorem toTemperedDistribution_ofRealCLM_compLp_apply_postcompCLM {μ : Measure E}
    [μ.HasTemperateGrowth] {p : ENNReal} [Fact (1 ≤ p)] (u : Lp ℝ p μ) (φ : 𝓢(E, ℝ)) :
    ((Complex.ofRealCLM.compLp u : Lp ℂ p μ) : 𝓢'(E, ℂ)) (φ.postcompCLM Complex.ofRealCLM) =
      ((∫ x, φ x * u x ∂μ : ℝ) : ℂ) := by
  rw [toTemperedDistribution_ofRealCLM_compLp_apply, ← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, Complex.ofReal_mul]

end NormedSpace

section InnerProductSpace

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The Fourier transform of an integrable function as a tempered distribution.** If the
`Lᵖ` function `v` agrees almost everywhere with an integrable function `f`, the distributional
Fourier transform of `v` is the function `𝓕 f` given by the absolutely convergent Fourier
integral: it pairs with a Schwartz function `φ` as `∫ φ • 𝓕 f`. -/
theorem fourier_toTemperedDistribution_apply {p : ENNReal} [Fact (1 ≤ p)]
    (v : Lp F p (volume : Measure E)) {f : E → F} (hf : Integrable f) (hvf : v =ᵐ[volume] f)
    (φ : 𝓢(E, ℂ)) :
    𝓕 (v : 𝓢'(E, F)) φ = ∫ x, φ x • 𝓕 f x := by
  rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
    integral_congr_ae (hvf.mono fun x hx => by rw [hx]), SchwartzMap.fourier_coe]
  -- On functions, `𝓕` is the Fourier integral for the pairing `⟪·, ·⟫`, which is its own flip,
  -- so this is the multiplication formula for that pairing.
  have hL : Continuous fun p : E × E => (innerₗ E) p.1 p.2 := by
    simp only [innerₗ_apply_apply]
    fun_prop
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip Real.continuous_fourierChar hL
    (φ.integrable (μ := volume)) hf
  rwa [flip_innerₗ] at h

/-- **The inverse Fourier transform of an integrable function as a tempered distribution.** If
the `Lᵖ` function `v` agrees almost everywhere with an integrable function `f`, the distributional
inverse Fourier transform of `v` is the function `𝓕⁻ f` given by the absolutely convergent Fourier
integral: it pairs with a Schwartz function `φ` as `∫ φ • 𝓕⁻ f`. -/
theorem fourierInv_toTemperedDistribution_apply {p : ENNReal} [Fact (1 ≤ p)]
    (v : Lp F p (volume : Measure E)) {f : E → F} (hf : Integrable f) (hvf : v =ᵐ[volume] f)
    (φ : 𝓢(E, ℂ)) :
    𝓕⁻ (v : 𝓢'(E, F)) φ = ∫ x, φ x • 𝓕⁻ f x := by
  rw [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply,
    integral_congr_ae (hvf.mono fun x hx => by rw [hx]), SchwartzMap.fourierInv_coe]
  -- On functions, `𝓕⁻` is defined (`Real.instFourierTransformInv`) as the Fourier integral for
  -- the pairing `-⟪·, ·⟫`, which is its own flip, so this is the multiplication formula for that
  -- pairing.
  have hflip : (-innerₗ E).flip = -innerₗ E :=
    LinearMap.ext₂ fun x y => by simp [real_inner_comm]
  have hL : Continuous fun p : E × E => (-innerₗ E) p.1 p.2 := by
    simp only [LinearMap.neg_apply, innerₗ_apply_apply]
    fun_prop
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip Real.continuous_fourierChar hL
    (φ.integrable (μ := volume)) hf
  rwa [hflip] at h

/-- **The representative of an `Lᵖ` function with integrable Fourier transform.** If the
distributional Fourier transform of `u ∈ Lᵖ` is an `L¹` function `v`, then `u` agrees almost
everywhere with the continuous function `𝓕⁻ v`. -/
theorem ae_eq_fourierInv_of_fourier_eq {p : ENNReal} [Fact (1 ≤ p)]
    {u : Lp F p (volume : Measure E)} {v : Lp F 1 (volume : Measure E)}
    (h : 𝓕 (u : 𝓢'(E, F)) = v) :
    u =ᵐ[volume] 𝓕⁻ (v : E → F) := by
  have hcont : Continuous (𝓕⁻ (v : E → F)) := (L1.integrable_coeFn v).continuous_fourierInv
  have hu : (u : 𝓢'(E, F)) = 𝓕⁻ (v : 𝓢'(E, F)) := by
    rw [← h, FourierTransform.fourierInv_fourier_eq]
  refine ae_eq_of_toTemperedDistribution_apply_eq u hcont.locallyIntegrable fun φ => ?_
  rw [hu, fourierInv_toTemperedDistribution_apply v (L1.integrable_coeFn v) .rfl]

/-- **The continuous representative of an `Lᵖ` function with integrable Fourier transform.** If
the distributional Fourier transform of `u ∈ Lᵖ` is an `L¹` function `v`, then every continuous
representative of `u` is the inverse Fourier transform `𝓕⁻ v`. -/
theorem eq_fourierInv_of_ae_eq {p : ENNReal} [Fact (1 ≤ p)]
    {u : Lp F p (volume : Measure E)} {v : Lp F 1 (volume : Measure E)}
    (h : 𝓕 (u : 𝓢'(E, F)) = v) {g : E → F} (hg : Continuous g) (hug : u =ᵐ[volume] g) :
    g = 𝓕⁻ (v : E → F) :=
  (hg.ae_eq_iff_eq volume (L1.integrable_coeFn v).continuous_fourierInv).1
    (hug.symm.trans (ae_eq_fourierInv_of_fourier_eq h))

/-- **The converse of `ae_eq_fourierInv_of_fourier_eq`.** If `u ∈ Lᵖ` agrees almost everywhere with
the inverse Fourier transform `𝓕⁻ h` of an integrable function `h`, then the tempered distribution
of `u` is the inverse Fourier transform of that of `h`. -/
theorem toTemperedDistribution_eq_fourierInv {p : ENNReal} [Fact (1 ≤ p)]
    {u : Lp F p (volume : Measure E)} {h : E → F} (hh : Integrable h) (hu : u =ᵐ[volume] 𝓕⁻ h) :
    (u : 𝓢'(E, F)) = 𝓕⁻ (((memLp_one_iff_integrable.2 hh).toLp h :
      Lp F 1 (volume : Measure E)) : 𝓢'(E, F)) := by
  ext φ
  rw [fourierInv_toTemperedDistribution_apply _ hh (MemLp.coeFn_toLp _),
    Lp.toTemperedDistribution_apply]
  exact integral_congr_ae (hu.mono fun x hx ↦ by simp only [hx])

/-- **Fourier multipliers on inverse Fourier transforms of integrable functions.** If `u ∈ Lᵖ`
agrees almost everywhere with `𝓕⁻ h` for an integrable function `h`, the Fourier multiplier with
symbol `σ` of temperate growth, applied to `u`, pairs with a Schwartz function `φ` as
`∫ (σ * 𝓕⁻ φ) • h`. -/
theorem fourierMultiplierCLM_apply_of_ae_eq_fourierInv {p : ENNReal} [Fact (1 ≤ p)]
    {u : Lp F p (volume : Measure E)} {h : E → F} (hh : Integrable h) (hu : u =ᵐ[volume] 𝓕⁻ h)
    {σ : E → ℂ} (hσ : σ.HasTemperateGrowth) (φ : 𝓢(E, ℂ)) :
    TemperedDistribution.fourierMultiplierCLM F σ (u : 𝓢'(E, F)) φ =
      ∫ ξ, (σ ξ * 𝓕⁻ φ ξ) • h ξ := by
  rw [TemperedDistribution.fourierMultiplierCLM_apply, toTemperedDistribution_eq_fourierInv hh hu,
    FourierTransform.fourier_fourierInv_eq, TemperedDistribution.fourierInv_apply,
    smulLeftCLM_toTemperedDistribution_apply hσ]
  refine integral_congr_ae ((memLp_one_iff_integrable.2 hh).coeFn_toLp.mono fun ξ hξ ↦ ?_)
  simp only [hξ, smul_smul, mul_comm]

end InnerProductSpace

end MeasureTheory.Lp

namespace SchwartzMap

open MeasureTheory

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

/-- Applying a continuous linear map `L` to the values of a Schwartz function `u` applies `L` to
the pairings of its tempered distribution, for the embedding against any measure of temperate
growth. -/
theorem toTemperedDistributionCLM_postcompCLM_apply {μ : Measure E} [μ.HasTemperateGrowth]
    (L : F →L[ℂ] G) (u : 𝓢(E, F)) (φ : 𝓢(E, ℂ)) :
    toTemperedDistributionCLM E G μ (u.postcompCLM L) φ =
      L (toTemperedDistributionCLM E F μ u φ) := by
  have hφu : Integrable (fun x ↦ φ x • u x) μ :=
    (φ.integrable (μ := μ)).smul_of_top_left (u.memLp_top μ)
  rw [toTemperedDistributionCLM_apply_apply μ, toTemperedDistributionCLM_apply_apply μ,
    ← L.integral_comp_comm hφu]
  simp only [postcompCLM_apply, map_smul]

end SchwartzMap

namespace ContinuousLinearMap

open MeasureTheory
open scoped ENNReal SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [CompleteSpace F]

/-- **Extension from Schwartz functions.** Let `T` be a continuous linear map from `Lᵖ`,
`p < ∞`, to tempered distributions, which on Schwartz functions `φ` is given by a linear
operator `M` on Schwartz functions, not necessarily continuous, with `‖M φ‖_p ≤ C ‖φ‖_p`. Then
`T` takes values in `Lᵖ`: every `T f` is the tempered distribution of some `g ∈ Lᵖ` with
`‖g‖_p ≤ C ‖f‖_p`.

The function `g` is the value at `f` of the bounded extension of `φ ↦ M φ` from the dense
Schwartz functions to `Lᵖ`; it agrees with `T f` because both sides are continuous in `f` with
values in the Hausdorff space of tempered distributions. -/
theorem exists_apply_eq_toTemperedDistribution_and_norm_le {μ : Measure E}
    [μ.HasTemperateGrowth] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (T : Lp F p μ →L[ℂ] 𝓢'(E, F)) (M : 𝓢(E, F) →ₗ[ℂ] 𝓢(E, F)) {C : ℝ}
    (hT : ∀ φ : 𝓢(E, F), T (φ.toLp p μ) = ((M φ).toLp p μ : 𝓢'(E, F)))
    (hM : ∀ φ : 𝓢(E, F), ‖(M φ).toLp p μ‖ ≤ C * ‖φ.toLp p μ‖) (f : Lp F p μ) :
    ∃ g : Lp F p μ, T f = g ∧ ‖g‖ ≤ C * ‖f‖ := by
  have := Measure.HasTemperateGrowth.isFiniteMeasureOnCompacts μ
  set e : 𝓢(E, F) →ₗ[ℂ] Lp F p μ := (SchwartzMap.toLpCLM ℂ F p μ).toLinearMap
  have he : DenseRange e := SchwartzMap.denseRange_toLpCLM (F := F) (μ := μ) hp
  set S : 𝓢(E, F) →ₗ[ℂ] Lp F p μ := e ∘ₗ M
  have hSe : ∀ φ, ‖S φ‖ ≤ C * ‖e φ‖ := fun φ ↦ by
    simpa only [S, e, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      SchwartzMap.toLpCLM_apply] using hM φ
  refine ⟨S.extendOfNorm e f, ?_, LinearMap.norm_extendOfNorm_apply_le he _ hSe f⟩
  refine congrFun (he.equalizer (g := T) (h := fun f ↦ (S.extendOfNorm e f : 𝓢'(E, F)))
    T.continuous ((Lp.toTemperedDistributionCLM F μ p).continuous.comp
      (S.extendOfNorm e).continuous) (funext fun φ ↦ ?_)) f
  simp only [Function.comp_apply, LinearMap.extendOfNorm_eq he ⟨_, hSe⟩]
  simpa only [S, e, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    SchwartzMap.toLpCLM_apply] using hT φ

end ContinuousLinearMap

namespace BoundedContinuousFunction

open MeasureTheory

variable {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [CompleteSpace F]

/-- For a measure of temperate growth that is positive on nonempty open sets, a bounded
continuous function is determined by its tempered distribution. -/
theorem toTemperedDistribution_toLpTop_injective {μ : Measure E} [μ.HasTemperateGrowth]
    [μ.IsOpenPosMeasure] :
    Function.Injective fun f : E →ᵇ F ↦ Lp.toTemperedDistribution (toLpTop μ ℂ f) :=
  have := Measure.HasTemperateGrowth.isFiniteMeasureOnCompacts μ
  Lp.toTemperedDistribution_injective.comp (toLpTop_injective (𝕜 := ℂ) μ)

/-- The tempered distribution of a bounded continuous function `f` is integration against `f`. -/
@[simp high]
theorem toTemperedDistribution_toLpTop_apply {μ : Measure E} [μ.HasTemperateGrowth] (f : E →ᵇ F)
    (g : SchwartzMap E ℂ) : Lp.toTemperedDistribution (toLpTop μ ℂ f) g = ∫ x, g x • f x ∂μ := by
  rw [Lp.toTemperedDistribution_apply]
  exact integral_congr_ae ((coeFn_toLpTop (𝕜 := ℂ) μ f).mono fun x hx ↦ by simp only [hx])

end BoundedContinuousFunction

namespace TemperedDistribution

open MeasureTheory
open scoped ENNReal SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {μ : Measure E} [μ.HasTemperateGrowth]

/-- **Moving weights into `Lᵖ` families.** Let `Uₖ`, `k ∈ ι`, and `U'ⱼ`, `j ∈ κ`, be tempered
distributions, let `wₖ > 0` and `w'ⱼ ≥ 0` be weights, and let each `Bⱼ` be an arbitrary real
function of a real family indexed by `ι`. Suppose that whenever the `Uₖ` are `Lᵖ` functions `fₖ`,
the `U'ⱼ` are `Lᵖ` functions `f'ⱼ` with `w'ⱼ ‖f'ⱼ‖_p ≤ Bⱼ (wₖ ‖fₖ‖_p)ₖ`. Then whenever the
`wₖ Uₖ` are `Lᵖ` functions `vₖ`, the `w'ⱼ U'ⱼ` are `Lᵖ` functions `v'ⱼ` with
`‖v'ⱼ‖_p ≤ Bⱼ (‖vₖ‖_p)ₖ`. -/
theorem exists_eq_smul_and_norm_le_of_exists_eq_and_mul_norm_le {ι κ : Type*} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {w : ι → ℝ} (hw : ∀ k, 0 < w k) {w' : κ → ℝ} (hw' : ∀ j, 0 ≤ w' j)
    {U : ι → 𝓢'(E, F)} {U' : κ → 𝓢'(E, F)} (B : κ → (ι → ℝ) → ℝ)
    (h : ∀ f : ι → Lp F p μ, (∀ k, U k = f k) → ∃ f' : κ → Lp F p μ, (∀ j, U' j = f' j) ∧
      ∀ j, w' j * ‖f' j‖ ≤ B j fun k ↦ w k * ‖f k‖)
    (v : ι → Lp F p μ) (hv : ∀ k, (v k : 𝓢'(E, F)) = (w k : ℂ) • U k) :
    ∃ v' : κ → Lp F p μ, (∀ j, (v' j : 𝓢'(E, F)) = (w' j : ℂ) • U' j) ∧
      ∀ j, ‖v' j‖ ≤ B j fun k ↦ ‖v k‖ := by
  have hw0 (k : ι) : (w k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hw k).ne'
  have hnorm {c : ℝ} (hc : 0 ≤ c) (g : Lp F p μ) : c * ‖g‖ = ‖(c : ℂ) • g‖ := by
    rw [norm_smul, Complex.norm_of_nonneg hc]
  -- Divide out the weights, compare the unweighted families, and put the weights back.
  obtain ⟨f', hf', hle⟩ := h (fun k ↦ (w k : ℂ)⁻¹ • v k) fun k ↦ by
    rw [Lp.toTemperedDistribution_smul, hv, inv_smul_smul₀ (hw0 k)]
  refine ⟨fun j ↦ (w' j : ℂ) • f' j, fun j ↦ by rw [Lp.toTemperedDistribution_smul, hf'],
    fun j ↦ ?_⟩
  simpa only [hnorm (hw' j), hnorm (hw _).le, smul_inv_smul₀ (hw0 _)] using hle j

/-- **Maps localised in frequency act on weighted `Lᵖ` pieces.** Let `Tⱼ`, `j ∈ ℤ`, be maps
between spaces of tempered distributions that are bounded on `Lᵖ` with norm at most `C 2^{jt}`, and
let `fₖ`, `k ∈ ℤ`, be `Lᵖ` functions, such as the blocks of a tempered distribution `u`. If
`Tⱼ u = ∑_{j - L ≤ k < j + L} Tⱼ fₖ` for every `j`, then the `Tⱼ u` are `Lᵖ` functions `f'ⱼ`, with
`2^{j(s-t)} ‖f'ⱼ‖_p ≤ max C 0 * 2^{|s| L} ∑_{-L ≤ i < L} 2^{(j + i)s} ‖f_{j + i}‖_p`. -/
theorem exists_eq_and_two_rpow_mul_norm_le_of_eq_sum_Ico (s : ℝ) {t C : ℝ} {L : ℕ}
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [CompleteSpace F']
    {T : ℤ → 𝓢'(E, F) → 𝓢'(E, F')} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hC : ∀ (j : ℤ) (f : Lp F p μ),
      ∃ g : Lp F' p μ, T j (f : 𝓢'(E, F)) = g ∧ ‖g‖ ≤ C * 2 ^ (t * j) * ‖f‖)
    {u : 𝓢'(E, F)} (f : ℤ → Lp F p μ)
    (hf : ∀ j : ℤ, T j u = ∑ k ∈ Finset.Ico (j - L) (j + L), T j (f k : 𝓢'(E, F))) :
    ∃ f' : ℤ → Lp F' p μ, (∀ j, T j u = f' j) ∧
      ∀ j : ℤ, 2 ^ ((s - t) * j) * ‖f' j‖ ≤ max C 0 * 2 ^ (|s| * L) *
        ∑ i ∈ Finset.Ico (-(L : ℤ)) L, 2 ^ (s * (j + i : ℤ)) * ‖f (j + i)‖ := by
  choose g hg hgC using fun j k ↦ hC j (f k)
  refine ⟨fun j ↦ ∑ i ∈ Finset.Ico (-(L : ℤ)) L, g j (j + i), fun j ↦ ?_, fun j ↦ ?_⟩
  · have hI : Finset.Ico (j - L) (j + L) = Finset.Ico (-(L : ℤ) + j) (L + j) := by
      congr 1 <;> ring
    rw [hf j, hI, ← Finset.sum_Ico_add]
    simp_rw [hg]
    exact (map_sum (Lp.toTemperedDistributionCLM F' μ p) _ _).symm
  · -- Move the factor `2^{-jt}` onto the pieces, which are then bounded uniformly.
    set c : ℂ := (((2 : ℝ) ^ (-(t * j)) : ℝ) : ℂ)
    have hc : ‖c‖ = 2 ^ (-(t * j)) := Complex.norm_of_nonneg (by positivity)
    have hbound (k : ℤ) : ‖c • g j k‖ ≤ C * ‖f k‖ := by
      rw [norm_smul, hc]
      calc _ ≤ 2 ^ (-(t * j)) * (C * 2 ^ (t * j) * ‖f k‖) := by gcongr; exact hgC j k
        _ = 2 ^ (-(t * j)) * 2 ^ (t * j) * (C * ‖f k‖) := by ring
        _ = C * ‖f k‖ := by
          rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, one_mul]
    refine le_of_eq_of_le ?_ (TauCeti.two_rpow_mul_norm_sum_Ico_add_le s hbound j L)
    rw [← Finset.smul_sum, norm_smul, hc, ← mul_assoc, ← Real.rpow_add two_pos,
      show (s - t) * (j : ℝ) = s * j + -(t * j) by ring]

end TemperedDistribution

namespace lp

open MeasureTheory
open scoped ENNReal SchwartzMap

variable {ι E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {μ : Measure E}
  [μ.HasTemperateGrowth] {p q : ℝ≥0∞} [Fact (1 ≤ p)]

/-- An element of `ℓ^q(ι, Lᵖ)` is determined by the tempered distributions of its entries. -/
theorem ext_toTemperedDistribution [FiniteDimensional ℝ E] {v w : lp (fun _ : ι ↦ Lp F p μ) q}
    (h : ∀ j, (v j : 𝓢'(E, F)) = w j) : v = w :=
  lp.ext (funext fun j ↦ Lp.toTemperedDistribution_injective (h j))

/-- The entries of an element of `ℓ^q(ι, Lᵖ)` as tempered distributions: the linear map
`ℓ^q(ι, Lᵖ) → (ι → 𝓢')`, which is injective (`lp.toTemperedDistributionPi_injective`). -/
def toTemperedDistributionPi : lp (fun _ : ι ↦ Lp F p μ) q →ₗ[ℂ] (ι → 𝓢'(E, F)) :=
  LinearMap.pi fun j ↦ (Lp.toTemperedDistributionCLM F μ p).toLinearMap ∘ₗ
    lp.evalₗ (𝕜 := ℂ) (fun _ : ι ↦ Lp F p μ) q j

@[simp]
theorem toTemperedDistributionPi_apply (v : lp (fun _ : ι ↦ Lp F p μ) q) (j : ι) :
    toTemperedDistributionPi v j = (v j : 𝓢'(E, F)) :=
  (rfl)

theorem toTemperedDistributionPi_injective [FiniteDimensional ℝ E] :
    Function.Injective (toTemperedDistributionPi (ι := ι) (F := F) (μ := μ) (p := p) (q := q)) :=
  fun _ _ h ↦ ext_toTemperedDistribution fun j ↦ congrFun h j

end lp
