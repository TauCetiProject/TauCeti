/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Integration on groups

Integrating against an inverse measure is equivalent to precomposing the integrand with
inversion (`TauCeti.integral_inv_measure`), and integrating against a negated measure to
precomposing it with negation (`TauCeti.integral_neg_measure`). This transports integrals between
left and right Haar measures. In particular, reflecting a law on `ℝ` preserves its second moment
(`TauCeti.integral_sq_neg_measure`).

For a measure invariant under addition, an integral over a ball can be translated to a ball
about the origin, and the integral of a translate of a function over a ball is the integral of
the function over the translated ball. Only measurability of translations is needed; the measure
need not be an additive Haar measure, and the function need not be integrable. If the measure is
also invariant under negation, the centre of a ball is its barycentre.

For a right-invariant `s`-finite measure `μ`, integrating `z ↦ f (x * g z)` or `z ↦ f (x / g z)`
against an `s`-finite measure `ν` (or over a set `s`) and then `x` against `μ` factors out
`ν univ` (or `ν s`) times `∫⁻ x, f x ∂μ` by Tonelli's theorem and right-translation invariance. More
generally, translating the first variable of a kernel `K (x, z)` by `g z` does not change its
iterated integral.

For a left-invariant measure `μ`, `∫ f g • φ (x * g) ∂μ = ∫ f (x⁻¹ * g) • φ g ∂μ`: a translation of
`φ` may be moved onto the weight `f`. If `F` is continuous with compact support, `f` is locally
integrable and `φ : α → G` takes values in a compact set, then `(a, g) ↦ F g • f (φ a * g)` is
integrable for `ρ.prod μ`, for every finite measure `ρ` on `α`.

For a group `G` acting jointly measurably on `X` and preserving an `s`-finite measure `μ`, and a
finite measure `ν` on `G`, the translates `(x, g) ↦ F (g • x)` of an integrable `F` are integrable
for `μ.prod ν`, and `∫ (∫ F (g • x) dν(g)) dμ(x) = ν(G) • ∫ F dμ` by Fubini's theorem and
invariance.

For a left-invariant `s`-finite measure `ν` on a group and integrable `A`, `B`, the substitution
`v = u t` in `∫∫ A(u) B(v) dν(u) dν(v)` gives `(∫ A dν) (∫ B dν) = ∫_t ∫_u A(u) B(u t) dν(u) dν(t)`;
this is the first step of Tate's proof of the local functional equation. The same shear gives
Fubini for a convolution of integrable weights tested against an essentially bounded function.
The autocorrelation `t ↦ ∫ g, x g * conj (x (t * g))` of a function against a left-invariant
measure is hermitian.

For a translation-invariant measure, the row and column integrals of a convolution kernel
`k (ξ - ζ)` with integrable `k ≥ 0` all equal `∫ k`; these are the bounds that Schur's test asks
of the kernel.

For a measure invariant under a group action, an integrand invariant under `g` has the same
integral, and the same integrability, on `g • V` as on `V`.

For a left-invariant measure, a function whose left translate by some `g` is `c • f` with `c ≠ 1`
has integral `0`: the integral of a character over a subgroup on which it is nontrivial vanishes.

Let `p : X → Y` be a measurable map between additive groups with a measurable section `ι` in the
sense that `p (ι y + x) = y + p x` (for example, restriction of finite adeles to finitely many
places, with extension by zero as the section). For invariant measures `μ` on `X` and `ν` on `Y`,
the map `(x, y) ↦ (ι (y - p x) + x, p x)` preserves `μ.prod ν`. So if `K ⊆ Y` is measurable and an
integrand has the form `f (ι y + x) = c x * a (y + p x)` whenever `p x ∈ K`, its integral over `X`
times the measure of `K` is the integral of `c` over `p ⁻¹' K` times the integral of `a` over `Y`;
for `ν K = 1` this computes the integral of `f`.

The integral of the difference `w (· + a) - w` of an integrable function against an
a.e. strongly measurable, essentially bounded function `φ` (that is, `φ ∈ L^∞`) equals the
integral of `w` against `φ (· - a) - φ`, by right-translation invariance. Only right translations
need to be measurable.

## Main declarations

* `TauCeti.integral_sq_neg_measure`: reflecting a law on `ℝ` preserves its second moment.
* `MeasureTheory.Integrable.integral_smul_comp_add_sub_eq` transfers a right translation from
  a vector-valued function to its scalar factor when the translated pairing is integrable.
* `TauCeti.integral_comp_add_sub_mul_eq`: moving a translation of an integrable function
  onto an a.e. strongly measurable, essentially bounded function inside an integral.
* `TauCeti.integral_smul_comp_mul_left`, `TauCeti.integral_smul_comp_add_left`: moving a left
  translation from a function onto a weight.
* `MeasureTheory.LocallyIntegrable.integrable_prod_smul_comp_mul_left`,
  `MeasureTheory.LocallyIntegrable.integrable_prod_smul_comp_add_left`: integrability of
  `F g • f (φ a * g)` in `(a, g)`, for `φ` with values in a compact set.
* `TauCeti.setIntegral_ball_eq_setIntegral_ball_zero_add`: translating a ball integral to the
  origin.
* `TauCeti.setIntegral_ball_comp_add_right`: the integral of a translate over a ball is the
  integral over the translated ball.
* `TauCeti.setIntegral_ball_sub_eq_zero`, `TauCeti.setAverage_ball_id`: for a measure invariant
  under translation and negation, the centre of a ball is its barycentre.
* `TauCeti.lintegral_lintegral_mul_right`, `TauCeti.lintegral_lintegral_add_right`,
  `TauCeti.lintegral_lintegral_div_right`, `TauCeti.lintegral_lintegral_sub_right`,
  `TauCeti.lintegral_setLIntegral_mul_right`, `TauCeti.lintegral_setLIntegral_add_right`,
  `TauCeti.lintegral_setLIntegral_div_right`, `TauCeti.lintegral_setLIntegral_sub_right`:
  factoring out the parameter measure when integrating right-translated lower Lebesgue integrals.
* `TauCeti.lintegral_lintegral_mul_right_eq_self`,
  `TauCeti.lintegral_lintegral_add_right_eq_self`:
  `∫⁻ x, ∫⁻ z, K (x * g z, z) = ∫⁻ x, ∫⁻ z, K (x, z)` for a measurable function `K`.
* `TauCeti.integrable_smul_prod`, `TauCeti.integral_integral_smul_eq` and their additive versions
  `TauCeti.integrable_vadd_prod`, `TauCeti.integral_integral_vadd_eq`: Fubini's theorem for the
  translates of an integrable function under a measure-preserving action.
* `TauCeti.integral_mul_integral_eq_integral_integral_mul`: the product of two integrals against
  a left-invariant measure as an iterated correlation integral.
* `TauCeti.integral_integral_mul_comp_inv_mul_swap`: Fubini for a convolution of integrable
  weights tested against an essentially bounded function.
* `TauCeti.integral_mul_conj_inv_mul`: the autocorrelation `t ↦ ∫ g, x g * conj (x (t * g))` is
  hermitian for a left-invariant measure.
* `TauCeti.lintegral_ofReal_sub_left_eq_ofReal_integral`,
  `TauCeti.lintegral_ofReal_sub_right_eq_ofReal_integral`: the row and column integrals of a
  convolution kernel.
* `TauCeti.setIntegral_smul_set`, `TauCeti.integrableOn_smul_set_iff`: integrals and
  integrability of an invariant integrand over a translated set.
* `TauCeti.setLIntegral_Ioc_comp_sub_le`: translating by `s ∈ [c, d]` bounds
  `∫⁻ t in Ioc a b, g (t - s) ∂μ` by `∫⁻ u in Icc (a - d) (b - c), g u ∂μ`.
* `TauCeti.integral_eq_zero_of_sum_comp_mul_right_eq_zero`: if right translations by the `m i`
  preserve the measure and the right translates of `F` by them add up to zero, `∫ F = 0`.
* `TauCeti.integral_eq_zero_of_mul_left_eq_smul`, `TauCeti.integral_eq_zero_of_add_left_eq_smul`:
  a function whose left translate by some `g` is `c • f` with `c ≠ 1` has integral `0` against a
  left-invariant measure.
* `TauCeti.measurePreserving_section_shear`: for a measurable map `p` with a measurable section
  `ι`, the shear `(x, y) ↦ (ι (y - p x) + x, p x)` preserves `μ.prod ν`.
* `TauCeti.integral_mul_measureReal_eq_mul_of_section`, `TauCeti.integral_eq_mul_of_section`: if
  `f (ι y + x) = c x * a (y + p x)` whenever `p x ∈ K`, then `∫ f ∂μ` times the measure of `K` is
  the integral of `c` over `p ⁻¹' K` times `∫ a ∂ν`; so if `ν K = 1`, then `∫ f ∂μ` is that
  product.

## Attribution

`TauCeti.integral_eq_zero_of_sum_comp_mul_right_eq_zero` is adapted from grh-lean
(https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/Adelic/TraceFormula/CoprimeFactors.lean`, a step of
`New.integral_indicator_iwasawaSet_eq_zero`.

`TauCeti.measurePreserving_section_shear` and `TauCeti.integral_eq_mul_of_section` are adapted from
`New.Floors.measurePreserving_section_shear` and `New.Floors.integral_eq_mul_of_section` in
`src/Lib/SiegelWeil/OneVector/FinitePlaceDensity.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0),
which descends from https://github.com/lsernau/grh-lean. The form without `ν K = 1` and for any
`RCLike` field, `TauCeti.integral_mul_measureReal_eq_mul_of_section`, is new here.
-/

public section

open MeasureTheory Metric Set

open scoped ENNReal Pointwise

namespace TauCeti

/-- An integral against `μ.inv` is an integral against `μ` with the argument inverted.
This orientation removes the inverse measure and needs no integrability assumption. -/
@[to_additive
  /-- An integral against `μ.neg` is an integral against `μ` with the argument negated.
  This orientation removes the negated measure and needs no integrability assumption. -/]
theorem integral_inv_measure {G E : Type*} [MeasurableSpace G] [InvolutiveInv G]
    [MeasurableInv G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : G → E) (μ : Measure G) :
    ∫ x, f x ∂μ.inv = ∫ x, f x⁻¹ ∂μ := by
  rw [Measure.inv_def]
  exact integral_map_equiv (MeasurableEquiv.inv G) f

/-- Reflecting a law on `ℝ` preserves its second moment. -/
@[simp]
theorem integral_sq_neg_measure (μ : Measure ℝ) : ∫ x, x ^ 2 ∂μ.neg = ∫ x, x ^ 2 ∂μ := by
  simp [integral_neg_measure]

/-- The integral of a compactly supported continuous function varies continuously
under right translation of its argument. -/
theorem continuous_integral_apply_mul {G E : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure G} [IsFiniteMeasureOnCompacts μ]
    {f : G → E} (hf : Continuous f) (hs : HasCompactSupport f) :
    Continuous (fun a : G ↦ ∫ x, f (x * a) ∂μ) := by
  have h := continuous_integral_apply_inv_mul (μ := μ.inv) hf hs
  simpa only [integral_inv_measure, inv_inv] using h

/-- For a measure invariant under right addition, integrating the translate `y ↦ f (y + a)` over
`ball x₀ R` is integrating `f` over the translated ball `ball (x₀ + a) R`. No integrability
hypothesis is needed. -/
theorem setIntegral_ball_comp_add_right
    {E F : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E] [MeasurableAdd E]
    {μ : Measure E} [μ.IsAddRightInvariant] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x₀ a : E) (R : ℝ) :
    ∫ y in ball x₀ R, f (y + a) ∂μ = ∫ y in ball (x₀ + a) R, f y ∂μ := by
  simpa using ((measurePreserving_add_right μ a).setIntegral_preimage_emb
    (MeasurableEquiv.addRight a).measurableEmbedding f (ball (x₀ + a) R))

/-- For a measure invariant under right addition, the integral over `ball x₀ R` is the integral
over `ball 0 R` of the translate `y ↦ f (y + x₀)`. No integrability hypothesis is needed. -/
theorem setIntegral_ball_eq_setIntegral_ball_zero_add
    {E F : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E] [MeasurableAdd E]
    {μ : Measure E} [μ.IsAddRightInvariant] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x₀ : E) (R : ℝ) :
    ∫ x in ball x₀ R, f x ∂μ = ∫ y in ball (0 : E) R, f (y + x₀) ∂μ := by
  simpa using (setIntegral_ball_comp_add_right f 0 x₀ R).symm

/-- For a measure invariant under right addition and under negation, such as an additive Haar
measure on a finite-dimensional real normed space, the integral of `x - x₀` over `ball x₀ R`
vanishes: the centre is the barycentre of the ball. -/
@[simp]
theorem setIntegral_ball_sub_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [MeasurableAdd E] [MeasurableNeg E] {μ : Measure E}
    [μ.IsAddRightInvariant] [μ.IsNegInvariant] (x₀ : E) (R : ℝ) :
    ∫ x in ball x₀ R, (x - x₀) ∂μ = 0 := by
  rw [setIntegral_ball_eq_setIntegral_ball_zero_add]
  simp only [add_sub_cancel_right]
  -- Restricted to the symmetric set `ball 0 R`, `μ` is still invariant under negation.
  have := Measure.isNegInvariant_restrict (μ := μ) (s := ball (0 : E) R) (by simp [neg_ball])
  exact integral_eq_zero_of_odd (g := fun y : E ↦ y) (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- For a measure invariant under right addition and under negation, such as an additive Haar
measure on a finite-dimensional real normed space, the average of the identity over a ball of
positive finite measure is its centre. -/
theorem setAverage_ball_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure E}
    [μ.IsAddRightInvariant] [μ.IsNegInvariant] {x₀ : E} {R : ℝ} (h0 : μ (ball x₀ R) ≠ 0)
    (hR : μ (ball x₀ R) ≠ ⊤) : ⨍ x in ball x₀ R, x ∂μ = x₀ := by
  have hint : IntegrableOn (fun x : E ↦ x - x₀) (ball x₀ R) μ :=
    .of_bound hR.lt_top (continuous_id.sub continuous_const).aestronglyMeasurable R
      (ae_restrict_of_forall_mem measurableSet_ball fun x hx ↦ (mem_ball_iff_norm.1 hx).le)
  have h := integral_add hint (integrableOn_const (C := x₀) hR)
  simp only [sub_add_cancel] at h
  rw [setAverage_eq, h, setIntegral_ball_sub_eq_zero, setIntegral_const, zero_add,
    inv_smul_smul₀ ((measureReal_ne_zero_iff hR).2 h0)]

section LIntegral

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
  {μ : Measure G} [SFinite μ] [μ.IsMulRightInvariant] {f : G → ℝ≥0∞}

/-- Integrating `z ↦ f (x * g z)` against an `s`-finite measure `ν` and then `x` against a
right-invariant `s`-finite measure `μ` factors out `ν univ` by Tonelli's theorem and
right-translation invariance of `μ`. -/
@[to_additive
/-- Integrating `z ↦ f (x + g z)` against an `s`-finite measure `ν` and then `x` against a
right-invariant `s`-finite measure `μ` factors out `ν univ` by Tonelli's theorem and
right-translation invariance of `μ`. -/]
theorem lintegral_lintegral_mul_right (hf : AEMeasurable f μ) {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [SFinite ν] {g : α → G} (hg : AEMeasurable g ν) :
    ∫⁻ x, ∫⁻ z, f (x * g z) ∂ν ∂μ = ν univ * ∫⁻ x, f x ∂μ := by
  have hqmp : QuasiMeasurePreserving (fun q : G × α ↦ q.1 * g q.2) (μ.prod ν) μ :=
    .prod_of_left (measurable_fst.aemeasurable.mul hg.comp_snd)
      (.of_forall fun z ↦ (measurePreserving_mul_right μ (g z)).quasiMeasurePreserving)
  have hm : AEMeasurable (Function.uncurry fun x z ↦ f (x * g z)) (μ.prod ν) :=
    hf.comp_quasiMeasurePreserving hqmp
  rw [lintegral_lintegral_swap hm]
  simp_rw [lintegral_mul_right_eq_self f]
  rw [lintegral_const, mul_comm]

/-- Translating the first variable of a function `K (x, z)` by a function `g z` of the second does
not change its iterated integral, for a right-invariant measure in `x`. -/
@[to_additive
/-- Translating the first variable of a function `K (x, z)` by a function `g z` of the second does
not change its iterated integral, for a right-invariant measure in `x`. -/]
theorem lintegral_lintegral_mul_right_eq_self {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [SFinite ν] {K : G × α → ℝ≥0∞} (hK : Measurable K) {g : α → G} (hg : Measurable g) :
    ∫⁻ x, ∫⁻ z, K (x * g z, z) ∂ν ∂μ = ∫⁻ x, ∫⁻ z, K (x, z) ∂ν ∂μ := by
  have hK' : Measurable fun q : G × α ↦ K (q.1 * g q.2, q.2) :=
    hK.comp ((measurable_fst.mul (hg.comp measurable_snd)).prodMk measurable_snd)
  rw [lintegral_lintegral_swap (f := fun x z ↦ K (x * g z, z)) hK'.aemeasurable,
    lintegral_lintegral_swap (f := fun x z ↦ K (x, z)) hK.aemeasurable]
  exact lintegral_congr fun z ↦ lintegral_mul_right_eq_self (fun x ↦ K (x, z)) (g z)

/-- Integrating `z ↦ f (x / g z)` against an `s`-finite measure `ν` and then `x` against a
right-invariant `s`-finite measure `μ` factors out `ν univ`. -/
@[to_additive
/-- Integrating `z ↦ f (x - g z)` against an `s`-finite measure `ν` and then `x` against a
right-invariant `s`-finite measure `μ` factors out `ν univ`. -/]
theorem lintegral_lintegral_div_right [MeasurableInv G] (hf : AEMeasurable f μ) {α : Type*}
    [MeasurableSpace α] {ν : Measure α} [SFinite ν] {g : α → G} (hg : AEMeasurable g ν) :
    ∫⁻ x, ∫⁻ z, f (x / g z) ∂ν ∂μ = ν univ * ∫⁻ x, f x ∂μ := by
  simp_rw [div_eq_mul_inv]
  exact lintegral_lintegral_mul_right hf hg.inv

/-- Integrating `z ↦ f (x * g z)` over `s` against an `s`-finite measure `ν` and then `x` against
a right-invariant `s`-finite measure `μ` factors out `ν s`. -/
@[to_additive
/-- Integrating `z ↦ f (x + g z)` over `s` against an `s`-finite measure `ν` and then `x` against
a right-invariant `s`-finite measure `μ` factors out `ν s`. -/]
theorem lintegral_setLIntegral_mul_right (hf : AEMeasurable f μ) {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [SFinite ν] {g : α → G} {s : Set α} (hg : AEMeasurable g (ν.restrict s)) :
    ∫⁻ x, ∫⁻ z in s, f (x * g z) ∂ν ∂μ = ν s * ∫⁻ x, f x ∂μ := by
  rw [lintegral_lintegral_mul_right hf hg, Measure.restrict_apply_univ]

/-- Integrating `z ↦ f (x / g z)` over `s` against an `s`-finite measure `ν` and then `x` against
a right-invariant `s`-finite measure `μ` factors out `ν s`. -/
@[to_additive
/-- Integrating `z ↦ f (x - g z)` over `s` against an `s`-finite measure `ν` and then `x` against
a right-invariant `s`-finite measure `μ` factors out `ν s`. -/]
theorem lintegral_setLIntegral_div_right [MeasurableInv G] (hf : AEMeasurable f μ) {α : Type*}
    [MeasurableSpace α] {ν : Measure α} [SFinite ν] {g : α → G} {s : Set α}
    (hg : AEMeasurable g (ν.restrict s)) :
    ∫⁻ x, ∫⁻ z in s, f (x / g z) ∂ν ∂μ = ν s * ∫⁻ x, f x ∂μ := by
  rw [lintegral_lintegral_div_right hf hg, Measure.restrict_apply_univ]

end LIntegral

section Substitution

/-- **Translation onto a weight.** For a left-invariant measure, the substitution `g ↦ x⁻¹ * g`
moves the translation by `x` from `φ` to the weight `f`. -/
@[to_additive (dont_translate := 𝕜) integral_smul_comp_add_left /-- **Translation onto a weight.**
For a left-invariant measure, the substitution `g ↦ -x + g` moves the translation by `x` from `φ` to
the weight `f`. -/]
theorem integral_smul_comp_mul_left {G 𝕜 E : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    {μ : Measure G} [μ.IsMulLeftInvariant] [NormedAddCommGroup E] [NormedSpace ℝ E] [SMul 𝕜 E]
    (f : G → 𝕜) (φ : G → E) (x : G) :
    ∫ g, f g • φ (x * g) ∂μ = ∫ g, f (x⁻¹ * g) • φ g ∂μ := by
  simpa using integral_mul_left_eq_self (fun g ↦ f (x⁻¹ * g) • φ g) x

/-- **Averages of a convolution.** Let `f` be locally integrable and `F` continuous with compact
support on a topological group `G` with a left-invariant measure `μ`, and let `φ : α → G` take
values in a compact set `K` almost everywhere for a finite measure `ρ`. Then `F g • f (φ a * g)` is
integrable in `(a, g)`. -/
@[to_additive (dont_translate := 𝕜) integrable_prod_smul_comp_add_left
/-- **Averages of a convolution.** Let `f` be locally integrable and `F` continuous with compact
support on an additive topological group `G` with a left-invariant measure `μ`, and let `φ : α → G`
take values in a compact set `K` almost everywhere for a finite measure `ρ`. Then
`F g • f (φ a + g)` is integrable in `(a, g)`. -/]
theorem _root_.MeasureTheory.LocallyIntegrable.integrable_prod_smul_comp_mul_left
    {G α 𝕜 E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
    [BorelSpace G] [MeasurableMul₂ G] [MeasurableSpace α] [NormedRing 𝕜] [NormedAddCommGroup E]
    [Module 𝕜 E] [IsBoundedSMul 𝕜 E] {μ : Measure G} [SFinite μ] [μ.IsMulLeftInvariant] {f : G → E}
    (hf : LocallyIntegrable f μ) {F : G → 𝕜} (hF : Continuous F) (hFc : HasCompactSupport F)
    {ρ : Measure α} [IsFiniteMeasure ρ] {φ : α → G} (hφ : Measurable φ) {K : Set G}
    (hK : IsCompact K) (hφK : ∀ᵐ a ∂ρ, φ a ∈ K) :
    Integrable (fun p : α × G ↦ F p.2 • f (φ p.1 * p.2)) (ρ.prod μ) := by
  obtain ⟨B, hB⟩ := hFc.exists_bound_of_continuous hF
  have hFm : StronglyMeasurable F := hF.stronglyMeasurable_of_hasCompactSupport hFc
  -- Only the values of `f` on the compact set `K' = closure (K * tsupport F)` matter.
  set K' := closure (K * tsupport F)
  have hf' : Integrable (K'.indicator f) μ :=
    (integrable_indicator_iff isClosed_closure.measurableSet).2
      (hf.integrableOn_isCompact (hK.mul hFc).closure)
  have hshear : MeasurePreserving (fun p : α × G ↦ (p.1, φ p.1 * p.2)) (ρ.prod μ) (ρ.prod μ) :=
    (MeasurePreserving.id ρ).skew_product (by fun_prop)
      (.of_forall fun a ↦ map_mul_left_eq_self μ (φ a))
  have h := (hshear.integrable_comp_of_integrable (hf'.comp_snd ρ)).bdd_smul B
    (hFm.comp_measurable measurable_snd).aestronglyMeasurable (.of_forall fun p ↦ hB p.2)
  refine h.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hφK] with p hp
  by_cases hp' : p.2 ∈ tsupport F
  · simp [K', indicator_of_mem (subset_closure (mul_mem_mul hp hp'))]
  · simp [image_eq_zero_of_notMem_tsupport hp']

end Substitution

section ActionFubini

variable {G X E : Type*} [MeasurableSpace G] [MeasurableSpace X] [Group G] [MulAction G X]
  [MeasurableSMul₂ G X] {μ : Measure X} [SFinite μ] [SMulInvariantMeasure G X μ]
  {ν : Measure G} [IsFiniteMeasure ν] [NormedAddCommGroup E] {F : X → E}

/-- For an integrable `F` and a finite measure `ν` on `G`, the translates `(x, g) ↦ F (g • x)` are
integrable for `μ.prod ν`. -/
@[to_additive integrable_vadd_prod
/-- For an integrable `F` and a finite measure `ν` on `G`, the translates `(x, g) ↦ F (g +ᵥ x)` are
integrable for `μ.prod ν`. -/]
theorem integrable_smul_prod (hF : Integrable F μ) :
    Integrable (fun p : X × G => F (p.2 • p.1)) (μ.prod ν) := by
  have hqmp : QuasiMeasurePreserving (fun p : X × G => p.2 • p.1) (μ.prod ν) μ :=
    .prod_of_left (measurable_snd.smul measurable_fst).aemeasurable
      (.of_forall fun g => (measurePreserving_smul g μ).quasiMeasurePreserving)
  refine (integrable_prod_iff' (hF.1.comp_quasiMeasurePreserving hqmp)).2
    ⟨ae_of_all _ fun g => (measurePreserving_smul g μ).integrable_comp_of_integrable hF, ?_⟩
  exact (integrable_const (∫ x, ‖F x‖ ∂μ)).congr
    (ae_of_all _ fun g => (integral_smul_eq_self (μ := μ) (fun x => ‖F x‖)).symm)

/-- For an integrable `F` and a finite measure `ν` on `G`,
`∫ (∫ F (g • x) dν(g)) dμ(x) = ν(G) • ∫ F dμ`. -/
@[to_additive
/-- For an integrable `F` and a finite measure `ν` on `G`,
`∫ (∫ F (g +ᵥ x) dν(g)) dμ(x) = ν(G) • ∫ F dμ`. -/]
theorem integral_integral_smul_eq [NormedSpace ℝ E] (hF : Integrable F μ) :
    ∫ x, (∫ g, F (g • x) ∂ν) ∂μ = ν.real univ • ∫ x, F x ∂μ := by
  rw [integral_integral_swap (integrable_smul_prod hF)]
  simp only [integral_smul_eq_self]
  by_cases hE : CompleteSpace E
  · exact integral_const _
  · simp [integral_of_not_completeSpace hE]

end ActionFubini

section Correlation

/-- **Correlation formula.** For a left-invariant s-finite measure `ν` on a group and integrable
`A`, `B`, `(∫ A) (∫ B) = ∫_t ∫_u A(u) B(u t)`: substitute `v = u t` in the double integral. -/
theorem integral_mul_integral_eq_integral_integral_mul {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] (ν : Measure G) [SFinite ν] [ν.IsMulLeftInvariant]
    {L : Type*} [RCLike L] {A B : G → L} (hA : Integrable A ν) (hB : Integrable B ν) :
    (∫ u, A u ∂ν) * (∫ v, B v ∂ν) = ∫ t, ∫ u, A u * B (u * t) ∂ν ∂ν := by
  have hmp := measurePreserving_prod_mul ν ν
  have he := (MeasurableEquiv.shearMulRight G).measurableEmbedding
  have hint : Integrable (fun z : G × G ↦ A z.1 * B z.2) (ν.prod ν) := hA.mul_prod hB
  rw [← integral_prod_mul, ← hmp.integral_comp he]
  exact integral_prod_symm _ ((hmp.integrable_comp_emb he).2 hint)

open scoped ComplexConjugate in
/-- **The autocorrelation is hermitian.** For a left-invariant measure on a group, the
autocorrelation `K t = ∫ g, x g * conj (x (t * g))` of any function `x` satisfies
`K t⁻¹ = conj (K t)`: substitute `g ↦ t * g`. No integrability is needed. -/
theorem integral_mul_conj_inv_mul {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    {μ : Measure G} [μ.IsMulLeftInvariant] {L : Type*} [RCLike L] (x : G → L) (t : G) :
    ∫ g, x g * conj (x (t⁻¹ * g)) ∂μ = conj (∫ g, x g * conj (x (t * g)) ∂μ) := by
  rw [← integral_conj, ← integral_mul_left_eq_self (fun g => x g * conj (x (t⁻¹ * g))) t]
  simp [mul_comm]

/-- Fubini for the convolution of two integrable weights, tested against an a.e. strongly
measurable, essentially bounded function. Only the inner measure must be left invariant. -/
theorem integral_integral_mul_comp_inv_mul_swap {G 𝕜 : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] [RCLike 𝕜]
    {μ ν : Measure G} [SFinite μ] [SFinite ν] [ν.IsMulLeftInvariant]
    {f k F : G → 𝕜} (hf : Integrable f μ) (hk : Integrable k ν) (hF : AEStronglyMeasurable F ν)
    {C : ℝ} (hbound : ∀ᵐ z ∂ν, ‖F z‖ ≤ C) :
    (∫ x, ∫ z, (f x * k (x⁻¹ * z)) * F z ∂ν ∂μ) =
      ∫ z, (∫ x, f x * k (x⁻¹ * z) ∂μ) * F z ∂ν := by
  have hmp := measurePreserving_prod_inv_mul (μ := μ) (ν := ν)
  have hint : Integrable (fun p : G × G ↦ (f p.1 * k (p.1⁻¹ * p.2)) * F p.2) (μ.prod ν) :=
    (hmp.integrable_comp_of_integrable (hf.mul_prod hk)).mul_bdd
      (hF.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
      (Measure.quasiMeasurePreserving_snd.ae hbound)
  rw [integral_integral_swap hint]
  simp_rw [integral_mul_const]

end Correlation

section ConvolutionKernel

variable {G : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableAdd G] {μ : Measure G}
  {k : G → ℝ}

/-- **The row integrals of a convolution kernel.** For a measure invariant under translation and
negation, every row integral `∫⁻ ζ, k (ξ - ζ)` of the kernel `k (ξ - ζ)` of an integrable `k ≥ 0`
equals `∫ k`. -/
theorem lintegral_ofReal_sub_left_eq_ofReal_integral [μ.IsAddLeftInvariant] [MeasurableNeg G]
    [μ.IsNegInvariant] (hk : Integrable k μ) (hk0 : 0 ≤ᵐ[μ] k) (ξ : G) :
    ∫⁻ ζ, ENNReal.ofReal (k (ξ - ζ)) ∂μ = ENNReal.ofReal (∫ η, k η ∂μ) := by
  rw [lintegral_sub_left_eq_self (fun η ↦ ENNReal.ofReal (k η)) ξ,
    ofReal_integral_eq_lintegral_ofReal hk hk0]

/-- **The column integrals of a convolution kernel.** For a right-invariant measure, every column
integral `∫⁻ ξ, k (ξ - ζ)` of the kernel `k (ξ - ζ)` of an integrable `k ≥ 0` equals `∫ k`. -/
theorem lintegral_ofReal_sub_right_eq_ofReal_integral [μ.IsAddRightInvariant]
    (hk : Integrable k μ) (hk0 : 0 ≤ᵐ[μ] k) (ζ : G) :
    ∫⁻ ξ, ENNReal.ofReal (k (ξ - ζ)) ∂μ = ENNReal.ofReal (∫ η, k η ∂μ) := by
  rw [lintegral_sub_right_eq_self (fun η ↦ ENNReal.ofReal (k η)) ζ,
    ofReal_integral_eq_lintegral_ofReal hk hk0]

end ConvolutionKernel

section SMulSet

variable {G α ε E : Type*} [Group G] [MulAction G α] [MeasurableSpace α]
  [MeasurableConstSMul G α] {μ : Measure α} [SMulInvariantMeasure G α μ]

/-- For an invariant measure, an integrand invariant under `g` is integrable on `g • V` exactly
when it is integrable on `V`. -/
theorem integrableOn_smul_set_iff [TopologicalSpace ε] [ContinuousENorm ε] {g : G} {f : α → ε}
    (hf : ∀ x, f (g • x) = f x) (V : Set α) : IntegrableOn f (g • V) μ ↔ IntegrableOn f V μ := by
  rw [← image_smul, (measurePreserving_smul g μ).integrableOn_image
    (measurableEmbedding_const_smul g)]
  exact iff_of_eq (congrArg (IntegrableOn · V μ) (funext hf))

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For an invariant measure, an integrand invariant under `g` has the same integral over
`g • V` as over `V`. No integrability or measurability hypothesis is needed. -/
theorem setIntegral_smul_set {g : G} {f : α → E} (hf : ∀ x, f (g • x) = f x)
    (V : Set α) : ∫ x in g • V, f x ∂μ = ∫ x in V, f x ∂μ := by
  rw [← image_smul, (measurePreserving_smul g μ).setIntegral_image_emb
    (measurableEmbedding_const_smul g) f V]
  simp_rw [hf]

end SMulSet

section Translation

variable {G 𝕜 : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableConstVAdd Gᵃᵒᵖ G]
  {μ : Measure G} [μ.IsAddRightInvariant] [NormedCommRing 𝕜] [NormedSpace ℝ 𝕜]

/-- Pairing an increment with a scalar function transfers the translation to the scalar
function with the opposite step. It suffices that the translated pairing is integrable.
If the untranslated pairing is not integrable, both integrals vanish by convention. -/
theorem _root_.MeasureTheory.Integrable.integral_smul_comp_add_sub_eq
    {R F : Type*} [Ring R] [NormedAddCommGroup F] [NormedSpace ℝ F] [Module R F]
    {f : G → F} {φ : G → R} {v : G}
    (h₁ : Integrable (fun y => φ (y - v) • f y) μ) :
    ∫ x, φ x • (f (x + v) - f x) ∂μ = ∫ y, (φ (y - v) - φ y) • f y ∂μ := by
  have hadd : MeasurePreserving (· + v) μ μ := measurePreserving_vadd (AddOpposite.op v) μ
  have h₂ : Integrable (fun x => φ x • f (x + v)) μ := by
    simpa [Function.comp_def] using (hadd.integrable_comp h₁.1).2 h₁
  simp only [smul_sub, sub_smul]
  by_cases h₀ : Integrable (fun y => φ y • f y) μ
  · rw [integral_sub h₂ h₀, integral_sub h₁ h₀]
    congr 1
    simpa using integral_vadd_eq_self (μ := μ) (fun y => φ (y - v) • f y) (g := AddOpposite.op v)
  · rw [integral_undef, integral_undef]
    · exact fun h => h₀ (by simpa [Pi.sub_def] using h₁.sub h)
    · exact fun h => h₀ (by simpa [Pi.sub_def] using h₂.sub h)

/-- Moving a translation from the integrable function `w` onto the a.e. strongly measurable,
essentially bounded function `φ` (the hypothesis `MemLp φ ∞ μ`) inside an integral:
`∫ (w (· + a) - w) * φ = ∫ (φ (· - a) - φ) * w`. Only right translations need to be measurable,
which `[MeasurableConstVAdd Gᵃᵒᵖ G]` expresses; `[MeasurableAdd G]` provides it. -/
theorem integral_comp_add_sub_mul_eq {w φ : G → 𝕜} (hw : Integrable w μ) (hφ : MemLp φ ∞ μ)
    (a : G) : ∫ x, (w (x + a) - w x) * φ x ∂μ = ∫ y, (φ (y - a) - φ y) * w y ∂μ := by
  have hsub : MeasurePreserving (· - a) μ μ := by
    simp only [sub_eq_add_neg]
    exact measurePreserving_vadd (AddOpposite.op (-a)) μ
  simp_rw [mul_comm (_ - _) (φ _)]
  exact Integrable.integral_smul_comp_add_sub_eq (φ := φ) (f := w) (v := a)
    (hw.mul_of_top_right (hφ.comp_measurePreserving hsub))

end Translation

/-- Translating by `s ∈ [c, d]` bounds the set Lebesgue integral of `t ↦ g (t - s)` over
`(a, b]` by the integral of `g` over `[a - d, b - c]`, for any right-invariant measure on an
ordered additive commutative group. -/
theorem setLIntegral_Ioc_comp_sub_le {G : Type*} [AddCommGroup G] [PartialOrder G]
    [IsOrderedAddMonoid G] [MeasurableSpace G] [MeasurableAdd G] {μ : Measure G}
    [μ.IsAddRightInvariant] (g : G → ℝ≥0∞) {a b c d s : G} (hs : s ∈ Set.Icc c d) :
    ∫⁻ t in Set.Ioc a b, g (t - s) ∂μ ≤ ∫⁻ u in Set.Icc (a - d) (b - c), g u ∂μ := by
  have hsub : Set.Ioc a b ⊆ (fun t : G ↦ t - s) ⁻¹' Set.Icc (a - d) (b - c) := by
    intro t ht
    exact ⟨sub_le_sub ht.1.le hs.2, sub_le_sub ht.2 hs.1⟩
  refine (lintegral_mono_set hsub).trans_eq ?_
  simpa [sub_eq_add_neg] using (measurePreserving_sub_right μ s).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.subRight s).measurableEmbedding g (Set.Icc (a - d) (b - c))

section TranslationScaling

variable {G 𝕜 E : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G] {μ : Measure G}
  [μ.IsMulLeftInvariant] [NormedDivisionRing 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module 𝕜 E] [NormSMulClass 𝕜 E] [SMulCommClass ℝ 𝕜 E]

/-- If a left translate `x ↦ f (g * x)` of a function is a scalar multiple `c • f` with `c ≠ 1`,
then the integral of `f` against a left-invariant measure is `0`. For `c = -1` this is
`MeasureTheory.integral_eq_zero_of_mul_left_eq_neg`; the typical use is the integral of a
character over a subgroup on which it is nontrivial. -/
@[to_additive (dont_translate := 𝕜) integral_eq_zero_of_add_left_eq_smul
  /-- If a left translate `x ↦ f (g + x)` of a function is a scalar multiple `c • f` with
  `c ≠ 1`, then the integral of `f` against a left-invariant measure is `0`. For `c = -1` this is
  `MeasureTheory.integral_eq_zero_of_add_left_eq_neg`; the typical use is the integral of a
  character over a subgroup on which it is nontrivial. -/]
theorem integral_eq_zero_of_mul_left_eq_smul {f : G → E} {g : G} {c : 𝕜} (hc : c ≠ 1)
    (hf : ∀ x, f (g * x) = c • f x) : ∫ x, f x ∂μ = 0 := by
  have h : c • ∫ x, f x ∂μ = ∫ x, f x ∂μ := by
    simp_rw [← integral_smul, ← hf, integral_mul_left_eq_self]
  have h' : (1 - c) • ∫ x, f x ∂μ = 0 := by rw [sub_smul, one_smul, h, sub_self]
  exact (smul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr hc.symm)

end TranslationScaling

section RightTranslates

variable {G E : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {μ : Measure G}

/-- If right translation by each `m i` preserves `μ`, and the right translates `g ↦ F (g * m i)`
of a function `F` add up to zero, then the integral of `F` is zero. -/
theorem integral_eq_zero_of_sum_comp_mul_right_eq_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    {m : ι → G} (hpres : ∀ i, MeasurePreserving (· * m i) μ μ) {F : G → E}
    (hsum : ∀ g, ∑ i, F (g * m i) = 0) : ∫ g, F g ∂μ = 0 := by
  by_cases hF : Integrable F μ
  swap
  · exact integral_undef hF
  have h : (Fintype.card ι : ℝ) • ∫ g, F g ∂μ = 0 :=
    calc _ = ∑ i, ∫ g, F (g * m i) ∂μ := by
          simp [(hpres _).integral_comp (measurableEmbedding_mulRight _) F, Finset.card_univ,
            Nat.cast_smul_eq_nsmul]
      _ = ∫ g, ∑ i, F (g * m i) ∂μ :=
          (integral_finsetSum _ fun i _ ↦ (hpres i).integrable_comp_of_integrable hF).symm
      _ = 0 := by simp [hsum]
  exact (smul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

end RightTranslates

section Section

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableAdd₂ X] [MeasurableAdd₂ Y] [MeasurableNeg Y] {μ : Measure X} {ν : Measure Y}
  [SFinite μ] [SFinite ν] [μ.IsAddLeftInvariant] [ν.IsAddLeftInvariant] [ν.IsNegInvariant]
  {ι : Y → X} {p : X → Y}

/-- **A shear along a section.** Let `μ` on `X` and `ν` on `Y` be s-finite translation-invariant
measures on additive groups, with `ν` also invariant under negation, and let `ι : Y → X` and
`p : X → Y` be measurable maps with `p (ι y + x) = y + p x`. Then the map
`(x, y) ↦ (ι (y - p x) + x, p x)` preserves `μ.prod ν`. -/
theorem measurePreserving_section_shear (hι : Measurable ι) (hp : Measurable p)
    (h_sec : ∀ (y : Y) (x : X), p (ι y + x) = y + p x) :
    MeasurePreserving (fun q : X × Y ↦ (ι (q.2 - p q.1) + q.1, p q.1)) (μ.prod ν) (μ.prod ν) := by
  -- The map is a composite of three shears and two swaps of the factors.
  have shear₁ : MeasurePreserving (fun q : X × Y ↦ (q.1, -p q.1 + q.2)) (μ.prod ν) (μ.prod ν) :=
    (MeasurePreserving.id μ).skew_product (g := fun x y ↦ -p x + y) (by fun_prop)
      (.of_forall fun x ↦ map_add_left_eq_self ν (-p x))
  have shear₂ : MeasurePreserving (fun q : Y × X ↦ (q.1, ι q.1 + q.2)) (ν.prod μ) (ν.prod μ) :=
    (MeasurePreserving.id ν).skew_product (g := fun y x ↦ ι y + x) (by fun_prop)
      (.of_forall fun y ↦ map_add_left_eq_self μ (ι y))
  have shear₃ : MeasurePreserving (fun q : X × Y ↦ (q.1, p q.1 - q.2)) (μ.prod ν) (μ.prod ν) :=
    (MeasurePreserving.id μ).skew_product (g := fun x y ↦ p x - y) (by fun_prop)
      (.of_forall fun x ↦ ν.map_sub_left_eq_self (p x))
  have h_eq : (fun q : X × Y ↦ (ι (q.2 - p q.1) + q.1, p q.1)) =
      (fun q ↦ (q.1, p q.1 - q.2)) ∘ Prod.swap ∘ (fun q ↦ (q.1, ι q.1 + q.2)) ∘
        Prod.swap ∘ fun q ↦ (q.1, -p q.1 + q.2) := by
    ext q
    · simp [neg_add_eq_sub]
    · simp [h_sec, neg_add_eq_sub]
  rw [h_eq]
  exact shear₃.comp (Measure.measurePreserving_swap.comp
    (shear₂.comp (Measure.measurePreserving_swap.comp shear₁)))

/-- **Integrals that split along a section.** Let `μ` on `X` and `ν` on `Y` be s-finite
translation-invariant measures on additive groups, with `ν` also invariant under negation, let
`ι : Y → X` and `p : X → Y` be measurable maps with `p (ι y + x) = y + p x`, and let `K` be a
measurable set. If `f (ι y + x) = c x * a (y + p x)` whenever `p x ∈ K`, then `∫ f ∂μ` times the
measure of `K` is the integral of `c` over `p ⁻¹' K` times `∫ a ∂ν`. -/
theorem integral_mul_measureReal_eq_mul_of_section [MeasurableNeg X] {𝕜 : Type*} [RCLike 𝕜]
    (hι : Measurable ι) (hp : Measurable p) (h_sec : ∀ (y : Y) (x : X), p (ι y + x) = y + p x)
    {K : Set Y} (hK : MeasurableSet K) {f c : X → 𝕜} {a : Y → 𝕜}
    (hf : ∀ (y : Y) (x : X), p x ∈ K → f (ι y + x) = c x * a (y + p x)) :
    (∫ x, f x ∂μ) * (ν.real K : 𝕜) = (∫ x in p ⁻¹' K, c x ∂μ) * ∫ y, a y ∂ν := by
  -- The map `e (x, y) = (ι (y - p x) + x, p x)` preserves `μ × ν` and carries
  -- `f x * 𝟙_K y` back to `𝟙_(p ⁻¹' K) x * c x * a y`.
  have h_sub (x : X) (y : Y) : p (x - ι y) = p x - y := by
    simpa [eq_sub_iff_add_eq'] using (h_sec y (x - ι y)).symm
  let e : X × Y ≃ᵐ X × Y :=
    { toFun q := (ι (q.2 - p q.1) + q.1, p q.1)
      invFun q := (q.1 - ι (p q.1 - q.2), p q.1)
      left_inv _ := by simp [h_sec]
      right_inv _ := by simp [h_sub]
      measurable_toFun := by dsimp; fun_prop
      measurable_invFun := by dsimp; fun_prop }
  have he : MeasurePreserving e (μ.prod ν) (μ.prod ν) :=
    measurePreserving_section_shear hι hp h_sec
  calc
    _ = ∫ q : X × Y, f q.1 * K.indicator 1 q.2 ∂μ.prod ν := by
      simp [integral_prod_mul f, integral_indicator hK, Measure.real, RCLike.real_smul_eq_coe_mul,
        mul_comm]
    _ = ∫ q : X × Y, (p ⁻¹' K).indicator c q.1 * a q.2 ∂μ.prod ν := by
      rw [← he.integral_comp']
      refine integral_congr_ae (.of_forall fun q ↦ ?_)
      by_cases hq : p q.1 ∈ K <;> simp [e, hf, hq]
    _ = _ := by rw [integral_prod_mul, integral_indicator (hp hK)]

/-- **Integrals that split along a section, for `ν K = 1`.** In the situation of
`integral_mul_measureReal_eq_mul_of_section`, if `ν K = 1` and `f (ι y + x) = c x * a (y + p x)`
whenever `p x ∈ K`, then `∫ f ∂μ` is the integral of `c` over `p ⁻¹' K` times `∫ a ∂ν`. -/
theorem integral_eq_mul_of_section [MeasurableNeg X] {𝕜 : Type*} [RCLike 𝕜] (hι : Measurable ι)
    (hp : Measurable p) (h_sec : ∀ (y : Y) (x : X), p (ι y + x) = y + p x) {K : Set Y}
    (hK : MeasurableSet K) (K_one : ν K = 1) {f c : X → 𝕜} {a : Y → 𝕜}
    (hf : ∀ (y : Y) (x : X), p x ∈ K → f (ι y + x) = c x * a (y + p x)) :
    ∫ x, f x ∂μ = (∫ x in p ⁻¹' K, c x ∂μ) * ∫ y, a y ∂ν := by
  rw [← integral_mul_measureReal_eq_mul_of_section hι hp h_sec hK hf, measureReal_def, K_one,
    ENNReal.toReal_one, RCLike.ofReal_one, mul_one]

end Section

end TauCeti
