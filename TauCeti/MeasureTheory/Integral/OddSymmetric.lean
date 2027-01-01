/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Measure.Prod

/-!
# Integrals of odd and even functions over symmetric domains

An odd integrand into a real normed space integrates to zero over an interval `[-R, R]`
symmetric about the origin, and more generally against any measure invariant under negation.
In particular a law invariant under negation has mean zero. An even integrand integrates over
`[-R, R]` to twice its integral from `0` to `R`. Oddness and evenness are only needed almost
everywhere; pointwise versions follow from `Filter.Eventually.of_forall`.

The odd and even interval results and the negation-invariant-measure results need no integrability
hypothesis. The substitution `t ↦ -t` is used in two ways
(`intervalIntegral.integral_comp_neg`). On `[-R, R]`, which it carries to itself, it identifies the
integral of `g` with that of `t ↦ g (-t)`; for odd `g` this is the negative of the original
integral, and in a real vector space an element equal to its own negative is zero. On `0..R` it
carries the interval to `(-R)..0`, so for even `g` the integrals over `(-R)..0` and `0..R` agree:
this is the reflection `∫ t in 0..-R, g t = -∫ t in 0..R, g t`, and splitting `[-R, R]` at `0`
gives the doubling formula. When `g` fails to be integrable, both sides of each of these statements
are `0`.

On the whole line the same substitution folds the integral of `g` onto `(0, ∞)`:
`∫ x, g x = ∫ x in Ioi 0, (g x + g (-x))`
(`MeasureTheory.integral_eq_setIntegral_Ioi_add_comp_neg`), and for an odd kernel `k`,
`∫ x, f x * k x = ∫ x in Ioi 0, (f x - f (-x)) * k x`
(`MeasureTheory.integral_mul_eq_setIntegral_Ioi_of_odd`). Unlike the results above, these two
require integrability (of `g`, respectively of `f * k`), since splitting the line at `0` uses it.
On a product `μ.prod ν` whose second factor `ν` is invariant under negation, an integrable `g` may
be symmetrized in the second variable:
`∫ z, (g z + g (z.1, -z.2)) ∂μ.prod ν = 2 • ∫ z, g z ∂μ.prod ν`
(`MeasureTheory.integral_add_comp_neg_snd`).
In the same way, for a negation-invariant measure `μ` and a measurable set `s` disjoint from its
reflection `-s`, the integral of an integrable `g` over `s ∪ -s` folds onto `s`:
`∫ x in s ∪ -s, g x ∂μ = ∫ x in s, (g x + g (-x)) ∂μ`
(`MeasureTheory.setIntegral_union_neg_eq_setIntegral_add_comp_neg`).
For any `f` interval integrable over `(-H)..H` and `(-T)..T`, the integrals over these two intervals
differ by `∫ t in T..H, (f (-t) + f t)`
(`intervalIntegral.integral_sub_integral_eq_integral_comp_neg_add`).

Dually, for a negation-invariant measure `μ`, the integral of an even function `φ` over
`{y | 0 ≤ g y}`, for any almost-everywhere measurable odd `g : G → ℝ` with null zero locus, equals
half of `∫ y, φ y ∂μ` (`MeasureTheory.setIntegral_setOf_nonneg_of_even`). Negation carries
`{y | 0 ≤ g y}` onto `{y | g y ≤ 0}` up to a null set, so `φ` is integrable on the first set only if
it is integrable on the whole space; again no integrability hypothesis is needed. On a
finite-dimensional real normed space with an additive Haar measure, every nonzero continuous linear
functional has null kernel, yielding the half-space formula
`MeasureTheory.setIntegral_halfSpace_of_even`.

## Main results

* `intervalIntegral.integral_eq_zero_of_odd` — `∫ t in -R..R, g t = 0` for almost-everywhere odd
  `g`.
* `intervalIntegral.integral_eq_two_smul_of_even` — `∫ t in -R..R, g t = 2 • ∫ t in 0..R, g t` for
  almost-everywhere even `g`.
* `intervalIntegral.integral_zero_neg_of_even` — `∫ t in 0..-R, g t = -∫ t in 0..R, g t` for
  almost-everywhere even `g`.
* `intervalIntegral.integral_sub_integral_eq_integral_comp_neg_add` —
  `(∫ t in -H..H, f t) - ∫ t in -T..T, f t = ∫ t in T..H, (f (-t) + f t)` for `f` interval
  integrable over both symmetric intervals.
* `MeasureTheory.integral_eq_zero_of_odd` — `∫ x, g x ∂μ = 0` for almost-everywhere odd `g`
  and a measure `μ` invariant under negation.
* `MeasureTheory.integral_prod_pow_eq_zero_of_odd` — `∫ v, ∏ i ∈ s, v i ^ A i ∂μ = 0` for a
  monomial of odd total degree and a measure `μ` on `ι → R` invariant under negation.
* `MeasureTheory.setIntegral_eq_zero_of_odd` — `∫ x in s, g x ∂μ = 0` for almost-everywhere odd
  `g`, a set `s` with `-s = s`, and a measure `μ` invariant under negation.
* `MeasureTheory.integral_eq_setIntegral_Ioi_add_comp_neg` — `∫ x, g x = ∫ x in Ioi 0, (g x +
  g (-x))` for integrable `g : ℝ → E`.
* `MeasureTheory.Integrable.comp_neg_snd`, `MeasureTheory.integral_add_comp_neg_snd` — for
  integrable `g` on a product whose second factor is invariant under negation, `z ↦ g (z.1, -z.2)`
  is integrable and `∫ z, (g z + g (z.1, -z.2)) ∂μ.prod ν = (2 : ℝ) • ∫ z, g z ∂μ.prod ν`.
* `TauCeti.setLIntegral_Ioi_add_smul_add_setLIntegral_Ioi_add_smul_neg` — for `f : E → ℝ≥0∞` on a
  real vector space, the lower integrals over two opposite rays add up to the one over the line.
* `MeasureTheory.setIntegral_union_neg_eq_setIntegral_add_comp_neg` — `∫ x in s ∪ -s, g x ∂μ =
  ∫ x in s, (g x + g (-x)) ∂μ` for negation-invariant `μ`, measurable `s` disjoint from `-s`, and
  `g` integrable on `s ∪ -s`.
* `MeasureTheory.setLIntegral_union_neg_eq_setLIntegral_add_comp_neg` — the same for the lower
  integral of `g : G → ℝ≥0∞`, almost-everywhere measurable on `s`.
* `MeasureTheory.integral_mul_eq_setIntegral_Ioi_of_odd` — `∫ x, f x * k x = ∫ x in Ioi 0,
  (f x - f (-x)) * k x` for almost-everywhere odd `k` with `f * k` integrable.
* `MeasureTheory.setIntegral_setOf_nonneg_of_even` — `∫ y in {y | 0 ≤ g y}, φ y ∂μ =
  (2 : ℝ)⁻¹ • ∫ y, φ y ∂μ` for almost-everywhere even `φ`, almost-everywhere measurable and
  almost-everywhere odd `g` with null zero set, and negation-invariant `μ`.
* `MeasureTheory.integral_eq_two_smul_setIntegral_Ioi_of_even` — the whole-line integral is twice
  the positive half-line integral for almost-everywhere even integrands and negation-invariant
  measures on `ℝ` with no atom at zero.
* `MeasureTheory.setIntegral_halfSpace_of_even` — `∫ y in {y | 0 ≤ L y}, φ y ∂μ =
  (2 : ℝ)⁻¹ • ∫ y, φ y ∂μ` for almost-everywhere even `φ`, nonzero `L : E →L[ℝ] ℝ`, and additive
  Haar measure `μ`.
* `MeasureTheory.setIntegral_Ioo_eq_two_smul_of_even` — `∫ x in Ioo (-w) w, g x =
  (2 : ℝ) • ∫ x in 0..w, g x` for `0 ≤ w` and `g` even almost everywhere on `(-w, w)` only.

## References

The folding over `s ∪ -s` generalizes a lemma of the closed Tau Ceti PR #62527 by bjbraams
(<https://github.com/TauCetiProject/TauCeti/pull/62527>).
-/

public section

namespace intervalIntegral

/-- **An almost-everywhere odd integrand integrates to zero over a symmetric interval.** No
integrability hypothesis is needed: the substitution `t ↦ -t` maps `[-R, R]` to itself, so the
integral equals its own negative. Pointwise oddness gives the hypothesis via
`Filter.Eventually.of_forall`. -/
@[simp]
theorem integral_eq_zero_of_odd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hodd : ∀ᵐ t, g (-t) = -g t) (R : ℝ) :
    ∫ t in (-R)..R, g t = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := -R) (b := R) g
  rw [neg_neg, intervalIntegral.integral_congr_ae (hodd.mono fun t ht _ ↦ ht),
    intervalIntegral.integral_neg, neg_eq_iff_add_eq_zero, ← two_smul ℝ] at h
  -- `h` says twice the integral vanishes; in a real vector space that forces `0`.
  exact (smul_eq_zero.1 h).resolve_left two_ne_zero

/-- The integral from `0` to `-R` of an almost-everywhere even integrand is the negative of its
integral from `0` to `R`. No integrability hypothesis is needed. -/
theorem integral_zero_neg_of_even {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (heven : ∀ᵐ t, g (-t) = g t) (R : ℝ) :
    ∫ t in (0 : ℝ)..-R, g t = -∫ t in (0 : ℝ)..R, g t := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := R) g
  rw [intervalIntegral.integral_congr_ae (heven.mono fun t ht _ ↦ ht), neg_zero] at h
  rw [h, intervalIntegral.integral_symm]

open MeasureTheory Set in
/-- **An almost-everywhere even integrand integrates over `[-R, R]` to twice its integral from
`0` to `R`.** Here `R : ℝ` is arbitrary, and no integrability hypothesis is needed: since
`uIcc 0 R ⊆ uIcc (-R) R`, if `g` is not interval integrable from `0` to `R` then it is not
interval integrable from `-R` to `R`, and both sides are `0`. -/
theorem integral_eq_two_smul_of_even {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (heven : ∀ᵐ t, g (-t) = g t) (R : ℝ) :
    ∫ t in (-R)..R, g t = (2 : ℝ) • ∫ t in (0 : ℝ)..R, g t := by
  by_cases hg : IntervalIntegrable g volume 0 R
  · have h1 : IntervalIntegrable g volume (-R) 0 := by
      simpa using ((IntervalIntegrable.iff_comp_neg (f := g)).1 hg).symm.congr_ae
        (ae_restrict_of_ae heven)
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 hg,
      intervalIntegral.integral_symm 0 (-R), integral_zero_neg_of_even heven, neg_neg, two_smul]
  · rw [intervalIntegral.integral_undef hg, smul_zero]
    refine intervalIntegral.integral_undef fun h ↦ hg (h.mono_set (uIcc_subset_uIcc
      (mem_uIcc.2 ?_) right_mem_uIcc))
    rcases le_total 0 R with hR | hR
    · exact Or.inl ⟨by linarith, hR⟩
    · exact Or.inr ⟨hR, by linarith⟩

open MeasureTheory Set in
/-- The integrals of `f` over `(-H)..H` and `(-T)..T` differ by the integral over `T..H` of the
sum of the values at `-t` and `t`. Here `H` and `T` are arbitrary real numbers, and `f` is interval
integrable over both symmetric intervals. -/
theorem integral_sub_integral_eq_integral_comp_neg_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {H T : ℝ} (hH : IntervalIntegrable f volume (-H) H)
    (hT : IntervalIntegrable f volume (-T) T) :
    (∫ t in (-H)..H, f t) - ∫ t in (-T)..T, f t = ∫ t in T..H, (f (-t) + f t) := by
  have h₀ (R : ℝ) : (0 : ℝ) ∈ uIcc (-R) R :=
    mem_uIcc.2 ((le_total 0 R).imp (fun h ↦ ⟨by linarith, h⟩) fun h ↦ ⟨h, by linarith⟩)
  have hleft {R : ℝ} (h : IntervalIntegrable f volume (-R) R) :
      IntervalIntegrable f volume (-R) 0 :=
    h.mono_set (uIcc_subset_uIcc left_mem_uIcc (h₀ R))
  have hlow : IntervalIntegrable f volume (-T) (-H) := (hleft hT).trans (hleft hH).symm
  have hneg : IntervalIntegrable (fun t ↦ f (-t)) volume T H := by
    simpa only [neg_neg] using (IntervalIntegrable.iff_comp_neg (f := f)).1 hlow
  -- Reflect the lower segment so both integrals run from `T` to `H`.
  rw [intervalIntegral.integral_interval_sub_interval_comm hH hT hlow.symm,
    intervalIntegral.integral_add hneg (hT.symm.trans (hlow.trans hH)),
    intervalIntegral.integral_comp_neg, intervalIntegral.integral_symm T H, sub_neg_eq_add]

end intervalIntegral

namespace MeasureTheory

/-- **An almost-everywhere odd integrand integrates to zero against a measure invariant under
negation.** No integrability hypothesis is needed: the substitution `x ↦ -x` preserves the
measure, so the integral equals its own negative. Pointwise oddness gives the hypothesis via
`Filter.Eventually.of_forall`. -/
theorem integral_eq_zero_of_odd {G E : Type*} [MeasurableSpace G] [InvolutiveNeg G]
    [MeasurableNeg G] [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure G} [μ.IsNegInvariant]
    {g : G → E} (hodd : ∀ᵐ x ∂μ, g (-x) = -g x) : ∫ x, g x ∂μ = 0 := by
  have h := (Measure.measurePreserving_neg μ).integral_comp measurableEmbedding_neg g
  rw [integral_congr_ae hodd, integral_neg] at h
  rw [neg_eq_iff_add_eq_zero, ← two_smul ℝ] at h
  exact (smul_eq_zero.1 h).resolve_left two_ne_zero

section Prod

variable {α G E : Type*} [MeasurableSpace α] [MeasurableSpace G] [Neg G] [MeasurableNeg G]
  {μ : Measure α} {ν : Measure G} [ν.IsNegInvariant]

/-- An integrable function on a product whose second factor is invariant under negation stays
integrable after negating the second variable. -/
theorem Integrable.comp_neg_snd [TopologicalSpace E] [ContinuousENorm E] {g : α × G → E}
    (hg : Integrable g (μ.prod ν)) : Integrable (fun z ↦ g (z.1, -z.2)) (μ.prod ν) :=
  ((MeasurePreserving.id μ).prodMap_of_sfinite_imp
    (Measure.measurePreserving_neg ν) id).integrable_comp_of_integrable hg

/-- **Symmetrization in the second variable.** For an integrable `g` on a product whose second
factor is invariant under negation,
`∫ z, (g z + g (z.1, -z.2)) ∂μ.prod ν = 2 • ∫ z, g z ∂μ.prod ν`. -/
theorem integral_add_comp_neg_snd [NormedAddCommGroup E] [NormedSpace ℝ E] {g : α × G → E}
    (hg : Integrable g (μ.prod ν)) :
    ∫ z, (g z + g (z.1, -z.2)) ∂μ.prod ν = (2 : ℝ) • ∫ z, g z ∂μ.prod ν := by
  have hp := (MeasurePreserving.id μ).prodMap_of_sfinite_imp (Measure.measurePreserving_neg ν) id
  have h := integral_map hp.aemeasurable (hp.map_eq.symm ▸ hg.aestronglyMeasurable)
  rw [hp.map_eq] at h
  rw [integral_add hg hg.comp_neg_snd, two_smul]
  exact congrArg _ h.symm

end Prod

/-- **Odd mixed moments vanish.** A monomial of odd total degree in the coordinates integrates to
zero against a measure on `ι → R` invariant under negation. No integrability hypothesis is needed.
-/
theorem integral_prod_pow_eq_zero_of_odd {ι R : Type*} [NormedCommRing R] [NormedSpace ℝ R]
    [MeasurableSpace R] [MeasurableNeg R] {μ : Measure (ι → R)} [μ.IsNegInvariant]
    {s : Finset ι} {A : ι → ℕ} (hA : Odd (∑ i ∈ s, A i)) :
    ∫ v, ∏ i ∈ s, v i ^ A i ∂μ = 0 := by
  refine integral_eq_zero_of_odd (ae_of_all _ fun v ↦ ?_)
  simp_rw [Pi.neg_apply, neg_pow (v _), Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    hA.neg_one_pow, neg_one_mul]

open scoped Pointwise in
/-- **An almost-everywhere odd integrand integrates to zero over a symmetric set** against a
measure invariant under negation. Restricting to a set `s` with `-s = s` keeps the measure
invariant under negation (`MeasureTheory.Measure.isNegInvariant_restrict`), so this is
`MeasureTheory.integral_eq_zero_of_odd` for the restricted measure. -/
theorem setIntegral_eq_zero_of_odd {G E : Type*} [MeasurableSpace G] [InvolutiveNeg G]
    [MeasurableNeg G] [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure G} [μ.IsNegInvariant]
    {s : Set G} (hsymm : -s = s) {g : G → E} (hodd : ∀ᵐ x ∂μ, g (-x) = -g x) :
    ∫ x in s, g x ∂μ = 0 :=
  have := Measure.isNegInvariant_restrict (μ := μ) hsymm
  integral_eq_zero_of_odd (ae_restrict_of_ae hodd)

open scoped Pointwise in
/-- **Folding an integral over a symmetric set.** For a measurable set `s` disjoint from its
reflection `-s` and a measure invariant under negation, the integral of a function integrable on
`s ∪ -s` folds onto `s`: `∫ x in s ∪ -s, g x ∂μ = ∫ x in s, (g x + g (-x)) ∂μ`. -/
theorem setIntegral_union_neg_eq_setIntegral_add_comp_neg {G E : Type*} [MeasurableSpace G]
    [InvolutiveNeg G] [MeasurableNeg G] [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure G}
    [μ.IsNegInvariant] {s : Set G} (hs : MeasurableSet s) (hd : Disjoint s (-s)) {g : G → E}
    (hg : IntegrableOn g (s ∪ -s) μ) :
    ∫ x in s ∪ -s, g x ∂μ = ∫ x in s, (g x + g (-x)) ∂μ := by
  have hmp := (Measure.measurePreserving_neg μ).restrict_preimage_emb measurableEmbedding_neg (-s)
  rw [Set.neg_preimage, neg_neg] at hmp
  have hleft := hg.mono_set Set.subset_union_left
  have hright := hg.mono_set Set.subset_union_right
  have hneg : IntegrableOn (fun x ↦ g (-x)) s μ :=
    (hmp.integrable_comp_emb measurableEmbedding_neg).2 hright
  rw [setIntegral_union hd hs.neg hleft hright, integral_add hleft hneg,
    ← hmp.integral_comp measurableEmbedding_neg]

open scoped Pointwise ENNReal in
/-- **Folding a lower integral over a symmetric set.** For a measurable set `s` disjoint from its
reflection `-s` and a measure invariant under negation, the lower integral of a function that is
almost-everywhere measurable on `s` folds onto `s`:
`∫⁻ x in s ∪ -s, g x ∂μ = ∫⁻ x in s, (g x + g (-x)) ∂μ`. -/
theorem setLIntegral_union_neg_eq_setLIntegral_add_comp_neg {G : Type*} [MeasurableSpace G]
    [InvolutiveNeg G] [MeasurableNeg G] {μ : Measure G} [μ.IsNegInvariant] {s : Set G}
    (hs : MeasurableSet s) (hd : Disjoint s (-s)) {g : G → ℝ≥0∞}
    (hg : AEMeasurable g (μ.restrict s)) :
    ∫⁻ x in s ∪ -s, g x ∂μ = ∫⁻ x in s, (g x + g (-x)) ∂μ := by
  have hmp := (Measure.measurePreserving_neg μ).restrict_preimage_emb measurableEmbedding_neg (-s)
  rw [Set.neg_preimage, neg_neg] at hmp
  rw [lintegral_union hs.neg hd, lintegral_add_left' hg,
    ← hmp.lintegral_comp_emb measurableEmbedding_neg]

open scoped Pointwise in
/-- An integral over the real line is the integral over `(0, ∞)` of the sum of the values at `x`
and `-x`: the substitution `x ↦ -x` carries `(-∞, 0]` onto `[0, ∞)`. -/
theorem integral_eq_setIntegral_Ioi_add_comp_neg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} (hg : Integrable g) :
    ∫ x, g x = ∫ x in Set.Ioi 0, (g x + g (-x)) := by
  have hu : Set.Ioi (0 : ℝ) ∪ -Set.Ioi 0 = {0}ᶜ := by
    rw [Set.neg_Ioi, neg_zero, Set.union_comm, Set.Iio_union_Ioi]
  rw [← setIntegral_union_neg_eq_setIntegral_add_comp_neg measurableSet_Ioi ?_ hg.integrableOn, hu,
    restrict_compl_singleton]
  rw [Set.neg_Ioi, neg_zero]
  exact Set.disjoint_left.2 fun _ h h' ↦ lt_asymm (Set.mem_Ioi.1 h) (Set.mem_Iio.1 h')

open Set in
open scoped ENNReal in
/-- The integrals of a function over the two opposite rays from `x` in the directions `v` and `-v`
add up to its integral over the line. -/
theorem _root_.TauCeti.setLIntegral_Ioi_add_smul_add_setLIntegral_Ioi_add_smul_neg {E : Type*}
    [AddCommGroup E] [Module ℝ E] (f : E → ℝ≥0∞) (x v : E) :
    (∫⁻ r in Ioi (0 : ℝ), f (x + r • v)) + ∫⁻ r in Ioi (0 : ℝ), f (x + r • -v) =
      ∫⁻ r : ℝ, f (x + r • v) := by
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
    measurableEmbedding_neg (fun r : ℝ => f (x + r • v)) (Iio 0)
  simp only [neg_preimage, neg_Iio, neg_zero] at h
  simp only [smul_neg, ← neg_smul, h]
  rw [add_comm, setLIntegral_congr Ioi_ae_eq_Ici, ← compl_Iio,
    lintegral_add_compl _ measurableSet_Iio]

/-- Integrating `f` against an almost-everywhere odd kernel `k` over the real line only sees the
odd part of `f`: `∫ x, f x * k x = ∫ x in Ioi 0, (f x - f (-x)) * k x`. This folds the integral
onto `(0, ∞)` by `MeasureTheory.integral_eq_setIntegral_Ioi_add_comp_neg`. -/
theorem integral_mul_eq_setIntegral_Ioi_of_odd {R : Type*} [NormedRing R] [NormedSpace ℝ R]
    {f k : ℝ → R} (hk : ∀ᵐ x, k (-x) = -k x) (hint : Integrable fun x ↦ f x * k x) :
    ∫ x, f x * k x = ∫ x in Set.Ioi 0, (f x - f (-x)) * k x := by
  rw [integral_eq_setIntegral_Ioi_add_comp_neg hint]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hk] with x hx
  rw [hx, mul_neg, sub_mul, sub_eq_add_neg]

/-- Integrating an almost-everywhere even function against a negation-invariant measure over
`{y | 0 ≤ g y}`, where `g : G → ℝ` is almost-everywhere measurable, almost-everywhere odd, and
vanishes only on a null set, yields half its full-space integral. No integrability hypothesis is
needed: negation carries `{y | 0 < g y}` to `{y | g y < 0}` up to a null set, so if `φ` is
integrable on `{y | 0 ≤ g y}` then it is integrable on the whole space, and otherwise both sides
are `0`. -/
theorem setIntegral_setOf_nonneg_of_even {G F : Type*} [MeasurableSpace G] [InvolutiveNeg G]
    [MeasurableNeg G] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure G} [μ.IsNegInvariant] {φ : G → F} (heven : ∀ᵐ y ∂μ, φ (-y) = φ y)
    {g : G → ℝ} (hg : AEMeasurable g μ) (hodd : ∀ᵐ y ∂μ, g (-y) = -g y)
    (hzero : μ {y | g y = 0} = 0) :
    ∫ y in {y | 0 ≤ g y}, φ y ∂μ = (2 : ℝ)⁻¹ • ∫ y, φ y ∂μ := by
  let N : Set G := {y | g y < 0}
  have hNc : Nᶜ = {y | 0 ≤ g y} := by ext y; simp [N]
  -- Up to a null set, negation carries `{y | 0 ≤ g y}` onto `N`.
  have hpos : {y | 0 ≤ g y} =ᵐ[μ] {y | 0 < g y} := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hzero] with y hy
    exact ⟨fun h ↦ h.lt_of_ne (Ne.symm hy), le_of_lt⟩
  have hneg : Neg.neg ⁻¹' {y | 0 < g y} =ᵐ[μ] N := by
    filter_upwards [hodd] with y hy
    simp [N, hy]
  have hmp : MeasurePreserving Neg.neg (μ.restrict N) (μ.restrict {y | 0 ≤ g y}) := by
    rw [Measure.restrict_congr_set hpos, ← Measure.restrict_congr_set hneg]
    exact (Measure.measurePreserving_neg μ).restrict_preimage_emb measurableEmbedding_neg _
  have hφN : (fun y ↦ φ (-y)) =ᵐ[μ.restrict N] φ := ae_restrict_of_ae heven
  by_cases hφ : Integrable φ μ
  · have hhalf : ∫ y in {y | 0 ≤ g y}, φ y ∂μ = ∫ y in N, φ y ∂μ := by
      rw [← hmp.integral_comp measurableEmbedding_neg]
      exact integral_congr_ae hφN
    have hsum : ∫ y in N, φ y ∂μ + ∫ y in Nᶜ, φ y ∂μ = ∫ y, φ y ∂μ :=
      integral_add_compl₀ (nullMeasurableSet_lt hg aemeasurable_const) hφ
    rw [hNc, hhalf, ← two_smul ℝ] at hsum
    rw [hhalf, ← hsum, inv_smul_smul₀ two_ne_zero]
  · rw [integral_undef hφ, smul_zero]
    refine integral_undef fun hP ↦ hφ ?_
    have hN : IntegrableOn φ N μ :=
      ((hmp.integrable_comp_emb measurableEmbedding_neg).2 hP).congr hφN
    rw [← integrableOn_univ, ← Set.union_compl_self N, hNc]
    exact hN.union hP

/-- The integral of an almost-everywhere even function against a negation-invariant measure on
`ℝ` is twice its integral over the positive half-line if the measure has no atom at zero. -/
theorem integral_eq_two_smul_setIntegral_Ioi_of_even {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure ℝ} [μ.IsNegInvariant] (h0 : μ {0} = 0)
    {f : ℝ → E} (heven : ∀ᵐ x ∂μ, f (-x) = f x) :
    ∫ x, f x ∂μ = (2 : ℝ) • ∫ x in Set.Ioi 0, f x ∂μ := by
  have hhalf : ∫ x in Set.Ici 0, f x ∂μ = (2 : ℝ)⁻¹ • ∫ x, f x ∂μ := by
    simpa only [Set.Ici_def] using
      setIntegral_setOf_nonneg_of_even heven (g := fun x ↦ x)
        measurable_id.aemeasurable (.of_forall fun _ ↦ rfl)
        (by simpa only [Set.ofPred_eq_eq_singleton] using h0)
  rw [integral_Ici_eq_integral_Ioi' h0] at hhalf
  rw [hhalf, smul_inv_smul₀ two_ne_zero]

/-- Integrating an almost-everywhere even function against an additive Haar measure over the
closed half-space `{y : E | 0 ≤ L y}` defined by any nonzero continuous linear functional
`L : E →L[ℝ] ℝ` yields half its full-space integral. No integrability hypothesis is needed. -/
theorem setIntegral_halfSpace_of_even {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E} [μ.IsAddHaarMeasure]
    {φ : E → F} (heven : ∀ᵐ y ∂μ, φ (-y) = φ y) {L : E →L[ℝ] ℝ} (hL : L ≠ 0) :
    ∫ y in {y : E | 0 ≤ L y}, φ y ∂μ = (2 : ℝ)⁻¹ • ∫ y, φ y ∂μ := by
  have hker : μ {y : E | L y = 0} = 0 := by
    have hneq : LinearMap.ker L.toLinearMap ≠ ⊤ := by
      rw [ne_eq, LinearMap.ker_eq_top]
      exact fun h ↦ hL (ContinuousLinearMap.coe_inj.mp h)
    have hset : ({y : E | L y = 0} : Set E) = (LinearMap.ker L.toLinearMap : Set E) := by
      ext y; simp
    exact hset ▸ Measure.addHaar_submodule μ (LinearMap.ker L.toLinearMap) hneq
  exact setIntegral_setOf_nonneg_of_even heven L.continuous.aemeasurable
    (.of_forall (map_neg L)) hker

/-- **An integrand that is even almost everywhere on `(-w, w)` integrates over `(-w, w)` to twice
its integral from `0` to `w`.** Unlike in `intervalIntegral.integral_eq_two_smul_of_even`, nothing
is assumed outside the interval. No integrability hypothesis is needed. -/
theorem setIntegral_Ioo_eq_two_smul_of_even {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : ℝ} (hw : 0 ≤ w) {g : ℝ → E}
    (heven : ∀ᵐ x ∂volume.restrict (Set.Ioo (-w) w), g (-x) = g x) :
    ∫ x in Set.Ioo (-w) w, g x = (2 : ℝ) • ∫ x in (0 : ℝ)..w, g x := by
  calc
    ∫ x in Set.Ioo (-w) w, g x = ∫ x in Set.Ioo (-w) w, g |x| := by
      refine integral_congr_ae (heven.mono fun x hx ↦ ?_)
      rcases abs_choice x with h | h <;> simp only [h, hx]
    _ = ∫ x in (-w)..w, g |x| :=
      (TauCeti.intervalIntegral.integral_eq_integral_Ioo_of_le (by linarith)).symm
    _ = (2 : ℝ) • ∫ x in (0 : ℝ)..w, g |x| :=
      intervalIntegral.integral_eq_two_smul_of_even (.of_forall fun x ↦ by rw [abs_neg]) w
    _ = _ := by
      congr 1
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le hw] at hx
      simp only [abs_of_nonneg hx.1]

end MeasureTheory

end
