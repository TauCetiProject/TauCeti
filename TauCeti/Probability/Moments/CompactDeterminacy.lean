/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Algebra.Group.Submonoid.Finsupp
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.MeasureTheory.Measure.FiniteMeasure.Ext

/-!
# Multivariate moment determinacy on a compact set

Two finite measures on a compact subset of `ι → ℝ` (`ι` finite) that agree on every mixed monomial
`x ↦ ∏ i, x i ^ n i` are equal.

When the common support is a finite set `Z` of an `RCLike` field, finitely many moments suffice:
those of order less than `card Z`.

This complements the univariate mechanism in `TauCeti/Probability/Moments/Determinacy.lean`, which
determines a finite measure on `ℝ` from its polynomial moments under a finite-exponential-moment
hypothesis. Here the hypothesis is compact support instead, and the conclusion is multivariate,
with the univariate case on `ℝ` as a corollary. The two are genuinely different routes: that one is
analytic (the moment generating function is analytic on a strip), this one is
approximation-theoretic (Stone–Weierstrass).

It supplies the determinacy input behind `mixedIID_mixingLaw_unique`, uniqueness of the mixing law
in de Finetti's representation, where the mixed monomials arise as the finite-dimensional moments
of a mixture of i.i.d. laws on a compact box.

## Main results

* `Measure.ext_of_forall_integral_monomial_eq` — the compact-subtype form.
* `Measure.ext_of_forall_integral_monomial_eq_of_support` — the ambient form on `ι → ℝ`, for
  measures supported on a common compact set.
* `Measure.ext_of_forall_integral_monomial_mul_pow_eq_of_support` — the same on a product
  `(ι → ℝ) × ℝ`, with the monomials `(∏ i, x i ^ n i) * y ^ k`.
* `Measure.ext_of_forall_integral_pow_eq_of_support` — the univariate form on `ℝ`: two finite
  measures supported on a common compact set and with the same moments `∫ xⁿ` are equal.
* `Measure.ext_of_forall_lt_card_integral_pow_eq_of_support` — on an `RCLike` field, two finite
  measures carried by a common finite set `Z` agree as soon as their moments `∫ wᵏ` agree for
  `k < card Z`, by the invertibility of the Vandermonde matrix of the points of `Z`.

## Scope

Mixed monomials are finite products of coordinate powers. On a compact subset of a finite real
product, their integrals determine a finite measure. The ambient version applies to two finite
measures when both are supported on the same compact set.
-/

public section

noncomputable section

open MeasureTheory Set BoundedContinuousFunction

namespace TauCeti

variable {ι : Type*} {K : Set (ι → ℝ)}

/-- The `i`-th coordinate, as a continuous function on a subset of `ι → ℝ`. -/
private def coordFun (K : Set (ι → ℝ)) (i : ι) : C(K, ℝ) :=
  ⟨fun x => (x : ι → ℝ) i, (continuous_apply i).comp continuous_subtypeVal⟩

/-- The `i`-th coordinate as a bounded continuous function, using compactness of `K`. -/
private def coordBCF (K : Set (ι → ℝ)) [CompactSpace K] (i : ι) : K →ᵇ ℝ :=
  mkOfCompact (coordFun K i)

@[simp]
private theorem coordBCF_apply [CompactSpace K] (i : ι) (x : K) :
    coordBCF K i x = (x : ι → ℝ) i :=
  rfl

/-- Every element of the multiplicative closure of the coordinate functions is a mixed monomial.
`Submonoid.exists_of_mem_closure_range` supplies the exponent vector; this only transports the
resulting equation of bounded continuous functions to its pointwise form. -/
private theorem exists_monomial_of_mem_closure [Fintype ι] [CompactSpace K] {g : K →ᵇ ℝ}
    (hg : g ∈ Submonoid.closure (Set.range (coordBCF K))) :
    ∃ n : ι → ℕ, ∀ x : K, g x = ∏ i, (x : ι → ℝ) i ^ n i := by
  obtain ⟨n, rfl⟩ := Submonoid.exists_of_mem_closure_range (coordBCF K) g hg
  exact ⟨n, fun x => by
    simp only [_root_.prod_apply, _root_.pow_apply,
      coordBCF_apply]⟩

/-- **Multivariate moment determinacy on a compact set.** Two finite Borel measures on a compact
subset `K` of `ι → ℝ` that assign the same integral to every mixed monomial
`x ↦ ∏ i, x i ^ n i` are equal.

Compactness is what makes the monomials suffice: it bounds the coordinates, so the polynomial
functions are dense in `C(K, ℝ)` by Stone–Weierstrass. Without it the conclusion fails, as the
classical lognormal counterexample on `ℝ` shows. -/
theorem Measure.ext_of_forall_integral_monomial_eq [Fintype ι] [CompactSpace K] [MeasurableSpace K]
    [BorelSpace K] {μ ν : Measure K} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hmom : ∀ n : ι → ℕ, ∫ x, ∏ i, (x : ι → ℝ) i ^ n i ∂μ
      = ∫ x, ∏ i, (x : ι → ℝ) i ^ n i ∂ν) :
    μ = ν := by
  have : PolishSpace K :=
    (isCompact_iff_compactSpace.mpr ‹CompactSpace K›).isClosed.polishSpace
  refine MeasureTheory.ext_of_forall_mem_submonoid_integral_eq_of_polish
    (S := Submonoid.closure (Set.range (coordBCF K))) (fun x y hxy => ?_) fun g hg => ?_
  · -- Distinct points of `K` differ in some coordinate.
    obtain ⟨i, hi⟩ := Function.ne_iff.mp fun h => hxy (Subtype.ext h)
    exact ⟨coordBCF K i, Submonoid.subset_closure (Set.mem_range_self i), hi⟩
  · obtain ⟨n, hn⟩ := exists_monomial_of_mem_closure hg
    simpa only [hn] using hmom n

/-- **Multivariate moment determinacy, ambient form.** Two finite Borel measures on `ι → ℝ`
that are both supported on a common compact set `K` and assign the same integral to every mixed
monomial are equal.

Both support hypotheses are required *by this proof*, which restricts to the compact subtype: that
route establishes only `μ.restrict K = ν.restrict K`, and each support hypothesis is what identifies
one restriction with the original measure.

`hν` cannot simply be dropped. Classically, a compactly supported finite measure is
moment-determinate among all finite measures *whose moments exist*. But `hmom` is stated with
Bochner integrals, and `MeasureTheory.integral_undef` makes `∫ f ∂ν = 0` when `f` is not
`ν`-integrable, so `hmom` asserts nothing where `ν`'s moments diverge. Taking `μ` a Dirac mass and
`ν` a Cauchy measure satisfies every hypothesis with `hν` deleted, since each side of `hmom` is `0`
for `n ≠ 0` — on the left because `0 ^ n = 0`, on the right because the integral is undefined. So
`hν` is what forces `ν`'s moments to exist at all.

The strengthening that *is* available replaces `hν` by moment-integrability of `ν`, which compact
support implies: with genuine moments, a Markov bound on `x i ^ (2 * m)` confines `ν` to the same
box. That strengthening is not formalised here; the callers in this library, such as
`Measure.ext_of_bind_infinitePi_eq`, already have both measures on a common compact box. -/
theorem Measure.ext_of_forall_integral_monomial_eq_of_support [Fintype ι] (hK : IsCompact K)
    {μ ν : Measure (ι → ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : μ Kᶜ = 0) (hν : ν Kᶜ = 0)
    (hmom : ∀ n : ι → ℕ, ∫ x, ∏ i, x i ^ n i ∂μ = ∫ x, ∏ i, x i ^ n i ∂ν) :
    μ = ν := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hKm : MeasurableSet K := hK.measurableSet
  have hμr : μ.restrict K = μ := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ)
  have hνr : ν.restrict K = ν := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hν)
  have hfin : ∀ (ρ : Measure (ι → ℝ)) [IsFiniteMeasure ρ],
      IsFiniteMeasure (Measure.comap Subtype.val ρ : Measure K) := by
    intro ρ _
    constructor
    rw [comap_subtypeVal_apply hKm]
    exact measure_lt_top ρ _
  have := hfin μ
  have := hfin ν
  have hmom' : ∀ n : ι → ℕ,
      ∫ x : K, ∏ i, (x : ι → ℝ) i ^ n i ∂(Measure.comap Subtype.val μ)
        = ∫ x : K, ∏ i, (x : ι → ℝ) i ^ n i ∂(Measure.comap Subtype.val ν) := by
    intro n
    rw [integral_subtype_comap hKm fun x => ∏ i, x i ^ n i,
      integral_subtype_comap hKm fun x => ∏ i, x i ^ n i, hμr, hνr]
    exact hmom n
  have hmap := congrArg (Measure.map (Subtype.val : K → (ι → ℝ)))
    (Measure.ext_of_forall_integral_monomial_eq hmom')
  rwa [map_comap_subtypeVal hKm, map_comap_subtypeVal hKm, hμr, hνr] at hmap

/-- Moment determinacy on a compact subset of the product `(ι → ℝ) × ℝ`: a finite measure carried by
such a set is determined by the integrals of `(∏ i, x i ^ n i) * y ^ k`. -/
theorem Measure.ext_of_forall_integral_monomial_mul_pow_eq_of_support [Fintype ι]
    {K : Set ((ι → ℝ) × ℝ)} (hK : IsCompact K) {μ ν : Measure ((ι → ℝ) × ℝ)} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμ : μ Kᶜ = 0) (hν : ν Kᶜ = 0)
    (hmom : ∀ (n : ι → ℕ) (k : ℕ),
      ∫ x, (∏ i, x.1 i ^ n i) * x.2 ^ k ∂μ = ∫ x, (∏ i, x.1 i ^ n i) * x.2 ^ k ∂ν) :
    μ = ν := by
  let e : (ι → ℝ) × ℝ → Option ι → ℝ := fun x o ↦ o.elim x.2 x.1
  have he : Continuous e :=
    continuous_pi fun o ↦ by cases o <;> simp only [e, Option.elim] <;> fun_prop
  have hsupp {ρ : Measure ((ι → ℝ) × ℝ)} (hρ : ρ Kᶜ = 0) : ρ.map e (e '' K)ᶜ = 0 := by
    rw [Measure.map_apply he.measurable (hK.image he).measurableSet.compl]
    exact measure_mono_null (t := Kᶜ) (fun x hx hxK ↦ hx (mem_image_of_mem e hxK)) hρ
  have key : μ.map e = ν.map e := by
    refine Measure.ext_of_forall_integral_monomial_eq_of_support (hK.image he) (hsupp hμ)
      (hsupp hν) fun n ↦ ?_
    have hmon : Continuous fun y : Option ι → ℝ ↦ ∏ o, y o ^ n o := by fun_prop
    rw [integral_map he.aemeasurable hmon.aestronglyMeasurable,
      integral_map he.aemeasurable hmon.aestronglyMeasurable]
    simpa [e, Fintype.prod_option, mul_comm] using hmom (fun i ↦ n (some i)) (n none)
  have hinv {ρ : Measure ((ι → ℝ) × ℝ)} :
      (ρ.map e).map (fun y ↦ (fun i ↦ y (some i), y none)) = ρ := by
    rw [Measure.map_map (by fun_prop) he.measurable]
    simp [e, Function.comp_def]
  rw [← hinv (ρ := μ), key, hinv]

/-- **Univariate moment determinacy on a compact set.** Two finite Borel measures on `ℝ` that are
both supported on a common compact set `K` and have the same moments `∫ xⁿ` are equal.

Neither support hypothesis can be dropped: the moments are Bochner integrals, which are `0` for
non-integrable integrands, so the Dirac mass at `0` and the standard Cauchy measure have the same
moments. -/
theorem Measure.ext_of_forall_integral_pow_eq_of_support {K : Set ℝ} (hK : IsCompact K)
    {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : μ Kᶜ = 0) (hν : ν Kᶜ = 0)
    (hmom : ∀ n : ℕ, ∫ x, x ^ n ∂μ = ∫ x, x ^ n ∂ν) :
    μ = ν := by
  let e := (MeasurableEquiv.funUnique Unit ℝ).symm
  have hpre : e ⁻¹' (univ.pi fun _ : Unit ↦ K)ᶜ = Kᶜ := by
    ext x
    simp [e]
  have key : μ.map e = ν.map e := by
    refine Measure.ext_of_forall_integral_monomial_eq_of_support (isCompact_univ_pi fun _ ↦ hK)
      ?_ ?_ fun n ↦ ?_
    · rw [e.map_apply, hpre, hμ]
    · rw [e.map_apply, hpre, hν]
    · rw [e.measurableEmbedding.integral_map, e.measurableEmbedding.integral_map]
      simpa [e] using hmom (n ())
  simpa using congrArg (Measure.map e.symm) key

/-- Two finite measures on `𝕜` carried by a finite set `Z` agree as soon as their moments
`∫ wᵏ` agree for `k < card Z`. -/
theorem Measure.ext_of_forall_lt_card_integral_pow_eq_of_support {𝕜 : Type*} [RCLike 𝕜]
    {μ ν : Measure 𝕜} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (Z : Finset 𝕜) (hμ : μ (↑Z)ᶜ = 0)
    (hν : ν (↑Z)ᶜ = 0) (h : ∀ k < Z.card, ∫ w, w ^ k ∂μ = ∫ w, w ^ k ∂ν) : μ = ν := by
  classical
  -- Integrals against a measure carried by `Z` are finite sums over `Z`.
  have hsum (ρ : Measure 𝕜) [IsFiniteMeasure ρ] (hρ : ρ (↑Z)ᶜ = 0) (k : ℕ) :
      ∫ w, w ^ k ∂ρ = ∑ z ∈ Z, (ρ.real {z} : 𝕜) * z ^ k := by
    calc ∫ w, w ^ k ∂ρ = ∫ w in (Z : Set 𝕜), w ^ k ∂ρ := by
          rw [Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hρ)]
      _ = ∑ z ∈ Z, ρ.real {z} • z ^ k := setIntegral_finset Z
          ((continuous_pow k).continuousOn.integrableOn_compact Z.finite_toSet.isCompact)
      _ = _ := by simp [RCLike.real_smul_eq_coe_mul]
  -- The point masses agree, by the invertibility of the Vandermonde matrix of the points of `Z`,
  -- enumerated by `e`.
  have hpt : ∀ z ∈ Z, μ.real {z} = ν.real {z} := by
    let e : Fin Z.card ≃ Z := Z.equivFin.symm
    have hv := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (f := fun j => (e j : 𝕜))
      (v := fun j => (μ.real {(e j : 𝕜)} : 𝕜) - ν.real {(e j : 𝕜)})
      (fun a b hab => e.injective (Subtype.ext hab)) fun i => by
        have hi := h i i.isLt
        rw [hsum μ hμ, hsum ν hν, ← sub_eq_zero, ← Finset.sum_sub_distrib,
          ← Finset.sum_coe_sort Z, ← e.sum_comp] at hi
        simpa [sub_mul] using hi
    intro z hz
    simpa [sub_eq_zero] using congrFun hv (e.symm ⟨z, hz⟩)
  ext s hs
  have hfin (ρ : Measure 𝕜) (hρ : ρ (↑Z)ᶜ = 0) :
      ρ s = ρ ↑({z ∈ Z | z ∈ s} : Finset 𝕜) := by
    have hres := Measure.restrict_eq_self_of_ae_mem (μ := ρ) (s := (Z : Set 𝕜)) (mem_ae_iff.2 hρ)
    calc ρ s = ρ.restrict Z s := by rw [hres]
      _ = ρ (s ∩ Z) := Measure.restrict_apply hs
      _ = _ := congrArg ρ (by ext w; simp [and_comm])
  rw [hfin μ hμ, hfin ν hν, ← sum_measure_singleton, ← sum_measure_singleton]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
  exact hpt z (Finset.mem_filter.1 hz).1

end TauCeti
