/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Marginal
import TauCeti.Algebra.BigOperators.Perm
import TauCeti.Data.List.Rotate.Basic
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.MeasureTheory.MeasurableSpace.Pi.Basic

/-!
# Integrals over finite product measures

This file collects integration results for finite product measures. In addition to the lower
integral product formula, it gives a Fubini identity obtained by refreshing two coordinates with
independent samples. It also integrates sums of a kernel over pairs of coordinates.

The `ℝ≥0∞`-valued companion of Mathlib's `MeasureTheory.integral_fintype_prod_eq_prod`: over
`MeasureTheory.Measure.pi`, the lower integral of a product `∏ i, f i (x i)` of functions each
depending on a single coordinate is the product of the one-dimensional lower integrals.
For arbitrary `ℝ≥0`-valued coordinate factors,
`TauCeti.lintegral_fintype_prod_le_prod` gives the upper bound without measurability.
`TauCeti.lintegral_pi_prod_reindex` transports the product lower integral along an
index equivalence, and `TauCeti.lintegral_pi_prod_succ` splits off coordinate zero
as a binary product lower integral.

Mathlib proves the Bochner version (and the matching integrability statements) but not this one,
even though the `ℝ≥0∞` version needs no integrability hypothesis at all, since every factor is
automatically "integrable" in the lower-integral sense. The proof is the same induction as
Mathlib's: reduce a `Fin (n + 1)`-indexed product to a binary product measure along
`MeasureTheory.measurePreserving_piFinSuccAbove`, split it with
`MeasureTheory.lintegral_prod_mul`, and transfer an arbitrary `Fintype` index to `Fin` along
`MeasureTheory.measurePreserving_piCongrLeft`.

`MeasureTheory.Measure.integral_pi_unique` and `MeasureTheory.Measure.integral_pi_option_unique`
identify integrals over one and two independent samples, indexed by `ι` and `Option ι` for a type
`ι` with one element, with integrals for the measure and for its product with itself.

The coordinate replacement bounds use `TauCeti.measurePreserving_piSplitAt` to isolate one
coordinate at a time before applying Fubini. For finite products of probability measures,
summing these bounds controls the difference of the product integrals.

## Main statements

* `MeasureTheory.Integrable.integrable_and_integral_sum_Ioi_eval_pair`: for a probability measure
  `μ` and a kernel
  `f` integrable under `μ.prod μ`, the sum `∑_{i<j} f (x i, x j)` is integrable under the product
  of copies of `μ`. Its integral is the number of pairs times the integral of `f`.
* `TauCeti.lintegral_fintype_prod_eq_prod`: the product formula, for measurable factors.
* `TauCeti.lintegral_fintype_prod_eq_prod₀`: the same for almost everywhere measurable factors.
* `TauCeti.lintegral_pi_comp_equiv`: relabelling the coordinates along a bijection of the index
  types preserves lower integrals.
* `MeasureTheory.Measure.lintegral_pi_ofFn_rotate`: for a product of `n` copies of a measure,
  rotating the word of the coordinates preserves lower integrals.
* `MeasureTheory.Measure.setLIntegral_univ_pi_comp_eval`: the integral over a box of a function of
  one coordinate.
* `MeasureTheory.Measure.lintegral_pi_fin_one_indicator_mul`: over families of one point, the
  integral of the indicator of a set times a function is the integral of the function over the set.
* `TauCeti.sum_mul_lintegral_pi_iSup_le`: for a product of copies of a measure, replacing the
  weights of a maximum over the coordinates by their mean does not increase the lower integral.
* `TauCeti.lintegral_eval_removeNth`: singling out one coordinate of a `Fin (n + 1)`-indexed
  product measure.
* `TauCeti.sum_lintegral_eval_removeNth`: the leave-one-out identity, singling out each of
  `n + 1` independent points in turn.
* `TauCeti.lintegral_pi_update`: refreshing a coordinate preserves lower integrals.
* `TauCeti.lintegral_lintegral_update_eval_swap`: exchanging a coordinate with an independent
  copy preserves lower integrals of functions of the pair.
* `TauCeti.integral_integral_update_eval_swap`: the exchange preserves Bochner integrals of
  integrable functions of the pair.
* `TauCeti.lintegral_lintegral_update_eq_of_add_eq`: two functions of the pair whose
  symmetrizations under the exchange agree have the same lower integral.
* `TauCeti.ae_memLp_pi_update`: almost every refreshed coordinate slice is in `Lᵖ`.
* `TauCeti.integral_pi_eq_integral_integral_update`: the two-coordinate Fubini
  identity.
* `TauCeti.integral_pi_succ`: splitting off the zeroth coordinate of a finite product measure.
* `TauCeti.integrable_pi_succ`: the integrability counterpart of `TauCeti.integral_pi_succ`.
* `TauCeti.integral_pi_fin_succ_eq_integral_integral_finCons`: the iterated form
  of `TauCeti.integral_pi_succ`, with `Fin.cons` in place of the equivalence.
* `TauCeti.integral_integral_update_pi`: the one-coordinate Fubini identity.
* `TauCeti.integrable_comp_update_prod`, `TauCeti.ae_integrable_comp_update`,
  `TauCeti.ae_forall_integrable_comp_update_eval`, `TauCeti.integrable_integral_update`,
  `TauCeti.integral_integral_update_pi_swap`: for an integrable function and a finite refreshed
  factor, the refresh pullback and almost every section through one coordinate are integrable, and
  so is the partial integral over the other coordinates, whose integral is that of the function
  times the mass of the refreshed factor (the last is `TauCeti.integral_integral_update_pi` with
  the two integrals in the opposite order).
* `TauCeti.integral_mul_comp_eval_eq`: Fubini for a function times a function of one coordinate,
  integrated against the partial integrals over the other coordinates.
* `TauCeti.integral_finset_prod_eq_smul_prod`: the product formula for the Bochner integral of a
  product over a finite set of coordinates, up to the product of the masses of the other factors;
  `TauCeti.integral_finset_prod_eq_prod` and `TauCeti.integral_finset_prod_volume_eq_prod` are its
  forms for probability measures and for the volume.
* `TauCeti.integral_comp_eval_mul_comp_eval`: functions of two distinct coordinates factorise,
  up to the product of the masses of the other factors.
* `TauCeti.integral_pi_sum_mul`: Fubini over a sum of index types, for a product of a function of
  each block of coordinates.
* `MeasureTheory.Integrable.integral_pi_option_sub_smul`: integrating out an additional sample that
  occurs linearly.
* `TauCeti.integral_norm_indicator_eval_mem_le`: the integral of a bounded function over the
  set where one coordinate lies in `A` is bounded by a multiple of the mass of `A`.
* `MeasureTheory.AEStronglyMeasurable.hasSum_integral_pi_smul_indicator_eval`: for a countable
  factor, an integral is the sum over the values of this coordinate.
* `TauCeti.setIntegral_prod_le_exp_mul_pow`: the exponential-moment (Chernoff) bound for the
  integral of `∏ i, g (x i)` over the half-space `∑ i, x i ≤ s`, by the `card ι`-th power of the
  one-dimensional integral of `exp (-(l * x)) * g x`.
* `TauCeti.norm_integral_pi_sub_integral_pi_le_of_eq_off` and
  `TauCeti.norm_integral_pi_sub_integral_pi_le_of_ae_slice_le`: bounds for replacing one coordinate
  or all coordinates of a product measure.
* `TauCeti.integral_pi_comp_perm`: a function invariant under a permutation of the coordinates
  has the same integral under the product measure and under the product of the permuted factors.
* `TauCeti.ae_slice_pi_eq_zero`: for a binary kernel whose second-variable slices are a.e.
  integrable with integral zero, fixing one coordinate and integrating another against
  `Measure.pi μ` yields an a.e. integrable function with integral zero.
* `TauCeti.integral_integral_finCons`, `TauCeti.ae_integrable_finCons`,
  `TauCeti.stronglyMeasurable_integral_finCons`: the partial integral over all coordinates but the
  zeroth has the integral of the function, almost every section is integrable, and the partial
  integral is strongly measurable; `TauCeti.integral_update_zero_eq_smul_integral_finCons` relates
  it to the integral over all coordinates of the function with the zeroth coordinate overwritten.
* `TauCeti.integral_mul_eq_zero_of_integral_piEquivPiSubtypeProd_symm_eq_zero`: if `G` does not
  depend on a block of coordinates over which `F` integrates to zero, then `∫ F G = 0`.

The partial integrals along `Fin.cons` and the last result are adapted from B. Braams, `lean-CKSD`
(<https://github.com/bjbraams/lean-CKSD>), file `CKSD/Asymptotics/UStatistics/Projection.lean`.
-/

public section

open Function MeasureTheory MeasureTheory.Measure

open scoped ENNReal NNReal

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
  [∀ i, MeasurableSpace (α i)]

/-- Refreshing one coordinate with an independent sample preserves the lower integral over a
finite product of probability measures. -/
theorem lintegral_pi_update (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {g : (∀ i, α i) → ℝ≥0∞} (hg : Measurable g) (i : ι) :
    (∫⁻ x, ∫⁻ y, g (Function.update x i y) ∂μ i ∂Measure.pi μ) =
      ∫⁻ x, g x ∂Measure.pi μ := by
  have hm : Measurable (fun q : (∀ j, α j) × α i ↦ g (Function.update q.1 i q.2)) :=
    hg.comp measurable_update'
  apply lintegral_eq_of_lmarginal_eq (μ := μ) {i} hm.lintegral_prod_right hg
  simp only [lmarginal_singleton]
  funext x
  simp only [Function.update_idem]
  simp

/-- **Exchanging a coordinate with an independent copy.** Over a finite product of σ-finite
measures, the pair `(update x i z, x i)` with `x ∼ Measure.pi μ` and `z ∼ μ i` independent has the
same law as `(x, z)`, so it gives the same lower integrals. -/
theorem lintegral_lintegral_update_eval_swap (μ : ∀ i, Measure (α i))
    [∀ i, SigmaFinite (μ i)] (i : ι) {K : (∀ j, α j) → α i → ℝ≥0∞}
    (hK : Measurable (Function.uncurry K)) :
    ∫⁻ x, ∫⁻ z, K (Function.update x i z) (x i) ∂μ i ∂Measure.pi μ =
      ∫⁻ x, ∫⁻ z, K x z ∂μ i ∂Measure.pi μ := by
  have h := measurePreserving_update_eval_swap μ i
  exact (lintegral_prod _ (hK.comp h.measurable).aemeasurable).symm.trans
    ((h.lintegral_comp hK).trans (lintegral_prod _ hK.aemeasurable))

/-- The Bochner form of `TauCeti.lintegral_lintegral_update_eval_swap`: for a function `K` of the
pair `(x, z)` integrable under `Measure.pi μ ⊗ μ i`, exchanging the `i`-th coordinate of `x` with
`z` does not change the iterated integral. -/
theorem integral_integral_update_eval_swap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] (i : ι) {K : (∀ j, α j) → α i → E}
    (hK : Integrable (Function.uncurry K) ((Measure.pi μ).prod (μ i))) :
    ∫ x, ∫ z, K (Function.update x i z) (x i) ∂μ i ∂Measure.pi μ =
      ∫ x, ∫ z, K x z ∂μ i ∂Measure.pi μ :=
  ((measurePreserving_update_eval_swap μ i).integral_integral_comp hK).trans (integral_prod _ hK)

/-- **Symmetrization under the exchange of a coordinate.** If two functions `K` and `L` of the pair
`(x, z)` have the same sum with their composition with the exchange
`(x, z) ↦ (update x i z, x i)`, then they have the same lower integral over
`Measure.pi μ ⊗ μ i`. -/
theorem lintegral_lintegral_update_eq_of_add_eq (μ : ∀ i, Measure (α i))
    [∀ i, SigmaFinite (μ i)] (i : ι) {K L : (∀ j, α j) → α i → ℝ≥0∞}
    (hK : Measurable (Function.uncurry K)) (hL : Measurable (Function.uncurry L))
    (h : ∀ x z, K x z + K (Function.update x i z) (x i) =
      L x z + L (Function.update x i z) (x i)) :
    ∫⁻ x, ∫⁻ z, K x z ∂μ i ∂Measure.pi μ = ∫⁻ x, ∫⁻ z, L x z ∂μ i ∂Measure.pi μ := by
  -- Each side is half the integral of its symmetrization.
  have hsym (M : (∀ j, α j) → α i → ℝ≥0∞) (hM : Measurable (Function.uncurry M)) :
      ∫⁻ x, ∫⁻ z, (M x z + M (Function.update x i z) (x i)) ∂μ i ∂Measure.pi μ =
        2 * ∫⁻ x, ∫⁻ z, M x z ∂μ i ∂Measure.pi μ := by
    have hM' : ∀ x, Measurable (M x) := fun x ↦ hM.comp measurable_prodMk_left
    rw [two_mul]
    nth_rw 2 [← lintegral_lintegral_update_eval_swap μ i hM]
    rw [← lintegral_add_left hM.lintegral_prod_right]
    exact lintegral_congr fun x ↦ lintegral_add_left (hM' x) _
  refine (ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).1 ?_
  rw [← hsym K hK, ← hsym L hL]
  simp_rw [h]

/-- For an `Lᵖ` function on a finite product of σ-finite measures, almost every section along a
finite factor is again in `Lᵖ` under that factor. -/
theorem ae_memLp_pi_update {E : Type*} [TopologicalSpace E] [ESeminormedAddMonoid E]
    (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] (i : ι) [IsFiniteMeasure (μ i)] {p : ℝ≥0∞}
    {g : (∀ i, α i) → E} (hL : MemLp g p (Measure.pi μ)) :
    ∀ᵐ x ∂Measure.pi μ, MemLp (fun y ↦ g (Function.update x i y)) p (μ i) := by
  refine (MemLp.comp_of_map ?_ measurable_update'.aemeasurable).ae_memLp_prod_right
  rw [map_update_prod_pi]
  exact hL.smul_measure (measure_ne_top _ _)

/-- **Fubini after a two-coordinate refresh.** An integral against a finite product of sigma-finite
measures is an outer integral over the assignment and an inner integral over a fresh independent
pair placed at the coordinates `a` and `b`, provided the law `μ a ⊗ μ b` of the pair is a
probability measure. -/
theorem integral_pi_eq_integral_integral_update {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] (a b : ι)
    [IsProbabilityMeasure ((μ a).prod (μ b))] {f : (∀ i, α i) → E}
    (hf : Integrable f (Measure.pi μ)) :
    ∫ x, f x ∂(Measure.pi μ) =
      ∫ z, (∫ p : α a × α b, f (update (update z a p.1) b p.2) ∂(μ a).prod (μ b))
        ∂(Measure.pi μ) :=
  ((measurePreserving_update_update μ a b).integral_integral_comp hf).symm

/-- Averaging an integrable function over a freshly resampled probability coordinate preserves its
expectation under `Measure.pi`. -/
theorem integral_integral_update_pi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] (i : ι) [IsProbabilityMeasure (μ i)]
    {h : (∀ j, α j) → E} (hh : Integrable h (Measure.pi μ)) :
    ∫ x, ∫ y, h (Function.update x i y) ∂μ i ∂Measure.pi μ = ∫ x, h x ∂Measure.pi μ :=
  (measurePreserving_update_prod_pi μ i).integral_integral_comp hh

/-- A predicate holding almost everywhere under a product of σ-finite measures also holds
almost everywhere along almost every section that varies one coordinate. -/
theorem ae_ae_pi_update (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] (i : ι)
    {p : (∀ i, α i) → Prop} (hp : ∀ᵐ x ∂Measure.pi μ, p x) :
    ∀ᵐ x ∂Measure.pi μ, ∀ᵐ y ∂μ i, p (update x i y) := by
  have hupdate : QuasiMeasurePreserving (fun q : (∀ j, α j) × α i ↦ update q.1 i q.2)
      ((Measure.pi μ).prod (μ i)) (Measure.pi μ) := by
    refine ⟨measurable_update'.aemeasurable, ?_⟩
    rw [map_update_prod_pi]
    exact Measure.smul_absolutelyContinuous
  exact ae_ae_of_ae_prod (hupdate.ae hp)

/-- The pullback `(y, a) ↦ T (update y i a)` of an integrable function `T` along the refresh of a
finite coordinate is integrable: the refresh pushes `Measure.pi P ⊗ P i` forward to a finite
multiple of `Measure.pi P` (`TauCeti.map_update_prod_pi`). -/
theorem integrable_comp_update_prod (P : ∀ i, Measure (α i)) [∀ i, SigmaFinite (P i)] (i : ι)
    [IsFiniteMeasure (P i)] {ε : Type*} [TopologicalSpace ε] [ESeminormedAddMonoid ε]
    {T : (∀ i, α i) → ε}
    (hT : Integrable T (Measure.pi P)) :
    Integrable (fun q : (∀ j, α j) × α i ↦ T (update q.1 i q.2)) ((Measure.pi P).prod (P i)) := by
  refine Integrable.comp_measurable ?_ measurable_update'
  rw [map_update_prod_pi]
  exact hT.smul_measure (measure_ne_top _ _)

/-- For an integrable function `T` on a product of σ-finite measures whose `i`-th factor is
finite, almost every section `y ↦ T (update y i a)` is integrable. -/
theorem ae_integrable_comp_update (P : ∀ i, Measure (α i)) [∀ i, SigmaFinite (P i)] (i : ι)
    [IsFiniteMeasure (P i)] {ε : Type*} [TopologicalSpace ε] [ESeminormedAddMonoid ε]
    {T : (∀ i, α i) → ε} (hT : Integrable T (Measure.pi P)) :
    ∀ᵐ a ∂(P i), Integrable (fun y ↦ T (update y i a)) (Measure.pi P) := by
  -- Tonelli for the extended norm of the refresh pullback.
  have hF := integrable_comp_update_prod P i hT
  have hfin : ∫⁻ a, ∫⁻ y, ‖T (update y i a)‖ₑ ∂(Measure.pi P) ∂(P i) ≠ ∞ := by
    rw [← lintegral_prod_symm _ hF.1.eNorm]
    exact hF.2.ne
  filter_upwards [hF.1.prodMk_right, ae_lt_top' hF.1.eNorm.lintegral_prod_left' hfin]
    with a h₁ h₂
  exact ⟨h₁, h₂⟩

/-- For an integrable function `T` on a product of finite measures, almost every `x` has
integrable sections `y ↦ T (update y i (x i))` through every coordinate `i`. -/
theorem ae_forall_integrable_comp_update_eval (P : ∀ i, Measure (α i))
    [∀ i, IsFiniteMeasure (P i)] {ε : Type*} [TopologicalSpace ε] [ESeminormedAddMonoid ε]
    {T : (∀ i, α i) → ε} (hT : Integrable T (Measure.pi P)) :
    ∀ᵐ x ∂(Measure.pi P), ∀ i, Integrable (fun y ↦ T (update y i (x i))) (Measure.pi P) :=
  ae_all_iff.2 fun i ↦ (Measure.quasiMeasurePreserving_eval P i).ae
    (ae_integrable_comp_update P i hT)

/-- The partial integral `a ↦ ∫ y, T (update y i a)` of an integrable function `T`, which
integrates out every coordinate but the `i`-th, is integrable under a finite `P i`. -/
theorem integrable_integral_update (P : ∀ i, Measure (α i)) [∀ i, SigmaFinite (P i)] (i : ι)
    [IsFiniteMeasure (P i)] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : (∀ i, α i) → E} (hT : Integrable T (Measure.pi P)) :
    Integrable (fun a ↦ ∫ y, T (update y i a) ∂(Measure.pi P)) (P i) :=
  (integrable_comp_update_prod P i hT).integral_prod_right

/-- **The tower property for one coordinate.** Integrating the partial integral
`a ↦ ∫ y, T (update y i a)` of an integrable `T` against a finite measure `P i` gives the
integral of `T` times the mass of `P i`; for a probability measure `P i` it is the integral of
`T`. This is `TauCeti.integral_integral_update_pi` with the two integrals in the opposite order:
there the inner integral is over the `i`-th coordinate, here it is over the others. -/
theorem integral_integral_update_pi_swap (P : ∀ i, Measure (α i)) [∀ i, SigmaFinite (P i)]
    (i : ι) [IsFiniteMeasure (P i)] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : (∀ i, α i) → E} (hT : Integrable T (Measure.pi P)) :
    ∫ a, ∫ y, T (update y i a) ∂(Measure.pi P) ∂(P i) =
      (P i).real Set.univ • ∫ x, T x ∂(Measure.pi P) := by
  have hmap := integral_map (μ := (Measure.pi P).prod (P i)) measurable_update'.aemeasurable
    (by rw [map_update_prod_pi]; exact hT.1.smul_measure _)
  rw [map_update_prod_pi, integral_smul_measure] at hmap
  rw [← integral_prod_symm _ (integrable_comp_update_prod P i hT), ← hmap]
  rfl

/-- **Fubini against a function of one coordinate.** If `x ↦ T x * h (xᵢ)` is integrable under a
product of σ-finite measures whose `i`-th factor is finite, its integral times the mass of `P i`
is the integral under `P i` of `a ↦ (∫ y, T (update y i a) ∂(Measure.pi P)) * h a`. This partial
integral integrates `T` over the other coordinates with the `i`-th held at `a`. The theorem asks
only for integrability of `x ↦ T x * h (xᵢ)`; when moreover `T` itself is integrable and every
factor is a probability measure, the partial integral is, for `P i`-almost every `a`, a version of
the conditional expectation `E(T | Xᵢ = a)`. -/
theorem integral_mul_comp_eval_eq {𝕜 : Type*} [RCLike 𝕜] (P : ∀ i, Measure (α i))
    [∀ i, SigmaFinite (P i)] {T : (∀ i, α i) → 𝕜} (i : ι) [IsFiniteMeasure (P i)]
    {h : α i → 𝕜}
    (hTh : Integrable (fun x ↦ T x * h (x i)) (Measure.pi P)) :
    (P i).real Set.univ • ∫ x, T x * h (x i) ∂(Measure.pi P) =
      ∫ a, (∫ y, T (update y i a) ∂(Measure.pi P)) * h a ∂(P i) := by
  rw [← integral_integral_update_pi_swap P i hTh]
  simp only [update_self, integral_mul_const]

/-- For a finite product of σ-finite measures, the integral of `∏ i ∈ s, f i (x i)` is the product
over `s` of the integrals of the factors, times the product of the masses of the other measures.
This is the companion of `MeasureTheory.integral_fintype_prod_eq_prod` for a subset of the
coordinates; like it, it needs no integrability of the factors. -/
theorem integral_finset_prod_eq_smul_prod {𝕜 : Type*} [RCLike 𝕜] {μ : ∀ i, Measure (α i)}
    [∀ i, SigmaFinite (μ i)] (s : Finset ι) (f : ∀ i, α i → 𝕜) :
    ∫ x, ∏ i ∈ s, f i (x i) ∂Measure.pi μ =
      (∏ i ∈ sᶜ, (μ i).real Set.univ) • ∏ i ∈ s, ∫ x, f i x ∂μ i := by
  have h := integral_fintype_prod_eq_prod (μ := μ) fun i x ↦ if i ∈ s then f i x else 1
  simp only [Finset.prod_ite_mem, Finset.univ_inter] at h
  rw [h, ← Finset.prod_mul_prod_compl s, RCLike.real_smul_eq_coe_mul, mul_comm, RCLike.ofReal_prod]
  congr 1
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp [Finset.mem_compl.1 hi, RCLike.real_smul_eq_coe_mul]
  · exact Finset.prod_congr rfl fun i hi ↦ by simp [hi]

/-- For a finite product of probability measures, the integral of `∏ i ∈ s, f i (x i)` is the
product over `s` of the integrals of the factors. -/
theorem integral_finset_prod_eq_prod {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] {α : ι → Type*}
    {mα : ∀ i, MeasurableSpace (α i)} {μ : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (μ i)]
    (s : Finset ι) (f : ∀ i, α i → 𝕜) :
    ∫ x, ∏ i ∈ s, f i (x i) ∂Measure.pi μ = ∏ i ∈ s, ∫ x, f i x ∂μ i := by
  classical
  simp [integral_finset_prod_eq_smul_prod]

/-- For a finite product of probability spaces, the integral of `∏ i ∈ s, f i (x i)` is the product
over `s` of the integrals of the factors. -/
theorem integral_finset_prod_volume_eq_prod {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] {α : ι → Type*}
    [∀ i, MeasureSpace (α i)] [∀ i, IsProbabilityMeasure (volume : Measure (α i))]
    (s : Finset ι) (f : ∀ i, α i → 𝕜) :
    ∫ x : ∀ i, α i, ∏ i ∈ s, f i (x i) = ∏ i ∈ s, ∫ x, f i x :=
  integral_finset_prod_eq_prod s f

/-- **Factorization over two distinct coordinates.** For `j ≠ i` and a product of σ-finite
measures, the Bochner integral of `x ↦ u (xⱼ) * v (xᵢ)` is the product of the Bochner integrals
of `u` under `P j` and of `v` under `P i`, times the product of the masses of the other factors
(which is `1` for probability measures). No measurability is assumed:
as in `MeasureTheory.integral_fintype_prod_eq_prod`, both sides are `0` when `u` or `v` is not
integrable. For square-integrable `u` and `v` under probability measures, it says that `u (Xⱼ)`
and `v (Xᵢ)` are uncorrelated. -/
theorem integral_comp_eval_mul_comp_eval {𝕜 : Type*} [RCLike 𝕜] (P : ∀ i, Measure (α i))
    [∀ i, SigmaFinite (P i)] {i j : ι} (hji : j ≠ i) (u : α j → 𝕜) (v : α i → 𝕜) :
    ∫ x, u (x j) * v (x i) ∂(Measure.pi P) =
      (∏ k ∈ ({j, i} : Finset ι)ᶜ, (P k).real Set.univ) •
        ((∫ a, u a ∂(P j)) * ∫ b, v b ∂(P i)) := by
  -- The integrand is the product over `{j, i}` of a family equal to `u` at `j` and `v` at `i`.
  let f : ∀ k, α k → 𝕜 := update (update (fun _ _ ↦ 1) j u) i v
  have hfj : f j = u := by simp [f, update_of_ne hji]
  have hfi : f i = v := by simp [f]
  simpa only [Finset.prod_pair hji, hfj, hfi] using
    integral_finset_prod_eq_smul_prod (μ := P) {j, i} f

/-- **Singling out one coordinate.** For a `Fin (n + 1)` family of σ-finite measures and any
coordinate `i`, the lower integral over the product measure of a function of the `i`-th point and
the others is its lower integral over the product of `μ i` with the product measure of the other
factors. The function need not be measurable. -/
theorem lintegral_eval_removeNth {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    (i : Fin (n + 1)) (f : α i × (∀ j, α (i.succAbove j)) → ℝ≥0∞) :
    ∫⁻ x, f (x i, i.removeNth x) ∂Measure.pi μ =
      ∫⁻ z, f z ∂(μ i).prod (Measure.pi fun j => μ (i.succAbove j)) := by
  rw [(measurePreserving_piFinSuccAbove μ i).lintegral_map_equiv f]
  simp only [MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply]

/-- For a `Fin (n + 1)` family of σ-finite measures, split the lower integral of a
coordinatewise product into a lower integral over the binary product of `μ 0` and the
remaining product measure. The factors `f i` need not be measurable. -/
theorem lintegral_pi_prod_succ {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (α i)] {μ : ∀ i, Measure (α i)} [∀ i, SigmaFinite (μ i)]
    {f : ∀ i, α i → ℝ≥0∞} :
    ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ =
      ∫⁻ z, f 0 z.1 * ∏ j, f ((0 : Fin (n + 1)).succAbove j) (z.2 j)
        ∂(μ 0).prod (Measure.pi fun j => μ ((0 : Fin (n + 1)).succAbove j)) := by
  rw [← lintegral_eval_removeNth μ 0]
  simp only [Fin.prod_univ_succAbove _ 0, Fin.removeNth_apply]

/-- **The leave-one-out identity.** For a σ-finite measure `μ`, integrating a function of one
point and `n` others over `n + 1` independent points, with each point singled out in turn, gives
`n + 1` times its integral over a point and `n` independent others. The function need not be
measurable. -/
theorem sum_lintegral_eval_removeNth {β : Type*} [MeasurableSpace β] (μ : Measure β)
    [SigmaFinite μ] {n : ℕ} (f : β × (Fin n → β) → ℝ≥0∞) :
    ∑ i : Fin (n + 1), ∫⁻ x, f (x i, i.removeNth x) ∂Measure.pi (fun _ : Fin (n + 1) ↦ μ) =
      (n + 1) * ∫⁻ z, f z ∂μ.prod (Measure.pi fun _ : Fin n ↦ μ) := by
  simp [lintegral_eval_removeNth (fun _ : Fin (n + 1) ↦ μ) _ f]

/-- Relabelling the coordinates of a finite product measure along a bijection `e` of index types
does not change lower integrals. The factors and the function are arbitrary. -/
theorem lintegral_pi_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] {α : κ → Type*}
    [∀ k, MeasurableSpace (α k)] (μ : ∀ k, Measure (α k)) (e : ι ≃ κ)
    (f : (∀ i, α (e i)) → ℝ≥0∞) :
    ∫⁻ x, f (fun i ↦ x (e i)) ∂Measure.pi μ = ∫⁻ x, f x ∂Measure.pi fun i ↦ μ (e i) :=
  (measurePreserving_pi_comp_equiv μ e).lintegral_comp_emb
    (MeasurableEquiv.piCongrLeft α e).symm.measurableEmbedding f

/-- Rotating the word `x 0, …, x (n - 1)` of the coordinates of a product of `n` copies of a measure
does not change the lower integral of a function of this word. The measure and the function are
arbitrary. -/
theorem _root_.MeasureTheory.Measure.lintegral_pi_ofFn_rotate {β : Type*} [MeasurableSpace β]
    (μ : Measure β) (n i : ℕ) (f : List β → ℝ≥0∞) :
    ∫⁻ x, f ((List.ofFn x).rotate i) ∂Measure.pi (fun _ : Fin n ↦ μ) =
      ∫⁻ x, f (List.ofFn x) ∂Measure.pi fun _ : Fin n ↦ μ := by
  simp only [← List.ofFn_comp_finRotate_pow]
  exact lintegral_pi_comp_equiv (fun _ ↦ μ) (finRotate n ^ i) fun x ↦ f (List.ofFn x)

/-- The integral over the box `Set.univ.pi s` of a function of the coordinate `i` is its integral
over `s i` times the product of the masses of the other sides. Neither the function nor the sides
need be measurable. -/
theorem _root_.MeasureTheory.Measure.setLIntegral_univ_pi_comp_eval (μ : ∀ i, Measure (α i))
    [∀ i, SigmaFinite (μ i)] (s : ∀ i, Set (α i)) (i : ι) (f : α i → ℝ≥0∞) :
    ∫⁻ x in Set.univ.pi s, f (x i) ∂Measure.pi μ =
      (∏ j ∈ Finset.univ.erase i, μ j (s j)) * ∫⁻ y in s i, f y ∂μ i := by
  have hmap := pi_map_eval (μ := fun j ↦ (μ j).restrict (s j)) i
  simp only [restrict_apply_univ] at hmap
  rw [restrict_pi_pi, ← smul_eq_mul, ← lintegral_smul_measure, ← hmap]
  refine le_antisymm ?_ (lintegral_map_le _ (measurable_pi_apply i).aemeasurable)
  -- Measurable functions below `f` and below `x ↦ f (x i)` with the same integrals. They are
  -- compared by integrating with respect to the coordinate `i` first.
  obtain ⟨h, hh, hhf, hhi⟩ := exists_measurable_le_lintegral_eq ((μ i).restrict (s i)) f
  obtain ⟨g, hg, hgf, hgi⟩ := exists_measurable_le_lintegral_eq
    (Measure.pi fun j ↦ (μ j).restrict (s j)) fun x ↦ f (x i)
  calc _ = ∫⁻ x, g x ∂Measure.pi fun j ↦ (μ j).restrict (s j) := hgi
    _ ≤ ∫⁻ x, h (x i) ∂Measure.pi fun j ↦ (μ j).restrict (s j) := by
      refine lintegral_le_of_lmarginal_le {i} hg (hh.comp (measurable_pi_apply i)) fun x ↦ ?_
      simp only [lmarginal_singleton, Function.update_self, ← hhi]
      exact lintegral_mono fun y ↦ (hgf _).trans_eq (congrArg f (Function.update_self i y x))
    _ = ∫⁻ y, h y ∂(Measure.pi fun j ↦ (μ j).restrict (s j)).map (Function.eval i) :=
      (lintegral_map hh (measurable_pi_apply i)).symm
    _ ≤ _ := lintegral_mono hhf

/-- The integral over the families `y` of one point of the indicator of a set `B` at this point
times `f y` is the integral over `B` of the values of `f` at the constant families. The measure and
the function are arbitrary. -/
theorem _root_.MeasureTheory.Measure.lintegral_pi_fin_one_indicator_mul {E : Type*}
    [MeasurableSpace E] (μ : Measure E) {B : Set E} (hB : MeasurableSet B)
    (f : (Fin 1 → E) → ℝ≥0∞) :
    ∫⁻ y, B.indicator 1 (y 0) * f y ∂(Measure.pi fun _ : Fin 1 ↦ μ) =
      ∫⁻ y in B, f (fun _ ↦ y) ∂μ := by
  rw [← lintegral_indicator hB]
  refine ((measurePreserving_funUnique μ (Fin 1)).symm.lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _) _).symm.trans (lintegral_congr fun y ↦ ?_)
  have hy : (MeasurableEquiv.funUnique (Fin 1) E).symm y = fun _ ↦ y := by
    ext
    simp
  rw [hy]
  by_cases hyB : y ∈ B <;> simp [hyB]

/-- **Averaging the weights of a maximum.** For independent coordinates `x i` with a common law `μ`,
the integral of `⨆ i, f (x i) * b i` does not change when the weights `b` are permuted. Averaging
over all permutations therefore bounds it below by the integral with every weight replaced by the
mean of `b`. The inequality is multiplied by `card ι`, so it also holds without coordinates. -/
theorem sum_mul_lintegral_pi_iSup_le {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) (b : ι → ℝ≥0∞) :
    (∑ i, b i) * ∫⁻ x, ⨆ i, f (x i) ∂Measure.pi (fun _ : ι ↦ μ) ≤
      Fintype.card ι * ∫⁻ x, ⨆ i, f (x i) * b i ∂Measure.pi fun _ : ι ↦ μ := by
  classical
  let N : ℝ≥0∞ := Fintype.card (Equiv.Perm ι)
  -- The averaged weights do not depend on the coordinate.
  have hb (i : ι) : Fintype.card ι * ∑ π : Equiv.Perm ι, b (π i) = N * ∑ j, b j := by
    simp only [N, ← nsmul_eq_mul, ← Equiv.Perm.sum_sum_apply]
    rw [← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun j _ ↦ Equiv.Perm.sum_apply_eq_sum_apply b i j
  have hm (i : ι) : AEMeasurable (fun x : ι → α ↦ f (x i)) (Measure.pi fun _ ↦ μ) :=
    ⟨fun x ↦ hf.mk f (x i), hf.measurable_mk.comp (measurable_pi_apply i), by
      filter_upwards [Measure.ae_pi_of_ae fun _ : ι ↦ hf.ae_eq_mk] with x hx using hx i⟩
  -- Permuting the weights does not change the integral.
  have hL (π : Equiv.Perm ι) :
      ∫⁻ x, ⨆ i, f (x i) * b (π i) ∂Measure.pi (fun _ : ι ↦ μ) =
        ∫⁻ x, ⨆ i, f (x i) * b i ∂Measure.pi fun _ : ι ↦ μ :=
    (lintegral_pi_comp_equiv (fun _ ↦ μ) π fun x ↦ ⨆ i, f (x i) * b (π i)).symm.trans <|
      lintegral_congr fun x ↦ π.iSup_comp (g := fun i ↦ f (x i) * b i)
  refine (ENNReal.mul_le_mul_iff_right (a := N) (by simp [N]) (ENNReal.natCast_ne_top _)).1 ?_
  calc
    N * ((∑ i, b i) * ∫⁻ x, ⨆ i, f (x i) ∂Measure.pi fun _ : ι ↦ μ) =
        (∫⁻ x, ⨆ i, f (x i) ∂Measure.pi fun _ : ι ↦ μ) * (N * ∑ i, b i) := by ring
    _ ≤ ∫⁻ x, ⨆ i, f (x i) * (Fintype.card ι * ∑ π : Equiv.Perm ι, b (π i))
          ∂Measure.pi fun _ : ι ↦ μ := by
      simpa only [hb, ← ENNReal.iSup_mul] using lintegral_mul_const_le _ _
    _ = Fintype.card ι * ∫⁻ x, ⨆ i, f (x i) * ∑ π : Equiv.Perm ι, b (π i)
          ∂Measure.pi fun _ : ι ↦ μ := by
      rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
      simp only [ENNReal.mul_iSup, mul_left_comm]
    _ ≤ Fintype.card ι * ∫⁻ x, ∑ π : Equiv.Perm ι, ⨆ i, f (x i) * b (π i)
          ∂Measure.pi fun _ : ι ↦ μ := by
      gcongr with x
      refine iSup_le fun i ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun π _ ↦ le_iSup (fun i ↦ f (x i) * b (π i)) i
    _ = N * (Fintype.card ι * ∫⁻ x, ⨆ i, f (x i) * b i ∂Measure.pi fun _ : ι ↦ μ) := by
      rw [lintegral_finsetSum' _ fun π _ ↦ .iSup fun i ↦ (hm i).mul_const _]
      simp [hL, N, mul_left_comm]

/-- Reindex a product integrand along an equivalence of finite index types. The factors of the
measure and of the integrand are arbitrary. -/
theorem lintegral_pi_prod_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    (e : κ ≃ ι) {f : ∀ i, α i → ℝ≥0∞} :
    ∫⁻ y, ∏ j, f (e j) (y j) ∂Measure.pi (fun j => μ (e j)) =
      ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ :=
  (lintegral_pi_comp_equiv μ e fun y ↦ ∏ j, f (e j) (y j)).symm.trans <|
    lintegral_congr fun x ↦ e.prod_comp fun i ↦ f i (x i)

/-- The product formula for a `Fin n`-indexed product measure, by induction on `n`. -/
private theorem lintegral_fin_nat_prod_eq_prod {n : ℕ} {α : Fin n → Type*}
    {mα : ∀ i, MeasurableSpace (α i)} {μ : ∀ i, Measure (α i)} [∀ i, SigmaFinite (μ i)]
    {f : ∀ i, α i → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : ∀ i, α i, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ y, f i y ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hprodm : Measurable fun z : ∀ j : Fin n, α ((0 : Fin (n + 1)).succAbove j) =>
          ∏ j, f ((0 : Fin (n + 1)).succAbove j) (z j) :=
        Finset.measurable_prod _ fun j _ => (hf _).comp (measurable_pi_apply j)
      calc ∫⁻ x : ∀ i, α i, ∏ i, f i (x i) ∂Measure.pi μ
          = ∫⁻ z, f 0 z.1 * ∏ j, f ((0 : Fin (n + 1)).succAbove j) (z.2 j)
              ∂(μ 0).prod (Measure.pi fun j => μ ((0 : Fin (n + 1)).succAbove j)) :=
            lintegral_pi_prod_succ
        _ = (∫⁻ y, f 0 y ∂μ 0)
              * ∫⁻ z, ∏ j, f ((0 : Fin (n + 1)).succAbove j) (z j)
                  ∂Measure.pi fun j => μ ((0 : Fin (n + 1)).succAbove j) :=
            lintegral_prod_mul (hf 0).aemeasurable hprodm.aemeasurable
        _ = (∫⁻ y, f 0 y ∂μ 0) * ∏ j, ∫⁻ y, f ((0 : Fin (n + 1)).succAbove j) y
              ∂μ ((0 : Fin (n + 1)).succAbove j) := by rw [ih fun j => hf _]
        _ = ∏ i, ∫⁻ y, f i y ∂μ i :=
            (Fin.prod_univ_succAbove (fun i => ∫⁻ y, f i y ∂μ i) 0).symm

/-- **The product formula for lower integrals over a finite product measure.** The lower integral
of `∏ i, f i (x i)` against `MeasureTheory.Measure.pi μ` is `∏ i, ∫⁻ y, f i y ∂μ i`.

This is the `ℝ≥0∞` analogue of `MeasureTheory.integral_fintype_prod_eq_prod`; unlike the Bochner
statement it needs no integrability of the factors. See
`TauCeti.lintegral_fintype_prod_eq_prod₀` for the almost everywhere measurable version, which is
obtained from this one by passing to measurable representatives. -/
theorem lintegral_fintype_prod_eq_prod {ι : Type*} [Fintype ι]
    {α : ι → Type*} {mα : ∀ i, MeasurableSpace (α i)} (μ : ∀ i, Measure (α i))
    [∀ i, SigmaFinite (μ i)] {f : ∀ i, α i → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : ∀ i, α i, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ y, f i y ∂μ i := by
  let e := (Fintype.equivFin ι).symm
  rw [← lintegral_pi_prod_reindex μ e, ← e.prod_comp]
  exact lintegral_fin_nat_prod_eq_prod fun j => hf (e j)

/-- **The product formula for lower integrals over a finite product measure**, for almost
everywhere measurable factors; see `TauCeti.lintegral_fintype_prod_eq_prod` for the measurable
version. -/
theorem lintegral_fintype_prod_eq_prod₀ {ι : Type*} [Fintype ι] {α : ι → Type*}
    {mα : ∀ i, MeasurableSpace (α i)} (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    {f : ∀ i, α i → ℝ≥0∞} (hf : ∀ i, AEMeasurable (f i) (μ i)) :
    ∫⁻ x : ∀ i, α i, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ y, f i y ∂μ i := by
  -- Each factor may be replaced by a measurable representative: a `μ i`-null exceptional set
  -- pulls back to a `Measure.pi μ`-null one along the `i`-th coordinate.
  have hae : ∀ᵐ x : ∀ i, α i ∂Measure.pi μ, ∀ i, f i (x i) = (hf i).mk (f i) (x i) :=
    Filter.eventually_all.2 fun i => tendsto_eval_ae_ae.eventually (hf i).ae_eq_mk
  rw [lintegral_congr_ae (hae.mono fun x hx => Finset.prod_congr rfl fun i _ => hx i),
    lintegral_fintype_prod_eq_prod μ fun i => (hf i).measurable_mk]
  exact Finset.prod_congr rfl fun i _ => (lintegral_congr_ae (hf i).ae_eq_mk).symm

/-- The product lower-integral bound for `Fin n`-indexed measures. -/
private theorem lintegral_fin_nat_prod_le_prod {n : ℕ} {α : Fin n → Type*}
    {mα : ∀ i, MeasurableSpace (α i)} {μ : ∀ i, Measure (α i)} [∀ i, SigmaFinite (μ i)]
    (f : ∀ i, α i → ℝ≥0) :
    ∫⁻ x, ∏ i, (f i (x i) : ℝ≥0∞) ∂Measure.pi μ ≤ ∏ i, ∫⁻ y, (f i y : ℝ≥0∞) ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [lintegral_pi_prod_succ (f := fun i y => (f i y : ℝ≥0∞)),
        Fin.prod_univ_succAbove (fun i => ∫⁻ y, (f i y : ℝ≥0∞) ∂μ i) 0]
      let g (z : ∀ j : Fin n, α ((0 : Fin (n + 1)).succAbove j)) :=
        ∏ j, f ((0 : Fin (n + 1)).succAbove j) (z j)
      have h := lintegral_prod_mul_le (μ 0)
        (Measure.pi fun j => μ ((0 : Fin (n + 1)).succAbove j)) (f 0) g
      simp only [g, ENNReal.ofNNReal_finsetProd] at h
      exact h.trans (mul_le_mul_right (ih fun j => f ((0 : Fin (n + 1)).succAbove j)) _)

/-- The lower integral of a product of `ℝ≥0`-valued coordinate factors is at most the
product of their lower integrals, without measurability of the factors. -/
theorem lintegral_fintype_prod_le_prod {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    [∀ i, SigmaFinite (μ i)] (f : ∀ i, α i → ℝ≥0) :
    ∫⁻ x, ∏ i, (f i (x i) : ℝ≥0∞) ∂Measure.pi μ ≤ ∏ i, ∫⁻ y, (f i y : ℝ≥0∞) ∂μ i := by
  let e := (Fintype.equivFin ι).symm
  rw [← lintegral_pi_prod_reindex μ e (f := fun i y => (f i y : ℝ≥0∞)),
    ← e.prod_comp fun i => ∫⁻ y, (f i y : ℝ≥0∞) ∂μ i]
  exact lintegral_fin_nat_prod_le_prod fun j => f (e j)

/-- **Fubini over a sum of index types.** Over a finite product measure indexed by `ι ⊕ ι'`, the
integral of a function of the `ι` coordinates times a function of the `ι'` coordinates is the
product of the two integrals. -/
theorem integral_pi_sum_mul {ι ι' : Type*} [Fintype ι] [Fintype ι'] {α : ι ⊕ ι' → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    {L : Type*} [RCLike L] (f : (∀ i, α (.inl i)) → L) (g : (∀ i, α (.inr i)) → L) :
    ∫ x, f (fun i => x (.inl i)) * g (fun i => x (.inr i)) ∂Measure.pi μ =
      (∫ y, f y ∂Measure.pi fun i => μ (.inl i)) * ∫ y, g y ∂Measure.pi fun i => μ (.inr i) := by
  rw [← (measurePreserving_sumPiEquivProdPi_symm μ).integral_comp']
  exact integral_prod_mul f g

/-- **Exponential-moment bound over a half-space.** For a nonnegative weight `g` on `ℝ` and
`0 ≤ l` such that `exp (-(l * x)) * g x` is integrable, the integral of `∏ i, g (x i)` over the
half-space `∑ i, x i ≤ s` of `ι → ℝ` is at most
`exp (l * s) * (∫ x, exp (-(l * x)) * g x) ^ card ι`. No integrability of `g` itself is
assumed. -/
theorem setIntegral_prod_le_exp_mul_pow {ι : Type*} [Fintype ι] {g : ℝ → ℝ}
    (hg : ∀ x, 0 ≤ g x) {l : ℝ} (hl : 0 ≤ l)
    (hint : Integrable fun x ↦ Real.exp (-(l * x)) * g x) (s : ℝ) :
    ∫ x in {x : ι → ℝ | ∑ i, x i ≤ s}, ∏ i, g (x i) ≤
      Real.exp (l * s) * (∫ x, Real.exp (-(l * x)) * g x) ^ Fintype.card ι := by
  -- On the half-space `1 ≤ exp (l * (s - ∑ i, x i))`. After multiplying by this factor the
  -- integrand `F` splits into a product over the coordinates, whose integral over all of
  -- `ι → ℝ` is the `card ι`-th power of a one-dimensional integral.
  set F : (ι → ℝ) → ℝ := fun x ↦ Real.exp (l * s) * ∏ i, (Real.exp (-(l * x i)) * g (x i))
  have hF : Integrable F := (Integrable.fintype_prod fun _ ↦ hint).const_mul _
  have hF₀ : ∀ x, 0 ≤ F x := fun x ↦
    mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun i _ ↦ mul_nonneg (Real.exp_pos _).le
      (hg _))
  have hS : MeasurableSet {x : ι → ℝ | ∑ i, x i ≤ s} :=
    measurableSet_le (by fun_prop) measurable_const
  calc ∫ x in {x : ι → ℝ | ∑ i, x i ≤ s}, ∏ i, g (x i)
      ≤ ∫ x in {x : ι → ℝ | ∑ i, x i ≤ s}, F x := by
        refine integral_mono_of_nonneg (.of_forall fun x ↦ Finset.prod_nonneg fun i _ ↦ hg _)
          hF.integrableOn (ae_restrict_of_forall_mem hS fun x (hx : ∑ i, x i ≤ s) ↦ ?_)
        -- `F x = exp (l * (s - ∑ i, x i)) * ∏ i, g (x i)`, and the exponent is nonnegative.
        simp only [F, Finset.prod_mul_distrib, ← Real.exp_sum, ← mul_assoc, ← Real.exp_add]
        refine le_mul_of_one_le_left (Finset.prod_nonneg fun i _ ↦ hg _) (Real.one_le_exp ?_)
        rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
        nlinarith
    _ ≤ ∫ x, F x := setIntegral_le_integral hF (.of_forall hF₀)
    _ = _ := by
      rw [integral_const_mul,
        integral_fintype_prod_volume_eq_pow fun x ↦ Real.exp (-(l * x)) * g x]

/-- Integrating over a finite product measure on `Fin (n + 1)` splits off the zeroth coordinate.
The remaining coordinates retain their dependent types, and the codomain of `f` can be any real
normed space. -/
theorem integral_pi_succ {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : (∀ i, α i) → E) :
    ∫ x, f x ∂Measure.pi μ =
      ∫ p : α 0 × (∀ i : Fin n, α (Fin.succAbove (0 : Fin (n + 1)) i)),
        f ((MeasurableEquiv.piFinSuccAbove α 0).symm p)
          ∂((μ 0).prod (Measure.pi fun i ↦ μ (Fin.succAbove (0 : Fin (n + 1)) i))) := by
  rw [← ((measurePreserving_piFinSuccAbove μ 0).symm).integral_comp']

/-- Integrability under a finite product measure on `Fin (n + 1)` transfers to the product of the
zeroth marginal with the product measure of the remaining coordinates, the integrability
counterpart of `integral_pi_succ`. -/
theorem integrable_pi_succ {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] {E : Type*} [NormedAddCommGroup E]
    {f : (∀ i, α i) → E} (hf : Integrable f (Measure.pi μ)) :
    Integrable (fun p : α 0 × (∀ i : Fin n, α (Fin.succAbove (0 : Fin (n + 1)) i)) ↦
        f ((MeasurableEquiv.piFinSuccAbove α 0).symm p))
      ((μ 0).prod (Measure.pi fun i ↦ μ (Fin.succAbove (0 : Fin (n + 1)) i))) :=
  (measurePreserving_piFinSuccAbove μ 0).symm.integrable_comp_of_integrable hf

/-- **Fubini by peeling off the zeroth coordinate.** Integrating an integrable function over a
finite product measure on `Fin (n + 1)` splits into the integral over the zeroth coordinate inside
the integral over the remaining ones, with `Fin.cons` assembling the coordinates. -/
theorem integral_pi_fin_succ_eq_integral_integral_finCons {n : ℕ}
    {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : (∀ i, α i) → E}
    (hf : Integrable f (Measure.pi μ)) :
    ∫ x, f x ∂Measure.pi μ =
      ∫ w, ∫ a, f (Fin.cons a w) ∂μ 0 ∂Measure.pi fun i : Fin n ↦ μ i.succ := by
  rw [integral_pi_succ μ, integral_prod_symm _ (integrable_pi_succ μ hf)]
  exact integral_congr_ae (.of_forall fun w ↦ integral_congr_ae (.of_forall fun a ↦
    congrArg f (MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons a w)))

/-- **Fubini with the zeroth coordinate outside.** The iterated form of `integral_pi_succ` with the
integral over the remaining coordinates inside: the partial integral `a ↦ ∫ w, f (Fin.cons a w)` of
an integrable function has the same integral as the function. -/
theorem integral_integral_finCons {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : (∀ i, α i) → E} (hf : Integrable f (Measure.pi μ)) :
    ∫ a, ∫ w, f (Fin.cons a w) ∂(Measure.pi fun i : Fin n ↦ μ i.succ) ∂μ 0 =
      ∫ x, f x ∂Measure.pi μ :=
  (Measure.measurePreserving_finCons_succ μ).integral_integral_comp hf

/-- For almost every value `a` of the zeroth coordinate, the section `w ↦ f (Fin.cons a w)` of a
function integrable under a finite product measure is integrable. -/
theorem ae_integrable_finCons {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] {E : Type*} [NormedAddCommGroup E]
    {f : (∀ i, α i) → E} (hf : Integrable f (Measure.pi μ)) :
    ∀ᵐ a ∂μ 0, Integrable (fun w ↦ f (Fin.cons a w)) (Measure.pi fun i : Fin n ↦ μ i.succ) :=
  ((Measure.measurePreserving_finCons_succ μ).integrable_comp_of_integrable hf).prod_right_ae

/-- The partial integral `a ↦ ∫ w, f (Fin.cons a w)` of a strongly measurable function over all
coordinates but the zeroth is strongly measurable. -/
theorem stronglyMeasurable_integral_finCons {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (α i)] (ν : ∀ i : Fin n, Measure (α i.succ)) [∀ i, SigmaFinite (ν i)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : (∀ i, α i) → E}
    (hf : StronglyMeasurable f) :
    StronglyMeasurable fun a ↦ ∫ w, f (Fin.cons a w) ∂Measure.pi ν :=
  (hf.comp_measurable measurable_id.comp_finCons).integral_prod_right'

/-- Integrating `f (update x 0 a)` over all coordinates `x` is integrating `f (Fin.cons a w)` over
the remaining coordinates `w`, up to the mass of the zeroth factor; for a probability measure
`μ 0` the two integrals agree. -/
theorem integral_update_zero_eq_smul_integral_finCons {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : (∀ i, α i) → E) (a : α 0) :
    ∫ x, f (update x 0 a) ∂Measure.pi μ =
      (μ 0).real Set.univ • ∫ w, f (Fin.cons a w) ∂(Measure.pi fun i : Fin n ↦ μ i.succ) := by
  calc ∫ x, f (update x 0 a) ∂Measure.pi μ
      = ∫ p : α 0 × (∀ i : Fin n, α i.succ), f (Fin.cons a p.2)
          ∂(μ 0).prod (Measure.pi fun i : Fin n ↦ μ i.succ) := by
        -- `integral_pi_succ` indexes the remaining coordinates by `Fin.succAbove 0 i`, which is
        -- `i.succ` by `rfl` (Mathlib's `Fin.succAbove_zero`).
        rw [integral_pi_succ μ]
        exact integral_congr_ae (.of_forall fun p ↦ congrArg f
          ((congrArg (update · 0 a)
            (MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons p.1 p.2)).trans
              (Fin.update_cons_zero p.1 p.2 a)))
    _ = _ := integral_fun_snd fun w ↦ f (Fin.cons a w)

/-- Given a binary kernel `g : α a → α b → F` whose slices `g x` are integrable with integral zero
for `μ a`-a.e. `x`, for `Measure.pi μ`-a.e. `z` the map `w ↦ g (z a) (w b)` is
`Measure.pi μ`-integrable with integral zero. -/
theorem ae_slice_pi_eq_zero {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ι} {g : α a → α b → F}
    (hae_int : ∀ᵐ x ∂μ a, Integrable (g x) (μ b)) (hae_zero : ∀ᵐ x ∂μ a, ∫ y, g x y ∂μ b = 0) :
    ∀ᵐ z ∂Measure.pi μ, Integrable (fun w : ∀ i, α i ↦ g (z a) (w b)) (Measure.pi μ) ∧
      ∫ w : ∀ i, α i, g (z a) (w b) ∂Measure.pi μ = 0 := by
  filter_upwards [(measurePreserving_eval μ a).quasiMeasurePreserving.ae hae_int,
    (measurePreserving_eval μ a).quasiMeasurePreserving.ae hae_zero] with z hz_int hz_zero
  have heval := (measurePreserving_eval μ b).map_eq
  have ha : AEMeasurable (Function.eval b) (Measure.pi μ) := (measurable_pi_apply b).aemeasurable
  exact ⟨(integrable_map_measure (heval ▸ hz_int.aestronglyMeasurable) ha).mp (heval.symm ▸ hz_int),
    (heval ▸ integral_map ha (heval ▸ hz_int.aestronglyMeasurable)).symm.trans hz_zero⟩

/-- If `G` does not depend on the coordinates where `p` holds, and the integral of `F` over these
coordinates vanishes for almost every value of the others, then `∫ F G = 0` under a finite
product of σ-finite measures. No integrability is assumed: when `F G` is not integrable, its
Bochner integral is `0` by definition. -/
theorem integral_mul_eq_zero_of_integral_piEquivPiSubtypeProd_symm_eq_zero {ι : Type*}
    [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    [∀ i, SigmaFinite (μ i)] (p : ι → Prop) [DecidablePred p] {𝕜 : Type*} [RCLike 𝕜]
    (F G : (∀ i, α i) → 𝕜)
    (hGp : ∀ x y : ∀ i, α i, (∀ l, ¬ p l → x l = y l) → G x = G y)
    (hFp : ∀ᵐ w ∂(Measure.pi fun l : {l // ¬ p l} ↦ μ l),
      ∫ u, F ((MeasurableEquiv.piEquivPiSubtypeProd α p).symm (u, w))
        ∂(Measure.pi fun l : {l // p l} ↦ μ l) = 0) :
    ∫ x, F x * G x ∂(Measure.pi μ) = 0 := by
  by_cases hFG : Integrable (fun x ↦ F x * G x) (Measure.pi μ)
  swap
  · exact integral_undef hFG
  set e := MeasurableEquiv.piEquivPiSubtypeProd α p
  have hes := (measurePreserving_piEquivPiSubtypeProd μ p).symm e
  rw [← hes.integral_comp' (fun x ↦ F x * G x),
    integral_prod_symm (fun z ↦ F (e.symm z) * G (e.symm z))
      (hes.integrable_comp_of_integrable hFG)]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hFp] with w hw
  -- If the block of coordinates where `p` holds has no values, the inner integral is zero.
  rcases isEmpty_or_nonempty (∀ l : {l // p l}, α l) with _ | ⟨⟨a⟩⟩
  · simp [integral_of_isEmpty]
  have hGc (u : ∀ l : {l // p l}, α l) : G (e.symm (u, w)) = G (e.symm (a, w)) :=
    hGp _ _ fun l hl ↦ by simp [e, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, hl]
  simp_rw [hGc]
  simp only [integral_mul_const, hw, zero_mul, Pi.zero_apply]

/-- **Symmetric integrands do not see the order of the factors.** A function on `ι → β` that is
invariant under precomposition with a permutation `σ` has the same integral under the product
measure `Measure.pi μ` and under the product `Measure.pi (μ ∘ σ)` of the permuted factors. -/
theorem integral_pi_comp_perm {ι β E : Type*} [Fintype ι] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : ι → Measure β) [∀ i, SigmaFinite (μ i)]
    (σ : Equiv.Perm ι) {g : (ι → β) → E} (hg : ∀ x, g (x ∘ σ) = g x) :
    ∫ x, g x ∂Measure.pi (fun i ↦ μ (σ i)) = ∫ x, g x ∂Measure.pi μ := by
  rw [← (measurePreserving_piCongrLeft μ σ).integral_comp']
  congr 1
  funext x
  rw [MeasurableEquiv.coe_piCongrLeft, ← hg (Equiv.piCongrLeft _ σ x)]
  congr 1
  funext i
  exact (Equiv.piCongrLeft_apply_apply (fun _ ↦ β) σ x i).symm

/-- An integral over functions on a type `ι` with one element is an integral over their value. -/
theorem _root_.MeasureTheory.Measure.integral_pi_unique {ι β E : Type*} [Fintype ι] [Unique ι]
    [MeasurableSpace β] [NormedAddCommGroup E] [NormedSpace ℝ E] (ν : Measure β) (g : β → E) :
    ∫ x : ι → β, g (x default) ∂Measure.pi (fun _ ↦ ν) = ∫ b, g b ∂ν := by
  obtain rfl : ‹Fintype ι› = Unique.fintype := Subsingleton.elim _ _
  simpa only [MeasurableEquiv.funUnique_apply] using
    (measurePreserving_funUnique ν ι).integral_comp' g

/-- The mean of a function of two independent samples of `ν`, indexed by `Option ι` for a type `ι`
with one element, is its integral for the product measure `ν.prod ν`. -/
theorem _root_.MeasureTheory.Measure.integral_pi_option_unique {ι β E : Type*} [Fintype ι]
    [Unique ι] [MeasurableSpace β] [NormedAddCommGroup E] [NormedSpace ℝ E] (ν : Measure β)
    [SigmaFinite ν] (g : β → β → E) :
    ∫ x : Option ι → β, g (x (some default)) (x none) ∂Measure.pi (fun _ ↦ ν) =
      ∫ p : β × β, g p.1 p.2 ∂ν.prod ν := by
  obtain rfl : ‹Fintype ι› = Unique.fintype := Subsingleton.elim _ _
  rw [← (measurePreserving_piOptionEquivProd_symm (β := fun _ : Option ι ↦ β)
    fun _ ↦ ν).integral_comp (MeasurableEquiv.measurableEmbedding _)]
  simp only [MeasurableEquiv.piOptionEquivProd_symm_apply_some,
    MeasurableEquiv.piOptionEquivProd_symm_apply_none]
  simpa only [Prod.map_fst, Prod.map_snd, MeasurableEquiv.funUnique_apply, id] using
    ((measurePreserving_funUnique ν ι).prod (.id ν)).integral_comp
      ((MeasurableEquiv.funUnique ι β).measurableEmbedding.prodMap .id) fun p ↦ g p.1 p.2

/-- Let `ν` have mass `0` or `1`. In the mean of `(∑ i, c (x i) - a c (x none)) φ(x)`, where `φ`
does not depend on the additional sample `x none`, the value `c (x none)` can be replaced by its
mean `∫ c dν`. -/
theorem _root_.MeasureTheory.Integrable.integral_pi_option_sub_smul {ι β E : Type*} [Fintype ι]
    [MeasurableSpace β] [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : Measure β}
    [IsZeroOrProbabilityMeasure ν] {c : β → ℝ} (hc : Integrable c ν) {φ : (ι → β) → E}
    (hφ : Integrable φ (Measure.pi fun _ ↦ ν)) (a : ℝ) :
    ∫ x : Option ι → β, (∑ i, c (x (some i)) - a * c (x none)) • φ (fun i ↦ x (some i))
        ∂Measure.pi (fun _ ↦ ν) =
      ∫ x, (∑ i, c (x i) - a * ∫ b, c b ∂ν) • φ x ∂Measure.pi (fun _ : ι ↦ ν) := by
  by_cases hE : CompleteSpace E; swap
  · simp [integral_of_not_completeSpace hE]
  rcases eq_zero_or_isProbabilityMeasure ν with rfl | hν
  · rcases isEmpty_or_nonempty ι with hι | hι <;> simp
  rw [← (measurePreserving_piOptionEquivProd_symm (β := fun _ : Option ι ↦ β)
    fun _ ↦ ν).integral_comp (MeasurableEquiv.measurableEmbedding _)]
  simp only [MeasurableEquiv.piOptionEquivProd_symm_apply_some,
    MeasurableEquiv.piOptionEquivProd_symm_apply_none, sub_smul]
  have h : Integrable (fun p : (ι → β) × β ↦ (a * c p.2) • φ p.1)
      ((Measure.pi fun _ ↦ ν).prod ν) := ((hc.const_mul a).smul_prod hφ).swap
  by_cases hcφ : Integrable (fun x ↦ (∑ i, c (x i)) • φ x) (Measure.pi fun _ ↦ ν); swap
  · -- neither side is integrable
    rw [integral_undef fun H ↦ hcφ ?_, integral_undef fun H ↦ hcφ ?_]
    · simpa [Pi.add_def] using H.add (hφ.smul (a * ∫ b, c b ∂ν))
    · simpa using (H.add h).integral_prod_left
  rw [integral_sub (hcφ.comp_fst ν) h, integral_sub hcφ (hφ.fun_smul _), integral_prod _ h,
    integral_fun_fst fun x : ι → β ↦ (∑ i, c (x i)) • φ x]
  simp [integral_smul_const, integral_const_mul]

/-- For a product of measures `μ j` of mass `0` or `1`, the integral of a function bounded by `M`
over the set where the coordinate `x i` lies in `A` is at most `|M| (μ i) A`. The set `A` need not
be measurable. -/
theorem integral_norm_indicator_eval_mem_le {ι E : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [NormedAddCommGroup E] {μ : ∀ i, Measure (α i)}
    [∀ i, IsZeroOrProbabilityMeasure (μ i)] {φ : (∀ i, α i) → E} {M : ℝ}
    (hφ : ∀ᵐ x ∂Measure.pi μ, ‖φ x‖ ≤ M) (i : ι) (A : Set (α i)) :
    ∫ x, ‖{x | x i ∈ A}.indicator φ x‖ ∂Measure.pi μ ≤ |M| * (μ i).real A := by
  by_cases hm : AEStronglyMeasurable (fun x ↦ ‖{x | x i ∈ A}.indicator φ x‖) (Measure.pi μ); swap
  · rw [integral_undef fun h ↦ hm h.aestronglyMeasurable]
    positivity
  have hA : Measure.pi μ {x | x i ∈ A} ≤ μ i A := by
    rcases eq_zero_or_isProbabilityMeasure (Measure.pi μ) with h0 | h1
    · simp [h0]
    have hμ (j : ι) : IsProbabilityMeasure (μ j) :=
      (eq_zero_or_isProbabilityMeasure (μ j)).resolve_left fun h ↦
        h1.ne_zero _ (Measure.pi_eq_zero_of_eq_zero h)
    rw [← measure_toMeasurable A]
    exact (measure_mono (t := Function.eval i ⁻¹' toMeasurable (μ i) A)
      fun x hx ↦ subset_toMeasurable (μ i) A hx).trans_eq
        ((measurePreserving_eval μ i).measure_preimage
          (measurableSet_toMeasurable _ _).nullMeasurableSet)
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ norm_nonneg _) hm]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  calc ∫⁻ x, ENNReal.ofReal ‖{x | x i ∈ A}.indicator φ x‖ ∂Measure.pi μ
      ≤ ∫⁻ x, {x | x i ∈ A}.indicator (fun _ ↦ ENNReal.ofReal |M|) x ∂Measure.pi μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hφ] with x hx
        by_cases hA : x i ∈ A
        · simpa [hA] using ENNReal.ofReal_le_ofReal (hx.trans (le_abs_self M))
        · simp [hA]
    _ ≤ ENNReal.ofReal |M| * Measure.pi μ {x | x i ∈ A} := lintegral_indicator_const_le _ _
    _ ≤ ENNReal.ofReal (|M| * (μ i).real A) := by
        rw [ENNReal.ofReal_mul (abs_nonneg M), ofReal_measureReal]
        gcongr

/-- **Decomposition by the value of one coordinate.** For a product of finite measures `μ j` whose
factor `α i` is countable, a bounded function `φ` and a `μ i`-integrable function `ξ`, the integral
of `ξ (x i) φ(x)` is the sum over the values `s` of `ξ s` times the integral of `φ` over the set
where `x i = s`. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.hasSum_integral_pi_smul_indicator_eval
    {ι E : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : ∀ i, Measure (α i)} [∀ i, IsFiniteMeasure (μ i)] {φ : (∀ i, α i) → E}
    {M : ℝ} (hφm : AEStronglyMeasurable φ (Measure.pi μ)) (hφ : ∀ᵐ x ∂Measure.pi μ, ‖φ x‖ ≤ M)
    (i : ι) [Countable (α i)] [MeasurableSingletonClass (α i)] {ξ : α i → ℝ}
    (hξ : Integrable ξ (μ i)) :
    HasSum (fun s ↦ ξ s • ∫ x, {x | x i = s}.indicator φ x ∂Measure.pi μ)
      (∫ x, ξ (x i) • φ x ∂Measure.pi μ) := by
  classical
  have hm (s : α i) : MeasurableSet {x : ∀ i, α i | x i = s} :=
    measurable_pi_apply i (measurableSet_singleton s)
  have hξi : Integrable (fun x : ∀ i, α i ↦ ξ (x i)) (Measure.pi μ) := by
    refine Integrable.comp_measurable (g := ξ) ?_ (measurable_pi_apply i)
    rw [show (fun x : ∀ i, α i ↦ x i) = Function.eval i from rfl, Measure.pi_map_eval]
    exact hξ.smul_measure (ENNReal.prod_ne_top fun j _ ↦ measure_ne_top _ _)
  have h := hasSum_integral_iUnion (f := fun x ↦ ξ (x i) • φ x) hm
    (fun s t hst ↦ Set.disjoint_left.2 fun x hs ht ↦ hst (hs.symm.trans ht))
    (hξi.smul_bdd M hφm hφ).integrableOn
  rw [Set.iUnion_eq_univ_iff.2 fun x ↦ ⟨x i, rfl⟩, setIntegral_univ] at h
  refine h.congr_fun fun s ↦ ?_
  rw [integral_indicator (hm s), ← integral_smul]
  exact setIntegral_congr_fun (hm s) fun x hx ↦ by rw [← show x i = s from hx]

section Replacement

open Finset

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
  [∀ i, MeasurableSpace (α i)] [NormedAddCommGroup E] [NormedSpace ℝ E] {f : (∀ i, α i) → E}

/-- When two finite product laws differ only in one coordinate and their common background
has finite mass, an almost-everywhere bound on the difference of the two slice integrals,
multiplied by the background mass, bounds the difference of the product integrals. -/
theorem norm_integral_pi_sub_integral_pi_le_of_eq_off
    (μ ν : ∀ j, Measure (α j)) [∀ j, SigmaFinite (μ j)] [∀ j, SigmaFinite (ν j)]
    (i : ι) [IsFiniteMeasure (Measure.pi fun j : {j // j ≠ i} ↦ μ j)]
    (heq : ∀ j ≠ i, μ j = ν j)
    (hμ : Integrable f (Measure.pi μ)) (hν : Integrable f (Measure.pi ν)) {C : ℝ}
    (hC : ∀ᵐ x ∂Measure.pi (fun j : {j // j ≠ i} ↦ μ j),
      ‖(∫ t, f ((MeasurableEquiv.piSplitAt i α).symm (t, x)) ∂μ i) -
      ∫ t, f ((MeasurableEquiv.piSplitAt i α).symm (t, x)) ∂ν i‖ ≤ C) :
    ‖(∫ x, f x ∂Measure.pi μ) - ∫ x, f x ∂Measure.pi ν‖ ≤
      C * (Measure.pi fun j : {j // j ≠ i} ↦ μ j).real Set.univ := by
  let e := MeasurableEquiv.piSplitAt i α
  have hr : (fun j : {j // j ≠ i} ↦ ν j) = (fun j : {j // j ≠ i} ↦ μ j) :=
    funext fun j ↦ (heq j j.property).symm
  have hprod (ρ : ∀ j, Measure (α j)) [∀ j, SigmaFinite (ρ j)]
      (hint : Integrable f (Measure.pi ρ)) :
      Integrable (fun p ↦ f (e.symm p)) ((ρ i).prod (Measure.pi fun j : {j // j ≠ i} ↦ ρ j)) ∧
        (∫ x, f x ∂Measure.pi ρ) = ∫ p, f (e.symm p)
          ∂((ρ i).prod (Measure.pi fun j : {j // j ≠ i} ↦ ρ j)) := by
    have he := MeasurePreserving.symm e (measurePreserving_piSplitAt ρ i)
    exact ⟨he.integrable_comp_of_integrable hint, (he.integral_comp' f).symm⟩
  obtain ⟨hμ', hμeq⟩ := hprod μ hμ
  obtain ⟨hν', hνeq⟩ := hprod ν hν
  rw [hμeq, hνeq, hr]
  rw [hr] at hν'
  rw [← integral_prod_swap (μ := μ i) (fun p ↦ f (e.symm p)),
    ← integral_prod_swap (μ := ν i) (fun p ↦ f (e.symm p))]
  exact norm_integral_prod_sub_integral_prod_le_of_ae hμ'.swap hν'.swap hC

/-- For finite products of probability measures, the sum of bounds on the changes in the
one-coordinate integrals bounds the change of the product integral. Each bound need only hold
almost everywhere under the corresponding product of the other coordinates. The integrand must
be integrable under all intermediate product laws. -/
theorem norm_integral_pi_sub_integral_pi_le_of_ae_slice_le
    (μ ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)]
    (hf : ∀ s : Finset ι, Integrable f (Measure.pi fun i ↦ if i ∈ s then ν i else μ i))
    (C : ι → ℝ)
    (hC : ∀ (s : Finset ι) (i : ι), i ∉ s →
      ∀ᵐ x ∂Measure.pi (fun j : {j // j ≠ i} ↦ if j.val ∈ s then ν j else μ j),
      ‖(∫ t, f ((MeasurableEquiv.piSplitAt i α).symm (t, x)) ∂μ i) -
      ∫ t, f ((MeasurableEquiv.piSplitAt i α).symm (t, x)) ∂ν i‖ ≤ C i) :
    ‖(∫ x, f x ∂Measure.pi μ) - ∫ x, f x ∂Measure.pi ν‖ ≤ ∑ i, C i := by
  let ρ (s : Finset ι) (i : ι) := if i ∈ s then ν i else μ i
  have (s : Finset ι) (i : ι) : IsProbabilityMeasure (ρ s i) := by
    dsimp [ρ]
    split <;> infer_instance
  let F (s : Finset ι) := ∫ x, f x ∂Measure.pi (ρ s)
  have hstep (s : Finset ι) (i : ι) (hi : i ∉ s) : ‖F s - F (insert i s)‖ ≤ C i := by
    have hstep := norm_integral_pi_sub_integral_pi_le_of_eq_off (ρ s) (ρ (insert i s)) i
      (fun j hj ↦ by simp [ρ, hj]) (hf s) (hf (insert i s)) (C := C i) (by
        simpa only [ρ, hi, mem_insert_self, ite_true, ite_false] using hC s i hi)
    simpa only [probReal_univ, mul_one, F] using hstep
  have h (s : Finset ι) : ‖F ∅ - F s‖ ≤ ∑ i ∈ s, C i := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [sum_insert hi]
      exact (norm_sub_le_norm_sub_add_norm_sub (F ∅) (F s) (F (insert i s))).trans
        (by linarith [hstep s i hi])
  simpa [F, ρ] using h univ

end Replacement

open Finset in
/-- Summing an integrable kernel over pairs of independent samples gives an integrable
function whose integral is the number of pairs times the integral of the kernel. -/
theorem _root_.MeasureTheory.Integrable.integrable_and_integral_sum_Ioi_eval_pair
    {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X × X → E} (hf : Integrable f (μ.prod μ)) (ι : Type*) [Fintype ι]
    [Preorder ι] [LocallyFiniteOrderTop ι] :
    Integrable (fun x : ι → X ↦ ∑ i, ∑ j ∈ Ioi i, f (x i, x j)) (Measure.pi fun _ ↦ μ) ∧
      ∫ x : ι → X, ∑ i, ∑ j ∈ Ioi i, f (x i, x j) ∂Measure.pi (fun _ ↦ μ) =
        (∑ i : ι, #(Ioi i)) • ∫ p, f p ∂μ.prod μ := by
  have hp (i j : ι) (hj : j ∈ Ioi i) :=
    measurePreserving_eval_pair (fun _ : ι ↦ μ) (mem_Ioi.mp hj).ne
  have hi (i j : ι) (hj : j ∈ Ioi i) :
      Integrable (fun x : ι → X ↦ f (x i, x j)) (Measure.pi fun _ ↦ μ) :=
    (hp i j hj).integrable_comp_of_integrable hf
  have hs (i : ι) := integrable_finsetSum (Ioi i) (hi i)
  refine ⟨integrable_finsetSum _ (fun i _ ↦ hs i), ?_⟩
  rw [integral_finsetSum _ (fun i _ ↦ hs i), sum_smul]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ (hi i), ← sum_const]
  refine sum_congr rfl fun j hj ↦ ?_
  have h := hp i j hj
  rw [← h.map_eq] at hf ⊢
  exact (integral_map h.measurable.aemeasurable hf.aestronglyMeasurable).symm

end TauCeti
