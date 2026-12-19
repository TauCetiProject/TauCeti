/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.MeasureTheory.Integral.Entropy.Basic
public import TauCeti.Probability.Moments.SubGamma
import Mathlib.Probability.Moments.IntegrableExpMul
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
import TauCeti.Probability.Concentration.EntropyMethod.Herbst
import TauCeti.Probability.Concentration.EntropyMethod.ModifiedLogSobolev
import TauCeti.Probability.Concentration.EntropyMethod.Transportation

/-!
# Bounded differences in quadratic mean

Let `f` be an integrable function on a finite product of probability spaces, and for each
coordinate `i` let `gᵢ` be a measurable function that does not depend on the `i`-th coordinate and
lies below `f` almost everywhere. If `∑ᵢ (f - gᵢ)² ≤ v` almost everywhere, then `f - E f` is
sub-Gaussian on the right with variance proxy `v`, so `P(f - E f ≥ ε) ≤ exp (-ε² / (2 v))` by
`TauCeti.HasSubgammaMGF.measureReal_ge_le`. A pointwise lower bound `gᵢ` lies below the infimum
of `f` over the `i`-th coordinate. The theorems below allow almost everywhere lower bounds and
do not require measurability of this infimum.

The bounded differences inequality of McDiarmid,
`TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences`, has the better variance proxy
`∑ᵢ cᵢ² / 4` but needs two-sided bounds `cᵢ` on each difference; here the hypothesis is one-sided
and bounds only the sum of the squares, and the conclusion is one-sided.

The proof is the entropy method. For `u ≥ 0`, `exp (-u) + u - 1 ≤ u² / 2`, so the modified
logarithmic Sobolev inequality gives `Ent (exp (t f)) ≤ (t² v / 2) E exp (t f)` for `t ≥ 0`, and
Herbst's argument turns this into the bound on the moment generating function. Both steps need
exponential moments of `f`; these are obtained by truncating `f` and the `gᵢ` from above at a
level `N`, which preserves the hypotheses, and the truncation is removed through the
transportation lemma.

## Main results

* `TauCeti.entropy_exp_le_integral_mul_of_sum_sq_le`: the entropy bound
  `Ent (exp (t f)) ≤ (t² / 2) E [V exp (t f)]` when `∑ i, (f - g i) ^ 2 ≤ V`.
* `TauCeti.entropy_exp_le_of_sum_sq_le`: the entropy bound
  `Ent (exp (t f)) ≤ (t² v / 2) E exp (t f)`.
* `TauCeti.hasSubgammaMGF_of_sum_sq_le`: `f - E f` is sub-gamma with variance factor `v` and
  scale parameter `0`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 6.7.
-/

public section

open MeasureTheory ProbabilityTheory Real Filter InformationTheory
open scoped NNReal ENNReal Topology

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  {P : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (P i)]

/-- **The entropy bound for one-sided differences in quadratic mean, pointwise form.** On a finite
product of probability spaces let `f` be measurable with `f exp (t f)` integrable for some
`t ≥ 0`, and let each `g i` be measurable, independent of the `i`-th coordinate and almost
everywhere at most `f`, with `∑ i, (f - g i) ^ 2 ≤ V` almost everywhere, where `V exp (t f)` is
integrable. Then `Ent (exp (t f)) ≤ (t² / 2) E [V exp (t f)]`. -/
theorem entropy_exp_le_integral_mul_of_sum_sq_le {f : (∀ i, α i) → ℝ} (hf : Measurable f)
    {g : ι → (∀ i, α i) → ℝ} (hg : ∀ i, Measurable (g i))
    (hgi : ∀ i x y, g i (Function.update x i y) = g i x)
    (hgf : ∀ᵐ x ∂(Measure.pi P), ∀ i, g i x ≤ f x) {V : (∀ i, α i) → ℝ}
    (hv : ∀ᵐ x ∂(Measure.pi P), ∑ i, (f x - g i x) ^ 2 ≤ V x) {t : ℝ} (ht : 0 ≤ t)
    (hfexp : Integrable (fun x ↦ f x * exp (t * f x)) (Measure.pi P))
    (hV : Integrable (fun x ↦ V x * exp (t * f x)) (Measure.pi P)) :
    (Measure.pi P).entropy (fun x ↦ exp (t * f x)) ≤
      t ^ 2 / 2 * ∫ x, V x * exp (t * f x) ∂(Measure.pi P) := by
  have hV0 : 0 ≤ᵐ[Measure.pi P] fun x ↦ t ^ 2 / 2 * (V x * exp (t * f x)) := by
    filter_upwards [hv] with x hx
    exact mul_nonneg (by positivity)
      (mul_nonneg ((Finset.sum_nonneg fun i _ ↦ sq_nonneg _).trans hx) (exp_pos _).le)
  rw [← ENNReal.ofReal_le_ofReal_iff (integral_const_mul (t ^ 2 / 2) _ ▸ integral_nonneg_of_ae hV0)]
  refine (entropy_exp_le_sum_lintegral hf hg hgi hfexp).trans ?_
  rw [← lintegral_finsetSum _ (fun i _ ↦ by fun_prop), ← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal (hV.const_mul _) hV0]
  refine lintegral_mono_ae ?_
  filter_upwards [hgf, hv] with x hx hvx
  have hφ (i : ι) : exp (-(t * (f x - g i x))) + t * (f x - g i x) - 1 ≤
      t ^ 2 / 2 * (f x - g i x) ^ 2 := by
    have := exp_le_one_add_add_sq_div_two_of_nonpos (x := -(t * (f x - g i x)))
      (neg_nonpos.2 (mul_nonneg ht (sub_nonneg.2 (hx i))))
    linarith [neg_sq (t * (f x - g i x)), mul_pow t (f x - g i x) 2]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
    mul_nonneg (exp_pos _).le (by linarith [add_one_le_exp (-(t * (f x - g i x)))])]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ∑ i, exp (t * f x) * (exp (-(t * (f x - g i x))) + t * (f x - g i x) - 1)
      ≤ ∑ i, exp (t * f x) * (t ^ 2 / 2 * (f x - g i x) ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hφ i) (exp_pos _).le
    _ = t ^ 2 / 2 * exp (t * f x) * ∑ i, (f x - g i x) ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ t ^ 2 / 2 * exp (t * f x) * V x := mul_le_mul_of_nonneg_left hvx (by positivity)
    _ = t ^ 2 / 2 * (V x * exp (t * f x)) := by ring

/-- **The entropy bound for one-sided differences in quadratic mean.** On a finite product of
probability spaces let `f` be measurable with `f exp (t f)` integrable for some `t ≥ 0`, and let
each `g i` be measurable, independent of the `i`-th coordinate and almost everywhere at most `f`,
with `∑ i, (f - g i) ^ 2 ≤ v` almost everywhere. Then
`Ent (exp (t f)) ≤ (t² v / 2) E exp (t f)`. -/
theorem entropy_exp_le_of_sum_sq_le {f : (∀ i, α i) → ℝ} (hf : Measurable f)
    {g : ι → (∀ i, α i) → ℝ} (hg : ∀ i, Measurable (g i))
    (hgi : ∀ i x y, g i (Function.update x i y) = g i x)
    (hgf : ∀ᵐ x ∂(Measure.pi P), ∀ i, g i x ≤ f x) {v : ℝ}
    (hv : ∀ᵐ x ∂(Measure.pi P), ∑ i, (f x - g i x) ^ 2 ≤ v) {t : ℝ} (ht : 0 ≤ t)
    (hfexp : Integrable (fun x ↦ f x * exp (t * f x)) (Measure.pi P)) :
    (Measure.pi P).entropy (fun x ↦ exp (t * f x)) ≤
      t ^ 2 * v / 2 * ∫ x, exp (t * f x) ∂(Measure.pi P) := by
  have hexp : Integrable (fun x ↦ exp (t * f x)) (Measure.pi P) :=
    (by fun_prop : Measurable fun x ↦ exp (t * f x)).aestronglyMeasurable
      |>.integrable_of_integrable_mul_log
        ((hfexp.const_mul t).congr (.of_forall fun x ↦ by simp only [log_exp]; ring))
  have h := entropy_exp_le_integral_mul_of_sum_sq_le hf hg hgi hgf (V := fun _ ↦ v) hv ht hfexp
    (hexp.const_mul v)
  rw [integral_const_mul] at h
  linarith

/-- The bound for one-sided differences in quadratic mean when `exp (t f)` is integrable for every
`t > 0`, by Herbst's argument. -/
private theorem hasSubgammaMGF_of_sum_sq_le_of_integrable_exp {f : (∀ i, α i) → ℝ}
    (hf : Measurable f) (hfi : Integrable f (Measure.pi P)) {g : ι → (∀ i, α i) → ℝ}
    (hg : ∀ i, Measurable (g i)) (hgi : ∀ i x y, g i (Function.update x i y) = g i x)
    (hgf : ∀ᵐ x ∂(Measure.pi P), ∀ i, g i x ≤ f x) {v : ℝ≥0}
    (hv : ∀ᵐ x ∂(Measure.pi P), ∑ i, (f x - g i x) ^ 2 ≤ v)
    (hint : ∀ t : ℝ, 0 < t → Integrable (fun x ↦ exp (t * f x)) (Measure.pi P)) :
    HasSubgammaMGF (fun x ↦ f x - ∫ y, f y ∂(Measure.pi P)) v 0 (Measure.pi P) := by
  refine hasSubgammaMGF_zero_of_entropy_le hfi hint fun t ht ↦ ?_
  have hi : t ∈ interior (integrableExpSet f (Measure.pi P)) :=
    interior_mono (s := Set.Ioi 0) (fun r hr ↦ hint r hr) (by rwa [interior_Ioi])
  exact entropy_exp_le_of_sum_sq_le hf hg hgi hgf hv ht.le
    (by simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet hi 1)

/-- The bound for one-sided differences in quadratic mean for a measurable function, by
truncation from above and the transportation lemma. -/
private theorem hasSubgammaMGF_of_sum_sq_le_of_measurable {f : (∀ i, α i) → ℝ}
    (hf : Measurable f) (hfi : Integrable f (Measure.pi P)) {g : ι → (∀ i, α i) → ℝ}
    (hg : ∀ i, Measurable (g i)) (hgi : ∀ i x y, g i (Function.update x i y) = g i x)
    (hgf : ∀ᵐ x ∂(Measure.pi P), ∀ i, g i x ≤ f x) {v : ℝ≥0}
    (hv : ∀ᵐ x ∂(Measure.pi P), ∑ i, (f x - g i x) ^ 2 ≤ v) :
    HasSubgammaMGF (fun x ↦ f x - ∫ y, f y ∂(Measure.pi P)) v 0 (Measure.pi P) := by
  refine (hasSubgammaMGF_zero_iff_forall_klDiv hfi).2 fun ν _ hν hfν ↦ ?_
  have hfn (n : ℕ) : Integrable (fun x ↦ min (f x) n) (Measure.pi P) :=
    hfi.inf (integrable_const _)
  have key (n : ℕ) : ∫ x, min (f x) n ∂ν - ∫ x, min (f x) n ∂(Measure.pi P) ≤
      √(2 * (v : ℝ) * (klDiv ν (Measure.pi P)).toReal) := by
    refine (hasSubgammaMGF_of_sum_sq_le_of_integrable_exp (hf.min measurable_const) (hfn n)
      (g := fun i x ↦ min (g i x) n) (fun i ↦ (hg i).min measurable_const)
      (fun i x y ↦ by rw [hgi]) ?_ ?_ fun t ht ↦ ?_).integral_sub_le_sqrt_klDiv
        (hfν.inf (integrable_const _)) hν
    · filter_upwards [hgf] with x hx i using min_le_min_right _ (hx i)
    · filter_upwards [hv] with x hx
      refine (Finset.sum_le_sum fun i _ ↦ sq_le_sq.2 ?_).trans hx
      exact (abs_min_sub_min_le_max _ _ _ _).trans (by simp)
    · exact integrable_exp_mul_of_le t n ht.le (hfn n).aemeasurable
        (ae_of_all _ fun x ↦ min_le_right _ _)
  have hlim : Tendsto (fun n : ℕ ↦ ∫ x, min (f x) n ∂ν) atTop (𝓝 (∫ x, f x ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ |f x|)
      (fun n ↦ (hfν.inf (integrable_const _)).aestronglyMeasurable) hfν.abs
      (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · exact abs_le.2 ⟨le_min (neg_abs_le _) ((neg_nonpos.2 (abs_nonneg _)).trans n.cast_nonneg),
        (min_le_left _ _).trans (le_abs_self _)⟩
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
        (eventually_ge_atTop (f x))] with n hn using (min_eq_left hn).symm
  have hle (n : ℕ) : ∫ x, min (f x) n ∂ν ≤ ∫ x, f x ∂(Measure.pi P) +
      √(2 * (v : ℝ) * (klDiv ν (Measure.pi P)).toReal) := by
    linarith [key n, integral_mono (hfn n) hfi fun x ↦ min_le_left (f x) n]
  linarith [le_of_tendsto' hlim hle]

/-- **Bounded differences in quadratic mean, one-sided.** On a finite product of probability
spaces let `f` be integrable, and let each `g i` be measurable, independent of the `i`-th
coordinate and almost everywhere at most `f`, with `∑ i, (f - g i) ^ 2 ≤ v` almost everywhere.
Then `f - E f` is sub-Gaussian on the right with variance proxy `v`:
`E exp (t (f - E f)) ≤ exp (v t² / 2)` for every `t ≥ 0`.

No exponential moment of `f` is assumed; the integrability of `exp (t f)` for `t ≥ 0` is part of
the conclusion. -/
theorem hasSubgammaMGF_of_sum_sq_le {f : (∀ i, α i) → ℝ}
    (hfi : Integrable f (Measure.pi P)) {g : ι → (∀ i, α i) → ℝ}
    (hg : ∀ i, Measurable (g i)) (hgi : ∀ i x y, g i (Function.update x i y) = g i x)
    (hgf : ∀ᵐ x ∂(Measure.pi P), ∀ i, g i x ≤ f x) {v : ℝ≥0}
    (hv : ∀ᵐ x ∂(Measure.pi P), ∑ i, (f x - g i x) ^ 2 ≤ v) :
    HasSubgammaMGF (fun x ↦ f x - ∫ y, f y ∂(Measure.pi P)) v 0 (Measure.pi P) := by
  obtain ⟨f', hf', hff'⟩ := hfi.aemeasurable
  have h := hasSubgammaMGF_of_sum_sq_le_of_measurable hf' (hfi.congr hff') hg hgi
    (by filter_upwards [hgf, hff'] with x hx hxf i using hxf ▸ hx i)
    (by filter_upwards [hv, hff'] with x hx hxf using hxf ▸ hx)
  refine h.congr ?_
  filter_upwards [hff'] with x hx
  rw [hx, integral_congr_ae hff']

end TauCeti
