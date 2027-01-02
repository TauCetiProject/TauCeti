/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.IndependentSeries.ChaosMoments
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Function.L2Space.OrthogonalSeries
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Probability.IndependentSeries.LevyEquivalence
import TauCeti.Probability.RandomSums.Norm.Orthogonal

/-!
# Series with independent coefficients in a Hilbert space

Let `a i` be independent scalar coefficients with a common centered law `ν` of finite nonzero
second moment, and let `x i` be vectors in a real or complex Hilbert space. If a larger moment of
the finite sums `∑ a i • x i` is controlled by their second moment, then the series converges
almost surely, in probability, or in any nonzero moment up to the larger one, exactly when
`∑ ‖x i‖²` is finite. Fair signs, uniform phases and standard Gaussians are examples. The case of
signs is stated in `TauCeti.Probability.IndependentSeries.RandomSigns`.

For a specified limit in probability, even in an incomplete inner product space, the second moment
of the limit is the second moment of the law times the sum of the squared norms. Conversely, in a
complete inner product space, square summability gives a limit in mean square even when the
coefficients are only pairwise independent, and no larger moment is needed.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.4, Theorem 6.4.5.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Topology
open TauCeti.Probability (partialSum partialSum_apply partialSum_eq_sum_fin_val memLp_partialSum
  aestronglyMeasurable_partialSum)
open scoped ENNReal NNReal InnerProductSpace

variable {Ω 𝕜 H : Type*} [MeasurableSpace Ω] [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {μ : Measure Ω} {ν : Measure 𝕜}
  {a : ℕ → Ω → 𝕜} {x : ℕ → H} {q : ℝ≥0∞} {K : ℝ≥0}

/-- **Second moment of a series with independent coefficients.** Let the coefficients have a
centered law with finite second moment, and let a larger moment of the finite sums be controlled by
the second one. If the series converges in probability, then the second moment of its limit is the
second moment of the law times the sum of the squared norms of the vectors. Neither completeness
nor a moment assumption on the limit is required. -/
theorem ProbabilityTheory.iIndepFun.hasSum_norm_sq_of_tendstoInMeasure_smul
    (hi : iIndepFun a μ) (ha : ∀ i, HasLaw (a i) ν μ) (hm : MemLp id 2 ν) (h0 : ∫ z, z ∂ν = 0)
    (hq : 2 < q) (hb : TauCeti.MomentBound ν H q 2 K) {S : Ω → H}
    (hc : TendstoInMeasure μ (partialSum fun i ω ↦ a i ω • x i) atTop S) :
    HasSum (fun i ↦ (∫ z, ‖z‖ ^ 2 ∂ν) * ‖x i‖ ^ 2) (∫ ω, ‖S ω‖ ^ 2 ∂μ) := by
  have := hi.isProbabilityMeasure
  have := (ha 0).isProbabilityMeasure_iff.1 this
  obtain ⟨hS, ht⟩ :=
    hi.memLp_and_tendsto_eLpNorm_partialSum_sub_of_momentBound_of_tendstoInMeasure ha hm hb hq hc
  have hZ (n : ℕ) : MemLp (partialSum (fun i ω ↦ a i ω • x i) n) 2 μ :=
    memLp_partialSum fun i _ ↦ ((ha i).memLp hm).smul (memLp_top_const (x i))
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity) _).2
    ((tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub (hS.mono_exponent hq.le) hZ
      (tendsto_eLpNorm_zero_of_exponent_le hq.le ht)).congr fun n ↦ ?_)
  -- The finite sums have the same law as the sums over the product measure.
  have hlaw : HasLaw (fun ω (i : Fin n) ↦ a i ω) (Measure.pi fun _ ↦ ν) μ :=
    (hi.precomp Fin.val_injective).hasLaw_pi fun i ↦ ha i
  have h := hlaw.integral_comp (f := fun z : Fin n → 𝕜 ↦ ‖∑ i, z i • x i‖ ^ 2)
    (Continuous.aestronglyMeasurable (by fun_prop))
  rw [integral_norm_sum_smul_sq hm h0 fun i : Fin n ↦ x i,
    Fin.sum_univ_eq_sum_range (fun i ↦ ‖x i‖ ^ 2), mul_sum] at h
  simpa only [partialSum_eq_sum_fin_val, Function.comp_def] using h

variable [CompleteSpace H]

/-- Pairwise independent coefficients with a common centered law of finite second moment and
vectors with square-summable norms in a Hilbert space give an unconditionally convergent family in
mean square, even for an arbitrary index set. -/
theorem Pairwise.exists_tendsto_eLpNorm_finsetSum_smul_sub_of_summable_norm_sq
    {ι : Type*} {b : ι → Ω → 𝕜} (hi : Pairwise fun i j ↦ IndepFun (b i) (b j) μ)
    (hb : ∀ i, HasLaw (b i) ν μ) (hm : MemLp id 2 ν) (h0 : ∫ z, z ∂ν = 0) {v : ι → H}
    (hv : Summable fun i ↦ ‖v i‖ ^ 2) :
    ∃ S : Ω → H, MemLp S 2 μ ∧ Tendsto
      (fun s : Finset ι ↦ eLpNorm ((fun ω ↦ ∑ i ∈ s, b i ω • v i) - S) 2 μ) atTop (𝓝 0) := by
  -- Independence is used through a lemma for the Borel σ-algebra `RCLike.measurableSpace`.
  obtain rfl : ‹MeasurableSpace 𝕜› = RCLike.measurableSpace :=
    BorelSpace.measurable_eq.trans (@BorelSpace.measurable_eq 𝕜 _ RCLike.measurableSpace _).symm
  refine Pairwise.exists_tendsto_eLpNorm_finsetSum_sub_of_summable_integral_norm_sq (𝕜 := 𝕜)
    (fun i j hij ↦ ?_) (fun i ↦ ((hb i).memLp hm).smul (memLp_top_const (v i)))
    ((hv.mul_left (∫ z, ‖z‖ ^ 2 ∂ν)).congr fun i ↦ ?_)
  · have hconj : Measurable (starRingEnd 𝕜) := RCLike.continuous_conj.measurable
    have hind : IndepFun (fun ω ↦ starRingEnd 𝕜 (b i ω)) (b j) μ :=
      (hi hij).comp hconj measurable_id
    simp only [inner_smul_left, inner_smul_right, ← mul_assoc, integral_mul_const]
    simp only [mul_comm (b j _)]
    rw [hind.integral_fun_mul_eq_mul_integral
      (hconj.comp_aemeasurable (hb i).aemeasurable).aestronglyMeasurable
      (hb j).aemeasurable.aestronglyMeasurable, (hb j).integral_eq, h0, mul_zero, zero_mul]
  · have h := (hb i).integral_comp (f := fun z ↦ ‖z‖ ^ 2)
      (Continuous.aestronglyMeasurable (by fun_prop))
    simp only [norm_smul, mul_pow, integral_mul_const, ← h, Function.comp_def]

namespace ProbabilityTheory.iIndepFun

/-- Let the coefficients have a centered law with nonzero finite second moment, and let a larger
moment of the finite sums be controlled by the second one. Then a series in a Hilbert space has a
limit in probability exactly when the norms of its vectors are square summable. -/
theorem exists_tendstoInMeasure_smul_iff_summable_norm_sq (hi : iIndepFun a μ)
    (ha : ∀ i, HasLaw (a i) ν μ) (h0 : ∫ z, z ∂ν = 0) (h2 : ∫ z, ‖z‖ ^ 2 ∂ν ≠ 0)
    (hq : 2 < q) (hb : TauCeti.MomentBound ν H q 2 K) :
    (∃ S, TendstoInMeasure μ (partialSum fun i ω ↦ a i ω • x i) atTop S) ↔
      Summable fun i ↦ ‖x i‖ ^ 2 := by
  have hm : MemLp id 2 ν := (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2
    (Integrable.of_integral_ne_zero h2)
  refine ⟨fun ⟨_, hc⟩ ↦ (summable_mul_left_iff h2).1
    (hi.hasSum_norm_sq_of_tendstoInMeasure_smul ha hm h0 hq hb hc).summable, fun hx ↦ ?_⟩
  obtain ⟨S, -, ht⟩ := Pairwise.exists_tendsto_eLpNorm_finsetSum_smul_sub_of_summable_norm_sq
    (fun _ _ hij ↦ hi.indepFun hij) ha hm h0 hx
  refine ⟨S, tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
    ((ht.comp tendsto_finset_range).congr fun n ↦ ?_)⟩
  rw [funext (partialSum_apply _ n), Function.comp_apply]

/-- Let the coefficients have a centered law with nonzero finite second moment, and let the moment
of order `q > 2` of the finite sums be controlled by the second one. Then, for every nonzero
exponent `p ≤ q`, a series in a Hilbert space has a limit in the moment of order `p` exactly when
the norms of its vectors are square summable. -/
theorem exists_tendsto_eLpNorm_smul_sub_iff_summable_norm_sq (hi : iIndepFun a μ)
    (ha : ∀ i, HasLaw (a i) ν μ) (h0 : ∫ z, z ∂ν = 0) (h2 : ∫ z, ‖z‖ ^ 2 ∂ν ≠ 0)
    (hq : 2 < q) (hb : TauCeti.MomentBound ν H q 2 K) {p : ℝ≥0∞} (hp : p ≠ 0) (hpq : p ≤ q) :
    (∃ S : Ω → H, Tendsto (fun n ↦ eLpNorm
      (partialSum (fun i ω ↦ a i ω • x i) n - S) p μ) atTop (𝓝 0)) ↔
      Summable fun i ↦ ‖x i‖ ^ 2 := by
  have := hi.isProbabilityMeasure
  have hm : MemLp id 2 ν := (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2
    (Integrable.of_integral_ne_zero h2)
  rw [← hi.exists_tendstoInMeasure_smul_iff_summable_norm_sq ha h0 h2 hq hb]
  exact exists_congr fun S ↦ ⟨tendstoInMeasure_of_tendsto_eLpNorm hp, fun hc ↦
    tendsto_eLpNorm_zero_of_exponent_le hpq
      (hi.memLp_and_tendsto_eLpNorm_partialSum_sub_of_momentBound_of_tendstoInMeasure
        ha hm hb hq hc).2⟩

/-- **Almost sure convergence of a series with independent coefficients in a Hilbert space.** Let
the coefficients have a centered law with nonzero finite second moment, and let a larger moment of
the finite sums be controlled by the second one. Then the series converges almost surely exactly
when the norms of its vectors are square summable. -/
theorem ae_exists_tendsto_smul_iff_summable_norm_sq (hi : iIndepFun a μ)
    (ha : ∀ i, HasLaw (a i) ν μ) (h0 : ∫ z, z ∂ν = 0) (h2 : ∫ z, ‖z‖ ^ 2 ∂ν ≠ 0)
    (hq : 2 < q) (hb : TauCeti.MomentBound ν H q 2 K) :
    (∀ᵐ ω ∂μ, ∃ l, Tendsto (fun n ↦ ∑ i ∈ range n, a i ω • x i) atTop (𝓝 l)) ↔
      Summable fun i ↦ ‖x i‖ ^ 2 := by
  have := hi.isProbabilityMeasure
  borelize H
  let X (i : ℕ) (ω : Ω) := a i ω • x i
  have hX (i : ℕ) : AEStronglyMeasurable (X i) μ :=
    (ha i).aemeasurable.aestronglyMeasurable.smul_const (x i)
  rw [← hi.exists_tendstoInMeasure_smul_iff_summable_norm_sq ha h0 h2 hq hb]
  constructor
  · intro h
    have hs (n : ℕ) := aestronglyMeasurable_partialSum (n := n) fun i _ ↦ hX i
    simp only [← partialSum_apply (fun i ω ↦ a i ω • x i)] at h
    obtain ⟨S, -, hS⟩ := exists_stronglyMeasurable_limit_of_tendsto_ae hs h
    exact ⟨S, tendstoInMeasure_of_tendsto_ae hs hS⟩
  · rintro ⟨S, hS⟩
    have hind : iIndepFun X μ := hi.comp (fun i z ↦ z • x i) fun i ↦ by fun_prop
    exact (hind.ae_tendsto_partialSum_of_tendstoInMeasure_of_aestronglyMeasurable hX hS).mono
      fun ω hω ↦ ⟨S ω, by simpa only [partialSum_apply, X] using hω⟩

end ProbabilityTheory.iIndepFun
