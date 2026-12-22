/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Probability.RandomSums.CoefficientLaw
import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Probability.RandomSums.CoefficientLaw.Ball
import TauCeti.Probability.RandomSums.Norm.Endpoints
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Near extremizers of the type-two and cotype-two constants

For a unit coefficient law `ν` (real signs over `ℝ`, uniform phases over `ℂ`), the fixed-length
constants `TauCeti.TypeCotype.typeAt E ν 2 2 N` and `TauCeti.TypeCotype.cotypeAt E ν 2 2 N` are at
most `√N`. This file shows that a tuple almost attaining either bound spans an almost isometric
copy of `ℓ¹_N`, respectively of `ℓ∞_N`, with explicit control of the distortion.

The probabilistic input is a localization: independent unit coefficients fall within distance
`π / K` of any prescribed unit tuple `θ` with probability at least `K ^ (-N)`, and on that event
the random sum is within `(π / K) ∑ ‖xᵢ‖` of `∑ θᵢ xᵢ`.

* `TauCeti.TypeCotype.one_sub_mul_sum_norm_le_norm_sum_smul`: if the mean square of the random
  sum is at least `(1 - δ) (∑ ‖xᵢ‖)²`, then every sum with unit coefficients has norm at least
  `(1 - K ^ N δ - π / K) ∑ ‖xᵢ‖`.
* `TauCeti.TypeCotype.norm_sum_smul_le_one_add_mul_lawNorm_one`: if the mean square is at most
  `1 + t²` times the square of the mean `H₁`, then every sum with unit coefficients has norm at
  most `(1 + K ^ N t) H₁ + (π / K) ∑ ‖xᵢ‖`.
* `TauCeti.TypeCotype.sub_mul_sum_norm_le_norm_sum_smul`,
  `TauCeti.TypeCotype.norm_sum_smul_le_mul_norm` and
  `TauCeti.TypeCotype.two_mul_sub_mul_norm_le_norm_sum_smul`: deterministic passage from bounds
  on unit-coefficient sums and on the lengths to the lower `ℓ¹` bound, to the upper `ℓ∞` bound on
  the whole coefficient polydisc, and to the lower `ℓ∞` bound by reflecting a coordinate of
  maximal modulus.
* `TauCeti.TypeCotype.exists_mul_sum_norm_le_norm_sum_smul_of_lt_typeAt`: with `0 < ε ≤ 1`,
  `h = ε / (20 N)` and `δ ≤ h ^ (N + 1)`, the strict inequality `√((1 - δ) N) < typeAt E ν 2 2 N`
  yields vectors `xᵢ` and a scale `b > 0` with `b ∑ ‖aᵢ‖ ≤ ‖∑ aᵢ xᵢ‖ ≤ (1 + ε) b ∑ ‖aᵢ‖`.
* `TauCeti.TypeCotype.exists_mul_norm_le_norm_sum_smul_of_lt_cotypeAt`: with
  `0 ≤ δ ≤ h ^ (2 (N + 1))`, the strict inequality `√(N / (1 + δ)) < cotypeAt E ν 2 2 N` yields
  vectors `xᵢ` and a scale `b > 0` with `b ‖a‖ ≤ ‖∑ aᵢ xᵢ‖ ≤ (1 + ε) b ‖a‖`, for the supremum
  norm `‖a‖`.

These are the near-extremizer estimates behind the Maurey–Pisier theorem: a space whose type-two
or cotype-two constants come close to `√N` contains `ℓ¹_N`, respectively `ℓ∞_N`, uniformly.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Lemmas 7.3.21–7.3.22, pp. 103–108.
-/

public section

open MeasureTheory MeasureTheory.Measure Real
open scoped ENNReal

namespace TauCeti.TypeCotype

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι]

omit [Fintype ι] in
/-- Every scalar is its norm times a scalar of norm one; the inverse of the unit in
`RCLike.exists_norm_eq_mul_self`. -/
private theorem exists_norm_mul_eq (z : 𝕜) : ∃ φ : 𝕜, ‖φ‖ = 1 ∧ (‖z‖ : 𝕜) * φ = z := by
  obtain ⟨c, hc, hcz⟩ := RCLike.exists_norm_eq_mul_self z
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (hc ▸ one_ne_zero)
  exact ⟨c⁻¹, by rw [norm_inv, hc, inv_one], by rw [hcz, mul_comm c, mul_assoc,
    mul_inv_cancel₀ hc0, mul_one]⟩

/-- If every sum with unit coefficients has norm at least `∑ ‖xᵢ‖ - d` and every vector has
length at least `c`, then `(c - d) ∑ ‖aᵢ‖ ≤ ‖∑ aᵢ xᵢ‖` for all coefficients. -/
theorem sub_mul_sum_norm_le_norm_sum_smul {x : ι → E} {c d : ℝ} (hc : ∀ i, c ≤ ‖x i‖)
    (hd : ∀ θ : ι → 𝕜, (∀ i, ‖θ i‖ = 1) → ∑ i, ‖x i‖ - d ≤ ‖∑ i, θ i • x i‖)
    (a : ι → 𝕜) : (c - d) * ∑ i, ‖a i‖ ≤ ‖∑ i, a i • x i‖ := by
  classical
  -- Write `aᵢ = |aᵢ| θᵢ` and compare with `(∑ |aⱼ|) ∑ θᵢ xᵢ`.
  set M := ∑ i, ‖a i‖
  choose θ hθ hθa using fun i ↦ exists_norm_mul_eq (a i)
  have hM (i : ι) : ‖a i‖ ≤ M :=
    Finset.single_le_sum (f := fun i ↦ ‖a i‖) (fun i _ ↦ norm_nonneg _) (Finset.mem_univ i)
  have hsplit : ∑ i, a i • x i =
      (M : 𝕜) • ∑ i, θ i • x i - ∑ i, ((M - ‖a i‖ : ℝ) : 𝕜) • θ i • x i := by
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => rw [← hθa i]
    rw [mul_smul, ← sub_smul]
    congr 1
    push_cast
    ring
  have hrest : ‖∑ i, ((M - ‖a i‖ : ℝ) : 𝕜) • θ i • x i‖ ≤
      M * ∑ i, ‖x i‖ - ∑ i, ‖a i‖ * ‖x i‖ := by
    calc ‖∑ i, ((M - ‖a i‖ : ℝ) : 𝕜) • θ i • x i‖
        ≤ ∑ i, ‖((M - ‖a i‖ : ℝ) : 𝕜) • θ i • x i‖ := norm_sum_le _ _
      _ = ∑ i, (M - ‖a i‖) * ‖x i‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_smul, norm_smul, hθ, one_mul, RCLike.norm_ofReal,
          abs_of_nonneg (sub_nonneg.2 (hM i))]
      _ = M * ∑ i, ‖x i‖ - ∑ i, ‖a i‖ * ‖x i‖ := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hmain : ‖(M : 𝕜) • ∑ i, θ i • x i‖ = M * ‖∑ i, θ i • x i‖ := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)]
  have hlow : c * M ≤ ∑ i, ‖a i‖ * ‖x i‖ := by
    rw [mul_comm, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hc i) (norm_nonneg _)
  have hθbound := mul_le_mul_of_nonneg_left (hd θ hθ)
    (Finset.sum_nonneg fun i _ ↦ norm_nonneg (a i) : 0 ≤ M)
  rw [hsplit]
  calc (c - d) * M ≤ M * ‖∑ i, θ i • x i‖ - (M * ∑ i, ‖x i‖ - ∑ i, ‖a i‖ * ‖x i‖) := by
        nlinarith
    _ ≤ ‖(M : 𝕜) • ∑ i, θ i • x i‖ - ‖∑ i, ((M - ‖a i‖ : ℝ) : 𝕜) • θ i • x i‖ := by
        rw [hmain]; linarith
    _ ≤ _ := norm_sub_norm_le _ _

/-- If every sum with unit coefficients has norm at most `U`, then `‖∑ aᵢ xᵢ‖ ≤ U ‖a‖` for all
coefficients, where `‖a‖` is the supremum norm. -/
theorem norm_sum_smul_le_mul_norm {x : ι → E} {U : ℝ}
    (hU : ∀ θ : ι → 𝕜, (∀ i, ‖θ i‖ = 1) → ‖∑ i, θ i • x i‖ ≤ U) (a : ι → 𝕜) :
    ‖∑ i, a i • x i‖ ≤ U * ‖a‖ := by
  classical
  -- The polydisc is the image of the real cube `[-1, 1] ^ ι`, the convex hull of the signs.
  have hdisc (a : ι → 𝕜) (ha : ∀ i, ‖a i‖ ≤ 1) : ‖∑ i, a i • x i‖ ≤ U := by
    choose φ hφ hφa using fun i ↦ exists_norm_mul_eq (a i)
    let S : Set (ι → ℝ) := {c | ‖∑ i, (c i : 𝕜) • φ i • x i‖ ≤ U}
    have hS : Convex ℝ S := by
      intro c hc d hd s t hs ht hst
      simp only [S, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hc hd ⊢
      have : ∑ i, ((s * c i + t * d i : ℝ) : 𝕜) • φ i • x i =
          (s : 𝕜) • ∑ i, (c i : 𝕜) • φ i • x i + (t : 𝕜) • ∑ i, (d i : 𝕜) • φ i • x i := by
        simp only [Finset.smul_sum, ← Finset.sum_add_distrib, smul_smul, ← add_smul]
        refine Finset.sum_congr rfl fun i _ ↦ by push_cast; ring_nf
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_nonneg hs,
        abs_of_nonneg ht]
      nlinarith [mul_le_mul_of_nonneg_left hc hs, mul_le_mul_of_nonneg_left hd ht,
        show s * U + t * U = U by rw [← add_mul, hst, one_mul]]
    have hsigns : Set.univ.pi (fun _ : ι ↦ ({-1, 1} : Set ℝ)) ⊆ S := by
      intro c hc
      simp only [S, Set.mem_ofPred_eq, smul_smul]
      refine hU _ fun i ↦ ?_
      have h := hc i (Set.mem_univ i)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with h | h <;> simp [h, hφ i]
    have hmem : (fun i ↦ ‖a i‖) ∈ S := by
      refine convexHull_min hsigns hS ?_
      rw [convexHull_pi, Set.mem_univ_pi]
      intro i
      rw [convexHull_pair, segment_eq_Icc (by norm_num)]
      exact ⟨by linarith [norm_nonneg (a i)], ha i⟩
    simpa only [S, Set.mem_ofPred_eq, smul_smul, hφa] using hmem
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have hpos : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hscale : ∑ i, a i • x i = (‖a‖ : 𝕜) • ∑ i, ((‖a‖ : 𝕜)⁻¹ * a i) • x i := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hpos.ne'), one_mul]
  rw [hscale, norm_smul, RCLike.norm_ofReal, abs_of_pos hpos, mul_comm U]
  refine mul_le_mul_of_nonneg_left (hdisc _ fun i ↦ ?_) hpos.le
  rw [norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hpos, inv_mul_le_iff₀ hpos, mul_one]
  exact norm_le_pi_norm a i

/-- If `‖∑ aᵢ xᵢ‖ ≤ U ‖a‖` for all coefficients, where `‖a‖` is the supremum norm, and every
vector has length at least `ℓ`, then `(2 ℓ - U) ‖a‖ ≤ ‖∑ aᵢ xᵢ‖`. -/
theorem two_mul_sub_mul_norm_le_norm_sum_smul {x : ι → E} {ℓ U : ℝ} (hℓ : ∀ i, ℓ ≤ ‖x i‖)
    (hU : ∀ a : ι → 𝕜, ‖∑ i, a i • x i‖ ≤ U * ‖a‖) (a : ι → 𝕜) :
    (2 * ℓ - U) * ‖a‖ ≤ ‖∑ i, a i • x i‖ := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Subsingleton.elim a 0]
  -- Reflect a coordinate `k` of maximal modulus.
  obtain ⟨k, hk⟩ := Finite.exists_max fun i ↦ ‖a i‖
  have hak : ‖a k‖ = ‖a‖ :=
    le_antisymm (norm_le_pi_norm a k) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hk)
  set a' : ι → 𝕜 := fun i ↦ if i = k then -a k else a i
  have hpt (i : ι) : ‖a' i‖ = ‖a i‖ := by by_cases hi : i = k <;> simp [a', hi]
  have ha' : ‖a'‖ = ‖a‖ := le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ (hpt i).trans_le (norm_le_pi_norm a i))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦
      (hpt i).symm.trans_le (norm_le_pi_norm a' i))
  have hdiff : ∑ i, a i • x i - ∑ i, a' i • x i = (2 * a k) • x k := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← sub_smul]
    rw [Finset.sum_eq_single k (fun i _ hi ↦ by simp [a', hi]) (by simp)]
    simp only [a', ite_eq_left]
    ring_nf
  have h1 : 2 * ‖a‖ * ‖x k‖ ≤ ‖∑ i, a i • x i‖ + U * ‖a‖ := by
    have := norm_sub_le (∑ i, a i • x i) (∑ i, a' i • x i)
    rw [hdiff, norm_smul, norm_mul, hak, RCLike.norm_ofNat] at this
    have h2 := hU a'
    rw [ha'] at h2
    linarith
  nlinarith [mul_le_mul_of_nonneg_left (hℓ k) (norm_nonneg a)]

omit [Fintype ι] in
/-- Moving each coefficient by at most `r` moves a finite sum by at most `r ∑ ‖xᵢ‖`. -/
private theorem norm_sum_smul_le_add {s : Finset ι} {u θ : ι → 𝕜} {r : ℝ}
    (h : ∀ i, ‖u i - θ i‖ ≤ r) (x : ι → E) :
    ‖∑ i ∈ s, u i • x i‖ ≤ ‖∑ i ∈ s, θ i • x i‖ + r * ∑ i ∈ s, ‖x i‖ := by
  calc ‖∑ i ∈ s, u i • x i‖ = ‖∑ i ∈ s, θ i • x i + ∑ i ∈ s, (u i - θ i) • x i‖ := by
        simp [sub_smul, Finset.sum_sub_distrib]
    _ ≤ ‖∑ i ∈ s, θ i • x i‖ + ∑ i ∈ s, ‖(u i - θ i) • x i‖ :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ ≤ ‖∑ i ∈ s, θ i • x i‖ + r * ∑ i ∈ s, ‖x i‖ := by
        rw [Finset.mul_sum]
        gcongr with i
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] {ν : Measure 𝕜}

/-- The real form of `MeasureTheory.Measure.IsUnitLaw.inv_natCast_pow_le_measure_pi_closedBall`. -/
private theorem inv_pow_le_measureReal_box [IsProbabilityMeasure ν] (hν : IsUnitLaw ν)
    {θ : ι → 𝕜} (hθ : ∀ i, ‖θ i‖ = 1) {K : ℕ} (hK : K ≠ 0) :
    ((K : ℝ) ^ Fintype.card ι)⁻¹ ≤ (Measure.pi fun _ : ι ↦ ν).real
      (Set.univ.pi fun i ↦ Metric.closedBall (θ i) (π / K)) := by
  have h := ENNReal.toReal_mono (measure_ne_top _ _)
    (hν.inv_natCast_pow_le_measure_pi_closedBall hθ hK)
  rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast] at h
  rwa [← inv_pow, measureReal_def]

/-- The mean square of a random sum with unit coefficients is the integral of its squared norm. -/
private theorem toReal_lawNorm_two_sq [IsProbabilityMeasure ν] (hν : IsUnitLaw ν) (x : ι → E) :
    (lawNorm ν 2 x).toReal ^ 2 = ∫ u, ‖∑ i, u i • x i‖ ^ 2 ∂Measure.pi fun _ : ι ↦ ν := by
  rw [lawNorm_def, ((hν.memLp_id 2).sum_smul_pi x).eLpNorm_two_eq_ofReal_sqrt_integral,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]

omit [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
/-- Taking square roots in `A² - (T + r A)² ≤ η A²` gives `(1 - η - r) A ≤ T`. -/
private theorem one_sub_sub_mul_le_of_sq_sub_le {A T r η : ℝ} (hA : 0 ≤ A) (hT : 0 ≤ T)
    (hr : 0 ≤ r) (hη : 0 ≤ η) (h : A ^ 2 - (T + r * A) ^ 2 ≤ η * A ^ 2) :
    (1 - η - r) * A ≤ T := by
  by_contra hcon
  have hlt : T + r * A < (1 - η) * A := by linarith [not_le.1 hcon]
  have h1η : 0 < 1 - η := by
    by_contra h'
    nlinarith [mul_nonneg hA (sub_nonneg.2 (not_lt.1 h')), mul_nonneg hr hA]
  nlinarith [mul_self_lt_mul_self (add_nonneg hT (mul_nonneg hr hA)) hlt,
    mul_nonneg hη (sq_nonneg A), mul_nonneg (mul_nonneg hη h1η.le) (sq_nonneg A)]

/-- If the random sum with independent coefficients of a unit law has mean square at least
`(1 - δ) (∑ ‖xᵢ‖)²`, then every sum with deterministic unit coefficients has norm at least
`(1 - K ^ N δ - π / K) ∑ ‖xᵢ‖`, where `N` is the number of vectors and `K ≥ 1` is arbitrary. -/
theorem one_sub_mul_sum_norm_le_norm_sum_smul [IsProbabilityMeasure ν] (hν : IsUnitLaw ν)
    {x : ι → E} {θ : ι → 𝕜} (hθ : ∀ i, ‖θ i‖ = 1) {K : ℕ} (hK : K ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (hH : (1 - δ) * (∑ i, ‖x i‖) ^ 2 ≤ (lawNorm ν 2 x).toReal ^ 2) :
    (1 - (K : ℝ) ^ Fintype.card ι * δ - π / K) * ∑ i, ‖x i‖ ≤ ‖∑ i, θ i • x i‖ := by
  classical
  set A := ∑ i, ‖x i‖
  set T := ‖∑ i, θ i • x i‖
  set r : ℝ := π / K
  set μ := Measure.pi fun _ : ι ↦ ν
  set B : Set (ι → 𝕜) := Set.univ.pi fun i ↦ Metric.closedBall (θ i) r
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  have hr : 0 ≤ r := by positivity
  have hT : 0 ≤ T := norm_nonneg _
  have hB : MeasurableSet B :=
    MeasurableSet.univ_pi fun i ↦ Metric.isClosed_closedBall.measurableSet
  -- Pointwise, the random sum is at most `A`, and at most `T + r A` on the box `B`.
  have hunit : ∀ᵐ u ∂μ, ∀ i, ‖u i‖ = 1 := ae_all_iff.2 fun i ↦
    (measurePreserving_eval (fun _ : ι ↦ ν) i).quasiMeasurePreserving.ae hν.ae_norm_eq_one
  have hpt : ∀ᵐ u ∂μ,
      ‖∑ i, u i • x i‖ ^ 2 ≤ A ^ 2 - (A ^ 2 - (T + r * A) ^ 2) * B.indicator 1 u := by
    filter_upwards [hunit] with u hu
    by_cases huB : u ∈ B
    · rw [Set.indicator_of_mem huB, Pi.one_apply, mul_one, sub_sub_cancel]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_smul_le_add (fun i ↦ by
        simpa [dist_eq_norm] using huB i (Set.mem_univ i)) x) 2
    · rw [Set.indicator_of_notMem huB, mul_zero, sub_zero]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun i _ ↦ by rw [norm_smul, hu i, one_mul])) 2
  -- Integrating, `(A² - (T + r A)²) μ(B) ≤ A² - H² ≤ δ A²`.
  have hint : (lawNorm ν 2 x).toReal ^ 2 ≤ A ^ 2 - (A ^ 2 - (T + r * A) ^ 2) * μ.real B := by
    rw [toReal_lawNorm_two_sq hν]
    have hind : Integrable (fun u ↦ (A ^ 2 - (T + r * A) ^ 2) * B.indicator 1 u) μ :=
      ((integrable_const (1 : ℝ)).indicator hB).const_mul _
    have hg : ∫ u, (A ^ 2 - (A ^ 2 - (T + r * A) ^ 2) * B.indicator 1 u) ∂μ =
        A ^ 2 - (A ^ 2 - (T + r * A) ^ 2) * μ.real B := by
      rw [integral_sub (integrable_const _) hind, integral_const_mul, integral_indicator_one hB,
        integral_const, probReal_univ, one_smul]
    exact (integral_mono_ae ((hν.memLp_id 2).sum_smul_pi x).norm.integrable_sq
      ((integrable_const _).sub hind) hpt).trans_eq hg
  have hμB := inv_pow_le_measureReal_box hν hθ hK
  have hKpos : (0 : ℝ) < (K : ℝ) ^ Fintype.card ι := by
    have : (0 : ℝ) < K := Nat.cast_pos.2 (Nat.pos_of_ne_zero hK)
    positivity
  have hη : 0 ≤ (K : ℝ) ^ Fintype.card ι * δ := mul_nonneg hKpos.le hδ
  have hdef : A ^ 2 - (T + r * A) ^ 2 ≤ (K : ℝ) ^ Fintype.card ι * δ * A ^ 2 := by
    rcases le_or_gt (A ^ 2 - (T + r * A) ^ 2) 0 with hcase | hcase
    · nlinarith [mul_nonneg hη (sq_nonneg A)]
    · have h1 : (A ^ 2 - (T + r * A) ^ 2) * ((K : ℝ) ^ Fintype.card ι)⁻¹ ≤ δ * A ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hμB hcase.le]
      rw [← div_eq_mul_inv, div_le_iff₀ hKpos] at h1
      linarith
  exact one_sub_sub_mul_le_of_sq_sub_le hA hT hr hη hdef

/-- The variance of the norm of a random sum with independent coefficients of a unit law is
`H₂² - H₁²`, where `Hₛ` is its `s`-th moment. -/
private theorem integral_norm_sum_smul_sub_sq [IsProbabilityMeasure ν] (hν : IsUnitLaw ν)
    (x : ι → E) :
    ∫ u, (‖∑ i, u i • x i‖ - (lawNorm ν 1 x).toReal) ^ 2 ∂Measure.pi (fun _ : ι ↦ ν) =
      (lawNorm ν 2 x).toReal ^ 2 - (lawNorm ν 1 x).toReal ^ 2 := by
  set μ := Measure.pi fun _ : ι ↦ ν
  have hmem := (hν.memLp_id 2).sum_smul_pi x
  have hH₁ : (lawNorm ν 1 x).toReal = ∫ u, ‖∑ i, u i • x i‖ ∂μ := by
    rw [lawNorm_def, eLpNorm_one_eq_lintegral_eNorm
        (hmem.integrable one_le_two).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hmem.integrable one_le_two),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  set H₁ := (lawNorm ν 1 x).toReal
  have i1 : Integrable (fun u ↦ ‖∑ i, u i • x i‖ ^ 2) μ := hmem.norm.integrable_sq
  have i2 : Integrable (fun u ↦ 2 * ‖∑ i, u i • x i‖ * H₁) μ :=
    ((hmem.integrable one_le_two).norm.const_mul 2).mul_const H₁
  have i3 : Integrable (fun u ↦ ‖∑ i, u i • x i‖ ^ 2 - 2 * ‖∑ i, u i • x i‖ * H₁) μ := by
    exact i1.sub i2
  simp_rw [sub_sq]
  rw [integral_add i3 (integrable_const _), integral_sub i1 i2, integral_mul_const,
    integral_const_mul, ← hH₁, ← toReal_lawNorm_two_sq hν, integral_const, probReal_univ,
    one_smul]
  ring

/-- If the random sum with independent coefficients of a unit law has mean square at most
`1 + t²` times the square of its mean, then every sum with deterministic unit coefficients has
norm at most `(1 + K ^ N t)` times that mean plus `(π / K) ∑ ‖xᵢ‖`, where `N` is the number of
vectors and `K ≥ 1` is arbitrary. -/
theorem norm_sum_smul_le_one_add_mul_lawNorm_one [IsProbabilityMeasure ν] (hν : IsUnitLaw ν)
    {x : ι → E} {θ : ι → 𝕜} (hθ : ∀ i, ‖θ i‖ = 1) {K : ℕ} (hK : K ≠ 0) {t : ℝ} (ht : 0 ≤ t)
    (hH : (lawNorm ν 2 x).toReal ^ 2 ≤ (1 + t ^ 2) * (lawNorm ν 1 x).toReal ^ 2) :
    ‖∑ i, θ i • x i‖ ≤
      (1 + (K : ℝ) ^ Fintype.card ι * t) * (lawNorm ν 1 x).toReal + π / K * ∑ i, ‖x i‖ := by
  classical
  set A := ∑ i, ‖x i‖
  set r : ℝ := π / K
  set μ := Measure.pi fun _ : ι ↦ ν
  set B : Set (ι → 𝕜) := Set.univ.pi fun i ↦ Metric.closedBall (θ i) r
  have hmem := (hν.memLp_id 2).sum_smul_pi x
  have hvar := integral_norm_sum_smul_sub_sq hν x
  set H₁ := (lawNorm ν 1 x).toReal
  set D := ‖∑ i, θ i • x i‖ - r * A - H₁
  have hB : MeasurableSet B :=
    MeasurableSet.univ_pi fun i ↦ Metric.isClosed_closedBall.measurableSet
  have hsq : Integrable (fun u ↦ (‖∑ i, u i • x i‖ - H₁) ^ 2) μ := by
    exact (hmem.norm.sub (memLp_const H₁)).integrable_sq
  have hH₁0 : 0 ≤ H₁ := ENNReal.toReal_nonneg
  have hKpos : (1 : ℝ) ≤ (K : ℝ) ^ Fintype.card ι :=
    one_le_pow₀ (Nat.one_le_cast.2 (Nat.pos_of_ne_zero hK))
  rcases le_or_gt D 0 with hD | hD
  · nlinarith [mul_nonneg (mul_nonneg (zero_le_one.trans hKpos) ht) hH₁0]
  -- On the box `B` the norm exceeds its mean by at least `D`, so `D² μ(B) ≤ t² H₁²`.
  have hpt : ∀ᵐ u ∂μ, D ^ 2 * B.indicator 1 u ≤ (‖∑ i, u i • x i‖ - H₁) ^ 2 := by
    refine Filter.Eventually.of_forall fun u ↦ ?_
    by_cases huB : u ∈ B
    · rw [Set.indicator_of_mem huB, Pi.one_apply, mul_one]
      have := norm_sum_smul_le_add (s := Finset.univ) (u := θ) (θ := u) (fun i ↦ by
        simpa [dist_eq_norm, norm_sub_rev] using huB i (Set.mem_univ i)) x
      exact pow_le_pow_left₀ hD.le (by linarith) 2
    · rw [Set.indicator_of_notMem huB, mul_zero]
      exact sq_nonneg _
  have h1 : D ^ 2 * μ.real B ≤ t ^ 2 * H₁ ^ 2 := by
    rw [← integral_indicator_one hB, ← integral_const_mul]
    refine (integral_mono_ae (((integrable_const (1 : ℝ)).indicator hB).const_mul _)
      hsq hpt).trans ?_
    rw [hvar]
    linarith
  -- Hence `D ≤ K ^ N t H₁`.
  have h2 : D ^ 2 ≤ ((K : ℝ) ^ Fintype.card ι * t * H₁) ^ 2 := by
    have h3 := mul_le_mul_of_nonneg_left (inv_pow_le_measureReal_box hν hθ hK) (sq_nonneg D)
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)] at h3
    have h4 : t ^ 2 * H₁ ^ 2 * (K : ℝ) ^ Fintype.card ι ≤
        t ^ 2 * H₁ ^ 2 * ((K : ℝ) ^ Fintype.card ι) ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      nlinarith
    nlinarith
  have h5 := (pow_le_pow_iff_left₀ hD.le (by positivity) two_ne_zero).1 h2
  linarith

omit [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
/-- The squared deviation of one real number from the mean of a finite family is at most the
total squared deviation `∑ yⱼ ^ 2 - (∑ yⱼ) ^ 2 / N`. -/
private theorem sq_sub_mean_le (y : ι → ℝ) (i : ι) :
    (y i - (∑ j, y j) / Fintype.card ι) ^ 2 ≤
      ∑ j, y j ^ 2 - (∑ j, y j) ^ 2 / Fintype.card ι := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨i⟩)
  set m := (∑ j, y j) / Fintype.card ι
  have hsum : ∑ j, (y j - m) ^ 2 = ∑ j, y j ^ 2 - (∑ j, y j) ^ 2 / Fintype.card ι := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum, m]
    field_simp
    ring
  rw [← hsum]
  exact Finset.single_le_sum (f := fun j ↦ (y j - m) ^ 2) (fun j _ ↦ sq_nonneg _)
    (Finset.mem_univ i)

omit [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
/-- If the Cauchy–Schwarz bound `(∑ yⱼ)² ≤ N ∑ yⱼ²` for nonnegative `yⱼ` is attained up to the
factor `1 - δ`, with `δ ≤ 1 / 400` and `δ N ≤ (ε / 20)²`, then each `yᵢ` lies within `ε / 19`
times the mean `s` of the mean. -/
private theorem abs_sub_mean_le_of_mul_sum_sq_le {y : ι → ℝ} {δ ε : ℝ} (hy : ∀ j, 0 ≤ y j)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 400) (hδN : δ * Fintype.card ι ≤ (ε / 20) ^ 2)
    (h : (1 - δ) * Fintype.card ι * ∑ j, y j ^ 2 ≤ (∑ j, y j) ^ 2) (i : ι) :
    |y i - (∑ j, y j) / Fintype.card ι| ≤ ε / 19 * ((∑ j, y j) / Fintype.card ι) := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨i⟩)
  have h1 := sq_sub_mean_le y i
  have hL0 : 0 ≤ ∑ j, y j ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg (y j)
  have hs0 : 0 ≤ (∑ j, y j) / Fintype.card ι := div_nonneg (Finset.sum_nonneg fun j _ ↦ hy j) hN.le
  generalize hs : (∑ j, y j) / (Fintype.card ι : ℝ) = s at h1 hs0 ⊢
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (by positivity) hs0)
  have hA : ∑ j, y j = Fintype.card ι * s := by rw [← hs]; field_simp
  rw [hA] at h h1
  generalize ∑ j, y j ^ 2 = L2 at h h1 hL0
  generalize (Fintype.card ι : ℝ) = N at hN hδN h h1
  rw [show (N * s) ^ 2 / N = N * s ^ 2 by field_simp] at h1
  have h2 : (1 - δ) * L2 ≤ N * s ^ 2 := le_of_mul_le_mul_left (by linarith) hN
  have h5 : (1 - δ) * (δ * L2) ≤ (ε / 20) ^ 2 * s ^ 2 := by
    calc (1 - δ) * (δ * L2) = δ * ((1 - δ) * L2) := by ring
      _ ≤ δ * (N * s ^ 2) := mul_le_mul_of_nonneg_left h2 hδ
      _ = (δ * N) * s ^ 2 := by ring
      _ ≤ (ε / 20) ^ 2 * s ^ 2 := mul_le_mul_of_nonneg_right hδN (sq_nonneg s)
  have h7 := mul_le_mul_of_nonneg_right (show (399 : ℝ) / 400 ≤ 1 - δ by linarith)
    (mul_nonneg hδ hL0)
  rw [show (ε / 20) ^ 2 * s ^ 2 = (ε * s) ^ 2 / 400 by ring] at h5
  rw [show (ε / 19 * s) ^ 2 = (ε * s) ^ 2 / 361 by ring]
  nlinarith [sq_nonneg (ε * s)]

/-- For `0 < h ≤ 1 / 20` there is `K ≥ 1` with `π / K ≤ (80 / 19) h` and `K ^ N t ≤ h` whenever
`t ≤ h ^ (N + 1)`. -/
private theorem exists_nat_pi_div_le (N : ℕ) {h : ℝ} (hh0 : 0 < h) (hh : h ≤ 1 / 20) :
    ∃ K : ℕ, K ≠ 0 ∧ π / K ≤ 80 / 19 * h ∧ ∀ t ≤ h ^ (N + 1), (K : ℝ) ^ N * t ≤ h := by
  set K := ⌊1 / h⌋₊
  have hK1 : (K : ℝ) * h ≤ 1 := (le_div_iff₀ hh0).1 (Nat.floor_le (by positivity))
  have hK2 : 19 / 20 ≤ (K : ℝ) * h := by
    have h1 : 1 / h < K + 1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hh0] at h1
    nlinarith
  have hKpos : (0 : ℝ) < K := by
    by_contra h0
    have : (K : ℝ) = 0 := le_antisymm (not_lt.1 h0) (Nat.cast_nonneg _)
    rw [this, zero_mul] at hK2
    norm_num at hK2
  refine ⟨K, by exact_mod_cast hKpos.ne', ?_, fun t ht ↦ ?_⟩
  · rw [div_le_iff₀ hKpos]
    nlinarith [pi_le_four]
  · calc (K : ℝ) ^ N * t ≤ (K : ℝ) ^ N * h ^ (N + 1) := by gcongr
      _ = ((K : ℝ) * h) ^ N * h := by ring
      _ ≤ 1 * h := by gcongr; exact pow_le_one₀ (by positivity) hK1
      _ = h := one_mul h

omit [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [Fintype ι] in
/-- The scale `h = ε / (20 N)` of the near-extremizer estimates. -/
private theorem div_twenty_mul_props {ε : ℝ} (hε : 0 < ε) {N : ℕ} (hN : N ≠ 0) :
    0 < ε / (20 * N) ∧ ε / (20 * N) * N = ε / 20 ∧ ε / (20 * N) ≤ ε / 20 := by
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hN)
  refine ⟨by positivity, by field_simp, div_le_div_of_nonneg_left hε.le (by norm_num) ?_⟩
  linarith

omit [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
/-- The constants of the `ℓ¹` estimate: if `c ≤ (99 / 380) ε s`, then the lower scale
`s - ε s / 19 - c` is positive and `1 + ε` times it dominates the upper scale `s + ε s / 19`. -/
private theorem ell_one_scale {ε s c : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hs : 0 < s)
    (hc : c ≤ 99 / 380 * (ε * s)) :
    0 < s - ε / 19 * s - c ∧ s + ε / 19 * s ≤ (1 + ε) * (s - ε / 19 * s - c) := by
  have hes : ε * s ≤ s := mul_le_of_le_one_left hs.le hε1
  have hb : s - 119 / 380 * (ε * s) ≤ s - ε / 19 * s - c := by
    linarith [show ε / 19 * s = 1 / 19 * (ε * s) by ring]
  refine ⟨by linarith, ?_⟩
  have h1 := mul_le_mul_of_nonneg_left hb (by linarith : (0 : ℝ) ≤ 1 + ε)
  have h2 : ε * (ε * s) ≤ ε * s := mul_le_of_le_one_left (by positivity) hε1
  linarith [mul_pos hε hs, show (1 + ε) * (s - 119 / 380 * (ε * s)) =
    s + ε * s - 119 / 380 * (ε * s) - 119 / 380 * (ε * (ε * s)) by ring,
    show ε / 19 * s = 1 / 19 * (ε * s) by ring]

/-- A tuple witnessing `√((1 - δ) N) < typeAt E ν 2 2 N` nearly attains both the trivial bound
`H ≤ ∑ ‖xᵢ‖` and the Cauchy–Schwarz bound `∑ ‖xᵢ‖ ≤ √N ‖x‖₂`. -/
private theorem exists_of_lt_typeAt [IsProbabilityMeasure ν] (hν : IsUnitLaw ν) {N : ℕ}
    {δ : ℝ} (hδ1 : δ < 1) (ht : ENNReal.ofReal √((1 - δ) * N) < typeAt E ν 2 2 N) :
    ∃ x : Fin N → E, 0 < ∑ i, ‖x i‖ ∧
      (1 - δ) * N * ∑ i, ‖x i‖ ^ 2 ≤ (∑ i, ‖x i‖) ^ 2 ∧
      (1 - δ) * (∑ i, ‖x i‖) ^ 2 ≤ (lawNorm ν 2 x).toReal ^ 2 := by
  rw [typeAt_def, lt_iSup_iff] at ht
  obtain ⟨x, hx⟩ := ht
  set L := ‖WithLp.toLp 2 x‖
  set A := ∑ i, ‖x i‖
  set H := (lawNorm ν 2 x).toReal
  have hupper : lawNorm ν 2 x ≤ ENNReal.ofReal A :=
    lawNorm_le_sum_norm_of_ae_norm_le_one (hν.ae_norm_eq_one.mono fun _ hz ↦ hz.le) x
  have hHA : H ≤ A := ENNReal.toReal_le_of_le_ofReal (Finset.sum_nonneg fun i _ ↦
    norm_nonneg _) hupper
  have hlt := ENNReal.mul_lt_of_lt_div hx
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)] at hlt
  have hHlt : √((1 - δ) * N) * L < H :=
    (ENNReal.ofReal_lt_iff_lt_toReal (by positivity)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hupper)).1 hlt
  have hL2 : L ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
    simpa [L] using PiLp.norm_sq_eq_of_L2 (fun _ : Fin N ↦ E) (WithLp.toLp 2 x)
  have hCS : A ^ 2 ≤ N * L ^ 2 := by
    simpa [hL2] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i ↦ ‖x i‖)
  have hsq : (1 - δ) * N * L ^ 2 ≤ H ^ 2 := by
    have h1 := mul_self_le_mul_self (by positivity) hHlt.le
    rwa [mul_mul_mul_comm, Real.mul_self_sqrt (by have := Nat.cast_nonneg (α := ℝ) N; nlinarith),
      ← sq, ← sq] at h1
  have hHA2 : H ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ ENNReal.toReal_nonneg hHA 2
  have hApos : 0 < A := lt_of_lt_of_le (lt_of_le_of_lt (by positivity) hHlt) hHA
  refine ⟨x, hApos, by rw [← hL2]; linarith, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hCS (by linarith : (0 : ℝ) ≤ 1 - δ)]

/-- **Near extremizers of type two.** Let `ν` be a unit law, `0 < ε ≤ 1`, `h = ε / (20 N)` and
`δ ≤ h ^ (N + 1)`. If the type-two constant of `N` vectors exceeds `√((1 - δ) N)`, then `E`
contains `ℓ¹_N` with distortion at most `1 + ε`: there are vectors `xᵢ` and a scale `b > 0` with
`b ∑ ‖aᵢ‖ ≤ ‖∑ aᵢ xᵢ‖ ≤ (1 + ε) b ∑ ‖aᵢ‖` for all scalars `aᵢ`. -/
theorem exists_mul_sum_norm_le_norm_sum_smul_of_lt_typeAt [IsProbabilityMeasure ν]
    (hν : IsUnitLaw ν) {N : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : δ ≤ (ε / (20 * N)) ^ (N + 1))
    (ht : ENNReal.ofReal √((1 - δ) * N) < typeAt E ν 2 2 N) :
    ∃ (x : Fin N → E) (b : ℝ), 0 < b ∧ ∀ a : Fin N → 𝕜,
      b * ∑ i, ‖a i‖ ≤ ‖∑ i, a i • x i‖ ∧ ‖∑ i, a i • x i‖ ≤ (1 + ε) * b * ∑ i, ‖a i‖ := by
  have hN : N ≠ 0 := by rintro rfl; simp at ht
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  -- Only `δ₀ = max δ 0` matters, and `δ₀ ≤ h ^ 2 ≤ 1 / 400`.
  set h := ε / (20 * N)
  set δ₀ := max δ 0
  obtain ⟨hh0, hhN, hh⟩ := div_twenty_mul_props hε hN
  have hδh : δ₀ ≤ h ^ (N + 1) := max_le hδ (by positivity)
  have hδ2 : δ₀ ≤ h ^ 2 := hδh.trans (pow_le_pow_of_le_one hh0.le (by linarith) (by omega))
  have hδ1 : δ₀ ≤ 1 / 400 := hδ2.trans (by nlinarith)
  obtain ⟨x, hA, hCS, hH⟩ := exists_of_lt_typeAt hν (δ := δ₀) (by linarith)
    (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_right (by linarith [le_max_left δ 0]) hNpos.le))) ht)
  set A := ∑ i, ‖x i‖
  -- Every sum with unit coefficients is almost as long as `A`.
  obtain ⟨K, hK0, hpiK, hKδ⟩ := exists_nat_pi_div_le N hh0 (by linarith)
  set η := (K : ℝ) ^ N * δ₀ + π / K
  have hη : η * N ≤ 99 / 380 * ε := by
    have := add_le_add (mul_le_mul_of_nonneg_right (hKδ δ₀ hδh) hNpos.le)
      (mul_le_mul_of_nonneg_right hpiK hNpos.le)
    simp only [η, add_mul]; linarith [show 80 / 19 * h * N = 80 / 19 * (h * N) by ring]
  -- Every length is within `ε s / 19` of the mean length `s`.
  set s := A / N
  have hAs : A = N * s := by simp only [s]; field_simp
  have hspos : 0 < s := div_pos hA hNpos
  have hlen (i : Fin N) : s - ε / 19 * s ≤ ‖x i‖ ∧ ‖x i‖ ≤ s + ε / 19 * s := by
    have hδN : δ₀ * (Fintype.card (Fin N) : ℝ) ≤ (ε / 20) ^ 2 := by
      rw [Fintype.card_fin]
      nlinarith [mul_le_mul_of_nonneg_right hδ2 hNpos.le, show h ^ 2 * N = h * (ε / 20) by
        rw [← hhN]; ring, mul_le_mul_of_nonneg_right hh (by positivity : (0 : ℝ) ≤ ε / 20)]
    have h1 := abs_sub_mean_le_of_mul_sum_sq_le (y := fun j ↦ ‖x j‖) (fun j ↦ norm_nonneg _)
      hε.le (le_max_right δ 0) hδ1 hδN (by simpa only [Fintype.card_fin] using hCS) i
    simp only [Fintype.card_fin] at h1
    constructor <;> linarith [abs_le.1 h1]
  -- The lower `ℓ¹` estimate uses every unit-coefficient sum, the upper one the lengths.
  have hηA : η * A ≤ 99 / 380 * (ε * s) := by
    have := mul_le_mul_of_nonneg_right hη hspos.le
    rw [hAs]
    linarith [show η * (N * s) = η * N * s by ring]
  obtain ⟨hb0, hb1⟩ := ell_one_scale hε hε1 hspos hηA
  refine ⟨x, s - ε / 19 * s - η * A, hb0, fun a ↦ ⟨?_, ?_⟩⟩
  · refine sub_mul_sum_norm_le_norm_sum_smul (fun i ↦ (hlen i).1) (fun θ hθ ↦ ?_) a
    have := one_sub_mul_sum_norm_le_norm_sum_smul hν hθ hK0 (le_max_right δ 0) hH
    simp only [Fintype.card_fin] at this
    linarith
  · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ (norm_smul_le _ _).trans
      (mul_le_mul_of_nonneg_left (hlen i).2 (norm_nonneg _))).trans ?_)
    rw [← Finset.sum_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hb1 (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)

/-- For a unit law each vector is at most the first moment of the random sum. -/
private theorem norm_le_toReal_lawNorm_one [IsProbabilityMeasure ν] (hν : IsUnitLaw ν)
    (x : ι → E) (i : ι) : ‖x i‖ ≤ (lawNorm ν 1 x).toReal := by
  -- The coordinate bound is stated for the canonical Borel structure on `𝕜`.
  obtain rfl : ‹MeasurableSpace 𝕜› = RCLike.measurableSpace := BorelSpace.measurable_eq
  have := hν.symmetricLaw.isNegInvariant
  simpa using ENNReal.toReal_mono ((hν.memLp_id 1).lawNorm_ne_top x)
    (eNorm_le_lawNorm_one_of_ae_norm_eq_one hν.ae_norm_eq_one x i)

/-- A tuple witnessing `√(N / (1 + δ)) < cotypeAt E ν 2 2 N` has positive first moment `H₁`,
every vector of length at most `H₁`, and `N H₂² ≤ (1 + δ) ∑ ‖xᵢ‖²`. -/
private theorem exists_of_lt_cotypeAt [IsProbabilityMeasure ν] (hν : IsUnitLaw ν) {N : ℕ}
    {δ : ℝ} (hδ : 0 ≤ δ) (hd : ENNReal.ofReal √(N / (1 + δ)) < cotypeAt E ν 2 2 N) :
    ∃ x : Fin N → E, 0 < (lawNorm ν 1 x).toReal ∧ (∀ i, ‖x i‖ ≤ (lawNorm ν 1 x).toReal) ∧
      N * (lawNorm ν 2 x).toReal ^ 2 ≤ (1 + δ) * ∑ i, ‖x i‖ ^ 2 ∧
      (lawNorm ν 1 x).toReal ≤ (lawNorm ν 2 x).toReal := by
  rw [cotypeAt_def, lt_iSup_iff] at hd
  obtain ⟨x, hx⟩ := hd
  have hfin : lawNorm ν 2 x ≠ ∞ := (hν.memLp_id 2).lawNorm_ne_top x
  set L := ‖WithLp.toLp 2 x‖
  have hlt := ENNReal.mul_lt_of_lt_div hx
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)] at hlt
  have hle1 (i : Fin N) : ‖x i‖ ≤ (lawNorm ν 1 x).toReal := norm_le_toReal_lawNorm_one hν x i
  have hL2 : L ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
    simpa [L] using PiLp.norm_sq_eq_of_L2 (fun _ : Fin N ↦ E) (WithLp.toLp 2 x)
  have hsq : N * (lawNorm ν 2 x).toReal ^ 2 ≤ (1 + δ) * L ^ 2 := by
    have h1 := mul_self_le_mul_self (by positivity) hlt.le
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (by positivity), ← sq, ← sq,
      div_mul_eq_mul_div, div_le_iff₀ (by linarith)] at h1
    linarith
  have hLpos : 0 < L := lt_of_le_of_lt (by positivity) hlt
  have hpos : 0 < (lawNorm ν 1 x).toReal := by
    by_contra hne
    have h0 : (lawNorm ν 1 x).toReal = 0 := le_antisymm (not_lt.1 hne) ENNReal.toReal_nonneg
    have : L ^ 2 ≤ 0 := by
      rw [hL2]
      exact Finset.sum_nonpos fun i _ ↦ by
        nlinarith [hle1 i, norm_nonneg (x i), h0]
    nlinarith
  exact ⟨x, hpos, hle1, hL2 ▸ hsq,
    ENNReal.toReal_mono hfin (lawNorm_mono_exponent one_le_two x)⟩

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
/-- If `N H² ≤ (1 + δ) ∑ ‖xⱼ‖²` with every `‖xⱼ‖ ≤ H` and `N δ ≤ ε / 20`, then every vector
has length at least `(1 - ε / 20) H`. -/
private theorem one_sub_mul_le_norm_of_mul_sq_le {N : ℕ} {x : Fin N → E} {H δ ε : ℝ}
    (hδ0 : 0 ≤ δ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδN : N * δ ≤ ε / 20)
    (hle : ∀ i, ‖x i‖ ≤ H)
    (h : N * H ^ 2 ≤ (1 + δ) * ∑ i, ‖x i‖ ^ 2) (i : Fin N) : (1 - ε / 20) * H ≤ ‖x i‖ := by
  -- The other `N - 1` vectors contribute at most `(N - 1) H²`.
  have hrest : ∑ j ∈ Finset.univ.erase i, ‖x j‖ ^ 2 ≤ (N - 1) * H ^ 2 := by
    have := Finset.sum_le_card_nsmul (Finset.univ.erase i) (fun j ↦ ‖x j‖ ^ 2) (H ^ 2)
      fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hle j) 2
    rwa [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub (Nat.succ_le_of_lt i.pos), Nat.cast_one] at this
  have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ ‖x j‖ ^ 2) (Finset.mem_univ i)
  have h1 : N * H ^ 2 ≤ (1 + δ) * (‖x i‖ ^ 2 + (N - 1) * H ^ 2) := by nlinarith
  have e1 : (1 + δ) * (1 - ε / 20) ^ 2 ≤ 1 - (N - 1) * δ := by
    have : (1 - ε / 20) ^ 2 ≤ 1 - ε / 20 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ 1 + δ),
      mul_nonneg hε.le hδ0]
  have e2 : (1 - (N - 1) * δ) * H ^ 2 ≤ (1 + δ) * ‖x i‖ ^ 2 := by nlinarith
  have h2 : ((1 - ε / 20) * H) ^ 2 ≤ ‖x i‖ ^ 2 := by
    refine le_of_mul_le_mul_left ?_ (by linarith : (0 : ℝ) < 1 + δ)
    nlinarith [mul_le_mul_of_nonneg_right e1 (sq_nonneg H), e2]
  by_cases hneg : (1 - ε / 20) * H ≤ 0
  · exact hneg.trans (norm_nonneg _)
  exact (pow_le_pow_iff_left₀ (not_le.1 hneg).le (norm_nonneg _) two_ne_zero).1 h2

omit [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
/-- The constants of the `ℓ∞` estimate: with `U = (1 + 99 ε / 380) H`, the lower scale
`2 (1 - ε / 20) H - U` is positive and `1 + ε` times it dominates `U`. -/
private theorem ell_infty_scale {ε H : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hH : 0 < H) :
    0 < 2 * ((1 - ε / 20) * H) - (1 + 99 / 380 * ε) * H ∧
      (1 + 99 / 380 * ε) * H ≤ (1 + ε) * (2 * ((1 - ε / 20) * H) - (1 + 99 / 380 * ε) * H) := by
  have hεH : ε * H ≤ H := mul_le_of_le_one_left hH.le hε1
  rw [show 2 * ((1 - ε / 20) * H) - (1 + 99 / 380 * ε) * H = H - 137 / 380 * (ε * H) by ring,
    show (1 + 99 / 380 * ε) * H = H + 99 / 380 * (ε * H) by ring]
  refine ⟨by linarith, ?_⟩
  have h1 : ε * (ε * H) ≤ ε * H := mul_le_mul_of_nonneg_left hεH hε.le
  rw [show (1 + ε) * (H - 137 / 380 * (ε * H)) =
    H + ε * H - 137 / 380 * (ε * H) - 137 / 380 * (ε * (ε * H)) by ring]
  nlinarith [mul_pos hε hH]

/-- **Near extremizers of cotype two.** Let `ν` be a unit law, `0 < ε ≤ 1`, `h = ε / (20 N)` and
`0 ≤ δ ≤ h ^ (2 (N + 1))`. If the cotype-two constant of `N` vectors exceeds `√(N / (1 + δ))`,
then `E` contains `ℓ∞_N` with distortion at most `1 + ε`: there are vectors `xᵢ` and a scale
`b > 0` with `b ‖a‖ ≤ ‖∑ aᵢ xᵢ‖ ≤ (1 + ε) b ‖a‖` for all scalars `aᵢ`, where `‖a‖` is the
supremum norm. -/
theorem exists_mul_norm_le_norm_sum_smul_of_lt_cotypeAt [IsProbabilityMeasure ν]
    (hν : IsUnitLaw ν) {N : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ (ε / (20 * N)) ^ (2 * (N + 1)))
    (hd : ENNReal.ofReal √(N / (1 + δ)) < cotypeAt E ν 2 2 N) :
    ∃ (x : Fin N → E) (b : ℝ), 0 < b ∧ ∀ a : Fin N → 𝕜,
      b * ‖a‖ ≤ ‖∑ i, a i • x i‖ ∧ ‖∑ i, a i • x i‖ ≤ (1 + ε) * b * ‖a‖ := by
  classical
  have hN : N ≠ 0 := by rintro rfl; simp at hd
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  set h := ε / (20 * N)
  obtain ⟨hh0, hhN, hh⟩ := div_twenty_mul_props hε hN
  -- `t = √δ ≤ h ^ (N + 1)` and `N δ ≤ ε / 20`.
  have ht : √δ ≤ h ^ (N + 1) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ h ^ (N + 1)), ← pow_mul, mul_comm]
    exact Real.sqrt_le_sqrt hδ
  have hδN : N * δ ≤ ε / 20 := by
    have h1 : δ ≤ h ^ 2 := hδ.trans (pow_le_pow_of_le_one hh0.le (by linarith) (by omega))
    nlinarith [mul_le_mul_of_nonneg_left h1 hNpos.le]
  obtain ⟨x, hH₁, hle1, hsq, h12⟩ := exists_of_lt_cotypeAt hν hδ0 hd
  set H₁ := (lawNorm ν 1 x).toReal
  have hL : ∑ i, ‖x i‖ ^ 2 ≤ N * H₁ ^ 2 := by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      pow_le_pow_left₀ (norm_nonneg _) (hle1 i) 2
  have hvar : (lawNorm ν 2 x).toReal ^ 2 ≤ (1 + √δ ^ 2) * H₁ ^ 2 := by
    rw [Real.sq_sqrt hδ0]
    refine le_of_mul_le_mul_left ?_ hNpos
    nlinarith [mul_le_mul_of_nonneg_left hL (by linarith : (0 : ℝ) ≤ 1 + δ)]
  -- Every sum with unit coefficients has norm at most `U = (1 + 99 ε / 380) H₁`.
  obtain ⟨K, hK0, hpiK, hKt⟩ := exists_nat_pi_div_le N hh0 (by linarith)
  have hU (θ : Fin N → 𝕜) (hθ : ∀ i, ‖θ i‖ = 1) :
      ‖∑ i, θ i • x i‖ ≤ (1 + 99 / 380 * ε) * H₁ := by
    have h1 := norm_sum_smul_le_one_add_mul_lawNorm_one hν hθ hK0 (Real.sqrt_nonneg δ) hvar
    simp only [Fintype.card_fin] at h1
    have h2 : (1 + (K : ℝ) ^ N * √δ) * H₁ ≤ (1 + ε / 20) * H₁ :=
      mul_le_mul_of_nonneg_right (by linarith [hKt _ ht]) hH₁.le
    have h3 : π / K * ∑ i, ‖x i‖ ≤ 80 / 19 * h * (N * H₁) :=
      mul_le_mul hpiK (by simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hle1 i)
        (Finset.sum_nonneg fun i _ ↦ norm_nonneg _) (by positivity)
    have h4 : 80 / 19 * h * (N * H₁) = 4 / 19 * ε * H₁ := by
      rw [show 80 / 19 * h * (N * H₁) = 80 / 19 * (h * N) * H₁ by ring, hhN]; ring
    linarith
  have hlen := one_sub_mul_le_norm_of_mul_sq_le hδ0 hε hε1 hδN hle1
    (by nlinarith [pow_le_pow_left₀ hH₁.le h12 2])
  obtain ⟨hb0, hb1⟩ := ell_infty_scale hε hε1 hH₁
  have hpoly := norm_sum_smul_le_mul_norm hU
  exact ⟨x, _, hb0, fun a ↦ ⟨two_mul_sub_mul_norm_le_norm_sum_smul hlen hpoly a,
    (hpoly a).trans (mul_le_mul_of_nonneg_right hb1 (norm_nonneg a))⟩⟩

end TauCeti.TypeCotype
