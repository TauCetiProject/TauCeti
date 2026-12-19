/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ProductMeasure
public import TauCeti.InformationTheory.Hellinger.Basic
import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
import Mathlib.MeasureTheory.Measure.MeasuredSets
import TauCeti.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.InformationTheory.Hellinger.DataProcessing
import TauCeti.InformationTheory.Hellinger.Pi
import TauCeti.InformationTheory.Hellinger.TotalVariation
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.ProductMeasure

/-!
# Kakutani's dichotomy for infinite products

Let `μ n` and `ν n`, `n ∈ ℕ`, be probability measures on measurable spaces `Xs n`. Kakutani's
theorem compares the infinite products `Measure.infinitePi μ` and `Measure.infinitePi ν` through
the squared Hellinger distances `sqHellinger (μ n) (ν n) = 2 (1 - ρₙ)`, `ρₙ` the Hellinger
affinity:

* if `ν n ≪ μ n` for every `n` and `∑ n, sqHellinger (μ n) (ν n) < ∞`, then
  `infinitePi ν ≪ infinitePi μ`;
* if `∑ n, sqHellinger (μ n) (ν n) = ∞`, the products are mutually singular.

The factors need not be equivalent; for equivalent factors the first half, applied in both
directions, gives equivalent products.

## Main results

* `TauCeti.hellingerAffinity_infinitePi_le_prod`: the affinity of two infinite products is at
  most the product of the affinities of the factors over any finite set of coordinates.
* `TauCeti.infinitePi_mutuallySingular_of_not_summable_sqHellinger`: the divergent half.
* `TauCeti.infinitePi_absolutelyContinuous_of_summable_sqHellinger`: the convergent half.
* `TauCeti.infinitePi_kakutani`: **Kakutani's dichotomy**, both halves.

## Proof

For the divergent half, the affinity of the products is at most `∏ n < N, ρₙ` by data processing
along the restriction to the first `N` coordinates, and `∏ n < N, ρₙ ≤ exp (-∑ n < N, (1 - ρₙ))`
tends to `0`; an affinity `0` means mutual singularity.

For the convergent half, let `νᴺ` be the product taking the first `N` factors from `ν` and the
others from `μ`. Each `νᴺ` is absolutely continuous with respect to `infinitePi μ`, since it
differs from it in finitely many absolutely continuous factors. For `N ≤ M` the products `νᴺ`
and `νᴹ` differ in the factors `N ≤ n < M` only, so their squared Hellinger distance is
`2 (1 - ∏ ρₙ) ≤ ∑_{n ≥ N} sqHellinger (μ n) (ν n)`, and Le Cam's inequality bounds their total
variation by twice its square root. A cylinder set depends on finitely many coordinates, so it
has the same mass under `infinitePi ν` and under `νᴹ` for large `M`. Approximating a
`infinitePi μ`-null set by cylinder sets for the finite measure
`infinitePi μ + infinitePi ν + νᴺ` then shows that its `infinitePi ν`-mass is at most the tail
bound, which tends to `0`.

## References

* S. Kakutani, *On equivalence of infinite product measures*, Ann. of Math. 49 (1948), 214–224.
* A. N. Shiryaev, *Probability-2*, 3rd ed., Graduate Texts in Mathematics 95, Springer, 2019,
  Chapter 7, §6, Theorem 3 (p. 169) and Corollary 1 of Theorem 4 (p. 172), for real coordinates
  and through likelihood-ratio martingales.
-/

public section

open MeasureTheory Measure Filter Finset Topology
open scoped ENNReal symmDiff

namespace TauCeti

/-- The Hellinger affinity of two infinite products is at most the product of the affinities of
the factors over any finite set `I` of coordinates. -/
theorem hellingerAffinity_infinitePi_le_prod {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (P Q : ∀ i, Measure (X i)) (I : Finset ι) :
    hellingerAffinity (infinitePi P) (infinitePi Q) ≤ ∏ i ∈ I, hellingerAffinity (P i) (Q i) := by
  -- Unless all factors are probability measures, one of the products is `0`.
  have h0 (R : Measure (∀ i, X i)) : hellingerAffinity 0 R = 0 := by
    rw [hellingerAffinity_def, zero_add]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Measure.rnDeriv_zero R] with x hx
    simp [hx]
  have hprod := prod_nonneg fun i (_ : i ∈ I) ↦ hellingerAffinity_nonneg (P i) (Q i)
  by_cases hP : ∀ i, IsProbabilityMeasure (P i)
  swap
  · rwa [MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure hP, h0]
  by_cases hQ : ∀ i, IsProbabilityMeasure (Q i)
  swap
  · rwa [MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure hQ, hellingerAffinity_comm,
      h0]
  have h : hellingerIntegral (1 / 2) (infinitePi P) (infinitePi Q) ≤
      hellingerIntegral (1 / 2) ((infinitePi P).map I.restrict) ((infinitePi Q).map I.restrict) :=
    hellingerIntegral_le_hellingerIntegral_map (by norm_num) (by norm_num)
      (measurable_restrict I).aemeasurable (measurable_restrict I).aemeasurable
  rw [infinitePi_map_restrict, infinitePi_map_restrict] at h
  rw [hellingerAffinity_eq_toReal_hellingerIntegral, ← Finset.prod_coe_sort I,
    ← hellingerAffinity_pi, hellingerAffinity_eq_toReal_hellingerIntegral]
  exact ENNReal.toReal_mono (hellingerIntegral_lt_top (by norm_num) (by norm_num)).ne h

variable {Xs : ℕ → Type*} [∀ n, MeasurableSpace (Xs n)] {μ ν : ∀ n, Measure (Xs n)}
  [∀ n, IsProbabilityMeasure (μ n)] [∀ n, IsProbabilityMeasure (ν n)]

omit [∀ n, IsProbabilityMeasure (μ n)] [∀ n, IsProbabilityMeasure (ν n)] in
/-- **Kakutani's dichotomy, divergent half.** If `∑ n, sqHellinger (μ n) (ν n)` diverges, the
infinite products of the `μ n` and of the `ν n` are mutually singular. -/
theorem infinitePi_mutuallySingular_of_not_summable_sqHellinger
    (h : ¬ Summable fun n ↦ sqHellinger (μ n) (ν n)) :
    infinitePi μ ⟂ₘ infinitePi ν := by
  -- Unless all factors are probability measures, one of the products is `0`.
  by_cases hμ : ∀ n, IsProbabilityMeasure (μ n)
  swap
  · rw [MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure hμ]
    exact .zero_left
  by_cases hν : ∀ n, IsProbabilityMeasure (ν n)
  swap
  · rw [MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure hν]
    exact .zero_right
  refine hellingerAffinity_eq_zero_iff.1 (le_antisymm ?_ (hellingerAffinity_nonneg _ _))
  have hlim : Tendsto (fun N ↦ Real.exp (-∑ n ∈ range N, sqHellinger (μ n) (ν n) / 2)) atTop
      (𝓝 0) := by
    have h' := (not_summable_iff_tendsto_nat_atTop_of_nonneg fun n ↦ sqHellinger_nonneg _ _).1 h
    refine Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_
    simpa only [Finset.sum_div] using h'.atTop_div_const two_pos
  refine ge_of_tendsto' hlim fun N ↦ (hellingerAffinity_infinitePi_le_prod μ ν (range N)).trans ?_
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  refine prod_le_prod₀ (fun n _ ↦ hellingerAffinity_nonneg _ _) fun n _ ↦ ?_
  have h1 := Real.add_one_le_exp (-(sqHellinger (μ n) (ν n) / 2))
  rw [sqHellinger_def] at h1 ⊢
  linarith

/-- The infinite product taking the first `N` factors from `ν` and the others from `μ`. -/
private noncomputable def mixPi (μ ν : ∀ n, Measure (Xs n)) (N : ℕ) : ∀ n, Measure (Xs n) :=
  fun n ↦ if n < N then ν n else μ n

private instance (N n : ℕ) : IsProbabilityMeasure (mixPi μ ν N n) := by
  unfold mixPi
  split_ifs <;> infer_instance

omit [∀ n, IsProbabilityMeasure (ν n)] in
/-- Each mixed product is absolutely continuous with respect to the product of the `μ n`. -/
private theorem infinitePi_mixPi_absolutelyContinuous (hac : ∀ n, ν n ≪ μ n) (N : ℕ) :
    infinitePi (mixPi μ ν N) ≪ infinitePi μ :=
  infinitePi_absolutelyContinuous_infinitePi _ _ (range N)
    (fun n hn ↦ ite_eq_right (by simpa using hn)) fun n hn ↦ by
      rw [mixPi, ite_eq_left (by simpa using hn)]
      exact hac n

/-- Two mixed products are close in total variation, up to the squared Hellinger distances of the
factors in which they differ: `|νᴹ C - νᴺ C| ≤ 2 √(∑_{N ≤ n < M} sqHellinger (μ n) (ν n))`. -/
private theorem abs_measureReal_mixPi_sub_le {N M : ℕ} (hNM : N ≤ M) (C : Set (∀ n, Xs n)) :
    |(infinitePi (mixPi μ ν M)).real C - (infinitePi (mixPi μ ν N)).real C| ≤
      2 * √(∑ n ∈ Ico N M, sqHellinger (μ n) (ν n)) := by
  set h := sqHellinger (infinitePi (mixPi μ ν N)) (infinitePi (mixPi μ ν M)) with hdef
  -- The two products differ in the factors `N ≤ n < M` only.
  have hρ : hellingerAffinity (infinitePi (mixPi μ ν N)) (infinitePi (mixPi μ ν M)) =
      ∏ n ∈ Ico N M, (1 - sqHellinger (μ n) (ν n) / 2) := by
    rw [hellingerAffinity_infinitePi _ _ (Ico N M)]
    · refine prod_congr rfl fun n hn ↦ ?_
      rw [mem_Ico] at hn
      rw [mixPi, mixPi, ite_eq_right hn.1.not_gt, ite_eq_left hn.2, sqHellinger_def]
      ring
    · intro n hn
      rw [mem_Ico, not_and_or, not_le, not_lt] at hn
      rcases hn with hn | hn
      · rw [mixPi, mixPi, ite_eq_left hn, ite_eq_left (hn.trans_le hNM)]
      · rw [mixPi, mixPi, ite_eq_right (hn.trans' hNM).not_gt, ite_eq_right hn.not_gt]
  have hh : h ≤ ∑ n ∈ Ico N M, sqHellinger (μ n) (ν n) := by
    have hW := one_sub_sum_le_prod (Ico N M) (fun n ↦ sqHellinger (μ n) (ν n) / 2)
      (fun n _ ↦ by have := sqHellinger_nonneg (μ n) (ν n); positivity)
      fun n _ ↦ by linarith [sqHellinger_le_two (μ n) (ν n)]
    rw [← hρ, ← Finset.sum_div] at hW
    rw [hdef, sqHellinger_def]
    linarith
  have h0 : 0 ≤ h := sqHellinger_nonneg _ _
  rw [abs_sub_comm]
  refine (abs_measureReal_sub_le_tvDist_div_two (by simp) C).trans ?_
  refine (half_le_self tvDist_nonneg).trans ((sqHellinger_le_tvDist_le).2.trans ?_)
  calc √(h * (4 - h)) ≤ √(2 ^ 2 * (∑ n ∈ Ico N M, sqHellinger (μ n) (ν n))) :=
        Real.sqrt_le_sqrt (by nlinarith)
    _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]

/-- The mass of a set under `νᴹ` exceeds its mass under `νᴺ`, `N ≤ M`, by at most `η`, any bound
on `2 √(∑_{N ≤ n < M} sqHellinger (μ n) (ν n))`. -/
private theorem infinitePi_mixPi_le_add {N M : ℕ} (hNM : N ≤ M) (C : Set (∀ n, Xs n)) {η : ℝ}
    (hη : 2 * √(∑ n ∈ Ico N M, sqHellinger (μ n) (ν n)) ≤ η) :
    infinitePi (mixPi μ ν M) C ≤ infinitePi (mixPi μ ν N) C + ENNReal.ofReal η := by
  have h := (abs_le.1 ((abs_measureReal_mixPi_sub_le hNM C).trans hη)).2
  have hη0 : 0 ≤ η := (mul_nonneg zero_le_two (Real.sqrt_nonneg _)).trans hη
  rw [← ofReal_measureReal, ← ofReal_measureReal, ← ENNReal.ofReal_add measureReal_nonneg hη0]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- A null set of `infinitePi μ` has `infinitePi ν`-mass at most `η`, for every bound `η` on
the tails `2 √(∑_{N ≤ n < M} sqHellinger (μ n) (ν n))`, `M ≥ N`. -/
private theorem infinitePi_le_of_measure_eq_zero (hac : ∀ n, ν n ≪ μ n) {A : Set (∀ n, Xs n)}
    (hA0 : infinitePi μ A = 0) (N : ℕ) {η : ℝ}
    (hη : ∀ M, N ≤ M → 2 * √(∑ n ∈ Ico N M, sqHellinger (μ n) (ν n)) ≤ η) :
    infinitePi ν A ≤ ENNReal.ofReal η := by
  obtain ⟨B, hAB, hB, hB0⟩ := exists_measurable_superset_of_null hA0
  refine (measure_mono hAB).trans (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
  replace hε : (0 : ℝ≥0∞) < ε := by exact_mod_cast hε
  clear hAB hA0
  -- Approximate `B` by a cylinder set `C` for a finite measure dominating the products involved.
  set L := infinitePi μ + infinitePi ν + infinitePi (mixPi μ ν N)
  obtain ⟨C, hC, hCA⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := L)
    isSetRing_measurableCylinders ⟨{Set.univ}, Set.countable_singleton _,
      Set.singleton_subset_iff.2 (univ_mem_measurableCylinders _), by simp⟩
    generateFrom_measurableCylinders.symm hB (ENNReal.half_pos hε.ne')
  simp only [L, add_apply] at hCA
  obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders C).1 hC
  set K := max N (s.sup id + 1)
  have hK : ∀ i ∈ s, i < K := fun i hi ↦
    (Nat.lt_succ_of_le (le_sup (f := id) hi)).trans_le (le_max_right _ _)
  -- The cylinder set depends on the coordinates below `K` only.
  have hνK : infinitePi ν (cylinder s S) = infinitePi (mixPi μ ν K) (cylinder s S) := by
    rw [infinitePi_cylinder _ hS, infinitePi_cylinder _ hS]
    congr 2
    exact funext fun i ↦ (ite_eq_left (hK i i.property)).symm
  have hNA : infinitePi (mixPi μ ν N) B = 0 := infinitePi_mixPi_absolutelyContinuous hac N hB0
  calc infinitePi ν B ≤ infinitePi ν (cylinder s S ∆ B) + infinitePi ν (cylinder s S) :=
        (measure_mono (le_symmDiff_sup_left _ _)).trans (measure_union_le _ _)
    _ ≤ ε / 2 + (infinitePi (mixPi μ ν N) (cylinder s S) + ENNReal.ofReal η) := by
        refine add_le_add ((le_add_self.trans le_self_add).trans hCA.le) ?_
        rw [hνK]
        exact infinitePi_mixPi_le_add (le_max_left _ _) _ (hη K (le_max_left _ _))
    _ ≤ ε / 2 + (ε / 2 + ENNReal.ofReal η) := by
        refine add_le_add le_rfl (add_le_add ?_ le_rfl)
        calc _ ≤ infinitePi (mixPi μ ν N) (cylinder s S ∆ B) + infinitePi (mixPi μ ν N) B :=
              (measure_mono (le_symmDiff_sup_right _ _)).trans (measure_union_le _ _)
          _ ≤ ε / 2 := by rw [hNA, add_zero]; exact le_add_self.trans hCA.le
    _ = ENNReal.ofReal η + ε := by rw [← add_assoc, ENNReal.add_halves, add_comm]

omit [∀ n, IsProbabilityMeasure (ν n)] in
/-- **Kakutani's dichotomy, convergent half.** If `ν n ≪ μ n` for every `n` and
`∑ n, sqHellinger (μ n) (ν n)` converges, the infinite product of the `ν n` is absolutely
continuous with respect to that of the `μ n` (a probability product). -/
theorem infinitePi_absolutelyContinuous_of_summable_sqHellinger (hac : ∀ n, ν n ≪ μ n)
    (hs : Summable fun n ↦ sqHellinger (μ n) (ν n)) : infinitePi ν ≪ infinitePi μ := by
  -- Unless all `ν n` are probability measures, the product of the `ν n` is `0`.
  by_cases hν : ∀ n, IsProbabilityMeasure (ν n)
  swap
  · rw [MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure hν]
    exact AbsolutelyContinuous.zero _
  set f : ℕ → ℝ := fun n ↦ sqHellinger (μ n) (ν n)
  have hT (N M : ℕ) : 2 * √(∑ n ∈ Ico N M, f n) ≤ 2 * √(∑' k, f (k + N)) := by
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) zero_le_two
    rw [Finset.sum_Ico_eq_sum_range]
    simp_rw [add_comm N]
    exact ((summable_nat_add_iff N).2 hs).sum_le_tsum _ fun k _ ↦ sqHellinger_nonneg _ _
  have hTlim : Tendsto (fun N ↦ ENNReal.ofReal (2 * √(∑' k, f (k + N)))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ((tendsto_sum_nat_add f).sqrt.const_mul 2)
  refine AbsolutelyContinuous.mk fun A _ hA0 ↦ le_antisymm ?_ zero_le
  exact ge_of_tendsto' hTlim fun N ↦ infinitePi_le_of_measure_eq_zero hac hA0 N fun M _ ↦ hT N M

/-- **Kakutani's dichotomy.** For probability measures `μ n` and measures `ν n` on measurable
spaces `Xs n`, `n ∈ ℕ`: if `ν n ≪ μ n` for every `n` and `∑ n, sqHellinger (μ n) (ν n)`
converges, the product of the `ν n` is absolutely continuous with respect to that of the `μ n`;
if the series diverges, the products are mutually singular. (Unless every `ν n` is a probability
measure, the product of the `ν n` is `0` and both statements are immediate.) -/
theorem infinitePi_kakutani (μ ν : ∀ n, Measure (Xs n)) [∀ n, IsProbabilityMeasure (μ n)] :
    ((∀ n, ν n ≪ μ n) → Summable (fun n ↦ sqHellinger (μ n) (ν n)) →
        infinitePi ν ≪ infinitePi μ) ∧
      (¬ Summable (fun n ↦ sqHellinger (μ n) (ν n)) → infinitePi μ ⟂ₘ infinitePi ν) :=
  ⟨infinitePi_absolutelyContinuous_of_summable_sqHellinger,
    infinitePi_mutuallySingular_of_not_summable_sqHellinger⟩

end TauCeti
