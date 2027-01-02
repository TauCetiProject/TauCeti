/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ProductMeasure
public import TauCeti.InformationTheory.Hellinger.Basic
import TauCeti.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.InformationTheory.Hellinger.Pi
import TauCeti.InformationTheory.Hellinger.TotalVariation
import TauCeti.MeasureTheory.Constructions.Cylinder.Approximation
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

* `TauCeti.infinitePi_mutuallySingular_of_not_summable_sqHellinger`: the divergent half.
* `TauCeti.infinitePi_const_mutuallySingular_iff`: infinite products of copies of `p` and of `q` are
  mutually singular exactly when `p ≠ q`.
* `TauCeti.infinitePi_absolutelyContinuous_of_summable_sqHellinger`: the convergent half.
* `TauCeti.infinitePi_kakutani`: **Kakutani's dichotomy**, both halves.

## Proof

For the divergent half, data processing on any finite set of coordinates `I` bounds the
product affinity `a` by `∏ i ∈ I, ρᵢ ≤ exp (-∑ i ∈ I, (1 - ρᵢ))`
(`TauCeti.hellingerAffinity_infinitePi_le_prod`). If `a > 0`, all finite sums of squared
Hellinger distances are bounded by `-2 log a`, contradicting divergence. Thus `a = 0`,
which means mutual singularity.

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

/-- **Kakutani's dichotomy, divergent half.** For any index type, if the squared Hellinger
distances of the factors are not summable, the infinite products are mutually singular. -/
theorem infinitePi_mutuallySingular_of_not_summable_sqHellinger
    {ι : Type*} {Xs : ι → Type*} [∀ n, MeasurableSpace (Xs n)] {μ ν : ∀ n, Measure (Xs n)}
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
  by_contra! ha
  apply h
  refine summable_of_sum_le (c := -2 * Real.log (hellingerAffinity (infinitePi μ) (infinitePi ν)))
    (fun n ↦ sqHellinger_nonneg _ _) fun I ↦ ?_
  suffices Real.log (hellingerAffinity (infinitePi μ) (infinitePi ν)) ≤
      -(∑ n ∈ I, sqHellinger (μ n) (ν n) / 2) by
    rw [← Finset.sum_div] at this
    linarith
  rw [Real.log_le_iff_le_exp ha]
  refine (hellingerAffinity_infinitePi_le_prod μ ν I).trans ?_
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  refine prod_le_prod₀ (fun n _ ↦ hellingerAffinity_nonneg _ _) fun n _ ↦ ?_
  have h1 := Real.add_one_le_exp (-(sqHellinger (μ n) (ν n) / 2))
  rw [sqHellinger_def] at h1 ⊢
  linarith

/-- For a probability measure `p`, a measure `q` and an infinite index type, the product of copies
of `p` and the product of copies of `q` are mutually singular exactly when `p ≠ q`. -/
@[simp]
theorem infinitePi_const_mutuallySingular_iff {ι X : Type*} [Infinite ι] [MeasurableSpace X]
    {p q : Measure X} [IsProbabilityMeasure p] :
    infinitePi (fun _ : ι ↦ p) ⟂ₘ infinitePi (fun _ : ι ↦ q) ↔ p ≠ q := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro h rfl
    exact IsProbabilityMeasure.ne_zero _ ((MutuallySingular.self_iff _).1 h)
  -- Unless `q` is a probability measure, the product of its copies is `0`.
  by_cases hq : IsProbabilityMeasure q
  · refine infinitePi_mutuallySingular_of_not_summable_sqHellinger ?_
    rwa [summable_const_iff, sqHellinger_eq_zero_iff]
  · rw [MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure (μ := fun _ : ι ↦ q)
      (by simpa using hq)]
    exact .zero_right

variable {Xs : ℕ → Type*} [∀ n, MeasurableSpace (Xs n)] {μ ν : ∀ n, Measure (Xs n)}
  [∀ n, IsProbabilityMeasure (μ n)] [∀ n, IsProbabilityMeasure (ν n)]

/-- The family of measures with the first `N` factors from `ν` and the rest from `μ`.
Its infinite product `infinitePi (mixPi μ ν N)` is the mixed product `νᴺ`. -/
private noncomputable def mixPi (μ ν : ∀ n, Measure (Xs n)) (N : ℕ) : ∀ n, Measure (Xs n) :=
  fun n ↦ if n < N then ν n else μ n

omit [∀ n, IsProbabilityMeasure (μ n)] [∀ n, IsProbabilityMeasure (ν n)] in
/-- Below `N` the factors of the mixed product are those of `ν`. -/
private theorem mixPi_of_lt {N n : ℕ} (h : n < N) : mixPi μ ν N n = ν n :=
  ite_eq_left h

omit [∀ n, IsProbabilityMeasure (μ n)] [∀ n, IsProbabilityMeasure (ν n)] in
/-- From `N` on the factors of the mixed product are those of `μ`. -/
private theorem mixPi_of_le {N n : ℕ} (h : N ≤ n) : mixPi μ ν N n = μ n :=
  ite_eq_right h.not_gt

private instance (N n : ℕ) : IsProbabilityMeasure (mixPi μ ν N n) := by
  rcases lt_or_ge n N with h | h
  · rw [mixPi_of_lt h]
    infer_instance
  · rw [mixPi_of_le h]
    infer_instance

omit [∀ n, IsProbabilityMeasure (ν n)] in
/-- Each mixed product is absolutely continuous with respect to the product of the `μ n`. -/
private theorem infinitePi_mixPi_absolutelyContinuous (hac : ∀ n, ν n ≪ μ n) (N : ℕ) :
    infinitePi (mixPi μ ν N) ≪ infinitePi μ :=
  infinitePi_absolutelyContinuous_infinitePi _ _ (range N)
    (fun n hn ↦ mixPi_of_le (by simpa using hn)) fun n hn ↦ by
      rw [mixPi_of_lt (by simpa using hn)]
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
      rw [mixPi_of_le hn.1, mixPi_of_lt hn.2, sqHellinger_def]
      ring
    · intro n hn
      rw [mem_Ico, not_and_or, not_le, not_lt] at hn
      rcases hn with hn | hn
      · rw [mixPi_of_lt hn, mixPi_of_lt (by omega)]
      · rw [mixPi_of_le (by omega), mixPi_of_le hn]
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
  -- Approximate `B` by a cylinder set for a finite measure dominating the products involved.
  set L := infinitePi μ + infinitePi ν + infinitePi (mixPi μ ν N)
  obtain ⟨s, S, hS, hCA⟩ := TauCeti.MeasureTheory.exists_cylinder_measure_symmDiff_lt
    (ρ := L) hB.nullMeasurableSet (ENNReal.half_pos hε.ne')
  simp only [L, add_apply] at hCA
  set K := max N (s.sup id + 1)
  have hK : ∀ i ∈ s, i < K := fun i hi ↦
    (Nat.lt_succ_of_le (le_sup (f := id) hi)).trans_le (le_max_right _ _)
  -- The cylinder set depends on the coordinates below `K` only.
  have hνK : infinitePi ν (cylinder s S) = infinitePi (mixPi μ ν K) (cylinder s S) := by
    rw [infinitePi_cylinder _ hS, infinitePi_cylinder _ hS]
    congr 2
    exact funext fun i ↦ (mixPi_of_lt (hK i i.property)).symm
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
