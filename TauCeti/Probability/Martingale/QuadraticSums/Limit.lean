/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Martingale.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Analysis.InnerProductSpace.LinearMap
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.LpLimit
import TauCeti.Probability.Martingale.QuadraticSums
import TauCeti.Probability.Martingale.QuadraticSums.UniformIntegrable

/-!
# Limits of the covariation sums of square integrable martingales

Let `X` and `Y` be square integrable martingales with values in Hilbert spaces, let `B` be a
continuous bilinear map, and consider the covariation sums

  `S k t = ∑ i < n k, B (X (τ k (i + 1) ∧ t) - X (τ k i ∧ t)) (Y (τ k (i + 1) ∧ t) - Y (τ k i ∧ t))`

along partitions `⊥ = τ k 0 ≤ ⋯ ≤ τ k (n k)` whose last points eventually exceed every time. If
`S k t` converges in probability to `V t` for every `t`, and `V` is adapted, then `B X Y - V` is a
martingale (`MeasureTheory.Martingale.martingale_bilin_sub_of_tendstoInMeasure`). For `X = Y` and
`B` the inner product, the limit of the sums of squared increments compensates `‖X‖²`
(`MeasureTheory.Martingale.martingale_norm_sq_sub_of_tendstoInMeasure`). The theorem uses neither a
stochastic integral nor path regularity, completeness of the filtration or a bound on `X` and `Y`.

The partitions are not assumed to become finer, so `V` need not be the quadratic covariation of `X`
and `Y`: for the partitions with the two points `⊥` and `T k`, the limit is
`V t = B (X t - X ⊥) (Y t - Y ⊥)`. The theorem applies to the quadratic covariation once that
process is known, by a separate result, to be the limit in probability of the sums along some
sequence of partitions.

## Main results

* `MeasureTheory.Martingale.integrable_of_tendstoInMeasure_sum_bilin_sub_sub`: a limit in
  probability of covariation sums along grids in `[r, t]` is integrable.
* `MeasureTheory.Martingale.tendsto_eLpNorm_sum_bilin_sub_sub`: the convergence then holds in `L¹`.
* `MeasureTheory.Martingale.setIntegral_eq_of_tendstoInMeasure_sum_bilin_sub_sub`: on an event known
  at time `r`, the integral of the limit along grids from `r` to `t` is that of the increment of
  `B X Y`; in particular its expectation is `E[B (X t) (Y t)] - E[B (X r) (Y r)]`.
* `MeasureTheory.Martingale.martingale_bilin_sub_of_tendstoInMeasure`,
  `MeasureTheory.Martingale.martingale_norm_sq_sub_of_tendstoInMeasure`: the martingales above.

## Proof

The covariation sums are uniformly integrable
(`MeasureTheory.Martingale.uniformIntegrable_sum_bilin_sub_sub`), so convergence in probability
improves to convergence in `L¹`. For one partition with last point `T`, the process
`t ↦ B (X (T ∧ t)) (Y (T ∧ t)) - S k t` is `B (X ⊥) (Y ⊥)` plus the sum over the cells `(σ, ρ]` of
`B (X (σ ∧ t)) (Y (ρ ∧ t) - Y (σ ∧ t)) + B (X (ρ ∧ t) - X (σ ∧ t)) (Y (σ ∧ t))`, hence a martingale,
and the martingale property passes to limits in `L¹`.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982.
* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, third edition,
  Chapter IV, §1.
-/

public section

open Filter Finset
open scoped ENNReal Topology

namespace MeasureTheory.Martingale

variable {ι Ω H K G : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

section Interval

variable [Preorder ι] {ℱ : Filtration ι mΩ} {X : ι → Ω → H} {Y : ι → Ω → K} {r t : ι}
  {τ : ℕ → ℕ → ι} {n : ℕ → ℕ} {V : Ω → G}

/-- **A limit of covariation sums is integrable.** Let `X` and `Y` be martingales with values in
Hilbert spaces, whose increments over `(r, t]` are square integrable. If the sums of the pairings of
their increments along finite grids in `[r, t]` converge in probability, the limit is integrable. -/
theorem integrable_of_tendstoInMeasure_sum_bilin_sub_sub (hX : Martingale X ℱ P)
    (hY : Martingale Y ℱ P) (B : H →L[ℝ] K →L[ℝ] G) (hX₂ : MemLp (X t - X r) 2 P)
    (hY₂ : MemLp (Y t - Y r) 2 P) (hτ : ∀ k, MonotoneOn (τ k) (Set.Iic (n k)))
    (hr : ∀ k, r ≤ τ k 0) (ht : ∀ k, τ k (n k) ≤ t)
    (hV : TendstoInMeasure P (fun k ω ↦ ∑ i ∈ range (n k),
      B (X (τ k (i + 1)) ω - X (τ k i) ω) (Y (τ k (i + 1)) ω - Y (τ k i) ω)) atTop V) :
    Integrable V P :=
  (hX.uniformIntegrable_sum_bilin_sub_sub hY B hX₂ hY₂ hτ hr ht).integrable_of_tendstoInMeasure hV

/-- **Covariation sums converge in `L¹` as soon as they converge in probability.** Let `X` and `Y`
be martingales with values in Hilbert spaces, whose increments over `(r, t]` are square integrable.
If the sums of the pairings of their increments along finite grids in `[r, t]` converge in
probability to `V`, they converge to `V` in `L¹`. -/
theorem tendsto_eLpNorm_sum_bilin_sub_sub (hX : Martingale X ℱ P)
    (hY : Martingale Y ℱ P) (B : H →L[ℝ] K →L[ℝ] G) (hX₂ : MemLp (X t - X r) 2 P)
    (hY₂ : MemLp (Y t - Y r) 2 P) (hτ : ∀ k, MonotoneOn (τ k) (Set.Iic (n k)))
    (hr : ∀ k, r ≤ τ k 0) (ht : ∀ k, τ k (n k) ≤ t)
    (hV : TendstoInMeasure P (fun k ω ↦ ∑ i ∈ range (n k),
      B (X (τ k (i + 1)) ω - X (τ k i) ω) (Y (τ k (i + 1)) ω - Y (τ k i) ω)) atTop V) :
    Tendsto (fun k ↦ eLpNorm ((fun ω ↦ ∑ i ∈ range (n k),
      B (X (τ k (i + 1)) ω - X (τ k i) ω) (Y (τ k (i + 1)) ω - Y (τ k i) ω)) - V) 1 P)
      atTop (𝓝 0) := by
  have hUI := hX.uniformIntegrable_sum_bilin_sub_sub hY B hX₂ hY₂ hτ hr ht
  exact tendsto_Lp_finite_of_tendstoInMeasure le_rfl ENNReal.one_ne_top hUI.aestronglyMeasurable
    (hUI.memLp_of_tendstoInMeasure hV one_ne_zero) hUI.unifIntegrable hV

/-- **Integral of a limit of covariation sums over a known event.** Let `X` and `Y` be
martingales with values in Hilbert spaces, square integrable at time `t`. If the sums of the
pairings of their increments along finite grids from `r` to `t` converge in probability to `V`, then
on every event `A` known at time `r` the integral of `V` is the integral of the increment
`B (X t) (Y t) - B (X r) (Y r)`. -/
theorem setIntegral_eq_of_tendstoInMeasure_sum_bilin_sub_sub (hX : Martingale X ℱ P)
    (hY : Martingale Y ℱ P) (B : H →L[ℝ] K →L[ℝ] G) (hX₂ : MemLp (X t) 2 P)
    (hY₂ : MemLp (Y t) 2 P) (hτ : ∀ k, MonotoneOn (τ k) (Set.Iic (n k)))
    (hr : ∀ k, τ k 0 = r) (ht : ∀ k, τ k (n k) = t)
    (hV : TendstoInMeasure P (fun k ω ↦ ∑ i ∈ range (n k),
      B (X (τ k (i + 1)) ω - X (τ k i) ω) (Y (τ k (i + 1)) ω - Y (τ k i) ω)) atTop V)
    {A : Set Ω} (hA : MeasurableSet[ℱ r] A) :
    ∫ ω in A, V ω ∂P = ∫ ω in A, (B (X t ω) (Y t ω) - B (X r ω) (Y r ω)) ∂P := by
  have hrt : r ≤ t := by
    rw [← hr 0, ← ht 0]
    exact hτ 0 (Set.mem_Iic.2 (Nat.zero_le _)) Set.self_mem_Iic (Nat.zero_le _)
  have hΔX := hX₂.sub (hX.memLp_of_le hrt one_le_two hX₂)
  have hΔY := hY₂.sub (hY.memLp_of_le hrt one_le_two hY₂)
  have hUI := hX.uniformIntegrable_sum_bilin_sub_sub hY B hΔX hΔY hτ (fun k ↦ (hr k).ge)
    fun k ↦ (ht k).le
  have hL := tendsto_setIntegral_of_L1' _
    (.of_forall fun k ↦ memLp_one_iff_integrable.1 (hUI.memLp one_ne_zero k))
    (hX.tendsto_eLpNorm_sum_bilin_sub_sub hY B hΔX hΔY hτ (fun k ↦ (hr k).ge)
      (fun k ↦ (ht k).le) hV) A
  refine tendsto_nhds_unique hL (tendsto_const_nhds.congr fun k ↦ ?_)
  rw [hX.setIntegral_sum_bilin_sub_sub hY B (p := 2) (q := 2) (hτ k) ((ht k).symm ▸ hX₂)
    ((ht k).symm ▸ hY₂) ((hr k).symm ▸ hA), ht k, hr k]

end Interval

section Process

variable [LinearOrder ι] {ℱ : Filtration ι mΩ} {X : ι → Ω → H} {Y : ι → Ω → K} [CompleteSpace G]

omit [CompleteSpace H] in
/-- For `σ ≤ ρ`, the integral against `Y` of the value of `X` at time `σ` over the interval `(σ, ρ]`
is a martingale. -/
private theorem martingale_bilin_min_sub_min (hX : Martingale X ℱ P) (hY : Martingale Y ℱ P)
    (B : H →L[ℝ] K →L[ℝ] G) (hX₂ : ∀ t, MemLp (X t) 2 P) (hY₂ : ∀ t, MemLp (Y t) 2 P) {σ ρ : ι}
    (hσρ : σ ≤ ρ) :
    Martingale (fun t ω ↦ B (X (min σ t) ω) (Y (min ρ t) ω - Y (min σ t) ω)) ℱ P := by
  have hint (a b c : ι) : Integrable (fun ω ↦ B (X a ω) (Y b ω - Y c ω)) P :=
    memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 (hX₂ a) ((hY₂ b).sub (hY₂ c)))
  -- The increments after a time at which `X a` is known have mean zero on the known events.
  have hzero {a u v : ι} (hau : a ≤ u) (huv : u ≤ v) {A : Set Ω} (hA : MeasurableSet[ℱ u] A) :
      ∫ ω in A, B (X a ω) (Y v ω - Y u ω) ∂P = 0 := by
    have h := hY.integral_bilin_sub_eq_zero B huv
      (((hX.stronglyMeasurable a).mono (ℱ.mono hau)).indicator hA).aestronglyMeasurable
    rw [← integral_indicator (ℱ.le u A hA), ← h]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    by_cases hω : ω ∈ A <;> simp [hω]
  have hm : StronglyAdapted ℱ fun t ω ↦ B (X (min σ t) ω) (Y (min ρ t) ω - Y (min σ t) ω) :=
    fun t ↦ B.continuous₂.comp_stronglyMeasurable
      (((hX.stronglyMeasurable _).mono (ℱ.mono (min_le_right σ t))).prodMk
        (((hY.stronglyMeasurable _).mono (ℱ.mono (min_le_right ρ t))).sub
          ((hY.stronglyMeasurable _).mono (ℱ.mono (min_le_right σ t)))))
  refine (hm.martingale_iff_setIntegral_eq fun t ↦ hint _ _ _).2 fun r t hrt A hA ↦ ?_
  rcases le_total r σ with hr | hr
  · -- Both integrals vanish.
    have h : ∫ ω in A, B (X (min σ t) ω) (Y (min ρ t) ω - Y (min σ t) ω) ∂P = 0 := by
      rcases le_total t σ with ht | ht
      · simp [min_eq_right ht, min_eq_right (ht.trans hσρ)]
      · rw [min_eq_left ht]
        exact hzero le_rfl (le_min hσρ ht) (ℱ.mono hr A hA)
    rw [h]
    simp [min_eq_right hr, min_eq_right (hr.trans hσρ)]
  · rw [min_eq_left hr, min_eq_left (hr.trans hrt)]
    rcases le_total ρ r with hρ | hρ
    · rw [min_eq_left hρ, min_eq_left (hρ.trans hrt)]
    · rw [min_eq_right hρ, ← sub_eq_zero,
        ← integral_sub (hint _ _ _).integrableOn (hint _ _ _).integrableOn, ← neg_eq_zero,
        ← integral_neg, ← hzero hr (le_min hρ hrt) hA]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      simp only [map_sub]
      abel

/-- For a finite grid with last point `T`, the product `B X Y` stopped at `T`, minus the covariation
sums of `X` and `Y` along the grid up to time `t`, is a martingale. -/
private theorem martingale_bilin_min_sub_sum [OrderBot ι] (hX : Martingale X ℱ P)
    (hY : Martingale Y ℱ P) (B : H →L[ℝ] K →L[ℝ] G) (hX₂ : ∀ t, MemLp (X t) 2 P)
    (hY₂ : ∀ t, MemLp (Y t) 2 P) {τ : ℕ → ι} {n : ℕ} (hτ : MonotoneOn τ (Set.Iic n))
    (h0 : τ 0 = ⊥) :
    Martingale (fun t ω ↦ B (X (min (τ n) t) ω) (Y (min (τ n) t) ω) -
      ∑ i ∈ range n, B (X (min (τ (i + 1)) t) ω - X (min (τ i) t) ω)
        (Y (min (τ (i + 1)) t) ω - Y (min (τ i) t) ω)) ℱ P := by
  have hc : Martingale (fun _ ω ↦ B (X ⊥ ω) (Y ⊥ ω)) ℱ P :=
    martingale_const_fun ℱ P (B.continuous₂.comp_stronglyMeasurable
      ((hX.stronglyMeasurable ⊥).prodMk (hY.stronglyMeasurable ⊥)))
      (memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 (hX₂ ⊥) (hY₂ ⊥)))
  have hsum : Martingale (∑ i ∈ range n,
      ((fun t ω ↦ B (X (min (τ i) t) ω) (Y (min (τ (i + 1)) t) ω - Y (min (τ i) t) ω)) +
        fun t ω ↦ B.flip (Y (min (τ i) t) ω)
          (X (min (τ (i + 1)) t) ω - X (min (τ i) t) ω))) ℱ P := by
    refine sum_induction _ (fun f ↦ Martingale f ℱ P) (fun _ _ ↦ Martingale.add)
      (martingale_zero G ℱ P) fun i hi ↦ ?_
    have hi := mem_range.1 hi
    have hle : τ i ≤ τ (i + 1) := hτ (Set.mem_Iic.2 hi.le) (Set.mem_Iic.2 hi) i.le_succ
    exact (hX.martingale_bilin_min_sub_min hY B hX₂ hY₂ hle).add
      (hY.martingale_bilin_min_sub_min hX B.flip hY₂ hX₂ hle)
  convert hc.add hsum using 1
  ext t ω
  have htel : B (X (min (τ n) t) ω) (Y (min (τ n) t) ω) = B (X ⊥ ω) (Y ⊥ ω) +
      ∑ i ∈ range n, (B (X (min (τ (i + 1)) t) ω) (Y (min (τ (i + 1)) t) ω) -
        B (X (min (τ i) t) ω) (Y (min (τ i) t) ω)) := by
    rw [sum_range_sub (fun i ↦ B (X (min (τ i) t) ω) (Y (min (τ i) t) ω)), h0,
      min_eq_left bot_le, add_sub_cancel]
  rw [htel, Pi.add_apply, Pi.add_apply, Finset.sum_apply, Finset.sum_apply, add_sub_assoc,
    ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.add_apply, ContinuousLinearMap.flip_apply, map_sub, _root_.sub_apply]
  abel

/-- **A limit of covariation sums compensates the product.** Let `X` and `Y` be square integrable
martingales with values in Hilbert spaces, and let `B` be a continuous bilinear map. Let
`⊥ = τ k 0 ≤ ⋯ ≤ τ k (n k)` be partitions whose last points eventually exceed every time. If, for
every `t`, the sums of the pairings of the increments of `X` and `Y` along the partitions up to time
`t` converge in probability to `V t`, and `V` is adapted, then `B X Y - V` is a martingale. -/
theorem martingale_bilin_sub_of_tendstoInMeasure [OrderBot ι] (hX : Martingale X ℱ P)
    (hY : Martingale Y ℱ P) (B : H →L[ℝ] K →L[ℝ] G) (hX₂ : ∀ t, MemLp (X t) 2 P)
    (hY₂ : ∀ t, MemLp (Y t) 2 P) {τ : ℕ → ℕ → ι} {n : ℕ → ℕ}
    (hτ : ∀ k, MonotoneOn (τ k) (Set.Iic (n k))) (h0 : ∀ k, τ k 0 = ⊥)
    (hT : ∀ t, ∀ᶠ k in atTop, t ≤ τ k (n k)) {V : ι → Ω → G} (hVm : StronglyAdapted ℱ V)
    (hV : ∀ t, TendstoInMeasure P (fun k ω ↦ ∑ i ∈ range (n k),
      B (X (min (τ k (i + 1)) t) ω - X (min (τ k i) t) ω)
        (Y (min (τ k (i + 1)) t) ω - Y (min (τ k i) t) ω)) atTop (V t)) :
    Martingale (fun t ω ↦ B (X t ω) (Y t ω) - V t ω) ℱ P := by
  refine martingale_of_tendsto_eLpNorm_one
    (fun k ↦ hX.martingale_bilin_min_sub_sum hY B hX₂ hY₂ (hτ k) (h0 k))
    (fun t ↦ (B.continuous₂.comp_stronglyMeasurable
      ((hX.stronglyMeasurable t).prodMk (hY.stronglyMeasurable t))).sub (hVm t)) fun t ↦ ?_
  have hL := hX.tendsto_eLpNorm_sum_bilin_sub_sub hY B (r := ⊥) (t := t)
    (τ := fun k i ↦ min (τ k i) t) ((hX₂ t).sub (hX₂ ⊥)) ((hY₂ t).sub (hY₂ ⊥))
    (fun k i hi j hj hij ↦ min_le_min_right t (hτ k hi hj hij)) (fun _ ↦ bot_le)
    (fun _ ↦ min_le_right _ _) (hV t)
  refine hL.congr' ?_
  filter_upwards [hT t] with k hk
  rw [min_eq_right hk, eLpNorm_sub_comm]
  congr 1
  ext ω
  simp only [Pi.sub_apply]
  abel

/-- **The limit of the sums of squared increments compensates the squared norm.** Let `X` be a
square integrable martingale with values in a Hilbert space and let `⊥ = τ k 0 ≤ ⋯ ≤ τ k (n k)` be
partitions whose last points eventually exceed every time. If, for every `t`, the sums of the
squared increments of `X` along the partitions up to time `t` converge in probability to `V t`, and
`V` is adapted, then `‖X‖² - V` is a martingale. -/
theorem martingale_norm_sq_sub_of_tendstoInMeasure [OrderBot ι] (hX : Martingale X ℱ P)
    (hX₂ : ∀ t, MemLp (X t) 2 P) {τ : ℕ → ℕ → ι} {n : ℕ → ℕ}
    (hτ : ∀ k, MonotoneOn (τ k) (Set.Iic (n k))) (h0 : ∀ k, τ k 0 = ⊥)
    (hT : ∀ t, ∀ᶠ k in atTop, t ≤ τ k (n k)) {V : ι → Ω → ℝ} (hVm : StronglyAdapted ℱ V)
    (hV : ∀ t, TendstoInMeasure P (fun k ω ↦ ∑ i ∈ range (n k),
      ‖X (min (τ k (i + 1)) t) ω - X (min (τ k i) t) ω‖ ^ 2) atTop (V t)) :
    Martingale (fun t ω ↦ ‖X t ω‖ ^ 2 - V t ω) ℱ P := by
  simpa only [innerSL_real_apply_apply, real_inner_self_eq_norm_sq] using
    hX.martingale_bilin_sub_of_tendstoInMeasure hX (innerSL ℝ) hX₂ hX₂ hτ h0 hT hVm
      (by simpa only [innerSL_real_apply_apply, real_inner_self_eq_norm_sq] using hV)

end Process

end MeasureTheory.Martingale
