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
import TauCeti.MeasureTheory.Function.UniformIntegrable
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.LpLimit
import TauCeti.Probability.Martingale.QuadraticSums
import TauCeti.Probability.Martingale.QuadraticSums.UniformIntegrable

/-!
# Limits of the covariation sums of square integrable martingales

Let `X` and `Y` be square integrable martingales with values in Hilbert spaces, let `B` be a
continuous bilinear map, and consider the covariation sums

  `S k t = ∑ i < n k, B (X (τ k (i + 1) ∧ t) - X (τ k i ∧ t)) (Y (τ k (i + 1) ∧ t) - Y (τ k i ∧ t))`

along partitions `⊥ = τ k 0 ≤ ⋯ ≤ τ k (n k)` whose last points eventually reach or exceed every
time. The index `k` runs along any nontrivial countably generated filter. If `B` takes values in a
Banach space, `S k t` converges in probability to `V t` for every `t`, and `V` is strongly adapted,
then `B X Y - V` is a martingale
(`MeasureTheory.Martingale.martingale_bilin_sub_of_tendstoInMeasure`). For `X = Y` and `B` the
inner product, the limit of the sums of squared increments compensates `‖X‖²`
(`MeasureTheory.Martingale.martingale_norm_sq_sub_of_tendstoInMeasure`). The theorem uses neither a
stochastic integral nor path regularity, completeness of the filtration or a bound on `X` and `Y`.

The partitions are not assumed to become finer, so `V` need not be the quadratic covariation of `X`
and `Y`: for the partitions with the two points `⊥` and `T k`, the limit is
`V t = B (X t - X ⊥) (Y t - Y ⊥)`. The theorem applies to the quadratic covariation once that
process is known, by a separate result, to be the limit in probability of the sums along some
family of partitions.

## Main results

* `MeasureTheory.Martingale.tendsto_eLpNorm_sum_bilin_sub_sub`: covariation sums along grids in
  `[r, t]` that converge in probability converge in `L¹`.
* `MeasureTheory.Martingale.setIntegral_eq_of_tendstoInMeasure_sum_bilin_sub_sub`: on an event known
  at time `r`, the integral of the limit along grids from `r` to `t` is that of the increment of
  `B X Y`; in particular its expectation is `E[B (X t) (Y t)] - E[B (X r) (Y r)]`.
* `MeasureTheory.Martingale.martingale_bilin_sub_of_tendstoInMeasure`,
  `MeasureTheory.Martingale.martingale_norm_sq_sub_of_tendstoInMeasure`: the martingales above.

## Proof

The covariation sums are uniformly integrable
(`MeasureTheory.Martingale.uniformIntegrable_sum_bilin_sub_sub`), so convergence in probability
improves to convergence in `L¹`. For one partition with last point `T`, the process
`t ↦ B (X (T ∧ t)) (Y (T ∧ t)) - B (X ⊥) (Y ⊥) - S k t` is a martingale
(`MeasureTheory.Martingale.martingale_bilin_min_sub_sum`), and the martingale property passes to
limits in `L¹`.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982.
* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, third edition,
  Chapter IV, §1.
-/

public section

open Filter Finset
open scoped ENNReal Topology

namespace MeasureTheory.Martingale

variable {ι κ Ω H K G : Type*} {l : Filter κ} [l.IsCountablyGenerated]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

section Interval

variable [Preorder ι] {ℱ : Filtration ι mΩ} {X : ι → Ω → H} {Y : ι → Ω → K} {r t : ι}
  {τ : κ → ℕ → ι} {n : κ → ℕ} {V : Ω → G}

/-- **Covariation sums converge in `L¹` as soon as they converge in probability.** Let `X` and `Y`
be martingales with values in Hilbert spaces, whose increments over `(r, t]` are square integrable.
If the sums of the pairings of their increments along finite grids in `[r, t]` converge in
probability to `V`, they converge to `V` in `L¹`. -/
theorem tendsto_eLpNorm_sum_bilin_sub_sub (hX : Martingale X ℱ P)
    (hY : Martingale Y ℱ P) (B : H →L[ℝ] K →L[ℝ] G) (hX₂ : MemLp (X t - X r) 2 P)
    (hY₂ : MemLp (Y t - Y r) 2 P) (hτ : ∀ k, MonotoneOn (τ k) (Set.Iic (n k)))
    (hr : ∀ k, r ≤ τ k 0) (ht : ∀ k, τ k (n k) ≤ t)
    (hV : TendstoInMeasure P (fun k ω ↦ ∑ i ∈ range (n k),
      B (X (τ k (i + 1)) ω - X (τ k i) ω) (Y (τ k (i + 1)) ω - Y (τ k i) ω)) l V) :
    Tendsto (fun k ↦ eLpNorm ((fun ω ↦ ∑ i ∈ range (n k),
      B (X (τ k (i + 1)) ω - X (τ k i) ω) (Y (τ k (i + 1)) ω - Y (τ k i) ω)) - V) 1 P)
      l (𝓝 0) := by
  refine tendsto_of_seq_tendsto fun ns hns ↦ ?_
  have hUI := (hX.uniformIntegrable_sum_bilin_sub_sub hY B hX₂ hY₂ hτ hr ht).comp ns
  exact tendsto_Lp_finite_of_tendstoInMeasure le_rfl ENNReal.one_ne_top hUI.aestronglyMeasurable
    (hUI.memLp_of_tendstoInMeasure (hV.comp hns) one_ne_zero) hUI.unifIntegrable (hV.comp hns)

/-- **Integral of a limit of covariation sums over a known event.** Let `X` and `Y` be
martingales with values in Hilbert spaces, square integrable at time `t`. If the sums of the
pairings of their increments along finite grids from `r` to `t` converge in probability to `V`, then
on every event `A` known at time `r` the integral of `V` is the integral of the increment
`B (X t) (Y t) - B (X r) (Y r)`. -/
theorem setIntegral_eq_of_tendstoInMeasure_sum_bilin_sub_sub [l.NeBot] (hX : Martingale X ℱ P)
    (hY : Martingale Y ℱ P) (B : H →L[ℝ] K →L[ℝ] G) (hX₂ : MemLp (X t) 2 P)
    (hY₂ : MemLp (Y t) 2 P) (hτ : ∀ k, MonotoneOn (τ k) (Set.Iic (n k)))
    (hr : ∀ k, τ k 0 = r) (ht : ∀ k, τ k (n k) = t)
    (hV : TendstoInMeasure P (fun k ω ↦ ∑ i ∈ range (n k),
      B (X (τ k (i + 1)) ω - X (τ k i) ω) (Y (τ k (i + 1)) ω - Y (τ k i) ω)) l V)
    {A : Set Ω} (hA : MeasurableSet[ℱ r] A) :
    ∫ ω in A, V ω ∂P = ∫ ω in A, (B (X t ω) (Y t ω) - B (X r ω) (Y r ω)) ∂P := by
  have hrt : r ≤ t := by
    obtain ⟨k⟩ := l.nonempty_of_neBot
    rw [← hr k, ← ht k]
    exact hτ k (Set.mem_Iic.2 (Nat.zero_le _)) Set.self_mem_Iic (Nat.zero_le _)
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

variable [LinearOrder ι] [l.NeBot] [CompleteSpace G] {ℱ : Filtration ι mΩ} {X : ι → Ω → H}
  {Y : ι → Ω → K}

/-- **A limit of covariation sums compensates the product.** Let `X` and `Y` be square integrable
martingales with values in Hilbert spaces, and let `B` be a continuous bilinear map with values in a
Banach space. Let `⊥ = τ k 0 ≤ ⋯ ≤ τ k (n k)` be partitions whose last points eventually reach or
exceed every time. If, for every `t`, the sums of the pairings of the increments of `X` and `Y`
along the partitions up to time `t` converge in probability to `V t`, and `V` is strongly adapted,
then `B X Y - V` is a martingale. -/
theorem martingale_bilin_sub_of_tendstoInMeasure [OrderBot ι] (hX : Martingale X ℱ P)
    (hY : Martingale Y ℱ P) (B : H →L[ℝ] K →L[ℝ] G) (hX₂ : ∀ t, MemLp (X t) 2 P)
    (hY₂ : ∀ t, MemLp (Y t) 2 P) {τ : κ → ℕ → ι} {n : κ → ℕ}
    (hτ : ∀ k, MonotoneOn (τ k) (Set.Iic (n k))) (h0 : ∀ k, τ k 0 = ⊥)
    (hT : ∀ t, ∀ᶠ k in l, t ≤ τ k (n k)) {V : ι → Ω → G} (hVm : StronglyAdapted ℱ V)
    (hV : ∀ t, TendstoInMeasure P (fun k ω ↦ ∑ i ∈ range (n k),
      B (X (min (τ k (i + 1)) t) ω - X (min (τ k i) t) ω)
        (Y (min (τ k (i + 1)) t) ω - Y (min (τ k i) t) ω)) l (V t)) :
    Martingale (fun t ω ↦ B (X t ω) (Y t ω) - V t ω) ℱ P := by
  obtain ⟨ns, hns⟩ := l.exists_seq_tendsto
  have hc : Martingale (fun _ ω ↦ B (X ⊥ ω) (Y ⊥ ω)) ℱ P :=
    martingale_const_fun ℱ P (B.continuous₂.comp_stronglyMeasurable
      ((hX.stronglyMeasurable ⊥).prodMk (hY.stronglyMeasurable ⊥)))
      (memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 (hX₂ ⊥) (hY₂ ⊥)))
  refine martingale_of_tendsto_eLpNorm_one
    (fun m ↦ (hX.martingale_bilin_min_sub_sum hY B (hτ (ns m)) (hX₂ _) (hY₂ _)).add hc)
    (fun t ↦ (B.continuous₂.comp_stronglyMeasurable
      ((hX.stronglyMeasurable t).prodMk (hY.stronglyMeasurable t))).sub (hVm t)) fun t ↦ ?_
  have hL := hX.tendsto_eLpNorm_sum_bilin_sub_sub hY B (r := ⊥) (t := t)
    (τ := fun k i ↦ min (τ k i) t) ((hX₂ t).sub (hX₂ ⊥)) ((hY₂ t).sub (hY₂ ⊥))
    (fun k i hi j hj hij ↦ min_le_min_right t (hτ k hi hj hij)) (fun _ ↦ bot_le)
    (fun _ ↦ min_le_right _ _) (hV t)
  refine (hL.comp hns).congr' ?_
  filter_upwards [hns.eventually (hT t)] with m hm
  rw [Function.comp_apply, eLpNorm_sub_comm]
  congr 1
  ext ω
  simp only [Pi.sub_apply, Pi.add_apply, min_eq_right hm, h0, min_eq_left bot_le]
  abel

/-- **The limit of the sums of squared increments compensates the squared norm.** Let `X` be a
square integrable martingale with values in a Hilbert space and let `⊥ = τ k 0 ≤ ⋯ ≤ τ k (n k)` be
partitions whose last points eventually reach or exceed every time. If, for every `t`, the sums of
the squared increments of `X` along the partitions up to time `t` converge in probability to `V t`,
and `V` is strongly adapted, then `‖X‖² - V` is a martingale. -/
theorem martingale_norm_sq_sub_of_tendstoInMeasure [OrderBot ι] (hX : Martingale X ℱ P)
    (hX₂ : ∀ t, MemLp (X t) 2 P) {τ : κ → ℕ → ι} {n : κ → ℕ}
    (hτ : ∀ k, MonotoneOn (τ k) (Set.Iic (n k))) (h0 : ∀ k, τ k 0 = ⊥)
    (hT : ∀ t, ∀ᶠ k in l, t ≤ τ k (n k)) {V : ι → Ω → ℝ} (hVm : StronglyAdapted ℱ V)
    (hV : ∀ t, TendstoInMeasure P (fun k ω ↦ ∑ i ∈ range (n k),
      ‖X (min (τ k (i + 1)) t) ω - X (min (τ k i) t) ω‖ ^ 2) l (V t)) :
    Martingale (fun t ω ↦ ‖X t ω‖ ^ 2 - V t ω) ℱ P := by
  simpa only [innerSL_real_apply_apply, real_inner_self_eq_norm_sq] using
    hX.martingale_bilin_sub_of_tendstoInMeasure hX (innerSL ℝ) hX₂ hX₂ hτ h0 hT hVm
      (by simpa only [innerSL_real_apply_apply, real_inner_self_eq_norm_sq] using hV)

end Process

end MeasureTheory.Martingale
