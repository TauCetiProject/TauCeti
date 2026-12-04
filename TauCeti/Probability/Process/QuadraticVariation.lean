/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import TauCeti.Analysis.QuadraticSums.BoundedVariation
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Quadratic sums and continuous finite-variation perturbations

The quadratic sum of a real process is its sum of squared increments along a finite grid.
Repeated dates and grids with no intervals are allowed.
`covariationSum` sums products of increments, and `tendstoInMeasure_covariationSum`
transfers convergence of quadratic sums to convergence of these cross-increment sums by
polarization.

Adding a continuous finite-variation process to a continuous real process does not change
its partition quadratic-variation limit in probability. The pathwise difference of quadratic
sums tends to zero: both the cross term and the finite-variation square term vanish.
This separates the finite-variation part of a continuous semimartingale from the part
contributing to its quadratic variation.

The result concerns deterministic partitions and their limits, not construction of a bracket.
It requires neither adaptation nor a martingale hypothesis. Path regularity and finite variation
hold outside a common sample-null set; no moment bound on total variation is assumed.

## References

* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, third edition,
  Chapter IV, §1.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace TauCeti.Probability

/-- The sum of squared increments of a real process along a finite grid. -/
def quadraticSum {Ω : Type*} {n : ℕ} (B : ℝ≥0 → Ω → ℝ)
    (t : Fin (n + 1) → ℝ≥0) (ω : Ω) : ℝ :=
  ∑ i : Fin n, (B (t i.succ) ω - B (t i.castSucc) ω) ^ 2

theorem quadraticSum_def {Ω : Type*} {n : ℕ} (B : ℝ≥0 → Ω → ℝ)
    (t : Fin (n + 1) → ℝ≥0) :
    quadraticSum B t = fun ω ↦ ∑ i : Fin n, (B (t i.succ) ω - B (t i.castSucc) ω) ^ 2 :=
  (rfl)

/-- A grid with no intervals has zero quadratic sum. -/
@[simp]
theorem quadraticSum_zero {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (t : Fin 1 → ℝ≥0) :
    quadraticSum B t = 0 := by
  ext ω
  simp [quadraticSum_def]

/-- Quadratic sums are nonnegative, independently of the order of the grid. -/
theorem quadraticSum_nonneg {Ω : Type*} {n : ℕ} (B : ℝ≥0 → Ω → ℝ)
    (t : Fin (n + 1) → ℝ≥0) (ω : Ω) : 0 ≤ quadraticSum B t ω :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The sum of products of increments of two real processes along a finite grid. -/
def covariationSum {Ω : Type*} {n : ℕ} (X Y : ℝ≥0 → Ω → ℝ) (t : Fin (n + 1) → ℝ≥0) (ω : Ω) : ℝ :=
  ∑ i : Fin n, (X (t i.succ) ω - X (t i.castSucc) ω) * (Y (t i.succ) ω - Y (t i.castSucc) ω)

/-- Evaluating `covariationSum` gives the finite sum of cross-increment products. -/
@[simp]
theorem covariationSum_apply {Ω : Type*} {n : ℕ} (X Y : ℝ≥0 → Ω → ℝ)
    (t : Fin (n + 1) → ℝ≥0) (ω : Ω) : covariationSum X Y t ω =
      ∑ i : Fin n, (X (t i.succ) ω - X (t i.castSucc) ω) * (Y (t i.succ) ω - Y (t i.castSucc) ω) :=
  (rfl)

/-- Cross-increment sums on the diagonal are quadratic sums. -/
@[simp]
theorem covariationSum_self {Ω : Type*} {n : ℕ} (X : ℝ≥0 → Ω → ℝ)
    (t : Fin (n + 1) → ℝ≥0) : covariationSum X X t = quadraticSum X t := by
  funext ω
  simp only [covariationSum_apply, quadraticSum_def, pow_two]

/-- Cross-increment sums are symmetric in the two processes. -/
theorem covariationSum_comm {Ω : Type*} {n : ℕ} (X Y : ℝ≥0 → Ω → ℝ)
    (t : Fin (n + 1) → ℝ≥0) : covariationSum X Y t = covariationSum Y X t := by
  funext ω
  simp only [covariationSum_apply, mul_comm]

/-- Polarization expresses cross-increment sums in terms of two quadratic sums. -/
theorem covariationSum_eq_quadraticSum_sub {Ω : Type*} {n : ℕ}
    (X Y : ℝ≥0 → Ω → ℝ) (t : Fin (n + 1) → ℝ≥0) :
    covariationSum X Y t =
      fun ω ↦ (1 / 4 : ℝ) * (quadraticSum (X + Y) t ω - quadraticSum (X - Y) t ω) := by
  funext ω
  simp only [covariationSum_apply, quadraticSum_def, ← Finset.sum_sub_distrib, Finset.mul_sum,
    Pi.add_apply, Pi.sub_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- If the quadratic sums of `X + Y` and `X - Y` converge in measure, then the cross-increment
sums converge in measure to one quarter of the difference of the limits. -/
theorem tendstoInMeasure_covariationSum {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {l : Filter ι} {N : ι → ℕ} {grid : ∀ k, Fin (N k + 1) → ℝ≥0}
    {X Y : ℝ≥0 → Ω → ℝ} {f g : Ω → ℝ}
    (hadd : TendstoInMeasure P (fun k ↦ quadraticSum (X + Y) (grid k)) l f)
    (hsub : TendstoInMeasure P (fun k ↦ quadraticSum (X - Y) (grid k)) l g) :
    TendstoInMeasure P (fun k ↦ covariationSum X Y (grid k)) l
      (fun ω ↦ (1 / 4 : ℝ) * (f ω - g ω)) := by
  simpa only [covariationSum_eq_quadraticSum_sub, smul_eq_mul] using
    (hadd.sub hsub).const_smul (1 / 4 : ℝ)

variable {Ω : Type*} {X A : ℝ≥0 → Ω → ℝ} {s : Set ℝ≥0}

private theorem tendsto_quadraticSum_add_sub {ι : Type*} {l : Filter ι} {N : ι → ℕ}
    {grid : ∀ k, Fin (N k + 1) → ℝ≥0} (hgrid : ∀ k, Monotone (grid k))
    (hmem : ∀ k i, grid k i ∈ s) {δ : ι → ℝ}
    (hmesh : ∀ k (i : Fin (N k)), dist (grid k i.succ) (grid k i.castSucc) ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) {ω : Ω} (hA : BoundedVariationOn (A · ω) s)
    (hcA : UniformContinuousOn (A · ω) s) (hcX : UniformContinuousOn (X · ω) s) :
    Tendsto (fun k ↦ quadraticSum (X + A) (grid k) ω - quadraticSum X (grid k) ω)
      l (𝓝 0) := by
  -- Extend a finite grid constantly to use the existing natural-index pathwise estimate.
  let u (k : ι) (j : ℕ) :=
    grid k ⟨min j (N k), Nat.lt_succ_of_le (Nat.min_le_right j (N k))⟩
  have hu (k : ι) : MonotoneOn (u k) (Iic (N k)) :=
    fun i _ j _ hij ↦ hgrid k (min_le_min_right (N k) hij)
  have hleft (k : ι) (i : Fin (N k)) : u k i = grid k i.castSucc := by
    simp only [u, min_eq_left (Nat.le_of_lt i.isLt)]
    rfl
  have hright (k : ι) (i : Fin (N k)) : u k (i + 1) = grid k i.succ := by
    simp only [u, min_eq_left (Nat.succ_le_of_lt i.isLt)]
    rfl
  have hmesh' (k : ι) (i : ℕ) (hi : i < N k) :
      dist (u k (i + 1)) (u k i) ≤ δ k := by
    simpa only [hright k ⟨i, hi⟩, hleft k ⟨i, hi⟩] using hmesh k ⟨i, hi⟩
  have hlim := hcX.tendsto_sum_sq_add_sub_of_boundedVariationOn hcA hA hu
    (fun k i _ ↦ hmem k _) hmesh' hδ
  simpa only [← Fin.sum_univ_eq_sum_range, hleft, hright, quadraticSum_def,
    Pi.add_apply] using hlim

/-- A continuous finite-variation perturbation preserves any quadratic-sum limit in
probability. Both processes need only have measurable values at the grid dates. -/
theorem tendstoInMeasure_quadraticSum_add {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] (hs : IsCompact s) {N : ℕ → ℕ}
    {grid : ∀ k, Fin (N k + 1) → ℝ≥0} (hgrid : ∀ k, Monotone (grid k))
    (hmem : ∀ k i, grid k i ∈ s) {δ : ℕ → ℝ}
    (hmesh : ∀ k (i : Fin (N k)), dist (grid k i.succ) (grid k i.castSucc) ≤ δ k)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hXmeas : ∀ k i, AEStronglyMeasurable (X (grid k i)) P)
    (hAmeas : ∀ k i, AEStronglyMeasurable (A (grid k i)) P)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (X · ω) s ∧ ContinuousOn (A · ω) s ∧
      BoundedVariationOn (A · ω) s)
    {V : Ω → ℝ} (hV : TendstoInMeasure P (fun k ↦ quadraticSum X (grid k)) atTop V) :
    TendstoInMeasure P (fun k ↦ quadraticSum (X + A) (grid k)) atTop V := by
  have hmeas (k : ℕ) : AEStronglyMeasurable (quadraticSum (X + A) (grid k)) P := by
    rw [quadraticSum_def]
    simpa only [Finset.sum_fn, Pi.pow_apply, Pi.sub_apply, Pi.add_apply] using
      Finset.aestronglyMeasurable_sum Finset.univ (fun (i : Fin (N k)) _ ↦
        (((hXmeas k i.succ).add (hAmeas k i.succ)).sub
          ((hXmeas k i.castSucc).add (hAmeas k i.castSucc))).pow 2)
  have herr : ∀ᵐ ω ∂P, Tendsto (fun k ↦
      quadraticSum (X + A) (grid k) ω - quadraticSum X (grid k) ω) atTop (𝓝 0) := by
    filter_upwards [hcont] with ω hω
    exact tendsto_quadraticSum_add_sub hgrid hmem hmesh hδ hω.2.2
      (hs.uniformContinuousOn_of_continuous hω.2.1)
      (hs.uniformContinuousOn_of_continuous hω.1)
  apply (exists_seq_tendstoInMeasure_atTop_iff hmeas).2
  intro ns hns
  obtain ⟨ms, hms, hlim⟩ := (hV.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ms, hms, ?_⟩
  filter_upwards [herr, hlim] with ω he hv
  have he' := he.comp (hns.comp hms).tendsto_atTop
  simpa only [Function.comp_apply, sub_add_cancel, zero_add] using he'.add hv

end TauCeti.Probability
