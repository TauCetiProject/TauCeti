/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import TauCeti.Analysis.QuadraticSums.BoundedVariation
public import TauCeti.Order.Fin.Clamp
public import TauCeti.Order.LeftStep
public import TauCeti.Probability.Process.TendstoUcp
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Quadratic sums and continuous finite-variation perturbations

The quadratic sum of a real process is its sum of squared increments along a finite grid.
Repeated dates and grids with no intervals are allowed.
`covariationSum` sums products of increments, and `tendstoInMeasure_covariationSum`
transfers convergence of quadratic sums to convergence of these cross-increment sums by
polarization.

The quadratic sum along a nondecreasing grid does not change when the process is reflected after
a point of the grid (`quadraticSum_two_mul_min_sub`). `exists_quadraticSum_eq_add_sum` compares the
quadratic sums along a grid and along a refinement of it with the same end points.

Adding a continuous finite-variation process to a continuous real process does not change
its partition quadratic-variation limit in probability. The pathwise difference of quadratic
sums tends to zero: both the cross term and the finite-variation square term vanish.
This separates the finite-variation part of a continuous semimartingale from the part
contributing to its quadratic variation.

For processes with values in a seminormed group and a linearly ordered time index, let the sums of
squared increments along finite sets of times converge uniformly on compacts in probability. The
limit almost surely starts at zero (`TauCeti.TendstoUcp.ae_apply_bot_of_sum_norm_sub_leftStep_sq`).
It is almost surely nondecreasing if the finite sets resolve the paths, in the sense that the value
at every time is the limit of the values at its left steps
(`TauCeti.TendstoUcp.ae_monotone_of_sum_norm_sub_leftStep_sq`).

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

/-- The quadratic sum along a grid `g` with `m` steps as a sum over natural numbers, for `g`
continued by its last point. -/
theorem quadraticSum_eq_sum_range {Ω : Type*} {m : ℕ} (X : ℝ≥0 → Ω → ℝ) (g : Fin (m + 1) → ℝ≥0) :
    quadraticSum X g = fun ω ↦ ∑ k ∈ Finset.range m,
      (X (g (Fin.clamp (k + 1) m)) ω - X (g (Fin.clamp k m)) ω) ^ 2 := by
  ext ω
  rw [quadraticSum_def, Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ ↦ (congrArg₂ (fun j k ↦ (X (g j) ω - X (g k) ω) ^ 2)
    (Fin.clamp_val_self i.succ) (Fin.clamp_val_self i.castSucc)).symm

/-- The quadratic sum along a nondecreasing grid does not change when the process is reflected
after the time of a point of the grid. -/
theorem quadraticSum_two_mul_min_sub {Ω : Type*} {m : ℕ} (X : ℝ≥0 → Ω → ℝ)
    {g : Fin (m + 1) → ℝ≥0} (hg : Monotone g) (j : Fin (m + 1)) :
    quadraticSum (fun t ω ↦ 2 * X (min t (g j)) ω - X t ω) g = quadraticSum X g := by
  simp only [quadraticSum_def]
  refine funext fun ω ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rcases lt_or_ge i.castSucc j with h | h
  · rw [min_eq_left (hg h.le), min_eq_left (hg (Fin.castSucc_lt_iff_succ_le.1 h))]
    ring
  · rw [min_eq_right (hg h), min_eq_right (hg (h.trans (Fin.castSucc_le_succ i)))]
    ring

/-- Let the points of a nondecreasing grid `g₀` be points of a nondecreasing grid `g` with the same
end points, both continued by their last point. There are nondecreasing indices `σ 0, σ 1, …` such
that the quadratic sum along `g₀` is the one along `g` plus a sum over `k < m₀`. Its terms are the
square of the increment along `g` from the index `σ k` to `σ (k + 1)`, minus the squares of the
steps of `g` between them. -/
theorem exists_quadraticSum_eq_add_sum {Ω : Type*} {m₀ m : ℕ}
    {g₀ : Fin (m₀ + 1) → ℝ≥0} {g : Fin (m + 1) → ℝ≥0} (hg₀ : Monotone g₀) (hg : Monotone g)
    (hsub : Set.range g₀ ⊆ Set.range g) (h0 : g₀ 0 = g 0)
    (hlast : g₀ (Fin.last m₀) = g (Fin.last m)) (X : ℝ≥0 → Ω → ℝ) :
    ∃ σ : ℕ → ℕ, Monotone σ ∧ quadraticSum X g₀ = quadraticSum X g + ∑ k ∈ Finset.range m₀, fun ω ↦
      (X (g (Fin.clamp (σ (k + 1)) m)) ω - X (g (Fin.clamp (σ k) m)) ω) ^ 2 -
        ∑ i ∈ Finset.Ico (σ k) (σ (k + 1)),
          (X (g (Fin.clamp (i + 1) m)) ω - X (g (Fin.clamp i m)) ω) ^ 2 := by
  let e₀ : ℕ → ℝ≥0 := fun k ↦ g₀ (Fin.clamp k m₀)
  let e : ℕ → ℝ≥0 := fun k ↦ g (Fin.clamp k m)
  have he : Monotone e := hg.comp Fin.clamp_monotone
  -- `σ k` is the first index at which the point `e₀ k` occurs in the finer grid.
  have hex (k : ℕ) : ∃ i, e i = e₀ k := by
    obtain ⟨j, hj⟩ := hsub (Set.mem_range_self (Fin.clamp k m₀))
    exact ⟨j, (congrArg g (Fin.clamp_val_self j)).trans hj⟩
  let σ : ℕ → ℕ := fun k ↦ Nat.find (hex k)
  have hσ (k : ℕ) : e (σ k) = e₀ k := Nat.find_spec (hex k)
  have hσm : Monotone σ := fun k l hkl ↦ by
    by_contra! h
    refine Nat.find_min (hex k) h (le_antisymm ((he h.le).trans_eq (hσ k)) ?_)
    exact (hg₀ (Fin.clamp_monotone hkl)).trans_eq (hσ l).symm
  have hσ0 : σ 0 = 0 := Nat.find_eq_zero (hex 0) |>.2 (by simpa [e, e₀, Fin.clamp] using h0.symm)
  have hlast' : e m = e₀ m₀ := by simp [e, e₀, Fin.clamp_eq_last, hlast]
  have hσl : σ m₀ ≤ m := Nat.find_min' (hex m₀) hlast'
  refine ⟨σ, hσm, funext fun ω ↦ ?_⟩
  let q : ℕ → ℝ := fun i ↦ (X (e (i + 1)) ω - X (e i) ω) ^ 2
  -- The steps of the finer grid after its last point is reached are `0`.
  have hS : ∑ i ∈ Finset.range (σ m₀), q i = ∑ i ∈ Finset.range m, q i := by
    refine Finset.sum_subset (Finset.range_mono hσl) fun i him hi ↦ ?_
    have h1 (l : ℕ) (hl : σ m₀ ≤ l) (hlm : l ≤ m) : e l = e m :=
      le_antisymm (he hlm) ((hlast'.trans (hσ m₀).symm).trans_le (he hl))
    rw [Finset.mem_range, not_lt] at hi
    rw [Finset.mem_range] at him
    simp only [q]
    rw [h1 i hi him.le, h1 (i + 1) (hi.trans i.le_succ) him, sub_self, zero_pow two_ne_zero]
  have h2 : ∑ k ∈ Finset.range m₀, ∑ i ∈ Finset.Ico (σ k) (σ (k + 1)), q i =
      ∑ i ∈ Finset.range m, q i := by
    rw [Finset.sum_range, Fin.sum_univ_sum_Ico hσm, hσ0, ← Finset.range_eq_Ico, hS]
  have h3 (k : ℕ) : g (Fin.clamp (σ k) m) = g₀ (Fin.clamp k m₀) := hσ k
  simp only [Pi.add_apply, Finset.sum_apply, Finset.sum_sub_distrib, h3, quadraticSum_eq_sum_range]
  simp only [q, e] at h2
  linarith

/-- The sum of products of increments of two real processes along a finite grid. -/
def covariationSum {Ω : Type*} {n : ℕ} (X Y : ℝ≥0 → Ω → ℝ) (t : Fin (n + 1) → ℝ≥0) (ω : Ω) : ℝ :=
  ∑ i : Fin n, (X (t i.succ) ω - X (t i.castSucc) ω) * (Y (t i.succ) ω - Y (t i.castSucc) ω)

/-- Evaluating `covariationSum` gives the finite sum of cross-increment products. -/
theorem covariationSum_def {Ω : Type*} {n : ℕ} (X Y : ℝ≥0 → Ω → ℝ)
    (t : Fin (n + 1) → ℝ≥0) (ω : Ω) : covariationSum X Y t ω =
      ∑ i : Fin n, (X (t i.succ) ω - X (t i.castSucc) ω) * (Y (t i.succ) ω - Y (t i.castSucc) ω) :=
  (rfl)

/-- Cross-increment sums on the diagonal are quadratic sums. -/
@[simp]
theorem covariationSum_self {Ω : Type*} {n : ℕ} (X : ℝ≥0 → Ω → ℝ)
    (t : Fin (n + 1) → ℝ≥0) : covariationSum X X t = quadraticSum X t := by
  funext ω
  simp only [covariationSum_def, quadraticSum_def, pow_two]

/-- Cross-increment sums are symmetric in the two processes. -/
theorem covariationSum_comm {Ω : Type*} {n : ℕ} (X Y : ℝ≥0 → Ω → ℝ)
    (t : Fin (n + 1) → ℝ≥0) : covariationSum X Y t = covariationSum Y X t := by
  funext ω
  simp only [covariationSum_def, mul_comm]

/-- Polarization expresses cross-increment sums in terms of two quadratic sums. -/
theorem covariationSum_eq_quadraticSum_sub {Ω : Type*} {n : ℕ}
    (X Y : ℝ≥0 → Ω → ℝ) (t : Fin (n + 1) → ℝ≥0) :
    covariationSum X Y t =
      fun ω ↦ (1 / 4 : ℝ) * (quadraticSum (X + Y) t ω - quadraticSum (X - Y) t ω) := by
  funext ω
  simp only [covariationSum_def, quadraticSum_def, ← Finset.sum_sub_distrib, Finset.mul_sum,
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
  have hmesh' (k : ι) (i : ℕ) (hi : i < N k) :
      dist (grid k (Fin.clamp (i + 1) (N k))) (grid k (Fin.clamp i (N k))) ≤ δ k := by
    have h := hmesh k ⟨i, hi⟩
    rwa [← Fin.clamp_val_self (Fin.succ _), ← Fin.clamp_val_self (Fin.castSucc _)] at h
  simpa only [quadraticSum_eq_sum_range, Pi.add_apply] using
    hcX.tendsto_sum_sq_add_sub_of_boundedVariationOn hcA hA
      (u := fun k i ↦ grid k (Fin.clamp i (N k)))
      (fun k ↦ ((hgrid k).comp Fin.clamp_monotone).monotoneOn _) (fun k _ _ ↦ hmem k _) hmesh' hδ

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

namespace TauCeti.TendstoUcp

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [LinearOrder ι] [OrderBot ι]
  [SeminormedAddCommGroup E] {X : ι → Ω → E}
  {A : ι → Ω → ℝ} {D : ℕ → Finset ι}

/-- A limit, uniformly on compacts in probability, of the sums of squared increments of a process
along finite sets of times almost surely starts at zero. Nothing is assumed on the process or on the
finite sets. -/
theorem ae_apply_bot_of_sum_norm_sub_leftStep_sq
    (h : TendstoUcp P (fun n t ω ↦ ∑ d ∈ insert t ((D n).filter (· < t)),
      ‖X d ω - X ((D n).leftStep d) ω‖ ^ 2) A) : ∀ᵐ ω ∂P, A ⊥ ω = 0 := by
  have h0 := h.tendstoInMeasure ⊥
  simp only [Finset.leftStep_bot, not_lt_bot, Finset.filter_false, insert_empty_eq,
    Finset.sum_singleton, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at h0
  exact (tendstoInMeasure_ae_unique (tendstoInMeasure_const _) h0).symm

/-- **Limits of sums of squared increments are nondecreasing.** Let the sums of squared increments
of a process along finite sets of times converge uniformly on compacts in probability. If almost
surely the values at the left steps at each time `t` converge to the value at `t`, as for finer and
finer finite sets and continuous paths (`Continuous.tendstoUniformlyOn_comp_leftStep`), then almost
every path of the limit is nondecreasing.

For limits which do not depend on the finite sets, the open pull request
https://github.com/TauCetiProject/TauCeti/pull/76951 (Rémy Degenne) has the corresponding statement
`ContinuousLinearMap.IsCovariation.ae_monotone`, for right-continuous paths; there the finite sets
are enlarged by the earlier time, while here the last term of the sum up to it is negligible. -/
theorem ae_monotone_of_sum_norm_sub_leftStep_sq [(atTop : Filter ι).IsCountablyGenerated]
    (h : TendstoUcp P (fun n t ω ↦ ∑ d ∈ insert t ((D n).filter (· < t)),
      ‖X d ω - X ((D n).leftStep d) ω‖ ^ 2) A)
    (hX : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n ↦ X ((D n).leftStep t) ω) atTop (𝓝 (X t ω))) :
    ∀ᵐ ω ∂P, Monotone (A · ω) := by
  obtain ⟨φ, hφ, hlim⟩ := h.exists_subseq_ae_tendstoUniformlyOn
  filter_upwards [hX, hlim] with ω hω hlim s t hst
  have hA (t : ι) := (hlim t).tendsto_at self_mem_Iic
  obtain rfl | hst := hst.eq_or_lt
  · exact le_rfl
  -- All terms of the sum at `s`, except the last one, are terms of the sum at `t`.
  have hlast : Tendsto (fun k ↦ ‖X s ω - X ((D (φ k)).leftStep s) ω‖ ^ 2) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (((hω s).const_sub (X s ω)).norm.pow 2).comp hφ.tendsto_atTop
  refine le_of_tendsto_of_tendsto' (by simpa using (hA s).sub hlast) (hA t) fun k ↦ ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (by grind) fun _ _ _ ↦ sq_nonneg _

end TauCeti.TendstoUcp
