/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.Martingale.ClassD
public import TauCeti.Probability.Martingale.DoobMeyer.Grid.Basic

import TauCeti.Data.Set.FiniteExhaustion
import TauCeti.Probability.Martingale.DoobMeyer.Grid.Limit
import TauCeti.Probability.Martingale.RightLimit
import TauCeti.Topology.Order.LeftRight

/-!
# Càdlàg martingale and increasing part from compensators along grids

Let `X` be a right-continuous submartingale of class DL and let `r ≤ T`. Along grids from `r` to `T`
which exhaust a countable dense set of times, forward convex combinations of the discrete Doob
compensators of `X` converge almost surely at each time of the dense set, and the limit is
`X t - E[X T - a | ℱ t]` for some integrable `a`. That limit only makes sense almost surely at each
fixed time. Under the usual conditions the closed martingale `E[X T - a | ℱ t]` has a modification
`M` with càdlàg paths. The process `X - M` is then right-continuous, so its paths, which are
nondecreasing along the dense set as limits of nondecreasing paths, are nondecreasing on the whole
interval `[r, T]`.

This writes `X` on `[r, T]` as the sum of a càdlàg martingale and of a process with nondecreasing
paths starting at `0`. It is the Doob–Meyer decomposition, except that the increasing part is not
shown to be predictable; without predictability the decomposition is not unique. The statement
keeps the approximation of `X - M` by the compensators along the grids, which are predictable
processes.

## Main results

* `TauCeti.IsClassDL.exists_isCadlag_martingale_ae_tendsto_gridPredictablePart`: the càdlàg
  martingale `M`, the monotonicity of `X - M`, and the convergence of convex combinations of the
  compensators along given grids to `X - M`.
* `TauCeti.IsClassDL.exists_isCadlag_martingale_monotoneOn_sub`: the resulting decomposition of `X`.

## References

* M. Beiglböck, W. Schachermayer, B. Veliyev, *A short proof of the Doob–Meyer theorem*,
  Stochastic Process. Appl. 122 (2012), 1204–1209.

## Provenance

The passage from the limit along a dense set of times to a càdlàg martingale and an increasing part
follows brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2025 Rémy Degenne: file
`BrownianMotion/StochasticIntegral/DoobMeyer.lean` by Rémy Degenne, with code by Yongxi Lin,
Francesco Chotuck and Raphael Coelho, declarations `martingale_martingalePartLim`,
`predictableConvexStep_ae_tendsto`, `predictablePartLim_monotoneOn_denseSet_ae` and
`predictablePartLim_monotone_ae`. The proofs are not copied. There the process is of class D on a
time set with a greatest element and the grids are the meshes of a dense set; here it is of class DL
and the grids are arbitrary.
-/

public section

open Convexity Filter MeasureTheory Set
open scoped Topology

namespace TauCeti.IsClassDL

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- At a time `t` which eventually belongs to the grids, forward convex combinations of the
compensators along the grids converge at `t` as soon as those of the discrete compensators converge
at the indices of `t`. -/
private theorem tendsto_sum_gridPredictablePart [PartialOrder ι] {ℱ : Filtration ι mΩ}
    {X : ι → Ω → ℝ} {η : ℕ → StdSimplex ℝ ℕ} (hη : ∀ n, ∀ m < n, (η n).weights m = 0)
    {g : ℕ → ℕ → ι} (hg : ∀ m, Monotone (g m)) {N j : ℕ → ℕ} {t : ι}
    (hj : ∀ᶠ m in atTop, j m ≤ N m ∧ g m (j m) = t) {ω : Ω} {y : ℝ}
    (h : Tendsto (fun n ↦ (η n).weights.sum fun m c ↦
      c • predictablePart (fun k ↦ X (g m k)) (ℱ.comp (hg m)) P (j m) ω) atTop (𝓝 y)) :
    Tendsto (fun n ↦ (η n).weights.sum fun m c ↦
      c • gridPredictablePart X ℱ P (g m) (N m) t ω) atTop (𝓝 y) := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hj
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop n₀] with n hn
  refine Finsupp.sum_congr fun m hm ↦ ?_
  have hnm : n ≤ m := not_lt.1 fun h ↦ Finsupp.mem_support_iff.1 hm (hη n m h)
  obtain ⟨hjN, hjt⟩ := hn₀ m (hn.trans hnm)
  rw [← (hg m).gridPredictablePart_apply_grid hjN, hjt]

variable [IsFiniteMeasure P]
  [LinearOrder ι] [Nonempty ι] [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
  {ℱ : Filtration ι mΩ} [ℱ.IsRightContinuous] [ℱ.IsComplete P] {X : ι → Ω → ℝ} {r T : ι}

/-- **Càdlàg martingale part of the limit of compensators along grids.** Under the usual conditions,
let `X` be a submartingale of class DL with almost surely right-continuous paths. Let `g m` be grids
from `r` to `T` which eventually contain each time in `[r, T]` of a countable dense set `D`, where
`D` contains the times of `[r, T)` isolated on the right. There are forward convex weights `η`,
`η n` vanishing below `n`, and a martingale `M` with càdlàg paths, such that

* `M t = M T` almost surely, for each `t ≥ T`;
* `M r = X r` almost surely, and almost every path of `X - M` is nondecreasing on `[r, T]`;
* the convex combinations with weights `η n` of the compensators of `X` along the grids converge
  almost surely to `X t - M t` at each time `t` which eventually belongs to the grids. -/
theorem exists_isCadlag_martingale_ae_tendsto_gridPredictablePart (hD : IsClassDL X ℱ P)
    (hX : Submartingale X ℱ P) (hXc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) {D : Set ι}
    (hDc : D.Countable) (hDd : Dense D) (hDi : ∀ t ∈ Ico r T, 𝓝[>] t = ⊥ → t ∈ D)
    {g : ℕ → ℕ → ι} (hg : ∀ m, Monotone (g m)) {N : ℕ → ℕ} (hg0 : ∀ m, g m 0 = r)
    (hgN : ∀ m, g m (N m) = T) (hgD : ∀ t ∈ D ∩ Icc r T, ∀ᶠ m in atTop, ∃ k ≤ N m, g m k = t) :
    ∃ η : ℕ → StdSimplex ℝ ℕ, (∀ n, ∀ m < n, (η n).weights m = 0) ∧
      ∃ M : ι → Ω → ℝ, Martingale M ℱ P ∧ (∀ ω, IsCadlag (M · ω)) ∧
        (∀ t, T ≤ t → M t =ᵐ[P] M T) ∧ M r =ᵐ[P] X r ∧
        (∀ᵐ ω ∂P, MonotoneOn (fun t ↦ X t ω - M t ω) (Icc r T)) ∧
        ∀ t, (∀ᶠ m in atTop, ∃ k ≤ N m, g m k = t) →
          ∀ᵐ ω ∂P, Tendsto (fun n ↦ (η n).weights.sum fun m c ↦
            c • gridPredictablePart X ℱ P (g m) (N m) t ω) atTop (𝓝 (X t ω - M t ω)) := by
  obtain ⟨η, hη, a, ha, hai, -, -, hlim⟩ :=
    hD.exists_stdSimplex_ae_tendsto_predictablePart hX hg hgN
  obtain ⟨M, hM, hMc, hMX⟩ := (martingale_condExp (X T - a) ℱ P).exists_isCadlag_modification
  have hconv (t : ι) (ht : ∀ᶠ m in atTop, ∃ k ≤ N m, g m k = t) :
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ (η n).weights.sum fun m c ↦
        c • gridPredictablePart X ℱ P (g m) (N m) t ω) atTop (𝓝 (X t ω - M t ω)) := by
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ht
    choose! j hj using hn₀
    have hj' := eventually_atTop.2 ⟨n₀, hj⟩
    filter_upwards [hlim t j hj', hMX t] with ω hω hMω
    rw [hMω]
    exact tendsto_sum_gridPredictablePart hη hg hj' hω
  refine ⟨η, hη, M, hM, hMc, fun t ht ↦ ?_, ?_, ?_, hconv⟩
  · -- after `T`, the martingale is closed by a variable known at time `T`
    have hXa : StronglyMeasurable[ℱ T] (X T - a) := (hX.stronglyAdapted T).sub ha
    have hXai : Integrable (X T - a) P := (hX.integrable T).sub hai
    refine (hMX t).trans (.trans ?_ (hMX T).symm)
    rw [condExp_of_stronglyMeasurable (ℱ.le t) (hXa.mono (ℱ.mono ht)) hXai,
      condExp_of_stronglyMeasurable (ℱ.le T) hXa hXai]
  · -- the compensators vanish at the beginning of the grids
    filter_upwards [hconv r (.of_forall fun m ↦ ⟨0, zero_le, hg0 m⟩)] with ω hω
    simp only [(hg _).gridPredictablePart_eq_zero_of_le (hg0 _).ge, Pi.zero_apply, smul_zero,
      Finsupp.sum_fun_zero] at hω
    exact (sub_eq_zero.1 (tendsto_nhds_unique hω tendsto_const_nhds)).symm
  · -- the limit is nondecreasing along `D`, and at all times by right-continuity
    have hDT : (insert T (D ∩ Icc r T)).Countable := (hDc.mono inter_subset_left).insert T
    have hconvD : ∀ᵐ ω ∂P, ∀ t ∈ insert T (D ∩ Icc r T), Tendsto (fun n ↦
        (η n).weights.sum fun m c ↦ c • gridPredictablePart X ℱ P (g m) (N m) t ω) atTop
        (𝓝 (X t ω - M t ω)) := by
      refine (ae_ball_iff hDT).2 fun t ht ↦ hconv t ?_
      rcases ht with rfl | ht
      exacts [.of_forall fun m ↦ ⟨N m, le_rfl, hgN m⟩, hgD t ht]
    filter_upwards [hXc, hconvD, ae_all_iff.2 fun m ↦ hX.monotone_gridPredictablePart (hg m) (N m)]
      with ω hXω hω hmono
    refine hDd.monotoneOn_Icc_of_continuousWithinAt_Ioi hDi
      (fun t _ ↦ (hXω t).sub ((hMc ω).isRightContinuous t)) fun s hs t ht hst ↦ ?_
    exact le_of_tendsto_of_tendsto' (hω s hs) (hω t ht) fun n ↦ Finset.sum_le_sum fun m _ ↦
      smul_le_smul_of_nonneg_left (hmono m hst) ((η n).nonneg m)

/-- **Càdlàg martingale plus nondecreasing process.** Under the usual conditions, let `X` be a
submartingale of class DL with almost surely right-continuous paths, and let `r ≤ T`. There is a
martingale `M` with càdlàg paths such that `M r = X r` almost surely and almost every path of
`X - M` is nondecreasing on `[r, T]`. The statement does not say that `X - M` is predictable, and
`M` is not unique. -/
theorem exists_isCadlag_martingale_monotoneOn_sub (hD : IsClassDL X ℱ P)
    (hX : Submartingale X ℱ P) (hXc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) (hrT : r ≤ T) :
    ∃ M : ι → Ω → ℝ, Martingale M ℱ P ∧ (∀ ω, IsCadlag (M · ω)) ∧ M r =ᵐ[P] X r ∧
      ∀ᵐ ω ∂P, MonotoneOn (fun t ↦ X t ω - M t ω) (Icc r T) := by
  obtain ⟨D, hDc, hDd, hDi⟩ :=
    TopologicalSpace.exists_countable_dense_forall_nhdsGT_eq_bot_mem ι
  obtain ⟨g, N, hg, hg0, hgN, hgD⟩ :=
    (hDc.mono inter_subset_left).exists_monotone_grid_exhaustion_of_subset_Icc hrT
      (inter_subset_right (s := D))
  obtain ⟨-, -, M, hM, hMc, -, hMr, hmono, -⟩ :=
    hD.exists_isCadlag_martingale_ae_tendsto_gridPredictablePart hX hXc hDc hDd
      (fun t _ ↦ hDi t) hg hg0 hgN fun t ht ↦ eventually_atTop.2 (hgD t ht)
  exact ⟨M, hM, hMc, hMr, hmono⟩

end TauCeti.IsClassDL
