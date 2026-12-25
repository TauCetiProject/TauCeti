/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.Martingale.DoobMeyer.Grid.Basic

import TauCeti.Probability.Martingale.DoobMeyer.Grid.Limit
import TauCeti.Probability.Martingale.Quasimartingale
import TauCeti.Probability.Martingale.RightLimit
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Topology.Order.LeftRight

/-!
# The càdlàg limit of the compensators along refining grids

Let the time set have a first time `⊥` and a last time `⊤`, and let `S` be a submartingale of class
D with right-continuous paths, for a filtration satisfying the usual conditions. Take finite grids
from `⊥` to `⊤` which eventually contain each time of a set `D`, dense and containing the times
isolated on the right. This file proves that there are a martingale `M` with càdlàg paths and
`M ⊥ = S ⊥`, such that `S - M` has nondecreasing paths, and convex combinations of the
compensators of `S` along the grids that converge to `S - M` almost surely, at all times of `D`.

The combinations are predictable processes with nondecreasing paths
(`TauCeti.isStronglyPredictable_sum_smul_gridPredictablePart` and
`MeasureTheory.Submartingale.monotone_sum_smul_gridPredictablePart`), and this is how `S - M` is
shown to be predictable in the existence proof of the Doob–Meyer decomposition. The convergence at
the times of `D` alone does not give predictability: at a jump time of `S - M` outside `D`, the
combinations need not converge to `S - M`.

## Main results

* `TauCeti.IsClassD.exists_isCadlag_martingale_ae_tendsto_gridPredictablePart`: the martingale `M`
  and the convergence of the compensators.

## References

* M. Beiglböck, W. Schachermayer, B. Veliyev, *A short proof of the Doob–Meyer theorem*,
  Stochastic Process. Appl. 122 (2012), 1204–1209.
-/

public section

open Convexity Filter MeasureTheory Set
open scoped Topology

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

namespace TauCeti

/-- Linear combinations of compensators along grids are strongly predictable. -/
theorem isStronglyPredictable_sum_smul_gridPredictablePart {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [LinearOrder ι] [OrderBot ι] {X : ι → Ω → E} {ℱ : Filtration ι mΩ}
    {g : ℕ → ℕ → ι} {N : ℕ → ℕ} (w : ℕ →₀ ℝ) :
    IsStronglyPredictable ℱ (w.sum fun m c ↦ c • gridPredictablePart X ℱ P (g m) (N m)) :=
  Finset.sum_induction _ (IsStronglyPredictable ℱ) (fun _ _ ↦ .add)
    (isStronglyPredictable_const ℱ 0)
    fun _ _ ↦ isStronglyPredictable_gridPredictablePart.const_smul _

end TauCeti

/-- For a submartingale, almost every path of a convex combination of compensators along grids is
nondecreasing. -/
theorem MeasureTheory.Submartingale.monotone_sum_smul_gridPredictablePart [Preorder ι]
    {X : ι → Ω → ℝ} {ℱ : Filtration ι mΩ} (hX : Submartingale X ℱ P) {g : ℕ → ℕ → ι}
    (hg : ∀ m, Monotone (g m)) (N : ℕ → ℕ) (w : StdSimplex ℝ ℕ) :
    ∀ᵐ ω ∂P, Monotone fun t ↦
      (w.weights.sum fun m c ↦ c • TauCeti.gridPredictablePart X ℱ P (g m) (N m)) t ω := by
  filter_upwards [ae_all_iff.2 fun m ↦ hX.monotone_gridPredictablePart (hg m) (N m)]
    with ω hω s t hst
  simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply]
  exact Finset.sum_le_sum fun m _ ↦ smul_le_smul_of_nonneg_left (hω m hst) (w.nonneg m)

namespace TauCeti

variable [LinearOrder ι] [BoundedOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  {ℱ : Filtration ι mΩ} {D : Set ι}

/-- On a time set with a first and a last time, real martingales have càdlàg modifications under the
usual conditions. -/
private theorem exists_isCadlag_martingale_ae_eq [IsFiniteMeasure P] [ℱ.IsRightContinuous]
    [ℱ.IsComplete P] {Y : ι → Ω → ℝ} (hY : Martingale Y ℱ P) (hDc : D.Countable) (hD : Dense D)
    (hDi : ∀ t, 𝓝[>] t = ⊥ → t ∈ D) :
    ∃ M : ι → Ω → ℝ, Martingale M ℱ P ∧ (∀ ω, IsCadlag (M · ω)) ∧ ∀ t, M t =ᵐ[P] Y t := by
  have hreg := hY.submartingale.ae_mem_regularitySet hDc (fun t _ ↦ bot_le (a := t)) ⊤
  have hfam := isRegularityFamily_regularitySet D Y
  refine hY.exists_isCadlag_ae_eq hDc hD hDi (hreg.mono fun ω hω t ↦ ?_)
    (hreg.mono fun ω hω t ↦ hfam.exists_tendsto_nhdsLT le_top hω)
  obtain rfl | ht := eq_top_or_lt_top t
  · exact ⟨0, by simp⟩
  · exact hfam.exists_tendsto_nhdsGT ht hω

/-- **Càdlàg limit of the compensators along refining grids.** Let the time set have a first and a
last time, and assume the usual conditions. Let `S` be a submartingale of class D with almost surely
right-continuous paths. Consider grids `g m 0 ≤ ⋯ ≤ g m (N m)` from `⊥` to `⊤` which eventually
contain each time of a dense set `D` containing the times isolated on the right. Then there are a
martingale `M` with càdlàg paths and convex weights `η n`, vanishing below `n`, such that

* `M ⊥ = S ⊥` almost surely, and almost every path of `S - M` is nondecreasing;
* almost surely, the convex combinations `∑ m, η n m • A^m` of the compensators `A^m` of `S` along
  the grids converge to `S - M` at all times of `D`. -/
theorem IsClassD.exists_isCadlag_martingale_ae_tendsto_gridPredictablePart [IsFiniteMeasure P]
    [ℱ.IsRightContinuous] [ℱ.IsComplete P] {S : ι → Ω → ℝ} (hSD : IsClassD S ℱ P)
    (hS : Submartingale S ℱ P) (hSc : ∀ᵐ ω ∂P, IsRightContinuous (S · ω)) {g : ℕ → ℕ → ι}
    (hg : ∀ m, Monotone (g m)) {N : ℕ → ℕ} (hg0 : ∀ m, g m 0 = ⊥) (hgN : ∀ m, g m (N m) = ⊤)
    (hD : Dense D) (hDi : ∀ t, 𝓝[>] t = ⊥ → t ∈ D)
    (hgD : ∀ t ∈ D, ∀ᶠ m in atTop, ∃ k ≤ N m, g m k = t) :
    ∃ (M : ι → Ω → ℝ) (η : ℕ → StdSimplex ℝ ℕ), Martingale M ℱ P ∧ (∀ ω, IsCadlag (M · ω)) ∧
      M ⊥ =ᵐ[P] S ⊥ ∧ (∀ᵐ ω ∂P, Monotone fun t ↦ S t ω - M t ω) ∧
      (∀ n, ∀ m < n, (η n).weights m = 0) ∧
      ∀ᵐ ω ∂P, ∀ t ∈ D, Tendsto (fun n ↦ ((η n).weights.sum fun m c ↦
        c • gridPredictablePart S ℱ P (g m) (N m)) t ω) atTop (𝓝 (S t ω - M t ω)) := by
  have hDc : D.Countable := (countable_range (Function.uncurry g)).mono fun t ht ↦ by
    obtain ⟨m, k, -, hk⟩ := (hgD t ht).exists
    exact ⟨(m, k), hk⟩
  obtain ⟨η, hη, a, -, -, -, -, hlim⟩ :=
    hSD.isClassDL.exists_stdSimplex_ae_tendsto_predictablePart hS hg hgN
  obtain ⟨M, hM, hMc, hMa⟩ :=
    exists_isCadlag_martingale_ae_eq (martingale_condExp (S ⊤ - a) ℱ P) hDc hD hDi
  -- at a time `t` in all grids but finitely many, the combinations converge to `S t - M t`
  have hlimM (t : ι) (ht : ∀ᶠ m in atTop, ∃ k ≤ N m, g m k = t) : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ ((η n).weights.sum fun m c ↦
        c • gridPredictablePart S ℱ P (g m) (N m)) t ω) atTop (𝓝 (S t ω - M t ω)) := by
    choose! j hj using fun m (h : ∃ k ≤ N m, g m k = t) ↦ h
    filter_upwards [hlim t j (ht.mono hj), hMa t] with ω hω hMω
    rw [hMω]
    refine hω.congr' ?_
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (ht.mono hj)
    filter_upwards [eventually_ge_atTop n₀] with n hn
    simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hnm : n ≤ m := not_lt.1 fun h ↦ Finsupp.mem_support_iff.1 hm (hη n m h)
    obtain ⟨hjN, hjt⟩ := hn₀ m (hn.trans hnm)
    rw [← (hg m).gridPredictablePart_apply_grid hjN, hjt]
  have hlimD := (ae_ball_iff hDc).2 fun t ht ↦ hlimM t (hgD t ht)
  refine ⟨M, η, hM, hMc, ?_, ?_, hη, hlimD⟩
  · filter_upwards [hlimM ⊥ (.of_forall fun m ↦ ⟨0, zero_le, hg0 m⟩)] with ω hω
    simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, gridPredictablePart_bot, Pi.zero_apply,
      smul_zero, Finset.sum_const_zero] at hω
    exact (sub_eq_zero.1 (tendsto_nhds_unique hω tendsto_const_nhds)).symm
  · filter_upwards [hlimD, hSc, ae_all_iff.2 fun n ↦
      hS.monotone_sum_smul_gridPredictablePart hg N (η n)] with ω hω hSω hmono
    exact hD.monotone_of_isRightContinuous hDi (hSω.sub (hMc ω).isRightContinuous)
      fun s hs t ht hst ↦ le_of_tendsto_of_tendsto' (hω s hs) (hω t ht) fun n ↦ hmono n hst

end TauCeti
