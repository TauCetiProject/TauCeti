/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Probability.Martingale.Centering
public import TauCeti.Probability.Martingale.ClassD
public import TauCeti.Probability.Process.Filtration.Comp

import TauCeti.Analysis.Convex.ForwardCombination
import TauCeti.Data.Set.FiniteExhaustion
import TauCeti.MeasureTheory.Function.ConditionalExpectation.Komlos
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.DoobMeyer.Discrete
import TauCeti.Probability.Martingale.DoobMeyer.UniformIntegrable

/-!
# Limits of discrete compensators along grids

Sample a submartingale `X` of class DL along finite grids `g m 0 ≤ ⋯ ≤ g m (N m) = T`, and let
`A^m` be the Doob compensator of the `m`-th sampled process. The terminal values `A^m_{N m}` are
uniformly integrable, so the Komlós lemma gives forward convex combinations of them that converge
in `L¹` to a random variable `a`. This file shows that the same convex combinations of the
compensators converge almost surely at every time `t` which eventually belongs to the grids, and
identifies the limit as `X t - P[X T - a | ℱ t]`.

Along grids exhausting a countable set `D` of times, this decomposes `X` on `D` as the sum of the
closed martingale `t ↦ P[X T - a | ℱ t]` and of a process whose paths are almost surely
nondecreasing. In the existence proof of the Doob–Meyer decomposition this is the step that precedes
the regularization of the paths and the predictability of the increasing part. It needs no path
regularity and no condition on the filtration, and the times may form any nonempty linear order.

## Main results

* `TauCeti.IsClassDL.exists_stdSimplex_ae_tendsto_predictablePart`: convergence of forward convex
  combinations of the discrete compensators along grids.
* `TauCeti.IsClassDL.exists_ae_monotoneOn_sub_condExp`: on a countable set of times, a submartingale
  of class DL is the sum of a closed martingale and of a process with nondecreasing paths.

## References

* M. Beiglböck, W. Schachermayer, B. Veliyev, *A short proof of the Doob–Meyer theorem*,
  Stochastic Process. Appl. 122 (2012), 1204–1209.
-/

public section

open Convexity Filter MeasureTheory Set
open scoped Topology

namespace TauCeti.IsClassDL

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]

section Preorder

variable [Preorder ι] {ℱ : Filtration ι mΩ} {X : ι → Ω → ℝ} {T : ι}

/-- At the time `g j` of a grid ending at `g N = T`, the discrete compensator is the sampled process
minus the martingale closed by `X T` minus the terminal compensator. -/
private theorem predictablePart_comp_ae_eq (hX : Submartingale X ℱ P) {g : ℕ → ι} (hg : Monotone g)
    {N j : ℕ} (hgN : g N = T) (hj : j ≤ N) :
    predictablePart (fun k ↦ X (g k)) (ℱ.comp hg) P j =ᵐ[P]
      X (g j) - (P[X T | ℱ (g j)] -
        P[predictablePart (fun k ↦ X (g k)) (ℱ.comp hg) P N | ℱ (g j)]) := by
  have hXg : Submartingale (fun k ↦ X (g k)) (ℱ.comp hg) P := hX.comp hg
  have hM := (martingale_martingalePart hXg.stronglyAdapted hXg.integrable).condExp_ae_eq hj
  have hsub := condExp_sub (hXg.integrable N)
    (integrable_predictablePart (ℱ := ℱ.comp hg) hXg.integrable N) (ℱ.comp hg j)
  have hdec : X (g N) - predictablePart (fun k ↦ X (g k)) (ℱ.comp hg) P N =
      martingalePart (fun k ↦ X (g k)) (ℱ.comp hg) P N := by
    rw [predictablePart_eq_sub N, sub_sub_cancel]
  rw [hdec] at hsub
  simp only [hgN, Filtration.comp_apply] at hM hsub
  rw [predictablePart_eq_sub j]
  exact .sub .rfl (hM.symm.trans hsub)

/-- **Limit of discrete compensators.** Sample a submartingale `X` of class DL along grids `g m`
ending at `g m (N m) = T`. There are forward convex weights `η`, `η n` vanishing below `n`, and a
nonnegative integrable `a`, known at time `T`, such that the convex combinations
`∑ m, η n m • A^m` of the compensators `A^m` of the sampled processes

* converge to `a` in `L¹` at the ends of the grids;
* converge almost surely to `X t - P[X T - a | ℱ t]` at every time `t` which belongs to the grid
  `g m` for all large `m`, at an index `j m ≤ N m`. -/
theorem exists_stdSimplex_ae_tendsto_predictablePart [Nonempty ι] (hD : IsClassDL X ℱ P)
    (hX : Submartingale X ℱ P) {g : ℕ → ℕ → ι} (hg : ∀ m, Monotone (g m)) {N : ℕ → ℕ}
    (hgN : ∀ m, g m (N m) = T) :
    ∃ η : ℕ → StdSimplex ℝ ℕ, (∀ n, ∀ m < n, (η n).weights m = 0) ∧
      ∃ a : Ω → ℝ, StronglyMeasurable[ℱ T] a ∧ Integrable a P ∧ 0 ≤ᵐ[P] a ∧
        Tendsto (fun n ↦ eLpNorm (((η n).weights.sum fun m c ↦
          c • predictablePart (fun k ↦ X (g m k)) (ℱ.comp (hg m)) P (N m)) - a) 1 P)
          atTop (𝓝 0) ∧
        ∀ (t : ι) (j : ℕ → ℕ), (∀ᶠ m in atTop, j m ≤ N m ∧ g m (j m) = t) →
          ∀ᵐ ω ∂P, Tendsto (fun n ↦ (η n).weights.sum fun m c ↦
            c • predictablePart (fun k ↦ X (g m k)) (ℱ.comp (hg m)) P (j m) ω)
            atTop (𝓝 (X t ω - (P[X T - a | ℱ t]) ω)) := by
  set A : ℕ → ℕ → Ω → ℝ := fun m ↦ predictablePart (fun k ↦ X (g m k)) (ℱ.comp (hg m)) P
  have hXm (m : ℕ) : Submartingale (fun k ↦ X (g m k)) (ℱ.comp (hg m)) P := hX.comp (hg m)
  have hAi (m k : ℕ) : Integrable (A m k) P := integrable_predictablePart (hXm m).integrable k
  have hA_meas (m : ℕ) : StronglyMeasurable[ℱ T] (A m (N m)) := by
    have h := stronglyAdapted_predictablePart' (f := fun k ↦ X (g m k)) (ℱ := ℱ.comp (hg m))
      (μ := P) (N m)
    rwa [Filtration.stronglyMeasurable_comp_iff, hgN] at h
  have hA_nonneg (m : ℕ) : 0 ≤ᵐ[P] A m (N m) := (hXm m).predictablePart_nonneg.mono fun _ h ↦ h _
  obtain ⟨η, hη, b, hb, hbL, hbae⟩ :=
    (hD.uniformIntegrable_predictablePart hX T hg
      fun m ↦ (hgN m).le).exists_stdSimplex_forall_ae_tendsto_condExp
  -- the terminal compensators are known at time `T`, hence so is their limit
  have hbT : ∀ᵐ ω ∂P, Tendsto (fun n ↦ (η n).weights.sum fun m c ↦ c • A m (N m) ω) atTop
      (𝓝 ((P[b | ℱ T]) ω)) := by
    simpa only [A, condExp_of_stronglyMeasurable (ℱ.le T) (hA_meas _) (hAi _ _)] using hbae (ℱ T)
  have hab : P[b | ℱ T] =ᵐ[P] b := by
    filter_upwards [hbT, hbae mΩ, condExp_of_aestronglyMeasurable' le_rfl
      hb.aestronglyMeasurable hb] with ω hω hω' hbω
    simp only [A, condExp_of_stronglyMeasurable le_rfl ((hA_meas _).mono (ℱ.le T)) (hAi _ _),
      hbω] at hω'
    exact tendsto_nhds_unique hω hω'
  refine ⟨η, hη, P[b | ℱ T], stronglyMeasurable_condExp, integrable_condExp, ?_,
    hbL.congr fun n ↦ eLpNorm_congr_ae (.sub .rfl hab.symm), ?_⟩
  · filter_upwards [hbT, ae_all_iff.2 hA_nonneg] with ω hω hpos
    exact ge_of_tendsto' hω fun n ↦ Finset.sum_nonneg fun m _ ↦
      smul_nonneg ((η n).nonneg m) (hpos m)
  · intro t j hj
    have htT : t ≤ T := by
      obtain ⟨m, hm, rfl⟩ := hj.exists
      exact hgN m ▸ hg m hm
    -- on the grid, the compensator is the process minus a closed martingale
    have hAt (m : ℕ) (hm : j m ≤ N m ∧ g m (j m) = t) :
        A m (j m) =ᵐ[P] X t - (P[X T | ℱ t] - P[A m (N m) | ℱ t]) := by
      obtain ⟨hjm, rfl⟩ := hm
      exact predictablePart_comp_ae_eq hX (hg m) (hgN m) hjm
    filter_upwards [hbae (ℱ t), ae_all_iff.2 fun m ↦ eventually_imp_distrib_left.2 (hAt m),
      condExp_sub (hX.integrable T) (integrable_condExp (m := ℱ T) (f := b)) (ℱ t),
      condExp_congr_ae (m := ℱ t) hab] with ω hω hAω hsub htower
    rw [hsub, Pi.sub_apply, htower, ← sub_add]
    -- the closed martingales converge by the choice of `η`, the remainder is eventually constant
    have hrem : Tendsto (fun m ↦ A m (j m) ω - (P[A m (N m) | ℱ t]) ω) atTop
        (𝓝 (X t ω - (P[X T | ℱ t]) ω)) :=
      tendsto_const_nhds.congr' <| hj.mono fun m hm ↦ by
        simp only [hAω m hm, Pi.sub_apply]
        ring
    refine ((hrem.sum_weights_smul_of_forall_lt_eq_zero hη).add hω).congr fun n ↦ ?_
    simp only [Finsupp.sum, ← Finset.sum_add_distrib, ← smul_add, sub_add_cancel, A]

end Preorder

section LinearOrder

variable [LinearOrder ι]

/-- **Doob–Meyer decomposition along a countable set of times.** Let `X` be a submartingale of class
DL, `r ≤ T`, and let `D` be a countable set of times in `[r, T]`. There is a nonnegative integrable
`a`, known at time `T`, such that `X` is the sum of the closed martingale `t ↦ P[X T - a | ℱ t]`
and of a process which vanishes at time `r` and whose paths are almost surely nondecreasing on
`D`. -/
theorem exists_ae_monotoneOn_sub_condExp [Nonempty ι] {ℱ : Filtration ι mΩ} {X : ι → Ω → ℝ}
    (hD : IsClassDL X ℱ P) (hX : Submartingale X ℱ P) {r T : ι} (hrT : r ≤ T) {D : Set ι}
    (hDc : D.Countable) (hDT : D ⊆ Icc r T) :
    ∃ a : Ω → ℝ, StronglyMeasurable[ℱ T] a ∧ Integrable a P ∧ 0 ≤ᵐ[P] a ∧
      X r =ᵐ[P] P[X T - a | ℱ r] ∧
      ∀ᵐ ω ∂P, MonotoneOn (fun t ↦ X t ω - (P[X T - a | ℱ t]) ω) D := by
  obtain ⟨g, N, hg, hg0, hgN, hgD⟩ := hDc.exists_monotone_nat_of_subset_Icc hrT hDT
  obtain ⟨η, hη, a, ha, hai, ha0, -, hlim⟩ :=
    hD.exists_stdSimplex_ae_tendsto_predictablePart hX hg hgN
  -- `j t m` is an index of the time `t` in the `m`-th grid, if there is one
  have hj (t : ι) : ∃ j : ℕ → ℕ, ∀ m, (∃ k ≤ N m, g m k = t) → j m ≤ N m ∧ g m (j m) = t := by
    choose! j hj using fun m (h : ∃ k ≤ N m, g m k = t) ↦ h
    exact ⟨j, hj⟩
  choose j hj using hj
  have hjD : ∀ t ∈ D, ∀ᶠ m in atTop, j t m ≤ N m ∧ g m (j t m) = t :=
    fun t ht ↦ (eventually_atTop.2 (hgD t ht)).mono (hj t)
  refine ⟨a, ha, hai, ha0, ?_, ?_⟩
  · -- the discrete compensators vanish at the beginning of the grids
    filter_upwards [hlim r 0 (.of_forall fun m ↦ ⟨zero_le, hg0 m⟩)] with ω hω
    simp only [Pi.zero_apply, predictablePart_zero, smul_zero, Finsupp.sum_fun_zero] at hω
    exact sub_eq_zero.1 (tendsto_nhds_unique hω tendsto_const_nhds)
  · filter_upwards [(ae_ball_iff hDc).2 fun t ht ↦ hlim t (j t) (hjD t ht),
      ae_all_iff.2 fun m ↦ (hX.comp (hg m)).monotone_predictablePart] with ω hω hmono s hs t ht hst
    refine le_of_tendsto_of_tendsto (hω s hs) (hω t ht) ?_
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((hjD s hs).and (hjD t ht))
    filter_upwards [eventually_ge_atTop n₀] with n hn
    refine Finset.sum_le_sum fun m hm ↦ smul_le_smul_of_nonneg_left ?_ ((η n).nonneg m)
    have hnm : n ≤ m := not_lt.1 fun h ↦ Finsupp.mem_support_iff.1 hm (hη n m h)
    obtain ⟨⟨-, hs'⟩, -, ht'⟩ := hn₀ m (hn.trans hnm)
    refine hmono m ?_
    rcases hst.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact ((hg m).reflect_lt (by rwa [hs', ht'])).le

end LinearOrder

end TauCeti.IsClassDL
