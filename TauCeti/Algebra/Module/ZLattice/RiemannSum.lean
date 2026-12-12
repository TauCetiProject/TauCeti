/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Algebra.Module.ZLattice.GaugeBasis
import TauCeti.MeasureTheory.Integral.Average.Lipschitz
import TauCeti.MeasureTheory.Integral.Tent
import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup

/-!
# Riemann sums over a translated lattice

Let `L` be a full lattice in a finite-dimensional real normed space `E` and `μ` a Haar measure on
`E`. For a Lipschitz function `f` of compact support, the sum of `f` over a translate `t + L` is
a Riemann sum for `∫ f ∂μ / covolume L μ`: if some fundamental domain `F` of `L` lies in the
closed ball of radius `h` about the origin, then

```text
|∑ ℓ ∈ L, f (t + ℓ) - ∫ f ∂μ / covolume L μ| ≤ c * h * #{ℓ ∈ L | t + ℓ ∈ cthickening h (support f)},
```

where `c` is a Lipschitz constant of `f`. The integral splits over the cells `t + ℓ + F`, and
the point `t + ℓ` is the sample of the cell `t + ℓ + F`. The cell lies in the closed ball of
radius `h` about its sample, but the sample need not lie in the cell, since `F` need not contain
`0`. So each value of `f` on the cell differs from the sample value `f (t + ℓ)` by at most
`c * h`, and the error of the cell, `f (t + ℓ)` minus the average of `f` over the cell, is at most
`c * h` in absolute value. That error vanishes if both the cell and its sample avoid the support
of `f`; if either of them meets the support, the sample lies in the closed `h`-thickening of the
support. So the error is counted by the points of `t + L` in that thickening. Apart from this
count, the bound sees `L` only through the radius `h`. The count is finite because a translate
of a discrete subgroup meets a bounded set in finitely many points
(`AddSubgroup.finite_setOf_add_mem`). The bound for one cell
is `LipschitzWith.abs_sub_setAverage_le`.

For a tent `x ↦ max (r - dist x y) 0`, the count of points of `t + L` within `h` of the ball of
radius `s` about `y`, multiplied by `r - (h + s)`, is in turn bounded by the sum of the tent over
`t + L`: within `h` of that ball the tent is at least `r - (h + s)`. This holds for any discrete
subgroup `L` of a proper metric additive group.

A fundamental domain of small radius exists as soon as `L` contains `n = dim E` linearly
independent vectors of norm at most `s`: by Cassels' lemma `ZLattice.exists_basis_gauge_le`,
`L` then has a `ℤ`-basis of vectors of norm at most `n * s`, whose parallelepiped lies in the
closed ball of radius `n ^ 2 * s`.

## Main results

* `ZLattice.abs_tsum_sub_integral_div_covolume_le`: the Riemann-sum estimate above.
* `ZLattice.exists_isAddFundamentalDomain_subset_closedBall`: a fundamental domain inside the
  closed ball of radius `n ^ 2 * s`, from `n` linearly independent lattice vectors of norm at
  most `s`.
* `AddSubgroup.mul_ncard_cthickening_ball_le_tsum`: for a discrete subgroup `L` of a proper
  metric additive group, the points of `t + L` within `h` of the ball of radius `s` about `y`,
  counted with weight `r - (h + s)`, are bounded by the sum over `t + L` of the tent of height `r`
  about `y`.

## References

* J. W. S. Cassels, *An Introduction to the Geometry of Numbers*, Springer, 1959, Chapter V.
* S. Lang, *Algebraic Number Theory*, Chapter VI.
* The estimate is the lattice form of the cell-by-cell bound
  `New.ZetaIntegral.norm_setIntegral_vadd_sub_adelicTent_le` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, file
  `src/Lib/ClassField/HeckeL/IdelicThetaSum.lean` (Apache 2.0; it descends from lsernau/grh-lean).
  This file is based on https://github.com/TauCetiProject/TauCeti/pull/47174 by Dharmavati213.
-/

public section

open MeasureTheory Metric Module Set Function Bornology
open scoped NNReal

namespace AddSubgroup

variable {E : Type*} [AddGroup E] [MetricSpace E] [IsTopologicalAddGroup E] [ProperSpace E]

/-- **Counting lattice points near a ball by a tent.** The points of a translate `t + L` of a
discrete subgroup within distance `h ≥ 0` of the open ball of radius `s` about `y` lie in the
closed ball of radius `h + s`, where the tent of height `r` about `y` is at least `r - (h + s)`.
So their number times `r - (h + s)` is at most the sum of that tent over `t + L`; this bounds the
error term of `ZLattice.abs_tsum_sub_integral_div_covolume_le` for a tent. -/
theorem mul_ncard_cthickening_ball_le_tsum (L : AddSubgroup E) [DiscreteTopology L] (y : E)
    {h : ℝ} (hh : 0 ≤ h) (s r : ℝ) (t : E) :
    (r - (h + s)) * {ℓ : L | t + (ℓ : E) ∈ cthickening h (ball y s)}.ncard ≤
      ∑' ℓ : L, max (r - dist (t + ℓ) y) 0 := by
  have hnonneg : 0 ≤ ∑' ℓ : L, max (r - dist (t + ℓ) y) 0 := tsum_nonneg fun _ ↦ le_max_right _ _
  -- For `s ≤ 0` the ball is empty, and so is its thickening.
  rcases le_or_gt s 0 with hs | hs
  · simp [ball_eq_empty.2 hs, hnonneg]
  have hsub : cthickening h (ball y s) ⊆ closedBall y (h + s) := by
    calc cthickening h (ball y s) ⊆ cthickening h (cthickening s {y}) := by
          rw [cthickening_singleton y hs.le]
          exact cthickening_subset_of_subset h ball_subset_closedBall
      _ ⊆ cthickening (h + s) {y} := cthickening_cthickening_subset hh hs.le _
      _ = closedBall y (h + s) := cthickening_singleton y (by linarith)
  set S := {ℓ : L | t + (ℓ : E) ∈ cthickening h (ball y s)}
  have hS : S.Finite :=
    (L.finite_setOf_add_mem isBounded_closedBall t).subset fun ℓ hℓ ↦ hsub hℓ
  -- The tent vanishes off the ball of radius `r`, which meets `t + L` in finitely many points.
  have hsum : Summable fun ℓ : L ↦ max (r - dist (t + ℓ) y) 0 :=
    summable_of_hasFiniteSupport <|
      (L.finite_setOf_add_mem (isBounded_ball (x := y) (r := r)) t).subset
        fun ℓ hℓ ↦ by rw [mem_ofPred_eq, ← TauCeti.support_max_sub_dist y r]; exact hℓ
  rw [ncard_eq_toFinset_card S hS, mul_comm, ← nsmul_eq_mul]
  exact (Finset.card_nsmul_le_sum _ _ _ fun ℓ hℓ ↦
      TauCeti.sub_le_max_sub_dist (mem_closedBall.1 (hsub (hS.mem_toFinset.1 hℓ))) r).trans
    (hsum.sum_le_tsum _ fun _ _ ↦ le_max_right _ _)

end AddSubgroup

namespace ZLattice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E]

/-- **A fundamental domain of small radius.** If a discrete subgroup `L` of `E` contains
`n = finrank ℝ E` linearly independent vectors of norm at most `s`, then some fundamental domain
of `L`, for any measure, lies in the closed ball of radius `n ^ 2 * s` about the origin. -/
theorem exists_isAddFundamentalDomain_subset_closedBall [OpensMeasurableSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] (μ : Measure E) {a : Fin (finrank ℝ E) → E}
    (haL : ∀ i, a i ∈ L) (ha : LinearIndependent ℝ a) {s : ℝ} (hs : ∀ i, ‖a i‖ ≤ s) :
    ∃ F : Set E, IsAddFundamentalDomain L F μ ∧ F ⊆ closedBall 0 (finrank ℝ E ^ 2 * s) := by
  -- The independent vectors span `E`, so `L` is a full lattice.
  have : IsZLattice ℝ L := ⟨eq_top_iff.2 <| (ha.span_eq_top_of_card_eq_finrank' (by simp)).ge.trans
    (Submodule.span_mono (Set.range_subset_iff.2 haL))⟩
  have hg (x : E) : gauge (closedBall (0 : E) 1) x = ‖x‖ := by
    rw [gauge_closedBall zero_le_one, div_one]
  obtain ⟨b, hb⟩ := exists_basis_gauge_le L (convex_closedBall 0 1)
    (fun x hx ↦ by simpa using hx) (absorbent_nhds_zero (closedBall_mem_nhds 0 one_pos)) rfl haL ha
  -- Cassels' bound `max ‖a j‖ ((∑ i ≤ j, ‖a i‖) / 2)` is at most `n * s`.
  have hbn (j : Fin (finrank ℝ E)) : ‖(b j : E)‖ ≤ finrank ℝ E * s := by
    have hs0 : 0 ≤ s := (norm_nonneg _).trans (hs j)
    have hn : (1 : ℝ) ≤ finrank ℝ E := by exact_mod_cast j.pos
    have hsum : ∑ i ∈ Finset.Iic j, ‖a i‖ ≤ finrank ℝ E * s := by
      calc ∑ i ∈ Finset.Iic j, ‖a i‖ ≤ ∑ _i ∈ Finset.Iic j, s := Finset.sum_le_sum fun i _ ↦ hs i
        _ ≤ ∑ _i : Fin (finrank ℝ E), s :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ hs0
        _ = finrank ℝ E * s := by simp
    have := hb j
    simp only [hg] at this
    refine this.trans (max_le ((hs j).trans (le_mul_of_one_le_left hs0 hn)) ?_)
    linarith [mul_nonneg (zero_le_one.trans hn) hs0]
  refine ⟨ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L), ZLattice.isAddFundamentalDomain b μ,
    fun x hx ↦ ?_⟩
  rw [mem_closedBall_zero_iff, ← ZSpan.fract_eq_self.2 hx]
  refine (ZSpan.norm_fract_le _ _).trans ?_
  calc ∑ j, ‖b.ofZLatticeBasis ℝ L j‖ ≤ ∑ _j : Fin (finrank ℝ E), finrank ℝ E * s :=
        Finset.sum_le_sum fun j _ ↦ by simpa using hbn j
    _ = finrank ℝ E ^ 2 * s := by simp; ring

variable [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Riemann sums over a translated lattice.** Let `L` be a full lattice in `E` with a
fundamental domain in the closed ball of radius `h`, and `f` a `c`-Lipschitz function of compact
support. Then the sum of `f` over the translate `t + L` differs from `∫ f ∂μ / covolume L μ` by at
most `c * h` times the number of points of `t + L` in the closed `h`-thickening of the support of
`f`. -/
theorem abs_tsum_sub_integral_div_covolume_le (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {F : Set E} (hF : IsAddFundamentalDomain L F μ) {h : ℝ}
    (hFh : F ⊆ closedBall 0 h) {c : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith c f)
    (hfs : HasCompactSupport f) (t : E) :
    |∑' ℓ : L, f (t + ℓ) - (∫ x, f x ∂μ) / covolume L μ| ≤
      c * h * {ℓ : L | t + (ℓ : E) ∈ cthickening h (support f)}.ncard := by
  set C := cthickening h (support f)
  set S := {ℓ : L | t + (ℓ : E) ∈ C}
  have hC : IsBounded C := (hfs.isCompact.isBounded.subset (subset_tsupport f)).cthickening
  -- Only finitely many points of `t + L` lie near the support of `f`; the discrete topology of
  -- `L` is that of `L.toAddSubgroup`, whose carrier type is `↥L`.
  have hS : S.Finite := L.toAddSubgroup.finite_setOf_add_mem hC t
  -- The action of `L` on `E` is that of the additive subgroup `L.toAddSubgroup`.
  have : MeasurableConstVAdd L E := (inferInstance : MeasurableConstVAdd L.toAddSubgroup E)
  have : VAddInvariantMeasure L E μ := (inferInstance : VAddInvariantMeasure L.toAddSubgroup E μ)
  have hFV : covolume L μ = μ.real F := covolume_eq_measure_fundamentalDomain L μ hF
  have hFfin : μ F < ⊤ := (isBounded_closedBall.subset hFh).measure_lt_top
  have hF0 : 0 < μ.real F := by
    rw [← hFV]
    exact covolume_pos L μ
  have hF0' : μ F ≠ 0 := fun h0 ↦ hF0.ne' (by rw [measureReal_def, h0, ENNReal.toReal_zero])
  -- A cell `t + ℓ + F` that meets the support of `f` has its sample `t + ℓ` in the thickening.
  have hcell (ℓ : L) (hℓ : ℓ ∉ hS.toFinset) (x : E) (hx : x ∈ F) : f (t + (ℓ + x)) = 0 := by
    by_contra hne
    refine hℓ (hS.mem_toFinset.2 (mem_cthickening_of_dist_le _ _ _ _ hne ?_))
    rw [← add_assoc, dist_comm, dist_eq_norm, add_sub_cancel_left]
    exact mem_closedBall_zero_iff.1 (hFh hx)
  have hsum : ∑' ℓ : L, f (t + ℓ) = ∑ ℓ ∈ hS.toFinset, f (t + ℓ) :=
    tsum_eq_sum fun ℓ hℓ ↦ by
      by_contra hne
      exact hℓ (hS.mem_toFinset.2 (self_subset_cthickening _ hne))
  -- Unfold the integral over the translates `t + ℓ + F` of the fundamental domain.
  have hint : Integrable (fun x ↦ f (t + x)) μ :=
    (hf.continuous.comp (continuous_const.add continuous_id)).integrable_of_hasCompactSupport
      (hfs.comp_homeomorph (Homeomorph.addLeft t))
  have hI : ∫ x, f x ∂μ = ∑ ℓ ∈ hS.toFinset, ∫ x in F, f (t + (ℓ + x)) ∂μ := by
    rw [← integral_add_left_eq_self f t, hF.integral_eq_tsum'' _ hint]
    exact tsum_eq_sum fun ℓ hℓ ↦ setIntegral_eq_zero_of_forall_eq_zero (hcell ℓ hℓ)
  rw [hsum, hI, hFV, Finset.sum_div, ← Finset.sum_sub_distrib,
    Set.ncard_eq_toFinset_card S hS, mul_comm (c * h : ℝ)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  -- The cell `t + ℓ + F` against its sample `t + ℓ`, through the translate `x ↦ f (t + ℓ + x)`.
  have hcellAvg := (hf.comp (isometry_add_left (t + (ℓ : E))).lipschitzWith).abs_sub_setAverage_le
    hF0' hFfin.ne (y := 0) hFh
  simpa only [comp_apply, add_zero, mul_one, add_assoc, setAverage_eq, smul_eq_mul,
    inv_mul_eq_div] using hcellAvg

end ZLattice
