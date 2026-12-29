/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.MongeAmpere.Basic
public import Mathlib.Topology.MetricSpace.Holder
import TauCeti.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.Function.Topology
import TauCeti.Topology.MetricSpace.Holder

/-!
# Uniform Hölder estimates from the Aleksandrov maximum principle

Let `u` be convex on a bounded subset `Ω` of a real inner product space of finite dimension `n ≥ 1`,
continuous on the closure and zero on the frontier. The Aleksandrov maximum principle
(`TauCeti.ofReal_neg_pow_mul_addHaar_ball_le_mul_mongeAmpereMeasure`) bounds `-u` by a multiple of
the power `1 / n` of the distance to the complement of `Ω`. The constant depends only on `n`, on the
reference measure and on upper bounds for the diameter of `Ω` and for the Monge–Ampère mass
`MA_u(Ω)`, so the estimate is uniform over all such sets and functions
(`MeasureTheory.Measure.exists_forall_neg_le_mul_infDist_compl_rpow_of_mongeAmpereMeasure_le`).

By convexity a modulus of continuity at the frontier is a global one
(`ConvexOn.exists_infDist_compl_le_abs_indicator_sub_le`). The extensions of these functions by zero
are therefore Hölder continuous on the whole space, with exponent `1 / n` and a common constant
(`MeasureTheory.Measure.exists_forall_holderWith_indicator_of_mongeAmpereMeasure_le`). For the
Dirichlet problem, the first estimate controls the boundary values of limits of solutions. By the
second, a family of solutions with zero boundary values, extended by zero, is relatively compact for
uniform convergence on the whole space as soon as the sets `Ω` lie in a common bounded set, with a
common bound on the masses.

The set `Ω` need not be open: the Monge–Ampère measure only sees the interior
(`MeasureTheory.Measure.mongeAmpereMeasure_ite_interior`).

## References

* C. E. Gutiérrez, *The Monge–Ampère Equation*, 2nd ed., Progress in Nonlinear Differential
  Equations and Their Applications 89, Birkhäuser, 2016, §1.4.
* G. De Philippis, A. Figalli, *The Monge–Ampère equation and its link to optimal transportation*,
  arXiv:1310.6167v1, Theorem 2.6.
-/

public section

open MeasureTheory Metric Module Set
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Aleksandrov's estimate at the frontier, with a uniform constant.** Let `n ≥ 1` be the
dimension. For every `D` and every finite `m` there is a constant `C` such that
`-u x ≤ C * dist(x, Ωᶜ) ^ (1 / n)` on the closure of `Ω`, for every bounded `Ω` of diameter at most
`D` and every `u` convex on `Ω`, continuous on the closure and nonnegative on the frontier, with
Monge–Ampère mass `MA_u(Ω) ≤ m`. -/
theorem exists_forall_neg_le_mul_infDist_compl_rpow_of_mongeAmpereMeasure_le
    [Nontrivial E] (D : ℝ) {m : ℝ≥0∞} (hm : m ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (Ω : Set E) [DecidablePred (· ∈ Ω)] (u : E → ℝ), Bornology.IsBounded Ω →
      diam Ω ≤ D → ConvexOn ℝ Ω u → ContinuousOn u (closure Ω) → (∀ z ∈ frontier Ω, 0 ≤ u z) →
      mongeAmpereMeasure μ (fun x => if x ∈ Ω then (u x : EReal) else ⊤) Ω ≤ m →
      ∀ x ∈ closure Ω, -u x ≤ C * infDist x Ωᶜ ^ (finrank ℝ E : ℝ)⁻¹ := by
  classical
  set n := finrank ℝ E
  set β := μ (ball (0 : E) 1)
  have hβ : β ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hβ' : β ≠ ∞ := measure_ball_ne_top
  obtain ⟨A, hA⟩ := ENNReal.canLift.prf (2 ^ (n + 1) * ENNReal.ofReal (D ^ (n - 1)) * m / β)
    (ENNReal.div_ne_top (by finiteness) hβ)
  refine ⟨A ^ (n : ℝ)⁻¹, fun Ω _ u hb hD hu huc hu0 hum x hx => ?_⟩
  have hd : 0 ≤ infDist x Ωᶜ := infDist_nonneg
  rcases le_or_gt 0 (u x) with hux | hux
  · exact (neg_nonpos.2 hux).trans (by positivity)
  have hxΩ : x ∈ interior Ω := by_contra fun h => hux.not_ge (hu0 x ⟨hx, h⟩)
  -- Apply the maximum principle on the interior of `Ω`, whose complement is the closure of `Ωᶜ`.
  have key := ofReal_neg_pow_mul_addHaar_ball_le_mul_mongeAmpereMeasure μ isOpen_interior
    (hb.subset interior_subset) (hu.subset interior_subset hu.1.interior)
    (huc.mono (closure_mono interior_subset)) (fun z hz => hu0 z (frontier_interior_subset hz)) hxΩ
  rw [μ.mongeAmpereMeasure_ite_interior hu, ← closure_compl, infDist_closure] at key
  have hA' : (-u x) ^ n ≤ A * infDist x Ωᶜ := by
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_
    rw [ENNReal.ofReal_pow (neg_pos.2 hux).le, ENNReal.ofReal_mul A.coe_nonneg,
      ENNReal.ofReal_coe_nnreal, hA, ← ENNReal.mul_div_right_comm,
      ENNReal.le_div_iff_mul_le (.inl hβ) (.inl hβ')]
    refine key.trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ← mul_assoc, mul_right_comm]
    gcongr
    · exact (diam_mono interior_subset hb).trans hD
    · exact (measure_mono interior_subset).trans hum
  rw [NNReal.coe_rpow, ← Real.mul_rpow A.coe_nonneg hd]
  exact (Real.le_rpow_inv_iff_of_pos (neg_pos.2 hux).le (by positivity)
    (Nat.cast_pos.2 finrank_pos)).2 (by rwa [Real.rpow_natCast])

/-- **Aleksandrov's Hölder estimate, with a uniform constant.** Let `n` be the dimension. For
every `D` and every finite `m` there is a constant `C` such that the extension by zero of `u` is
Hölder continuous on the whole space, with exponent `1 / n` and constant `C`, for every bounded `Ω`
of diameter at most `D` and every `u` convex on `Ω`, continuous on the closure and zero on the
frontier, with Monge–Ampère mass `MA_u(Ω) ≤ m`. -/
theorem exists_forall_holderWith_indicator_of_mongeAmpereMeasure_le
    (D : ℝ) {m : ℝ≥0∞} (hm : m ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (Ω : Set E) [DecidablePred (· ∈ Ω)] (u : E → ℝ), Bornology.IsBounded Ω →
      diam Ω ≤ D → ConvexOn ℝ Ω u → ContinuousOn u (closure Ω) → (∀ z ∈ frontier Ω, u z = 0) →
      mongeAmpereMeasure μ (fun x => if x ∈ Ω then (u x : EReal) else ⊤) Ω ≤ m →
      HolderWith C (finrank ℝ E : ℝ≥0)⁻¹ (Ω.indicator u) := by
  rcases subsingleton_or_nontrivial E with _ | _
  · exact ⟨0, fun Ω _ u _ _ _ _ _ _ => holderOnWith_univ.1 (subsingleton_univ.holderOnWith _ _ _)⟩
  obtain ⟨C, hC⟩ := μ.exists_forall_neg_le_mul_infDist_compl_rpow_of_mongeAmpereMeasure_le D hm
  refine ⟨C, fun Ω _ u hb hD hu huc hu0 hum =>
    holderOnWith_univ.1 (.of_dist_le fun x _ y _ => ?_)⟩
  obtain ⟨z, hz, hle⟩ :=
    (hu.closure_of_continuousOn huc).exists_infDist_compl_le_abs_indicator_sub_le hb hu0 x y
  refine (Real.dist_eq _ _).trans_le (hle.trans ?_)
  by_cases hzΩ : z ∈ Ω
  · rw [indicator_of_mem hzΩ]
    refine (hC Ω u hb hD hu huc (fun z hz => (hu0 z hz).ge) hum z (subset_closure hzΩ)).trans ?_
    push_cast
    gcongr
    exact infDist_nonneg
  · rw [indicator_of_notMem hzΩ, neg_zero]
    positivity

end MeasureTheory.Measure
