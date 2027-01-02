/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Probability.Process.TimeMeasure
import Mathlib.Topology.Order.AtTopBotIxx
import TauCeti.Analysis.Normed.Module.FiniteSum
import TauCeti.Analysis.QuadraticSums.BoundedVariation
import TauCeti.Analysis.QuadraticSums.ItoFormula
import TauCeti.Order.Interval.Set.Subdivision
import TauCeti.Topology.Order.GridCell

/-!
# Pathwise Taylor sums along a path with an absolutely continuous part

Let `x = w + ∫ g` be the sum of a continuous path `w : ℝ≥0 → E` in a real Banach space and the time
integral of a function `g` integrable on every finite horizon, and let `f : E → G` be `C²`. This
file computes the limit of the second-order Taylor sums of `f` along `x` in which only the
increments `Δw` of `w` appear,

`∑ₘ (Df(x tₘ)(Δw) + 1/2 D²f(x tₘ)(Δw, Δw))`,

along grids of `[0, t]` whose mesh tends to zero and on which the sums of the `‖Δw‖ ^ 2` stay
bounded: it is `f (x t) - f (x 0) - ∫_(0,t] Df(x s)(g s) ds`
(`TauCeti.Probability.tendsto_sum_taylor_of_eq_add_integral`). No probability is involved. This is
Föllmer's expansion `IsCadlag.tendsto_sum_fderiv_add_fderiv_fderiv` along `x`: the time integral has
bounded variation, so it contributes only through the first-order term.

If `w = x₀ + ∑ i, β i • v i` is driven by finitely many real coordinates, the first-order and
second-order sums split into sums over the coordinates, and their limits determine `f (x t)`
(`TauCeti.Probability.apply_eq_add_integral_of_tendsto_sum`). This is the deterministic step in the
proof of Itô's formula for a process driven by several Brownian coordinates, with drift.

## References

* H. Föllmer, *Calcul d'Itô sans probabilités*, Séminaire de Probabilités XV, Lecture Notes in
  Mathematics 850, Springer, 1981, pp. 143–150.
-/

public section

open MeasureTheory Filter Set
open Finset hiding Iic mem_Iic
open scoped NNReal Topology

namespace TauCeti.Probability

variable {E G κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {f : E → G} {l : Filter κ} {N : κ → ℕ} {u : κ → ℕ → ℝ≥0} {t : ℝ≥0} {δ : κ → ℝ}

/-- **Cross terms.** Let `ψ` be a continuous family of bilinear maps. If, along grids of `[0, t]`,
the sums of the products of increment sizes of `w` and `A`, and those of the squared increment sizes
of `A`, tend to zero, then so do the sums of the second-order terms of `ψ` that involve an increment
of `A`. -/
private theorem tendsto_sum_cross_of_tendsto_sum_dist_mul_dist {ψ : ℝ≥0 → E →L[ℝ] E →L[ℝ] G}
    (hψ : Continuous ψ) {w A : ℝ≥0 → E}
    (hwA : Tendsto (fun k ↦ ∑ m ∈ range (N k), dist (w (u k (m + 1))) (w (u k m)) *
      dist (A (u k (m + 1))) (A (u k m))) l (𝓝 0))
    (hAA : Tendsto (fun k ↦ ∑ m ∈ range (N k), dist (A (u k (m + 1))) (A (u k m)) *
      dist (A (u k (m + 1))) (A (u k m))) l (𝓝 0))
    (hut : ∀ k i, i ≤ N k → u k i ∈ Iic t) :
    Tendsto (fun k ↦ ∑ m ∈ range (N k),
      (ψ (u k m) (w (u k (m + 1)) - w (u k m)) (A (u k (m + 1)) - A (u k m)) +
        ψ (u k m) (A (u k (m + 1)) - A (u k m)) (w (u k (m + 1)) - w (u k m)) +
        ψ (u k m) (A (u k (m + 1)) - A (u k m)) (A (u k (m + 1)) - A (u k m)))) l (𝓝 0) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := ψ) (s := Icc 0 t)
    hψ.continuousOn
  have hlim := ((hwA.const_mul 2).add hAA).const_mul M
  rw [mul_zero, add_zero, mul_zero] at hlim
  refine squeeze_zero_norm (fun k ↦ ?_) hlim
  rw [mul_sum, ← sum_add_distrib, mul_sum]
  refine norm_sum_le_of_le _ fun m hm ↦ ?_
  have hb (a b : E) : ‖ψ (u k m) a b‖ ≤ M * ‖a‖ * ‖b‖ :=
    ((ψ (u k m)).le_opNorm₂ a b).trans
      (by gcongr; exact hM _ ⟨zero_le, hut k m (Finset.mem_range.1 hm).le⟩)
  simp only [dist_eq_norm]
  refine (norm_add₃_le.trans (add_le_add_three (hb _ _) (hb _ _) (hb _ _))).trans_eq ?_
  ring

/-- **Pathwise Taylor sums.** Let `x = w + ∫ g` be the sum of a continuous path `w` and the time
integral of a function `g` integrable on every finite horizon, and let `f` be `C²`. Along grids
of `[0, t]` whose mesh tends to zero and on which the sums of the `‖Δw‖ ^ 2` stay bounded, the
Taylor sums `∑ₘ (Df(x tₘ)(Δw) + 1/2 D²f(x tₘ)(Δw, Δw))` over the increments of `w` converge to
`f (x t) - f (x 0) - ∫_(0,t] Df(x s)(g s) ds`. -/
theorem tendsto_sum_taylor_of_eq_add_integral [CompleteSpace E] [CompleteSpace G]
    (hf : ContDiff ℝ 2 f) {w x g : ℝ≥0 → E}
    (hw : Continuous w) (hg : ∀ T, Integrable g (timeMeasure T))
    (hx : ∀ s, x s = w s + ∫ r, g r ∂timeMeasure s)
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) (hu0 : ∀ k, u k 0 = 0) (huN : ∀ k, u k (N k) = t)
    (hmesh : ∀ k m, m < N k → (u k (m + 1) : ℝ) - u k m ≤ δ k) (hδ : Tendsto δ l (𝓝 0))
    {C : ℝ} (hC : ∀ᶠ k in l, ∑ m ∈ range (N k), ‖w (u k (m + 1)) - w (u k m)‖ ^ 2 ≤ C) :
    Tendsto (fun k ↦ ∑ m ∈ range (N k),
      (fderiv ℝ f (x (u k m)) (w (u k (m + 1)) - w (u k m)) +
        (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ f) (x (u k m)) (w (u k (m + 1)) - w (u k m))
          (w (u k (m + 1)) - w (u k m)))) l
      (𝓝 (f (x t) - f (x 0) - ∫ s, fderiv ℝ f (x s) (g s) ∂timeMeasure t)) := by
  set A := fun s ↦ ∫ r, g r ∂timeMeasure s
  have hA : Continuous A := continuous_integral_timeMeasure hg
  have hxc : Continuous x := (hw.add hA).congr fun s ↦ (hx s).symm
  have hΔx (k : κ) (m : ℕ) : x (u k (m + 1)) - x (u k m) =
      (w (u k (m + 1)) - w (u k m)) + (A (u k (m + 1)) - A (u k m)) := by
    rw [hx, hx, add_sub_add_comm]
  have hcell {k : κ} {m : ℕ} (hm : m < N k) : u k m ≤ u k (m + 1) :=
    hu k (mem_Iic.2 hm.le) (mem_Iic.2 hm) m.le_succ
  have hdist (k : κ) (m : ℕ) (hm : m < N k) : dist (u k (m + 1)) (u k m) ≤ δ k := by
    rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 (hcell hm)))]
    exact hmesh k m hm
  have hut (k : κ) (i : ℕ) (hi : i ≤ N k) : u k i ∈ Iic t :=
    ((hu k).mem_Icc_of_map_zero_of_map_last (hu0 k) (huN k) hi).2
  -- Increments of the time integral are negligible against those of a continuous path.
  have hmixed {y : ℝ≥0 → E} (hy : Continuous y) :=
    ((isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0 : ℝ≥0) t)
      hy.continuousOn).mono fun _ hs ↦ ⟨zero_le, hs⟩
        ).tendsto_sum_dist_mul_dist_of_boundedVariationOn
      (boundedVariationOn_integral_timeMeasure (hg t)) hu hut hdist hδ
  -- The sums of the squared increments of `x` stay bounded.
  have hCx : ∀ᶠ k in l, ∑ m ∈ range (N k), ‖x (u k (m + 1)) - x (u k m)‖ ^ 2 ≤
      2 * C + 2 * 1 := by
    filter_upwards [hC, (hmixed hA).eventually_le_const one_pos] with k hk hAk
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hk zero_le_two)
      (mul_le_mul_of_nonneg_left hAk zero_le_two))
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun m _ ↦ ?_
    rw [hΔx, dist_eq_norm, ← sq, ← mul_add]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans add_sq_le
  -- Föllmer's pathwise Taylor expansion along the continuous path `x`.
  have hT := hxc.isCadlag.tendsto_sum_fderiv_add_fderiv_fderiv (f' := x)
    (fun s _ ↦ ((hxc.tendsto s).mono_left nhdsWithin_le_nhds).comp (map_coe_Iio_atTop s).le) hf
    hu hu0 huN (fun s hs U hU ↦ TauCeti.eventually_exists_mem_of_dist_le hu hu0 huN
      (fun k i hi ↦ (dist_comm _ _).trans_le (hdist k i hi)) hδ hs hU) hCx
  simp only [sub_self, map_zero, smul_zero, tsum_zero, sub_zero] at hT
  -- The first-order drift terms and the cross terms.
  have hD := tendsto_sum_clm_apply_integral_timeMeasure_sub
    ((hf.continuous_fderiv two_ne_zero).comp hxc).continuousOn (hg t) hu0 huN
    (fun k m hm ↦ left_mem_Icc.2 (hcell hm)) hmesh hδ
  have hX := tendsto_sum_cross_of_tendsto_sum_dist_mul_dist
    (((hf.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero).comp hxc)
    (hmixed hw) (hmixed hA) hut
  have h := (hT.sub hD).sub (hX.const_smul (2⁻¹ : ℝ))
  rw [smul_zero, sub_zero] at h
  refine h.congr fun k ↦ ?_
  rw [smul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun m _ ↦ ?_
  simp only [Function.comp_apply, hΔx, map_add, add_apply, smul_add]
  abel

/-- The first and second-order Taylor terms of a linear combination `∑ i, c i • v i`, expanded in
the directions `v i`. -/
private theorem apply_sum_smul_add_apply_sum_smul {ι : Type*} [Fintype ι] {v : ι → E}
    (D : E →L[ℝ] G) (H : E →L[ℝ] E →L[ℝ] G) (c : ι → ℝ) :
    D (∑ i, c i • v i) + (2⁻¹ : ℝ) • H (∑ i, c i • v i) (∑ i, c i • v i) =
      ∑ i, c i • D (v i) + (2⁻¹ : ℝ) • ∑ i, ∑ j, (c i * c j) • H (v i) (v j) := by
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_sum, mul_smul]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by rw [smul_comm (c j)]

/-- **Pathwise identification of the limits.** Let `x = x₀ + ∑ i, β i • v i + ∫ g` for continuous
coordinates `β i` and a function `g` integrable on every finite horizon, and let `f` be `C²`. If,
along grids of `[0, t]` whose mesh tends to zero, the first-order sums
`∑ i, ∑ₘ Δβ i • Df(x tₘ)(v i)` converge to `a`, the second-order sums
`∑ i, ∑ j, ∑ₘ (Δβ i Δβ j) • D²f(x tₘ)(v i, v j)` converge to `c`, and the quadratic sums
`∑ i, ∑ₘ (Δβ i) ^ 2` converge, then
`f (x t) = f (x 0) + a + (∫_(0,t] Df(x s)(g s) ds + 1/2 c)`. -/
theorem apply_eq_add_integral_of_tendsto_sum [CompleteSpace E] [CompleteSpace G] [l.NeBot]
    {ι : Type*} [Fintype ι] {v : ι → E} (hf : ContDiff ℝ 2 f) {β : ι → ℝ≥0 → ℝ}
    (hβ : ∀ i, Continuous (β i)) {g : ℝ≥0 → E} (hg : ∀ T, Integrable g (timeMeasure T))
    {x : ℝ≥0 → E} {x₀ : E} (hx : ∀ s, x s = x₀ + ∑ i, β i s • v i + ∫ r, g r ∂timeMeasure s)
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) (hu0 : ∀ k, u k 0 = 0) (huN : ∀ k, u k (N k) = t)
    (hmesh : ∀ k m, m < N k → (u k (m + 1) : ℝ) - u k m ≤ δ k) (hδ : Tendsto δ l (𝓝 0))
    {a c : G} {q : ℝ}
    (ha : Tendsto (fun k ↦ ∑ i, ∑ m ∈ range (N k),
      (β i (u k (m + 1)) - β i (u k m)) • fderiv ℝ f (x (u k m)) (v i)) l (𝓝 a))
    (hc : Tendsto (fun k ↦ ∑ i, ∑ j, ∑ m ∈ range (N k),
      ((β i (u k (m + 1)) - β i (u k m)) * (β j (u k (m + 1)) - β j (u k m))) •
        fderiv ℝ (fderiv ℝ f) (x (u k m)) (v i) (v j)) l (𝓝 c))
    (hq : Tendsto (fun k ↦ ∑ i, ∑ m ∈ range (N k), (β i (u k (m + 1)) - β i (u k m)) ^ 2) l
      (𝓝 q)) :
    f (x t) = f (x 0) + a +
      ((∫ s, fderiv ℝ f (x s) (g s) ∂timeMeasure t) + (2⁻¹ : ℝ) • c) := by
  -- The continuous part `w` of `x` and the bound on its quadratic sums.
  let w (s : ℝ≥0) : E := x₀ + ∑ i, β i s • v i
  have hw : Continuous w :=
    continuous_const.add (continuous_finsetSum _ fun i _ ↦ (hβ i).smul continuous_const)
  have hΔw (s s' : ℝ≥0) : w s' - w s = ∑ i, (β i s' - β i s) • v i := by
    simp only [w, add_sub_add_left_eq_sub, ← sum_sub_distrib, sub_smul]
  have hC : ∀ᶠ k in l, ∑ m ∈ range (N k), ‖w (u k (m + 1)) - w (u k m)‖ ^ 2 ≤
      (q + 1) * ∑ i, ‖v i‖ ^ 2 := by
    filter_upwards [hq.eventually_le_const (lt_add_one q)] with k hk
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hk (by positivity))
    rw [sum_comm, sum_mul]
    refine sum_le_sum fun m _ ↦ ?_
    simpa only [hΔw, Real.norm_eq_abs, sq_abs] using TauCeti.norm_sum_smul_sq_le Finset.univ
      (fun i ↦ β i (u k (m + 1)) - β i (u k m)) v
  have hlim := tendsto_nhds_unique
    (tendsto_sum_taylor_of_eq_add_integral hf hw hg hx hu hu0 huN hmesh hδ hC)
    ((ha.add (hc.const_smul (2⁻¹ : ℝ))).congr fun k ↦ ?_)
  · rw [sub_sub, sub_eq_iff_eq_add] at hlim
    rw [hlim]
    abel
  · simp only [hΔw, apply_sum_smul_add_apply_sum_smul]
    rw [sum_add_distrib, ← smul_sum, sum_comm (s := range (N k))]
    congr 2
    rw [sum_comm (s := range (N k))]
    exact sum_congr rfl fun _ _ ↦ sum_comm

end TauCeti.Probability
