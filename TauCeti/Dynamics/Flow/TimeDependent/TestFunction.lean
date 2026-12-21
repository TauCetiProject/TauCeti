/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.MetricSpace.Thickening
public import TauCeti.Dynamics.Flow.TimeDependent
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Dynamics.Flow.Interval
import TauCeti.Dynamics.Flow.Variational

/-!
# Test functions transported by a time-dependent flow

Let `Y t T` be the two-time flow of a globally Lipschitz field `W` (`TauCeti.timeDependentFlow`),
which carries a point at time `t` to its position at time `T`. For a test function `ζ` on space,
`G (t, x) = ζ (Y t T x)` is constant along the trajectories of `W`, so it solves the transport
equation `∂ₜG + ⟪W, ∇G⟫ = 0` (`TauCeti.fderiv_comp_timeDependentFlow_apply_eq_zero`). This is the
test function of the duality method for continuity equations. The file records its smoothness, its
transport equation, a bound on its spatial derivative, and where it vanishes.

## Main declarations

* `TauCeti.contDiff_comp_timeDependentFlow`: `G` is smooth when `W` and `ζ` are.
* `TauCeti.fderiv_comp_timeDependentFlow_apply_eq_zero`: `G` solves the transport equation.
* `TauCeti.norm_fderiv_comp_timeDependentFlow_apply_le`: the spatial derivative of `G` is at most
  `Lζ exp (L (T - t))` for `t ≤ T`.
* `TauCeti.comp_timeDependentFlow_eq_zero_of_notMem_cthickening` and
  `TauCeti.fderiv_comp_timeDependentFlow_eq_zero_of_notMem_cthickening`: `G` and its derivative
  vanish off a thickening of `tsupport ζ`.
-/

public section

open ContinuousLinearMap Function Metric Real Set
open scoped NNReal Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {W : ℝ → E → E} {K : ℝ≥0} (hW : LipschitzWith K (timeDependentSuspension W)) {ζ : E → ℝ}
  (T : ℝ)

/-- The test function `(t, x) ↦ ζ (Y t T x)` transported by a smooth flow is smooth. -/
theorem contDiff_comp_timeDependentFlow (hWs : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × E ↦ W p.1 p.2)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) :
    ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × E ↦ ζ (timeDependentFlow W hW p.1 T p.2) := by
  refine contDiff_infty.2 fun n ↦ ?_
  have h := contDiff_succ_timeDependentFlow hW n (hWs.of_le (by exact_mod_cast le_top))
  have h2 : ContDiff ℝ (n + 1) fun p : ℝ × E ↦ timeDependentFlow W hW p.1 T p.2 :=
    h.comp (by fun_prop : ContDiff ℝ (n + 1) fun p : ℝ × E ↦ ((p.1, T), p.2))
  exact ((hζ.of_le (by exact_mod_cast le_top)).comp h2).of_le (by exact_mod_cast Nat.le_succ n)

/-- **The transported test function solves the transport equation**: `∂ₜG + ⟪W, ∇G⟫ = 0` for
`G (t, x) = ζ (Y t T x)`. -/
theorem fderiv_comp_timeDependentFlow_apply_eq_zero
    (hWs : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × E ↦ W p.1 p.2) (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (t : ℝ)
    (x : E) :
    fderiv ℝ (fun p : ℝ × E ↦ ζ (timeDependentFlow W hW p.1 T p.2)) (t, x) (1, W t x) = 0 := by
  set G := fun p : ℝ × E ↦ ζ (timeDependentFlow W hW p.1 T p.2)
  have hG : Differentiable ℝ G :=
    (contDiff_comp_timeDependentFlow hW T hWs hζ).differentiable (by simp)
  have hγ : HasDerivAt (fun s ↦ (s, timeDependentFlow W hW t s x)) ((1 : ℝ), W t x) t := by
    simpa [timeDependentFlow_self] using
      (hasDerivAt_id t).prodMk (hasDerivAt_timeDependentFlow W hW t t x)
  have hcomp := (hG (t, timeDependentFlow W hW t t x)).hasFDerivAt.comp_hasDerivAt t hγ
  have hconst : (G ∘ fun s ↦ (s, timeDependentFlow W hW t s x)) =
      fun _ ↦ ζ (timeDependentFlow W hW t T x) := by
    ext s; simp [G, timeDependentFlow_trans]
  rw [hconst, timeDependentFlow_self] at hcomp
  exact ((hasDerivAt_const t _).unique hcomp).symm

/-- **The spatial derivative of the transported test function.** If `ζ` is `Lζ`-Lipschitz and every
`W s` is `L`-Lipschitz, then for `t ≤ T` the derivative of `G (t, x) = ζ (Y t T x)` in a spatial
direction `h` is at most `Lζ exp (L (T - t)) ‖h‖`. -/
theorem norm_fderiv_comp_timeDependentFlow_apply_le
    (hWs : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × E ↦ W p.1 p.2) (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    {Lζ L : ℝ≥0} (hζL : LipschitzWith Lζ ζ)
    (hL : ∀ s, LipschitzWith L (W s)) {t : ℝ} (htT : t ≤ T) (x h : E) :
    ‖fderiv ℝ (fun p : ℝ × E ↦ ζ (timeDependentFlow W hW p.1 T p.2)) (t, x) (0, h)‖ ≤
      Lζ * Real.exp (L * (T - t)) * ‖h‖ := by
  set G := fun p : ℝ × E ↦ ζ (timeDependentFlow W hW p.1 T p.2)
  have hG : Differentiable ℝ G :=
    (contDiff_comp_timeDependentFlow hW T hWs hζ).differentiable (by simp)
  have hpart : fderiv ℝ G (t, x) (0, h) = fderiv ℝ (fun y ↦ G (t, y)) x h := by
    have hd : HasFDerivAt (fun y ↦ G (t, y))
        ((fderiv ℝ G (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x :=
      (hG (t, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
    rw [hd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  have hY : LipschitzWith (Real.exp (L * (T - t))).toNNReal (timeDependentFlow W hW t T) :=
    (isFlowOn_timeDependentFlow hW (a := t) (b := T)).lipschitzWith (fun s _ ↦ hL s)
      ⟨htT, le_rfl⟩
  have hGL : LipschitzWith (Lζ * (Real.exp (L * (T - t))).toNNReal) fun y ↦ G (t, y) :=
    hζL.comp hY
  rw [hpart]
  refine (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  refine (norm_fderiv_le_of_lipschitz ℝ hGL).trans_eq ?_
  rw [NNReal.coe_mul, Real.coe_toNNReal _ (Real.exp_nonneg _)]

/-- The transported test function vanishes off the image of `tsupport ζ` under the flow back from
time `T`. -/
theorem comp_timeDependentFlow_eq_zero {S : Set ℝ} {t : ℝ} (ht : t ∈ S) {x : E}
    (hx : x ∉ (fun q : ℝ × E ↦ timeDependentFlow W hW T q.1 q.2) '' (S ×ˢ tsupport ζ)) :
    ζ (timeDependentFlow W hW t T x) = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ hx ⟨(t, timeDependentFlow W hW t T x), ⟨ht, h⟩,
    by simp [timeDependentFlow_trans, timeDependentFlow_self]⟩

/-- For `χ` and `ζ` compactly supported, `χ(t) ζ (Y t T x)` is compactly supported. -/
theorem hasCompactSupport_mul_comp_timeDependentFlow {χ : ℝ → ℝ} (hχc : HasCompactSupport χ)
    (hζc : HasCompactSupport ζ) :
    HasCompactSupport (fun p : ℝ × E ↦ χ p.1 * ζ (timeDependentFlow W hW p.1 T p.2)) := by
  set Φ : ℝ × E → ℝ × E := fun q ↦ (q.1, timeDependentFlow W hW T q.1 q.2)
  have hΦ : Continuous Φ := continuous_fst.prodMk ((continuous_timeDependentFlow W hW).comp
    (by fun_prop : Continuous fun q : ℝ × E ↦ ((T, q.1), q.2)))
  have hcpt : IsCompact (Φ '' (tsupport χ ×ˢ tsupport ζ)) := (hχc.prod hζc).image hΦ
  have hsub : support (fun p : ℝ × E ↦ χ p.1 * ζ (timeDependentFlow W hW p.1 T p.2)) ⊆
      Φ '' (tsupport χ ×ˢ tsupport ζ) := fun p hp ↦
    ⟨(p.1, timeDependentFlow W hW p.1 T p.2),
      ⟨subset_tsupport _ (left_ne_zero_of_mul hp), subset_tsupport _ (right_ne_zero_of_mul hp)⟩,
      by simp [Φ, timeDependentFlow_trans, timeDependentFlow_self]⟩
  exact hcpt.of_isClosed_subset (isClosed_tsupport _) (closure_minimal hsub hcpt.isClosed)

/-- A flow of a field bounded by `V` moves points by at most `V |s - T|`. -/
theorem dist_timeDependentFlow_le {V : ℝ} (hWV : ∀ s x, ‖W s x‖ ≤ V) (s : ℝ) (x : E) :
    dist (timeDependentFlow W hW T s x) x ≤ V * |s - T| := by
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u ↦ timeDependentFlow W hW T u x)
    (fun u _ ↦ (hasDerivAt_timeDependentFlow W hW T u x).hasDerivWithinAt)
    (fun u _ ↦ hWV u _) (mem_univ T) (mem_univ s)
  rwa [timeDependentFlow_self, ← dist_eq_norm, Real.norm_eq_abs] at h

/-- If `‖W‖ ≤ V` and `T ∈ [a, c]`, the transported test function `ζ (Y s T y)` vanishes at times
`s ∈ (a - 1, c + 1)` and points `y` off the `V (c - a + 2)`-thickening of `tsupport ζ`. -/
private theorem comp_timeDependentFlow_eq_zero_of_mem_Ioo {V : ℝ} (hWV : ∀ s x, ‖W s x‖ ≤ V)
    {a c : ℝ} (hT : T ∈ Icc a c) {s : ℝ} (hs : s ∈ Ioo (a - 1) (c + 1)) {y : E}
    (hy : y ∉ cthickening (V * (c - a + 2)) (tsupport ζ)) :
    ζ (timeDependentFlow W hW s T y) = 0 := by
  have hV : 0 ≤ V := (norm_nonneg _).trans (hWV 0 0)
  refine comp_timeDependentFlow_eq_zero hW T (S := Ioo (a - 1) (c + 1)) hs
    fun ⟨q, hq, hqy⟩ ↦ hy (mem_cthickening_of_dist_le y q.2 _ _ hq.2 ?_)
  rw [← hqy]
  refine (dist_timeDependentFlow_le hW T hWV q.1 q.2).trans (mul_le_mul_of_nonneg_left ?_ hV)
  rw [abs_le]; constructor <;> linarith [hq.1.1, hq.1.2, hT.1, hT.2]

/-- If `‖W‖ ≤ V` and `t, T ∈ [a, c]`, the transported test function `ζ (Y t T x)` vanishes off the
`V (c - a + 2)`-thickening of `tsupport ζ`. -/
theorem comp_timeDependentFlow_eq_zero_of_notMem_cthickening {V : ℝ}
    (hWV : ∀ s x, ‖W s x‖ ≤ V) {a c : ℝ} (hT : T ∈ Icc a c) {t : ℝ} (ht : t ∈ Icc a c) {x : E}
    (hx : x ∉ cthickening (V * (c - a + 2)) (tsupport ζ)) :
    ζ (timeDependentFlow W hW t T x) = 0 :=
  comp_timeDependentFlow_eq_zero_of_mem_Ioo hW T hWV hT
    ⟨by linarith [ht.1], by linarith [ht.2]⟩ hx

/-- If `‖W‖ ≤ V` and `t, T ∈ [a, c]`, the derivative of the transported test function
`(s, y) ↦ ζ (Y s T y)` vanishes at `(t, x)` for `x` off the `V (c - a + 2)`-thickening of
`tsupport ζ`. -/
theorem fderiv_comp_timeDependentFlow_eq_zero_of_notMem_cthickening {V : ℝ}
    (hWV : ∀ s x, ‖W s x‖ ≤ V) {a c : ℝ} (hT : T ∈ Icc a c) {t : ℝ} (ht : t ∈ Icc a c) {x : E}
    (hx : x ∉ cthickening (V * (c - a + 2)) (tsupport ζ)) :
    fderiv ℝ (fun p : ℝ × E ↦ ζ (timeDependentFlow W hW p.1 T p.2)) (t, x) = 0 := by
  have h : (fun p : ℝ × E ↦ ζ (timeDependentFlow W hW p.1 T p.2)) =ᶠ[𝓝 (t, x)] fun _ ↦ 0 := by
    filter_upwards [prod_mem_nhds (Ioo_mem_nhds (by linarith [ht.1] : a - 1 < t)
      (by linarith [ht.2] : t < c + 1)) (isClosed_cthickening.isOpen_compl.mem_nhds hx)] with q hq
    exact comp_timeDependentFlow_eq_zero_of_mem_Ioo hW T hWV hT hq.1 hq.2
  rw [h.fderiv_eq]
  exact fderiv_const_apply _

end TauCeti
