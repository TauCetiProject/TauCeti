/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.ODE.Basic
public import TauCeti.Analysis.Calculus.ContDiff.DifferentialEquation
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.SecondOrderExpansion
import TauCeti.Topology.Order.Interval.Basic

/-!
# Regularity of solutions to first-order ODEs

This file contains the basic regularity theorem that a solution of a first-order equation gains one
derivative over a right-hand side that is already differentiable on its range. The parameter
set is arbitrary, so the result also applies at closed interval endpoints. It holds over any
nontrivially normed field and for finite or infinite order of differentiability. At a single
point, a solution near `t₀` of `f' = v(f)` is `C^(n + 1)` at `t₀` when `v` is `C^n` at `f t₀`
(`TauCeti.contDiffAt_succ_of_hasDerivAt_comp`), and `g ∘ f` is `C^n` at `t₀` when `g` is also `C^n`
at `f t₀` (`TauCeti.contDiffAt_comp_of_hasDerivAt_comp`).
A solution of a time-dependent equation `x' = X(t, x)` with a jointly `C^n` right-hand side is
`C^(n + 1)` (`TauCeti.contDiff_succ_of_hasDerivAt`); in particular it is `C¹` when the right-hand
side is jointly continuous (`TauCeti.contDiff_one_of_hasDerivAt`). Such an equation is the
autonomous system `(t, x)' = (1, X(t, x))` along the curve `t ↦ (t, x t)`; near a time `t₀`, with
the time shifted to start at `0`, this is `TauCeti.eventually_hasDerivAt_autonomous`.
The same holds for a linear equation `f' = A_t f` whose coefficient `A` is `C^n` in `t`
(`TauCeti.contDiff_succ_of_hasDerivAt_clm_apply`).
For a field that is Lipschitz in time and state, a bound on the speed of a solution gives
a Lipschitz constant for its velocity (`IsIntegralCurveOn.lipschitzOnWith_velocity`).
At the left end point of a time interval a solution with differentiable velocity has a second order
Taylor expansion (`IsIntegralCurveOn.isLittleO_const_add_sub_taylor_two`).

For a real time set, `IsIntegralCurveOn.contDiffOn_succ` specializes
`TauCeti.contDiffOn_succ_of_hasFDerivWithinAt_comp` to fields regular on the solution graph.
The velocity inherits the field's regularity on the graph. Where the field is differentiable
in the ambient space, its derivative applied to `(1, f t (y t))` gives the acceleration.
On a compact interval, `C²` regularity on the graph alone gives Lipschitz constants `M₂` for
velocity and `M₃` for acceleration
(`IsIntegralCurveOn.exists_lipschitzOnWith_velocity_acceleration`).
The cubic defect estimates for the explicit midpoint and trapezoidal methods also require
a separate uniform Lipschitz bound `L` on the field in the state variable.
-/

public section

open Set
open scoped Asymptotics ContDiff NNReal Topology

/-- On a convex time set, a solution with speed at most `B` has `(K + L * B)`-Lipschitz
velocity if the field is `K`-Lipschitz in time and `L`-Lipschitz in state along the solution's
range. -/
theorem IsIntegralCurveOn.lipschitzOnWith_velocity {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {y : ℝ → E} {f : ℝ → E → E} {s : Set ℝ}
    {K L B : ℝ≥0} (hy : IsIntegralCurveOn y f s) (hs : Convex ℝ s)
    (hK : ∀ u ∈ y '' s, LipschitzOnWith K (fun t ↦ f t u) s)
    (hL : ∀ t ∈ s, LipschitzOnWith L (f t) (y '' s))
    (hB : ∀ t ∈ s, ‖f t (y t)‖₊ ≤ B) :
    LipschitzOnWith (K + L * B) (fun t ↦ f t (y t)) s := by
  have hyLip := hs.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (fun t ht ↦ hy t ht) hB
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro t ht r hr
  calc
    dist (f t (y t)) (f r (y r)) ≤ dist (f t (y t)) (f r (y t)) +
        dist (f r (y t)) (f r (y r)) := dist_triangle _ _ _
    _ ≤ K * dist t r + L * dist (y t) (y r) :=
      add_le_add ((hK _ (mem_image_of_mem y ht)).dist_le_mul t ht r hr)
        ((hL r hr).dist_le_mul _ (mem_image_of_mem y ht) _ (mem_image_of_mem y hr))
    _ ≤ K * dist t r + L * (B * dist t r) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (hyLip.dist_le_mul t ht r hr) L.coe_nonneg)
    _ = (↑(K + L * B) : ℝ) * dist t r := by push_cast; ring

namespace IsIntegralCurveOn

open Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {y : ℝ → E} {f : ℝ → E → E} {s : Set ℝ} {n : ℕ∞}

/-- A solution gains one derivative over the joint regularity of the field on its graph.
The time set is arbitrary and the order may be infinite. -/
theorem contDiffOn_succ (hy : IsIntegralCurveOn y f s)
    (hf : ContDiffOn ℝ n (uncurry f) ((fun t ↦ (t, y t)) '' s)) :
    ContDiffOn ℝ (n + 1) y s :=
  TauCeti.contDiffOn_succ_of_hasFDerivWithinAt_comp
    (V := fun p ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (uncurry f p))
    (contDiffOn_const.smulRight hf) (mapsTo_image _ _)
    fun t ht ↦ by
      simpa only [ContinuousLinearMap.smulRight_one_eq_toSpanSingleton, uncurry] using
        (hy t ht).hasFDerivWithinAt

/-- The velocity has the same regularity as the field on the solution graph. -/
theorem contDiffOn_velocity (hy : IsIntegralCurveOn y f s)
    (hf : ContDiffOn ℝ n (uncurry f) ((fun t ↦ (t, y t)) '' s)) :
    ContDiffOn ℝ n (fun t ↦ f t (y t)) s :=
  hf.comp (contDiffOn_id.prodMk (hy.contDiffOn_succ hf).of_succ) (mapsTo_image _ _)

/-- **The second order Taylor expansion of a solution** at the left end point of an interval, if its
velocity has the derivative `v` there:
`y (a + h) = y a + h • f a (y a) + (h ^ 2 / 2) • v + o(h ^ 2)` as `h → 0⁺`. -/
theorem isLittleO_const_add_sub_taylor_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y : ℝ → E} {f : ℝ → E → E} {v : E} {a b : ℝ} (hy : IsIntegralCurveOn y f (Icc a b))
    (hab : a < b) (hv : HasDerivWithinAt (fun r ↦ f r (y r)) v (Icc a b) a) :
    (fun h ↦ y (a + h) - (y a + h • f a (y a)) - (h ^ 2 / 2) • v)
      =o[𝓝[>] 0] fun h : ℝ ↦ h ^ 2 := by
  refine (((convex_Icc a b).isLittleO_sub_taylor_two (left_mem_Icc.2 hab.le) hy hv).comp_tendsto
    (TauCeti.tendsto_const_add_nhdsGT_nhdsWithin_Icc hab)).congr (fun h ↦ ?_) fun h ↦ ?_
  · simp only [comp_apply, add_sub_cancel_left]
    module
  · simp

/-- Acceleration along a solution is the total derivative of the field applied to the
time-velocity pair. Only differentiability at the point in question is needed. -/
theorem hasDerivWithinAt_velocity (hy : IsIntegralCurveOn y f s) {t : ℝ} (ht : t ∈ s)
    (hf : DifferentiableAt ℝ (uncurry f) (t, y t)) :
    HasDerivWithinAt (fun r ↦ f r (y r)) (fderiv ℝ (uncurry f) (t, y t) (1, f t (y t))) s t :=
  hf.hasFDerivAt.comp_hasDerivWithinAt (f := fun r ↦ (r, y r)) t
    ((hasDerivAt_id' t).hasDerivWithinAt.prodMk (hy t ht))

/-- A field of class `C^(n+1)` at each point of the solution graph gives a `C^n`
acceleration on the time set. -/
theorem contDiffOn_acceleration (hy : IsIntegralCurveOn y f s)
    (hf : ∀ t ∈ s, ContDiffAt ℝ (n + 1) (uncurry f) (t, y t)) :
    ContDiffOn ℝ n (fun t ↦ fderiv ℝ (uncurry f) (t, y t) (1, f t (y t))) s := by
  have h : ContDiffOn ℝ n (uncurry f) ((fun t ↦ (t, y t)) '' s) := by
    rintro _ ⟨t, ht, rfl⟩
    exact ((hf t ht).of_le le_self_add).contDiffWithinAt
  have hd := TauCeti.contDiffOn_comp_graph (J := fun t x ↦ fderiv ℝ (uncurry f) (t, x))
    (fun t ht ↦ (hf t ht).fderiv_right_succ) (hy.contDiffOn_succ h).of_succ
  exact hd.clm_apply (contDiffOn_const.prodMk (hy.contDiffOn_velocity h))

/-- On a compact convex time set, a field of class `C²` on the solution graph
gives a Lipschitz velocity with a Lipschitz derivative. The same constants work for all
steps in the interval. -/
theorem exists_lipschitzOnWith_velocity_acceleration (hy : IsIntegralCurveOn y f s)
    (hf : ContDiffOn ℝ 2 (uncurry f) ((fun t ↦ (t, y t)) '' s))
    (hs : Convex ℝ s) (hc : IsCompact s) :
    ∃ (M₂ M₃ : ℝ≥0) (y₂ : ℝ → E), LipschitzOnWith M₂ (fun t ↦ f t (y t)) s ∧
      (∀ t ∈ s, HasDerivWithinAt (fun r ↦ f r (y r)) (y₂ t) s t) ∧ LipschitzOnWith M₃ y₂ s := by
  have hv := hy.contDiffOn_velocity (n := 2) hf
  have ha : ContDiffOn ℝ 1 (derivWithin (fun t ↦ f t (y t)) s) s := by
    rcases s.subsingleton_or_nontrivial with hsub | hnt
    · intro t ht
      rw [hsub.eq_singleton_of_mem ht]
      exact contDiffWithinAt_singleton
    exact hv.derivWithin (uniqueDiffOn_convex hs (hs.nontrivial_iff_nonempty_interior.1 hnt))
      (by norm_num)
  obtain ⟨M₂, h₂⟩ := hv.exists_lipschitzOnWith (by simp) hs hc
  obtain ⟨M₃, h₃⟩ := ha.exists_lipschitzOnWith one_ne_zero hs hc
  exact ⟨M₂, M₃, _, h₂, fun t ht ↦ (hv.differentiableOn (by norm_num) t ht).hasDerivWithinAt, h₃⟩

end IsIntegralCurveOn

namespace TauCeti

/-- A solution of a first-order equation with a `C^n` right-hand side is `C^(n + 1)`
within any parameter set. The order `n` may be infinite: a solution of an equation with a
smooth right-hand side is smooth. -/
theorem contDiffOn_succ_of_hasDerivWithinAt_comp {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : ℕ∞} {f : 𝕜 → F} {v : F → F} {s : Set 𝕜}
    {u : Set F} (hv : ContDiffOn 𝕜 n v u) (hfu : MapsTo f s u)
    (hf : ∀ t ∈ s, HasDerivWithinAt f (v (f t)) s t) :
    ContDiffOn 𝕜 (n + 1) f s := by
  apply contDiffOn_succ_of_hasFDerivWithinAt_comp
    (V := fun p : 𝕜 × F ↦ (1 : 𝕜 →L[𝕜] 𝕜).smulRight (v p.2))
    (S := univ ×ˢ u)
  · exact contDiffOn_const.smulRight (hv.comp contDiffOn_snd fun _ hx ↦ hx.2)
  · exact fun t ht ↦ ⟨mem_univ t, hfu ht⟩
  · exact fun t ht ↦ (hasDerivWithinAt_iff_hasFDerivWithinAt.mp (hf t ht))

/-- A solution near `t₀` of a first-order equation `f' = v(f)` is `C^(n + 1)` at `t₀` when `v` is
`C^n` at `f t₀`. The order `n` may be infinite. -/
theorem contDiffAt_succ_of_hasDerivAt_comp {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : ℕ∞} {f : 𝕜 → F} {v : F → F} {t₀ : 𝕜}
    (hv : ContDiffAt 𝕜 n v (f t₀)) (hf : ∀ᶠ t in 𝓝 t₀, HasDerivAt f (v (f t)) t) :
    ContDiffAt 𝕜 (n + 1) f t₀ := by
  -- at a finite order `v` is regular on a neighbourhood of `f t₀`
  have key (m : ℕ) (hm : m ≤ n) : ContDiffAt 𝕜 (m + 1) f t₀ := by
    obtain ⟨u, hu, hvu⟩ := (hv.of_le (mod_cast hm)).contDiffOn (m := m) le_rfl (by simp)
    have hs := hf.and (hf.self_of_nhds.continuousAt.eventually_mem hu)
    exact (contDiffOn_succ_of_hasDerivWithinAt_comp (n := m)
      (s := {t | HasDerivAt f (v (f t)) t ∧ f t ∈ u}) hvu (fun t ht ↦ ht.2)
      fun t ht ↦ ht.1.hasDerivWithinAt).contDiffAt hs
  cases n with
  | top => exact contDiffAt_infty.2 fun m ↦ (key m le_top).of_le (mod_cast m.le_succ)
  | coe m => exact key m le_rfl

/-- If `f' = v (f)` near `t₀` and both `g` and `v` are `C^n` at `f t₀`, then `g ∘ f` is `C^n` at
`t₀`. The order `n` may be infinite. -/
theorem contDiffAt_comp_of_hasDerivAt_comp {𝕜 F G : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {n : ℕ∞} {f : 𝕜 → F} {v : F → F} {g : F → G} {t₀ : 𝕜}
    (hg : ContDiffAt 𝕜 n g (f t₀)) (hv : ContDiffAt 𝕜 n v (f t₀))
    (hf : ∀ᶠ t in 𝓝 t₀, HasDerivAt f (v (f t)) t) :
    ContDiffAt 𝕜 n (g ∘ f) t₀ :=
  hg.comp t₀ ((contDiffAt_succ_of_hasDerivAt_comp hv hf).of_le le_self_add)

/-- **The autonomous form of a non-autonomous equation.** If `u' = f(t, u)` near `t₀`, the curve
`τ ↦ (t₀ + τ, u (t₀ + τ))` solves the autonomous system `(t, y)' = (1, f(t, y))` near `0`. -/
theorem eventually_hasDerivAt_autonomous {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : 𝕜 → F → F} {u : 𝕜 → F} {t₀ : 𝕜}
    (hu : ∀ᶠ t in 𝓝 t₀, HasDerivAt u (f t (u t)) t) :
    ∀ᶠ τ in 𝓝 (0 : 𝕜), HasDerivAt (fun τ ↦ (t₀ + τ, u (t₀ + τ)))
      ((1 : 𝕜), Function.uncurry f (t₀ + τ, u (t₀ + τ))) τ := by
  have : Filter.Tendsto (t₀ + ·) (𝓝 (0 : 𝕜)) (𝓝 t₀) :=
    (continuous_const_add t₀).tendsto' 0 t₀ (add_zero t₀)
  filter_upwards [this.eventually hu] with τ hτ
  exact ((hasDerivAt_id τ).const_add t₀).prodMk (hτ.comp_const_add t₀ τ)

/-- A solution of a time-dependent first-order equation `x' = X(t, x)` with a jointly `C^n`
right-hand side is `C^(n + 1)`: the curve `t ↦ (t, x t)` solves the autonomous equation of the
vector field `(t, y) ↦ (1, X(t, y))`. The order `n` may be infinite. -/
theorem contDiff_succ_of_hasDerivAt {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : ℕ∞} {X : 𝕜 → F → F} {x : 𝕜 → F}
    (hX : ContDiff 𝕜 n (Function.uncurry X)) (hx : ∀ t, HasDerivAt x (X t (x t)) t) :
    ContDiff 𝕜 (n + 1) x := by
  have h := contDiffOn_succ_of_hasDerivWithinAt_comp (f := fun t ↦ (t, x t)) (s := univ)
    (u := univ) (v := fun p ↦ ((1 : 𝕜), Function.uncurry X p))
    (contDiff_const.prodMk hX).contDiffOn (mapsTo_univ _ _)
    fun t _ ↦ (HasDerivAt.prodMk (hasDerivAt_id t) (hx t)).hasDerivWithinAt
  exact contDiff_snd.comp (contDiffOn_univ.1 h)

/-- A solution of a time-dependent first-order equation `x' = X(t, x)` with a jointly continuous
right-hand side is `C¹`. -/
theorem contDiff_one_of_hasDerivAt {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {X : 𝕜 → F → F} {x : 𝕜 → F}
    (hX : Continuous (Function.uncurry X)) (hx : ∀ t, HasDerivAt x (X t (x t)) t) :
    ContDiff 𝕜 1 x := by
  simpa using contDiff_succ_of_hasDerivAt (n := 0) (contDiff_zero.2 hX) hx

/-- A solution of a linear equation `f' = A_t f` whose coefficient `A` is `C^n` is `C^(n + 1)`.
The order `n` may be infinite. -/
theorem contDiff_succ_of_hasDerivAt_clm_apply {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : ℕ∞} {A : 𝕜 → F →L[𝕜] F} {f : 𝕜 → F}
    (hA : ContDiff 𝕜 n A) (hf : ∀ t, HasDerivAt f (A t (f t)) t) :
    ContDiff 𝕜 (n + 1) f := by
  have key (m : ℕ) (hm : m ≤ n + 1) : ContDiff 𝕜 m f := by
    induction m with
    | zero => exact contDiff_zero.mpr (continuous_iff_continuousAt.2 fun t ↦ (hf t).continuousAt)
    | succ m ih =>
      have hmn : (m : ℕ∞) ≤ n := by simpa using hm
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨fun t ↦ (hf t).differentiableAt, by simp, ?_⟩
      rw [show deriv f = fun t ↦ A t (f t) from funext fun t ↦ (hf t).deriv]
      exact (hA.of_le (mod_cast hmn)).clm_apply (ih (hmn.trans le_self_add))
  exact_mod_cast contDiff_iff_forall_nat_le.mpr key

end TauCeti

end
