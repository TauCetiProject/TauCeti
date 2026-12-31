/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.MongeAmpere.Basic
public import TauCeti.Analysis.Convex.Function.Topology
public import TauCeti.Topology.Sets.OuterInnerLimit
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Extrema
import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Convex.KuratowskiLimit
import TauCeti.MeasureTheory.Integral.CompactlySupported
import TauCeti.MeasureTheory.Measure.Regular
import TauCeti.MeasureTheory.Measure.Vague

/-!
# Weak continuity of the Monge–Ampère measure

Let `Ω` be an open subset of a finite-dimensional real inner product space `E`, and let
`F k → u` locally uniformly on `Ω` along a filter `l`, where the `F k` are eventually convex on
`Ω`. Then the limit `u` is convex on `Ω`, and the Aleksandrov Monge–Ampère measures
`MA_{F k}` (of `F k` extended by `⊤` off `Ω`) converge to `MA_u` in the weak sense:

* for a compact `K ⊆ Ω`, `limsup MA_{F k}(K) ≤ MA_u(K)`;
* for an open `U ⊆ Ω`, `MA_u(U) ≤ liminf MA_{F k}(U)`;
* consequently, `MA_{F k}(s) → MA_u(s)` for every bounded `s` with closure inside `Ω` and
  `MA_u(frontier s) = 0`;
* `∫ f ∂MA_{F k} → ∫ f ∂MA_u` for every continuous `f` with compact support in `Ω`.

In the first three statements, the measures are taken with respect to any measure `μ` absolutely
continuous with respect to an additive Haar measure (outer regular for the bounds on compact sets),
so the weighted measures `∫_{∂u(s)} g` are covered as well. The convergence of integrals, and the
fact that these integrals determine `MA_u`, assume instead that `μ` is finite on compact sets.

The stability of Aleksandrov solutions under locally uniform convergence is the limiting step when
the Dirichlet problem for the Monge–Ampère equation is solved by approximation.

The bound on compact sets follows from the upper semicontinuity of subgradient images
(`TauCeti.eventually_biUnion_subset_of_tendstoLocallyUniformlyOn`): every open neighbourhood `V`
of `∂u(K)` eventually contains `∂F_k(K)`. Outer regularity of `μ` then bounds
`limsup μ(∂F_k(K))` by `μ(∂u(K))`.

For the bound on open sets, first let `U` be bounded with closure inside `Ω`. Almost every
`y ∈ ∂u(U)` is a subgradient of `u` at a single point `x₀ ∈ U`
(`TauCeti.measure_setOf_exists_ne_mem_subdifferential_eq_zero`). For such `y` the convex
function `u - ⟪·, y⟫` exceeds its value at `x₀` by some `η > 0` on a small sphere about `x₀`.
Once `|F k - u| < η / 2` on the closure of `U`, the function `F k - ⟪·, y⟫` attains its minimum
over the closed ball inside the ball, so `y ∈ ∂F_k(U)`. Sorting such `y` by `η` gives an
increasing sequence of sets, each eventually contained in `∂F_k(U)`. A general open `U ⊆ Ω` is
the increasing union of bounded open sets with closure inside `U`.

The convergence on continuity sets then follows from both bounds by Mathlib's
`MeasureTheory.tendsto_measure_of_le_liminf_measure_of_limsup_measure_le`.

The convergence of integrals (`MeasureTheory.Measure.tendsto_integral_mongeAmpereMeasure`) allows
the domains to vary as well: `F k` need only be convex on a set `Ωs k`, provided `Ω` is convex and
each of its points is a limit of points of the `Ωs k`. The support of `f` has a convex open
neighbourhood relatively compact in `Ω`, which the convex sets `Ωs k` eventually contain
(`IsCompact.eventually_subset_interior_of_subset_interior_innerLimit`), and the Monge–Ampère measure
is local.

## Main statements

* `TauCeti.limsup_mongeAmpereMeasure_le` — the bound on compact sets;
* `TauCeti.mongeAmpereMeasure_le_liminf` — the bound on open sets;
* `TauCeti.tendsto_mongeAmpereMeasure` — convergence on relatively compact continuity sets;
* `MeasureTheory.Measure.tendsto_integral_mongeAmpereMeasure` — vague convergence, for domains that
  may vary;
* `MeasureTheory.Measure.mongeAmpereMeasure_ite_eq_of_forall_integral_eq` — `MA_u` is determined by
  its integrals of continuous functions with compact support in the interior of the domain;
* `TauCeti.mongeAmpereMeasure_eq_of_tendstoLocallyUniformlyOn` — identification of `MA_u` with a
  finite measure that the `MA_{F k}` approximate on thickenings of compact sets, without excess
  mass.

## References

* C. E. Gutiérrez, *The Monge–Ampère Equation*, 2nd ed., Progress in Nonlinear Differential
  Equations and Their Applications 89, Birkhäuser, 2016, §1.2.
* A. Figalli, *The Monge–Ampère Equation and Its Applications*, Zurich Lectures in Advanced
  Mathematics, EMS, 2017, §2.1.
-/

public section

namespace TauCeti

open MeasureTheory Measure Set Filter Metric

open scoped Topology ENNReal CompactlySupported

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Set E} {l : Filter ι} {F : ι → E → ℝ} {u : E → ℝ}

/-- Let `g` be convex on an open set `Ω ⊇ U`, and let the closed ball of radius `r > 0` about `x₀`
lie in `U`. If `u - ⟪·, y⟫` exceeds its value at `x₀` by at least `η` on the sphere of radius `r`
about `x₀`, and `|g - u| < η / 2` on the ball, then `y` is a subgradient of `g` relative to `Ω` at
some point of `U`. -/
private theorem mem_biUnion_of_forall_sphere {g : E → ℝ} (hΩ : IsOpen Ω) (hg : ConvexOn ℝ Ω g)
    {U : Set E} (hUΩ : U ⊆ Ω) {x₀ y : E} {r η : ℝ} (hr : 0 < r) (hball : closedBall x₀ r ⊆ U)
    (hη : ∀ z ∈ sphere x₀ r, η ≤ u z - u x₀ - inner ℝ (z - x₀) y)
    (hgu : ∀ z ∈ closedBall x₀ r, |g z - u z| < η / 2) :
    y ∈ ⋃ x ∈ U ∩ Ω, {y | ∀ x' ∈ Ω, g x + inner ℝ (x' - x) y ≤ g x'} := by
  -- `g - ⟪·, y⟫` attains its minimum over the closed ball at a point of the open ball, since on
  -- the sphere it exceeds its value at the centre.
  set h : E → ℝ := fun z => g z - inner ℝ z y
  have hcont : ContinuousOn h (closedBall x₀ r) :=
    ((hg.continuousOn hΩ).mono (hball.trans hUΩ)).sub
      (continuous_id.inner continuous_const).continuousOn
  obtain ⟨z, hz, hmin⟩ := (isCompact_closedBall x₀ r).exists_isMinOn_mem_subset hcont
    (mem_closedBall_self hr.le) (s := ball x₀ r) fun z' hz' => by
      have hz's : z' ∈ sphere x₀ r := by
        rw [← closedBall_sdiff_ball]
        exact hz'
      have h₁ := hη z' hz's
      have h₂ := (abs_lt.1 (hgu z' hz'.1)).1
      have h₃ := (abs_lt.1 (hgu x₀ (mem_closedBall_self hr.le))).2
      simp only [h, inner_sub_left] at h₁ ⊢
      linarith
  have hzΩ : z ∈ Ω := hUΩ (hball (ball_subset_closedBall hz))
  -- A local minimum of the convex function `g - ⟪·, y⟫` on `Ω` is a global one.
  have hconv : ConvexOn ℝ Ω h := hg.sub ((innerₗ E).flip y |>.concaveOn hg.1)
  have hloc := hmin.isLocalMin (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)
  have hglob := IsMinOn.of_isLocalMinOn_of_convexOn hzΩ (hloc.isLocalMinOn Ω) hconv
  refine mem_biUnion ⟨hball (ball_subset_closedBall hz), hzΩ⟩ fun x' hx' => ?_
  have := isMinOn_iff.1 hglob x' hx'
  simp only [h, inner_sub_left] at this ⊢
  linarith

/-- Let `u` be continuous on an open set `Ω`, let `U ⊆ Ω` be open, and let `y` be a subgradient
of `u` relative to `Ω` at `x₀ ∈ U` which is a subgradient of `u` (extended by `⊤` off `Ω`) at no
other point. Then `u - ⟪·, y⟫` exceeds its value at `x₀` by some `η > 0` on a sphere about `x₀`
whose closed ball lies in `U`. -/
private theorem exists_forall_sphere [DecidablePred (· ∈ Ω)] (hu : ContinuousOn u Ω)
    {U : Set E} (hU : IsOpen U) (hUΩ : U ⊆ Ω) {x₀ y : E} (hx₀ : x₀ ∈ U)
    (hy : ∀ x' ∈ Ω, u x₀ + inner ℝ (x' - x₀) y ≤ u x')
    (huniq : ∀ x, y ∈ subdifferential (innerₗ E)
      (fun x => if x ∈ Ω then (u x : EReal) else ⊤) x → x = x₀) :
    ∃ r > 0, ∃ η > 0, closedBall x₀ r ⊆ U ∧
      ∀ z ∈ sphere x₀ r, η ≤ u z - u x₀ - inner ℝ (z - x₀) y := by
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx₀)
  -- On the sphere, `u - ⟪·, y⟫` is strictly above its value at `x₀`: equality at `z` would make
  -- `y` a subgradient at `z ≠ x₀`.
  have hpos : ∀ z ∈ sphere x₀ r, 0 < u z - u x₀ - inner ℝ (z - x₀) y := fun z hz => by
    have hzΩ : z ∈ Ω := hUΩ (hball (sphere_subset_closedBall hz))
    refine lt_of_le_of_ne (by linarith [hy z hzΩ]) fun heq => ?_
    have hzx : z ≠ x₀ := ne_of_mem_sphere hz hr.ne'
    refine hzx (huniq z ((mem_subdifferential_ite_iff (innerₗ E) hzΩ).2 fun x' hx' => ?_))
    have := hy x' hx'
    simp only [innerₗ_apply_apply]
    rw [show x' - x₀ = (x' - z) + (z - x₀) by abel, inner_add_left] at this
    linarith
  rcases (sphere x₀ r).eq_empty_or_nonempty with he | hne
  · exact ⟨r, hr, 1, one_pos, hball, by simp [he]⟩
  have hcont : ContinuousOn (fun z => u z - u x₀ - inner ℝ (z - x₀) y) (sphere x₀ r) :=
    ((hu.mono ((sphere_subset_closedBall.trans hball).trans hUΩ)).sub continuousOn_const).sub
      ((continuous_id.sub continuous_const).inner continuous_const).continuousOn
  obtain ⟨z₀, hz₀, hmin⟩ := (isCompact_sphere x₀ r).exists_isMinOn hne hcont
  exact ⟨r, hr, _, hpos z₀ hz₀, hball, fun z hz => isMinOn_iff.1 hmin z hz⟩

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) {ν : Measure E}
  [ν.IsAddHaarMeasure] [DecidablePred (· ∈ Ω)]

/-- **Upper semicontinuity of the Monge–Ampère measure on compact sets.** Let `F k → u` locally
uniformly on an open set `Ω`, where the `F k` are eventually convex on `Ω`. For every compact
`K ⊆ Ω`, `limsup MA_{F k}(K) ≤ MA_u(K)`, for the Monge–Ampère measures of `F k` and `u` (extended
by `⊤` off `Ω`) with respect to an outer regular measure `μ` absolutely continuous with respect
to an additive Haar measure. -/
theorem limsup_mongeAmpereMeasure_le [μ.OuterRegular] (hμ : μ ≪ ν) (hΩ : IsOpen Ω)
    (hF : ∀ᶠ k in l, ConvexOn ℝ Ω (F k)) (hFu : TendstoLocallyUniformlyOn F u l Ω)
    {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    limsup (fun k => mongeAmpereMeasure μ (fun x => if x ∈ Ω then (F k x : EReal) else ⊤) K) l ≤
      mongeAmpereMeasure μ (fun x => if x ∈ Ω then (u x : EReal) else ⊤) K := by
  rcases l.eq_or_neBot with rfl | _
  · simp
  have hu : ConvexOn ℝ Ω u := convexOn_of_tendsto hF.frequently fun x hx => hFu.tendsto_at hx
  rw [mongeAmpereMeasure_ite_apply μ hΩ hu hμ hK.measurableSet, inter_eq_left.2 hKΩ,
    Set.measure_eq_iInf_isOpen]
  refine le_iInf₂ fun V hKV => le_iInf fun hV => limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hF, eventually_biUnion_subset_of_tendstoLocallyUniformlyOn hΩ
    (hu.continuousOn hΩ) hFu hK hKΩ hV hKV] with k hk hkV
  rw [mongeAmpereMeasure_ite_apply μ hΩ hk hμ hK.measurableSet, inter_eq_left.2 hKΩ]
  exact measure_mono hkV

/-- The lower bound `MA_u(U) ≤ liminf MA_{F k}(U)` for a bounded open `U` whose closure lies in
`Ω`. -/
private theorem mongeAmpereMeasure_le_liminf_of_isBounded (hμ : μ ≪ ν) (hΩ : IsOpen Ω)
    (hF : ∀ᶠ k in l, ConvexOn ℝ Ω (F k)) (hFu : TendstoLocallyUniformlyOn F u l Ω)
    {U : Set E} (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUΩ : closure U ⊆ Ω) :
    mongeAmpereMeasure μ (fun x => if x ∈ Ω then (u x : EReal) else ⊤) U ≤
      liminf (fun k => mongeAmpereMeasure μ (fun x => if x ∈ Ω then (F k x : EReal) else ⊤) U)
        l := by
  rcases l.eq_or_neBot with rfl | _
  · simp
  have hu : ConvexOn ℝ Ω u := convexOn_of_tendsto hF.frequently fun x hx => hFu.tendsto_at hx
  have hUΩ' : U ⊆ Ω := subset_closure.trans hUΩ
  rw [mongeAmpereMeasure_ite_apply μ hΩ hu hμ hU.measurableSet]
  -- `A n` is the set of slopes `y` for which `u - ⟪·, y⟫` exceeds its value at the centre of a
  -- closed ball in `U` by at least `1 / (n + 1)` on the boundary sphere.
  set A : ℕ → Set E := fun n => {y | ∃ x₀ r, 0 < r ∧ closedBall x₀ r ⊆ U ∧
    ∀ z ∈ sphere x₀ r, 1 / ((n : ℝ) + 1) ≤ u z - u x₀ - inner ℝ (z - x₀) y}
  have hAmono : Monotone A := fun n m hnm y ⟨x₀, r, hr, hball, hη⟩ =>
    ⟨x₀, r, hr, hball, fun z hz => (Nat.one_div_le_one_div hnm).trans (hη z hz)⟩
  -- Each `A n` is eventually contained in the subgradient image of `U` under `F k`.
  have hA : ∀ n, μ (A n) ≤ liminf (fun k =>
      mongeAmpereMeasure μ (fun x => if x ∈ Ω then (F k x : EReal) else ⊤) U) l := fun n => by
    refine le_liminf_of_le (by isBoundedDefault) ?_
    have hη : 0 < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
    filter_upwards [hF, hFu.eventually_forall_dist_lt hUb.isCompact_closure hUΩ
      (half_pos hη)] with k hk hk'
    simp only [Real.dist_eq] at hk'
    rw [mongeAmpereMeasure_ite_apply μ hΩ hk hμ hU.measurableSet]
    exact measure_mono fun y ⟨x₀, r, hr, hball, hyη⟩ =>
      mem_biUnion_of_forall_sphere hΩ hk hUΩ' hr hball hyη fun z hz =>
        hk' z (subset_closure (hball hz))
  -- Up to the null set of slopes that are subgradients at two distinct points, every subgradient
  -- of `u` at a point of `U` lies in some `A n`.
  set N := {y | ∃ x₁ x₂, x₁ ≠ x₂ ∧
    y ∈ subdifferential (innerₗ E) (fun x => if x ∈ Ω then (u x : EReal) else ⊤) x₁ ∧
    y ∈ subdifferential (innerₗ E) (fun x => if x ∈ Ω then (u x : EReal) else ⊤) x₂}
  have hN : μ N = 0 := hμ (measure_setOf_exists_ne_mem_subdifferential_eq_zero ν _)
  have hSA : (⋃ x ∈ U ∩ Ω, {y | ∀ x' ∈ Ω, u x + inner ℝ (x' - x) y ≤ u x'}) \ N ⊆
      ⋃ n, A n := by
    rintro y ⟨hy, hyN⟩
    obtain ⟨x₀, ⟨hx₀U, hx₀Ω⟩, hy⟩ := mem_iUnion₂.1 hy
    have hy₀ : y ∈ subdifferential (innerₗ E) (fun x => if x ∈ Ω then (u x : EReal) else ⊤) x₀ :=
      (mem_subdifferential_ite_iff (innerₗ E) hx₀Ω).2 fun x' hx' => by
        simpa only [innerₗ_apply_apply] using hy x' hx'
    obtain ⟨r, hr, η, hη, hball, hsph⟩ := exists_forall_sphere (hu.continuousOn hΩ) hU hUΩ'
      hx₀U hy fun x hx => by_contra fun hne => hyN ⟨x, x₀, hne, hx, hy₀⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
    exact mem_iUnion.2 ⟨n, x₀, r, hr, hball, fun z hz => hn.le.trans (hsph z hz)⟩
  calc μ (⋃ x ∈ U ∩ Ω, {y | ∀ x' ∈ Ω, u x + inner ℝ (x' - x) y ≤ u x'})
      = μ ((⋃ x ∈ U ∩ Ω, {y | ∀ x' ∈ Ω, u x + inner ℝ (x' - x) y ≤ u x'}) \ N) :=
        (measure_sdiff_null hN).symm
    _ ≤ μ (⋃ n, A n) := measure_mono hSA
    _ = ⨆ n, μ (A n) := hAmono.measure_iUnion
    _ ≤ _ := iSup_le hA

/-- **Lower semicontinuity of the Monge–Ampère measure on open sets.** Let `F k → u` locally
uniformly on an open set `Ω`, where the `F k` are eventually convex on `Ω`. For every open
`U ⊆ Ω`, `MA_u(U) ≤ liminf MA_{F k}(U)`, for the Monge–Ampère measures of `F k` and `u` (extended
by `⊤` off `Ω`) with respect to any measure `μ` absolutely continuous with respect to an additive
Haar measure. -/
theorem mongeAmpereMeasure_le_liminf (hμ : μ ≪ ν) (hΩ : IsOpen Ω)
    (hF : ∀ᶠ k in l, ConvexOn ℝ Ω (F k)) (hFu : TendstoLocallyUniformlyOn F u l Ω)
    {U : Set E} (hU : IsOpen U) (hUΩ : U ⊆ Ω) :
    mongeAmpereMeasure μ (fun x => if x ∈ Ω then (u x : EReal) else ⊤) U ≤
      liminf (fun k => mongeAmpereMeasure μ (fun x => if x ∈ Ω then (F k x : EReal) else ⊤) U)
        l := by
  -- Exhaust `U` by the bounded open sets `V n` of points of norm `< n` at distance
  -- `> 1 / (n + 1)` from the complement of `U`; their closures lie in `U`.
  set V : ℕ → Set E := fun n => ball 0 n ∩ (fun x => infEDist x Uᶜ) ⁻¹' Ioi ((n : ℝ≥0∞) + 1)⁻¹
  have hVmono : Monotone V := fun n m hnm => inter_subset_inter
    (ball_subset_ball (by exact_mod_cast hnm)) fun x hx => by
      refine lt_of_le_of_lt ?_ (show ((n : ℝ≥0∞) + 1)⁻¹ < infEDist x Uᶜ from hx)
      gcongr
  have hVU : ∀ n, closure (V n) ⊆ U := fun n x hx => by
    by_contra hxU
    have := closure_lt_subset_le continuous_const continuous_infEDist
      (closure_mono inter_subset_right hx)
    rw [mem_ofPred_eq, infEDist_zero_of_mem hxU] at this
    simp at this
  have hUV : ⋃ n, V n = U := by
    refine Subset.antisymm (iUnion_subset fun n => subset_closure.trans (hVU n)) fun x hx => ?_
    have hd : infEDist x Uᶜ ≠ 0 := by
      rw [← pos_iff_ne_zero, infEDist_pos_iff_notMem_closure, hU.isClosed_compl.closure_eq]
      exact not_not.2 hx
    obtain ⟨N, hN⟩ := ENNReal.exists_inv_nat_lt hd
    obtain ⟨M, hM⟩ := exists_nat_gt ‖x‖
    refine mem_iUnion.2 ⟨max N M, mem_ball_zero_iff.2 (hM.trans_le ?_), lt_of_le_of_lt ?_ hN⟩
    · exact_mod_cast le_max_right N M
    · gcongr
      exact_mod_cast (le_max_left N M).trans (Nat.le_succ _)
  calc mongeAmpereMeasure μ (fun x => if x ∈ Ω then (u x : EReal) else ⊤) U
      = ⨆ n, mongeAmpereMeasure μ (fun x => if x ∈ Ω then (u x : EReal) else ⊤) (V n) := by
        rw [← hVmono.measure_iUnion, hUV]
    _ ≤ _ := iSup_le fun n => (mongeAmpereMeasure_le_liminf_of_isBounded μ hμ hΩ hF hFu
        ((isOpen_ball).inter (isOpen_Ioi.preimage continuous_infEDist))
        (isBounded_ball.subset inter_subset_left) ((hVU n).trans hUΩ)).trans
      (liminf_le_liminf (Eventually.of_forall fun k =>
        measure_mono (subset_closure.trans (hVU n))))

/-- **Weak continuity of the Monge–Ampère measure.** Let `F k → u` locally uniformly on an open set
`Ω`, where the `F k` are eventually convex on `Ω`. For every bounded set `s` whose closure lies in
`Ω` and whose frontier is `MA_u`-null, `MA_{F k}(s) → MA_u(s)`, for the Monge–Ampère measures of
`F k` and `u` (extended by `⊤` off `Ω`) with respect to an outer regular measure `μ` absolutely
continuous with respect to an additive Haar measure. -/
theorem tendsto_mongeAmpereMeasure [μ.OuterRegular] (hμ : μ ≪ ν) (hΩ : IsOpen Ω)
    (hF : ∀ᶠ k in l, ConvexOn ℝ Ω (F k)) (hFu : TendstoLocallyUniformlyOn F u l Ω)
    {s : Set E} (hsb : Bornology.IsBounded s) (hsΩ : closure s ⊆ Ω)
    (hfr : mongeAmpereMeasure μ (fun x => if x ∈ Ω then (u x : EReal) else ⊤) (frontier s) = 0) :
    Tendsto (fun k => mongeAmpereMeasure μ (fun x => if x ∈ Ω then (F k x : EReal) else ⊤) s) l
      (𝓝 (mongeAmpereMeasure μ (fun x => if x ∈ Ω then (u x : EReal) else ⊤) s)) :=
  tendsto_measure_of_le_liminf_measure_of_limsup_measure_le interior_subset subset_closure hfr
    (mongeAmpereMeasure_le_liminf μ hμ hΩ hF hFu isOpen_interior
      (interior_subset.trans (subset_closure.trans hsΩ)))
    (limsup_mongeAmpereMeasure_le μ hμ hΩ hF hFu hsb.isCompact_closure hsΩ)

/-- Vague convergence of the Monge–Ampère measures on a fixed open set; see
`tendsto_integral_mongeAmpereMeasure` for domains that vary. -/
private theorem tendsto_integral_mongeAmpereMeasure_of_convexOn [IsFiniteMeasureOnCompacts μ]
    (hΩ : IsOpen Ω) (hF : ∀ᶠ k in l, ConvexOn ℝ Ω (F k)) (hFu : TendstoLocallyUniformlyOn F u l Ω)
    (f : C_c(E, ℝ)) (hf : tsupport f ⊆ Ω) :
    Tendsto (fun k => ∫ x, f x ∂mongeAmpereMeasure μ
        (fun x => if x ∈ Ω then (F k x : EReal) else ⊤)) l
      (𝓝 (∫ x, f x ∂mongeAmpereMeasure μ (fun x => if x ∈ Ω then (u x : EReal) else ⊤))) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  by_cases hμ : μ ≪ (addHaar : Measure E)
  swap
  · simp only [mongeAmpereMeasure_eq_zero_of_not_absolutelyContinuous μ hμ]
    exact tendsto_const_nhds
  have hu : ConvexOn ℝ Ω u := convexOn_of_tendsto hF.frequently fun x hx => hFu.tendsto_at hx
  set M := mongeAmpereMeasure μ (fun x => if x ∈ Ω then (u x : EReal) else ⊤)
  have : SigmaFinite M := sigmaFinite_mongeAmpereMeasure μ _
  -- Some thickening of the support is relatively compact in `Ω` and has an `M`-null frontier.
  have hK := f.hasCompactSupport.isCompact
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open hΩ hf
  obtain ⟨r, ⟨hr, hrδ⟩, hfr⟩ := exists_null_frontier_thickening M (tsupport f) hδ
  have hrc : closure (thickening r (tsupport f)) ⊆ cthickening r (tsupport f) :=
    closure_thickening_subset_cthickening r _
  have hrK : IsCompact (closure (thickening r (tsupport f))) :=
    hK.cthickening.of_isClosed_subset isClosed_closure hrc
  have hrΩ : closure (thickening r (tsupport f)) ⊆ Ω :=
    hrc.trans ((cthickening_mono hrδ.le _).trans hδΩ)
  have hfin : M (closure (thickening r (tsupport f))) < ∞ := mongeAmpereMeasure_lt_top μ
    (convexOn_iff_convex_epigraph_ite.1 hu) ite_ne_bot hμ hrK
      (by rwa [setOf_ite_ne_top, hΩ.interior_eq])
  refine tendsto_integral_of_forall_isOpen_le_liminf_of_support_subset isOpen_thickening
    ((measure_mono subset_closure).trans_lt hfin).ne
    (fun G hG hGU => mongeAmpereMeasure_le_liminf μ hμ hΩ hF hFu hG
      (hGU.trans (subset_closure.trans hrΩ))) ?_
    f.toBoundedContinuousFunction ((subset_tsupport f).trans (self_subset_thickening hr _))
  exact (tendsto_mongeAmpereMeasure μ hμ hΩ hF hFu (hrK.isBounded.subset subset_closure) hrΩ
    hfr).limsup_eq.le

/-- **Vague continuity of the Monge–Ampère measure, for varying domains.** Let `Ω` be open and
convex, and let each point of `Ω` be a limit of points of the sets `Ωs k`
(`Ω ⊆ TauCeti.innerLimit l Ωs`). Suppose that the `F k` are eventually convex on `Ωs k` and that
`F k → u` locally uniformly on `Ω`. For every continuous function `f` with compact support in `Ω`,
`∫ f ∂MA_{F k} → ∫ f ∂MA_u`, for the Monge–Ampère measures of `F k` (extended by `⊤` off `Ωs k`) and
`u` (extended by `⊤` off `Ω`) with respect to a measure `μ` finite on compact sets. -/
theorem _root_.MeasureTheory.Measure.tendsto_integral_mongeAmpereMeasure
    [IsFiniteMeasureOnCompacts μ]
    {Ωs : ι → Set E} [∀ k, DecidablePred (· ∈ Ωs k)] (hΩ : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hΩs : Ω ⊆ innerLimit l Ωs) (hF : ∀ᶠ k in l, ConvexOn ℝ (Ωs k) (F k))
    (hFu : TendstoLocallyUniformlyOn F u l Ω) (f : C_c(E, ℝ)) (hf : tsupport f ⊆ Ω) :
    Tendsto (fun k => ∫ x, f x ∂mongeAmpereMeasure μ
        (fun x => if x ∈ Ωs k then (F k x : EReal) else ⊤)) l
      (𝓝 (∫ x, f x ∂mongeAmpereMeasure μ (fun x => if x ∈ Ω then (u x : EReal) else ⊤))) := by
  classical
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have hsub {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) : ∀ᶠ k in l, K ⊆ Ωs k :=
    (hK.eventually_subset_interior_of_subset_interior_innerLimit (hF.mono fun _ h => h.1)
      (hKΩ.trans (hΩ.subset_interior_iff.2 hΩs))).mono fun _ h => h.trans interior_subset
  have hu : ConvexOn ℝ Ω u :=
    hΩc.convexOn_of_tendsto_of_subset_interior_innerLimit (hΩ.subset_interior_iff.2 hΩs)
      hF.frequently fun x hx => hFu.tendsto_at hx
  -- Localize to a convex open neighbourhood `U` of the support that is relatively compact in `Ω`.
  have hK := f.hasCompactSupport.isCompact.convexHull (𝕜 := ℝ)
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open hΩ (convexHull_min hf hΩc)
  set U := thickening δ (convexHull ℝ (tsupport f))
  have hUc : Convex ℝ U := (convex_convexHull ℝ _).thickening δ
  have hUΩ : U ⊆ Ω := (thickening_subset_cthickening _ _).trans hδΩ
  have hfU : tsupport f ⊆ U := (subset_convexHull ℝ _).trans (self_subset_thickening hδ _)
  have hUs : ∀ᶠ k in l, U ⊆ Ωs k :=
    (hsub hK.cthickening hδΩ).mono fun _ => (thickening_subset_cthickening _ _).trans
  have key {S : Set E} [DecidablePred (· ∈ S)] {v : E → ℝ} (hv : ConvexOn ℝ S v) (hUS : U ⊆ S) :
      ∫ x, f x ∂mongeAmpereMeasure μ (fun x => if x ∈ U then (v x : EReal) else ⊤) =
        ∫ x, f x ∂mongeAmpereMeasure μ (fun x => if x ∈ S then (v x : EReal) else ⊤) := by
    rw [mongeAmpereMeasure_ite_eq_restrict μ isOpen_thickening hUc hUS hv]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx (hfU h)
  rw [← key hu hUΩ]
  refine (tendsto_integral_mongeAmpereMeasure_of_convexOn μ isOpen_thickening ?_ (hFu.mono hUΩ)
    f hfU).congr' ?_
  · filter_upwards [hF, hUs] with k hk hUk using hk.subset hUk hUc
  · filter_upwards [hF, hUs] with k hk hUk using key hk hUk

/-- **A Monge–Ampère measure is determined by its integrals of test functions.** Let `μ` be finite
on compact sets, and let `u` and `v` be real functions, not necessarily convex. If the Monge–Ampère
measures of `u` and `v` (extended by `⊤` off `Ω`) give the same integral to every continuous
function with compact support in the interior of `Ω`, then they are equal. -/
theorem _root_.MeasureTheory.Measure.mongeAmpereMeasure_ite_eq_of_forall_integral_eq
    [IsFiniteMeasureOnCompacts μ] {v : E → ℝ}
    (h : ∀ f : C_c(E, ℝ), tsupport f ⊆ interior Ω →
      ∫ x, f x ∂mongeAmpereMeasure μ (fun x => if x ∈ Ω then (u x : EReal) else ⊤) =
        ∫ x, f x ∂mongeAmpereMeasure μ (fun x => if x ∈ Ω then (v x : EReal) else ⊤)) :
    mongeAmpereMeasure μ (fun x => if x ∈ Ω then (u x : EReal) else ⊤) =
      mongeAmpereMeasure μ (fun x => if x ∈ Ω then (v x : EReal) else ⊤) := by
  have h0 (v : E → ℝ) : mongeAmpereMeasure μ
      (fun x => if x ∈ Ω then (v x : EReal) else ⊤) (interior Ω)ᶜ = 0 := by
    simpa only [setOf_ite_ne_top] using mongeAmpereMeasure_compl_interior μ
      (f := fun x => if x ∈ Ω then (v x : EReal) else ⊤)
  have hfin (v : E → ℝ) (K : Set E) (hK : IsCompact K) (hKΩ : K ⊆ interior Ω) :
      mongeAmpereMeasure μ (fun x => if x ∈ Ω then (v x : EReal) else ⊤) K < ∞ := by
    by_cases hv : mongeAmpereMeasure μ (fun x => if x ∈ Ω then (v x : EReal) else ⊤) = 0
    · simp [hv]
    have hμ : μ ≪ (addHaar : Measure E) := not_not.1 fun hμ =>
      hv (mongeAmpereMeasure_eq_zero_of_not_absolutelyContinuous μ hμ)
    exact mongeAmpereMeasure_lt_top μ (convexOn_iff_convex_epigraph_ite.1
      (μ.convexOn_of_mongeAmpereMeasure_ne_zero hv)) ite_ne_bot hμ hK (by rwa [setOf_ite_ne_top])
  exact ext_of_integral_eq_on_compactlySupported_of_isOpen isOpen_interior (h0 u) (h0 v) (hfin u)
    (hfin v) h

/-- **Identification of the limit measure.** Let `F k → u` locally uniformly on an open set `Ω`,
where the `F k` are eventually convex on `Ω`, and let `ρ` be a finite measure carried by `Ω`.
Suppose that eventually the total mass of `MA_{F k}` is at most that of `ρ`, and that for every
compact `K ⊆ Ω` and every `δ > 0`, eventually `ρ K ≤ MA_{F k} (cthickening δ K)`.
Then `MA_u = ρ`. -/
theorem mongeAmpereMeasure_eq_of_tendstoLocallyUniformlyOn [IsFiniteMeasureOnCompacts μ]
    [l.NeBot] {ρ : Measure E} [IsFiniteMeasure ρ] (hΩ : IsOpen Ω) (hρ : ρ Ωᶜ = 0)
    (hF : ∀ᶠ k in l, ConvexOn ℝ Ω (F k))
    (hFu : TendstoLocallyUniformlyOn F u l Ω)
    (hle : ∀ᶠ k in l,
      mongeAmpereMeasure μ (fun x => if x ∈ Ω then (F k x : EReal) else ⊤) univ ≤ ρ univ)
    (hge : ∀ K ⊆ Ω, IsCompact K → ∀ δ > 0, ∀ᶠ k in l, ρ K ≤
      mongeAmpereMeasure μ (fun x => if x ∈ Ω then (F k x : EReal) else ⊤) (cthickening δ K)) :
    mongeAmpereMeasure μ (fun x => if x ∈ Ω then (u x : EReal) else ⊤) = ρ := by
  by_cases hμ : μ ≪ (addHaar : Measure E)
  swap
  · simp only [mongeAmpereMeasure_eq_zero_of_not_absolutelyContinuous μ hμ] at hge ⊢
    exact (le_antisymm (Measure.le_of_forall_isCompact_subset hρ fun K hKΩ hK =>
      (hge K hKΩ hK 1 one_pos).exists.choose_spec) (Measure.zero_le ρ)).symm
  have hu : ConvexOn ℝ Ω u := convexOn_of_tendsto hF.frequently fun x hx => hFu.tendsto_at hx
  set M := mongeAmpereMeasure μ (fun x => if x ∈ Ω then (u x : EReal) else ⊤)
  have hM : M Ωᶜ = 0 := by
    simpa only [setOf_ite_ne_top, hΩ.interior_eq] using mongeAmpereMeasure_compl_interior μ
      (f := fun x => if x ∈ Ω then (u x : EReal) else ⊤)
  have hρM : ρ ≤ M := by
    refine Measure.le_of_forall_isCompact_subset hρ fun K hKΩ hK => ?_
    obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
    have hfin : M (cthickening δ K) ≠ ∞ := (mongeAmpereMeasure_lt_top μ
      (convexOn_iff_convex_epigraph_ite.1 hu) ite_ne_bot hμ hK.cthickening
      (by rwa [setOf_ite_ne_top, hΩ.interior_eq])).ne
    refine ge_of_tendsto (x := 𝓝[>] 0) ((tendsto_measure_cthickening_of_isClosed ⟨δ, hδ, hfin⟩
      hK.isClosed).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with η hη
    calc ρ K = limsup (fun _ => ρ K) l := (limsup_const _).symm
      _ ≤ _ := limsup_le_limsup (hge K hKΩ hK η hη.1)
      _ ≤ _ := limsup_mongeAmpereMeasure_le μ hμ hΩ hF hFu hK.cthickening
        ((cthickening_mono hη.2.le K).trans hδΩ)
  refine (Measure.eq_of_le_of_measure_univ_eq hρM (le_antisymm (hρM univ) ?_)).symm
  calc M univ = M Ω := by rw [← measure_inter_conull hM, univ_inter]
    _ ≤ _ := mongeAmpereMeasure_le_liminf μ hμ hΩ hF hFu hΩ subset_rfl
    _ ≤ liminf (fun _ => ρ univ) l :=
      liminf_le_liminf (hle.mono fun k hk => (measure_mono (subset_univ _)).trans hk)
    _ = ρ univ := liminf_const _

end TauCeti
