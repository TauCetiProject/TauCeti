/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Topology.Semicontinuity.GammaConvergence
import Mathlib.Analysis.Normed.Affine.Convex
import TauCeti.Analysis.Convex.Hull
import TauCeti.Analysis.Convex.LocalUpperBound
import TauCeti.Analysis.Convex.Quasiconvex

/-!
# Γ-convergence of quasiconvex functions

On a proper normed space, quasiconvexity replaces equicoercivity in the convergence of
minimizers. If quasiconvex functions `F n` Γ-converge to `f`, and `f` has a strict minimizer `x`,
then every sequence of points `p n` with `limsup F n (p n) ≤ f x`, in particular every sequence of
minimizers of the `F n`, converges to `x`: if `p n` stayed away from `x`, the segments from a
recovery sequence of `x` to `p n` would meet a fixed sphere around `x`, where quasiconvexity keeps
the values of `F n` low, and a cluster point on the sphere would contradict the strict minimality
of `x`.

## Main results

* `TauCeti.TendstoGamma.tendsto_of_limsup_le`: almost minimizers of quasiconvex functions converge
  to a strict minimizer of the Γ-limit.
* `Convex.gammaLimsup_le_of_dense_limsup_le`: a convex function locally bounded above at one
  point and bounding the pointwise limsup on a dense set bounds the upper epi-limit.
* `TauCeti.exists_mem_nhds_eventually_forall_le_of_mem_interior_gammaLimsup_lt_top`:
  eventually quasiconvex functions are eventually uniformly bounded above near every interior
  point of the effective domain of their upper epi-limit.
-/

public section

open Filter Metric Set Topology

namespace TauCeti

/-- **Convergence of almost minimizers without equicoercivity.** On a proper normed space let
eventually quasiconvex functions `F n` Γ-converge to `f`, and let `x` be a strict minimizer of `f`.
Then points `p n` with `limsup F n (p n) ≤ f x` converge to `x`. -/
theorem TendstoGamma.tendsto_of_limsup_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {F : ℕ → E → EReal} {f : E → EReal} (h : TendstoGamma F f)
    (hF : ∀ᶠ n in atTop, QuasiconvexOn ℝ univ (F n)) {x : E} (hx : ∀ y, y ≠ x → f x < f y)
    {p : ℕ → E} (hp : limsup (fun n ↦ F n (p n)) atTop ≤ f x) : Tendsto p atTop (𝓝 x) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  by_contra hfar
  rw [not_eventually] at hfar
  obtain ⟨u, hu, hle⟩ := h.exists_tendsto_limsup_le x
  -- Infinitely often the segment from `u n` to `p n` meets the sphere around `x` of radius `ε`.
  have hsphere : ∃ᶠ n in atTop, ∃ q ∈ sphere x ε, F n q ≤ max (F n (u n)) (F n (p n)) := by
    refine (hfar.and_eventually (hF.and (hu.eventually (ball_mem_nhds x hε)))).mono ?_
    rintro n ⟨hpn, hFn, hun⟩
    obtain ⟨q, hq, hqε⟩ := (convex_segment (𝕜 := ℝ) (u n) (p n)).isPreconnected.intermediate_value
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
      (continuous_id.dist continuous_const).continuousOn
      ⟨(mem_ball.1 hun).le, not_lt.1 hpn⟩
    exact ⟨q, hqε, hFn.le_max_of_mem_segment (mem_univ _) (mem_univ _) hq⟩
  obtain ⟨φ, hφ, hφq⟩ := extraction_of_frequently_atTop hsphere
  choose q hq hqle using hφq
  obtain ⟨q₀, hq₀, ψ, hψ, hψq⟩ := (isCompact_sphere x ε).tendsto_subseq hq
  have hlt : f x < f q₀ := hx q₀ fun h₀ ↦ by simp [h₀, hε.ne] at hq₀
  obtain ⟨c, hxc, hcq⟩ := exists_between hlt
  -- Along the subsequence the values at the points of the sphere are below `c < f q₀`.
  have hlow : ∀ᶠ n in atTop, max (F n (u n)) (F n (p n)) < c :=
    ((eventually_lt_of_limsup_lt (hle.trans_lt hxc)).and
      (eventually_lt_of_limsup_lt (hp.trans_lt hxc))).mono fun _ hn ↦ max_lt hn.1 hn.2
  have hφψ := (hφ.comp hψ).tendsto_atTop
  refine hcq.not_ge (((h.comp hφψ).le_liminf hψq).trans ?_)
  exact (liminf_le_liminf ((hφψ.eventually hlow).mono fun k hk ↦
    (hqle (ψ k)).trans hk.le)).trans_eq (liminf_const c)

/-- A convex function locally bounded above at some point that bounds the pointwise limsup on
a dense set also bounds the upper epi-limit. The functions `f n` can be arbitrary. -/
theorem _root_.Convex.gammaLimsup_le_of_dense_limsup_le {V : Type*} [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] [SeparatelyContinuousAdd V] [ContinuousSMul ℝ V]
    {f : ℕ → V → EReal} {g : V → EReal} (hg : Convex ℝ {p : V × ℝ | g p.1 ≤ p.2})
    {x₀ : V} {M : ℝ} (hM : ∀ᶠ y in 𝓝 x₀, g y ≤ M) {D : Set V} (hD : Dense D)
    (hfD : ∀ x ∈ D, limsup (fun n ↦ f n x) atTop ≤ g x) : gammaLimsup f ≤ g := by
  intro x
  rw [gammaLimsup_def]
  refine iSup₂_le fun U hU ↦ EReal.le_of_forall_lt_iff_le.1 fun c hc ↦ ?_
  obtain ⟨d, hd, hdD⟩ := hD.inter_open_nonempty _ isOpen_interior
    (hg.interior_inter_sublevel_nonempty_of_eventually_le hM hc hU)
  obtain ⟨hdU, hdc⟩ := interior_subset hd
  rw [mem_ofPred_eq] at hdc
  calc limsup (fun n ↦ ⨅ y ∈ U, f n y) atTop ≤ limsup (fun n ↦ f n d) atTop :=
        limsup_le_limsup (Eventually.of_forall fun n ↦ iInf₂_le d hdU)
    _ ≤ g d := hfD d hdD
    _ ≤ c := hdc.le

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : ℕ → E → EReal} {x : E}

/-- **Equi-boundedness from above.** Eventually quasiconvex functions `f n : E → EReal` on a
finite-dimensional real normed space are eventually bounded above by one real number on a
neighbourhood of every interior point of the set where their upper epi-limit is below `⊤`. -/
theorem exists_mem_nhds_eventually_forall_le_of_mem_interior_gammaLimsup_lt_top
    (hf : ∀ᶠ n in atTop, QuasiconvexOn ℝ univ (f n))
    (hx : x ∈ interior {y | gammaLimsup f y < ⊤}) :
    ∃ U ∈ 𝓝 x, ∃ M : ℝ, ∀ᶠ n in atTop, ∀ y ∈ U, f n y ≤ M := by
  obtain ⟨b, hxb, hbS⟩ :=
    exists_mem_interior_convexHull_affineBasis (mem_interior_iff_mem_nhds.1 hx)
  obtain ⟨ε, hε, hεb⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hxb)
  have hball : closedBall x (ε / 3 + ε / 3) ⊆ convexHull ℝ (range b) :=
    (closedBall_subset_ball (by linarith)).trans hεb
  -- Near each vertex, `f n` eventually takes a value below some real number.
  have hv (i) : ∃ M : ℝ, ∀ᶠ n in atTop, ∃ y ∈ ball (b i) (ε / 3), f n y < M := by
    obtain ⟨M, hM, -⟩ :=
      EReal.exists_between_coe_real (hbS (subset_convexHull ℝ _ (mem_range_self i)))
    refine ⟨M, ?_⟩
    obtain ⟨u, hu, hle⟩ := exists_tendsto_limsup_le_gammaLimsup f (b i)
    filter_upwards [hu.eventually_mem (ball_mem_nhds _ (show 0 < ε / 3 by positivity)),
      eventually_lt_of_limsup_lt (hle.trans_lt hM)] with n h₁ h₂ using ⟨u n, h₁, h₂⟩
  choose M hM using hv
  refine ⟨closedBall x (ε / 3), closedBall_mem_nhds _ (by positivity),
    Finset.univ.sup' Finset.univ_nonempty M, ?_⟩
  filter_upwards [eventually_all.2 hM, hf] with n hn hfn
  choose y hyb hyM using hn
  -- The convex hull of these points contains a ball, on which `f n` is below the largest bound.
  have hsub := closedBall_subset_closure_convexHull_of_forall_exists_dist_le (t := range y)
    (by positivity) hball (by
      rintro _ ⟨i, rfl⟩
      exact ⟨y i, mem_range_self i, (mem_ball.1 (hyb i)).le⟩)
  rw [((finite_range y).isCompact_convexHull (𝕜 := ℝ)).isClosed.closure_eq] at hsub
  have hconv : Convex ℝ {z | f n z ≤ (Finset.univ.sup' Finset.univ_nonempty M : ℝ)} := by
    simpa only [mem_univ, true_and] using
      hfn (Finset.univ.sup' Finset.univ_nonempty M : ℝ)
  refine fun z hz ↦ convexHull_min ?_ hconv (hsub hz)
  rintro _ ⟨i, rfl⟩
  exact (hyM i).le.trans (EReal.coe_le_coe_iff.2 (Finset.le_sup' M (Finset.mem_univ i)))

end TauCeti
