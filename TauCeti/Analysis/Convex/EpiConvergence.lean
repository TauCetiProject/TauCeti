/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Topology.Semicontinuity.EpiConvergence
import Mathlib.Analysis.Normed.Affine.Convex
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.Hull
import TauCeti.Analysis.Convex.LocalUpperBound

/-!
# Epi-convergence of convex functions

On a finite-dimensional real normed space `E`, let `f n : E → EReal` have convex real epigraphs
and let `g : E → EReal` have convex real epigraph, be lower semicontinuous, and have effective
domain `{x | g x ≠ ⊤}` with nonempty interior. Then `f n` epi-converges to `g` exactly when
`f n x → g x` for every `x` of some dense set. The value `⊥` is allowed for all functions; a
lower semicontinuous `g` of this kind that takes the value `⊥` is `⊥` on the closure of its
domain and `⊤` elsewhere, and the equivalence covers that case too.

Convexity makes upper bounds spread: if the functions `f n` are eventually bounded above near
the vertices of a simplex, in the sense that the upper epi-limit is finite there, they are
eventually bounded above, uniformly, on a ball inside the simplex. This turns recovery sequences
into pointwise convergence on the interior of the domain of the epi-limit, and pointwise
convergence on a dense set into the liminf inequality everywhere.

## Main results

* `TauCeti.exists_mem_nhds_eventually_forall_le_of_mem_interior`: eventually quasiconvex
  functions are eventually uniformly bounded above near every interior point of the effective
  domain of their upper epi-limit.
* `TauCeti.EpiTendsto.tendsto_of_mem_interior`: an epi-convergent sequence of eventually convex
  functions converges pointwise on the interior of the effective domain of the limit.
* `Convex.gammaLimsup_le_of_dense_limsup_le`: a convex function locally bounded above at one
  point and bounding the pointwise limsup on a dense set bounds the upper epi-limit.
* `TauCeti.epiTendsto_of_dense_tendsto` and `TauCeti.epiTendsto_iff_exists_dense_tendsto`:
  epi-convergence to a convex lower semicontinuous function whose domain has nonempty interior is
  pointwise convergence on a dense set.

## References

* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren 317, Springer,
  1998, Theorem 7.17 (pp. 252–253).
-/

public section

open Filter Set Topology Metric

namespace TauCeti

/-- A convex function locally bounded above at some point that bounds the pointwise limsup on
a dense set also bounds the upper epi-limit. The functions `f n` can be arbitrary. -/
theorem _root_.Convex.gammaLimsup_le_of_dense_limsup_le {V : Type*} [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] [ContinuousAdd V] [ContinuousSMul ℝ V]
    {f : ℕ → V → EReal} {g : V → EReal} (hg : Convex ℝ {p : V × ℝ | g p.1 ≤ p.2})
    {x₀ : V} {M : ℝ} (hM : ∀ᶠ y in 𝓝 x₀, g y ≤ M) {D : Set V} (hD : Dense D)
    (hfD : ∀ x ∈ D, limsup (fun n ↦ f n x) atTop ≤ g x) : gammaLimsup f ≤ g := by
  intro x
  rw [gammaLimsup_def]
  refine iSup₂_le fun U hU ↦ EReal.le_of_forall_lt_iff_le.1 fun c hc ↦ ?_
  obtain ⟨d, ⟨hdD, hdU⟩, hdc⟩ := hg.exists_mem_inter_apply_lt_of_dense_of_eventually_le hM hD hc hU
  calc limsup (fun n ↦ ⨅ y ∈ U, f n y) atTop ≤ limsup (fun n ↦ f n d) atTop :=
        limsup_le_limsup (Eventually.of_forall fun n ↦ iInf₂_le d hdU)
    _ ≤ g d := hfD d hdD
    _ ≤ c := hdc.le

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : ℕ → E → EReal} {g : E → EReal} {x : E}

/-- **Equi-boundedness from above.** Eventually quasiconvex functions `f n : E → EReal` on a
finite-dimensional real normed space are eventually bounded above by one real number on a
neighbourhood of every interior point of the set where their upper epi-limit is below `⊤`. -/
theorem exists_mem_nhds_eventually_forall_le_of_mem_interior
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

/-- An epi-convergent sequence of functions on a finite-dimensional real normed space
whose real epigraphs are eventually convex converges pointwise at every interior point of the
effective domain of the limit. -/
theorem EpiTendsto.tendsto_of_mem_interior (h : EpiTendsto f g)
    (hf : ∀ᶠ n in atTop, Convex ℝ {p : E × ℝ | f n p.1 ≤ p.2}) (hx : x ∈ interior {y | g y ≠ ⊤}) :
    Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)) := by
  have hγ := epiTendsto_iff.1 h
  have hsup := (epiTendsto_iff_gammaLiminf_eq_and_gammaLimsup_eq.1 h).2
  obtain ⟨U, hU, M, hM⟩ := exists_mem_nhds_eventually_forall_le_of_mem_interior
    (hf.mono fun _ hn ↦ hn.quasiconvexOn_of_convex_epigraph)
    (by simpa only [hsup, lt_top_iff_ne_top] using hx)
  obtain ⟨u, hu, hlim⟩ := hγ.exists_tendsto_limsup_le x
  refine tendsto_of_le_liminf_of_limsup_le (hγ.le_liminf tendsto_const_nhds)
    (EReal.le_of_forall_lt_iff_le.1 fun c hc ↦ ?_)
  obtain ⟨r, hxr, hrc⟩ := EReal.exists_between_coe_real hc
  obtain ⟨T, hT⟩ :=
    (eventually_forall_apply_add_lt_of_convex_epigraph (V := E) (M := M) hrc).exists
  -- `x` lies between the recovery point `u n` and the point `u n + T • (x - u n)` near `x`.
  have hw : Tendsto (fun n ↦ u n + T • (x - u n)) atTop (𝓝 x) := by
    simpa using hu.add (((tendsto_const_nhds (x := x)).sub hu).const_smul T)
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_lt_of_limsup_lt (hlim.trans_lt hxr), hw.eventually_mem hU, hM, hf]
    with n hn hwn hMn hfn
  simpa only [add_sub_cancel] using (hT (f n) hfn (u n) (x - u n) hn.le (hMn _ hwn)).le

/-- Functions on a finite-dimensional real normed space with eventually convex real epigraphs
that converge on a dense set to a lower semicontinuous function `g` with convex real epigraph,
whose effective domain has nonempty interior, epi-converge to `g`. -/
theorem epiTendsto_of_dense_tendsto (hf : ∀ᶠ n in atTop, Convex ℝ {p : E × ℝ | f n p.1 ≤ p.2})
    (hg : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2}) (hgl : LowerSemicontinuous g)
    (hint : (interior {x | g x ≠ ⊤}).Nonempty) {D : Set E} (hD : Dense D)
    (hfD : ∀ x ∈ D, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) : EpiTendsto f g := by
  obtain ⟨x₀, hx₀⟩ := hint
  obtain ⟨B, hB⟩ := hg.exists_eventually_le_real_of_mem_interior hx₀
  have hsup := hg.gammaLimsup_le_of_dense_limsup_le (f := f) hB hD
    (fun x hx ↦ (hfD x hx).limsup_eq.le)
  obtain ⟨V, hV, M, hM⟩ := exists_mem_nhds_eventually_forall_le_of_mem_interior
    (hf.mono fun _ hn ↦ hn.quasiconvexOn_of_convex_epigraph)
    (interior_mono (fun y hy ↦ (hsup y).trans_lt (lt_top_iff_ne_top.2 hy)) hx₀)
  refine epiTendsto_iff.2 ⟨fun x u hu ↦ ?_, gammaLimsup_le_iff.1 hsup⟩
  refine EReal.ge_of_forall_gt_iff_ge.1 fun c hc ↦ le_liminf_of_le (by isBoundedDefault) ?_
  obtain ⟨c₂, hc₂, hc₂x⟩ := EReal.exists_between_coe_real hc
  -- Pick `T` and a point `d` of `D` near `x + T⁻¹ • (x₀ - x)` with `c₂ < g d`, so that
  -- `u n + T • (d - u n)` is eventually near `x₀`, where `f n` is at most `M`.
  have hyT : Tendsto (fun T : ℝ ↦ x + T⁻¹ • (x₀ - x)) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.add ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const (x₀ - x))
  obtain ⟨T, hT, hTx, hT0⟩ := ((eventually_forall_apply_add_lt_of_convex_epigraph (V := E)
    (M := M) hc₂).and ((hyT.eventually (interior_mem_nhds.2 (hgl x c₂ hc₂x))).and
      (eventually_gt_atTop 0))).exists
  have hW : interior {z | (c₂ : EReal) < g z} ∩ {d | x + T • (d - x) ∈ interior V} ∈
      𝓝 (x + T⁻¹ • (x₀ - x)) := by
    refine inter_mem (isOpen_interior.mem_nhds hTx) ((isOpen_interior.preimage
      (by fun_prop)).mem_nhds ?_)
    simpa [smul_smul, hT0.ne'] using mem_interior_iff_mem_nhds.2 hV
  obtain ⟨d, hdD, hdg, hdV⟩ := hD.inter_nhds_nonempty hW
  have hw : Tendsto (fun n ↦ u n + T • (d - u n)) atTop (𝓝 (x + T • (d - x))) :=
    hu.add ((tendsto_const_nhds.sub hu).const_smul T)
  filter_upwards [(hfD d hdD).eventually_const_lt (interior_subset hdg),
    hw.eventually_mem (isOpen_interior.mem_nhds hdV), hM, hf] with n hn hwn hMn hfn
  by_contra! hlt
  have := hT (f n) hfn (u n) (d - u n) hlt.le (hMn _ (interior_subset hwn))
  rw [add_sub_cancel] at this
  exact hn.not_gt this

/-- **Epi-convergence of convex functions is pointwise convergence on a dense set.** On a
finite-dimensional real normed space, let `f n` have convex real epigraphs and let `g` be lower
semicontinuous with convex real epigraph and effective domain of nonempty interior. Then `f n`
epi-converges to `g` exactly when `f n x → g x` for every `x` of some dense set. -/
theorem epiTendsto_iff_exists_dense_tendsto (hf : ∀ n, Convex ℝ {p : E × ℝ | f n p.1 ≤ p.2})
    (hg : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2}) (hgl : LowerSemicontinuous g)
    (hint : (interior {x | g x ≠ ⊤}).Nonempty) :
    EpiTendsto f g ↔
      ∃ D : Set E, Dense D ∧ ∀ x ∈ D, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)) := by
  refine ⟨fun h ↦ ⟨interior {x | g x ≠ ⊤} ∪ {x | g x ≠ ⊤}ᶜ, fun x ↦ ?_, ?_⟩,
    fun ⟨D, hD, hfD⟩ ↦ epiTendsto_of_dense_tendsto (Eventually.of_forall hf) hg hgl hint hD hfD⟩
  · -- The interior of the convex domain is dense in it, and its complement is in the set.
    by_cases hx : g x ≠ ⊤
    · refine closure_mono subset_union_left ?_
      rw [(convex_setOf_ne_top hg).closure_interior_eq_closure_of_nonempty_interior hint]
      exact subset_closure hx
    · exact subset_closure (Or.inr hx)
  · rintro x (hx | hx)
    · exact h.tendsto_of_mem_interior (Eventually.of_forall hf) hx
    · -- Where `g x = ⊤`, the liminf inequality along the constant sequence gives `f n x → ⊤`.
      rw [mem_compl_iff, mem_ofPred_eq, not_not] at hx
      rw [hx]
      refine tendsto_of_le_liminf_of_limsup_le ?_ le_top
      simpa only [hx] using (epiTendsto_iff.1 h).le_liminf (tendsto_const_nhds (x := x))

end TauCeti
