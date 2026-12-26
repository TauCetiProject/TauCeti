/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Converse
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple
import TauCeti.Analysis.PDE.PoissonIntegral.Ball
import TauCeti.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Integral.SubMeanValue.Basic
import TauCeti.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Continuous subharmonic functions

Let `E` be a finite-dimensional real inner product space with its volume measure. This file
defines continuous subharmonic functions `u : E → ℝ` on a set `U` by the local sub-mean-value
inequality: `u` is continuous on `U`, and at every `x ∈ U` the value `u x` is at most the average
of `u` over `ball x r` for arbitrarily small radii `r > 0`. No differentiability is assumed, so
the class is closed under pointwise maxima, which is what Perron's method for the Dirichlet
problem needs.

The main result is the **comparison principle**: a subharmonic function on a bounded open set
`U` that lies below a harmonic function `h` on `frontier U`, both continuous on `closure U`, lies
below `h` on all of `closure U`. Applied to balls, it shows that the definition used here implies
the one of Gilbarg–Trudinger, Section 2.8: a subharmonic function lies below every harmonic
function that dominates it on the boundary sphere of a ball. The proof reduces to the maximum
principle for the sub-mean-value property on a compact superlevel set
(`IsCompact.exists_mem_frontier_isMaxOn_of_le_setAverage_ball`).

The comparison principle also holds between a subharmonic function `u` and a *superharmonic*
function `w` (one with `-w` subharmonic): if `u ≤ w` on `frontier U`, both continuous on
`closure U`, then `u ≤ w` on `closure U`. This is the form needed to compare members of the Perron
family with upper barriers.

## Main declarations

* `TauCeti.SubharmonicOn`: continuous functions with the local sub-mean-value inequality.
* `InnerProductSpace.HarmonicOnNhd.subharmonicOn`: harmonic functions are subharmonic.
* `TauCeti.SubharmonicOn.frequently_le_setAverage_of_le`: a continuous function touching a
  subharmonic function from above satisfies the sub-mean-value inequality at the contact point.
* `TauCeti.SubharmonicOn.congr`, `TauCeti.subharmonicOn_of_locally_subharmonicOn`: on open sets,
  subharmonicity depends only on the values of the function, and it is a local property.
* `ConvexOn.subharmonicOn`: a convex function on an open set is subharmonic, by Jensen's
  inequality, since the centre of a ball is its barycentre.
* `ContDiffOn.subharmonicOn_of_laplacian_nonneg`: a `C²` function with nonnegative Laplacian on an
  open set is subharmonic, by the sub-mean-value inequality on balls.
* `TauCeti.SubharmonicOn.sup`: the pointwise maximum of two subharmonic functions is subharmonic.
* `TauCeti.SubharmonicOn.const_smul`: a nonnegative multiple of a subharmonic function is
  subharmonic.
* `TauCeti.SubharmonicOn.sub_harmonicOnNhd`: subtracting a harmonic function preserves
  subharmonicity.
* `TauCeti.SubharmonicOn.piecewise_ball`: replacing a subharmonic function inside a ball by a
  harmonic function with the same boundary values preserves subharmonicity.
* `TauCeti.SubharmonicOn.le_piecewise_ball`: such a harmonic replacement dominates the original
  function everywhere.
* `TauCeti.SubharmonicOn.le_of_le_frontier`: the comparison principle on a bounded open set.
* `TauCeti.eqOn_closure_of_laplacian_eq_of_eqOn_frontier`: uniqueness for Poisson's equation on a
  bounded open set.
* `TauCeti.SubharmonicOn.le_of_le_sphere`: the comparison principle on a ball.
* `TauCeti.SubharmonicOn.le_of_le_frontier_of_subharmonicOn_neg`: the comparison principle
  between a subharmonic and a superharmonic function on a bounded open set.
* `TauCeti.SubharmonicOn.le_of_forall_frontier_eventually_le`: the same comparison principle with
  boundary conditions in `limsup` form, for functions not continuous up to the boundary.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Section 2.8.
-/

public section

namespace TauCeti

open InnerProductSpace MeasureTheory Metric Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {u v w h : E → ℝ} {U V : Set E}

/-- A function `u` is **subharmonic** on `U` if it is continuous on `U` and satisfies the local
sub-mean-value inequality there: at every `x ∈ U`, the value `u x` is at most the average of `u`
over `ball x r` for arbitrarily small radii `r > 0`. -/
structure SubharmonicOn (u : E → ℝ) (U : Set E) : Prop where
  /-- A subharmonic function is continuous. -/
  continuousOn : ContinuousOn u U
  /-- The local sub-mean-value inequality. -/
  frequently_le_setAverage : ∀ x ∈ U, ∃ᶠ r in 𝓝[>] 0, u x ≤ ⨍ y in ball x r, u y

/-- A function subharmonic on a set is subharmonic on every subset. -/
theorem SubharmonicOn.mono (hu : SubharmonicOn u U) (hVU : V ⊆ U) : SubharmonicOn u V :=
  ⟨hu.continuousOn.mono hVU, fun x hx ↦ hu.frequently_le_setAverage x (hVU hx)⟩

/-- A superharmonic function, one whose negation is subharmonic, is continuous. -/
theorem SubharmonicOn.continuousOn_of_neg (hw : SubharmonicOn (-w) U) : ContinuousOn w U := by
  simpa using hw.continuousOn.neg

/-- A harmonic function is subharmonic. -/
theorem _root_.InnerProductSpace.HarmonicOnNhd.subharmonicOn (hu : HarmonicOnNhd u U) :
    SubharmonicOn u U := by
  -- `u` is harmonic on the open set of points where it is harmonic, which contains `U`.
  obtain ⟨hc, hmean⟩ := (harmonicOnNhd_iff_continuousOn_setAverage_ball_eq (μ := volume)
    (isOpen_setOfPred_harmonicAt (f := u))).1 fun x hx ↦ hx
  exact ⟨hc.mono hu, fun x hx ↦ (hmean x (hu x hx)).mono fun _ h ↦ h.ge⟩

/-- On an open set, a function equal to a subharmonic function is subharmonic. -/
theorem SubharmonicOn.congr (hu : SubharmonicOn u U) (hU : IsOpen U) (h : EqOn v u U) :
    SubharmonicOn v U := by
  refine ⟨hu.continuousOn.congr h, fun x hx ↦ ?_⟩
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x hx
  refine ((hu.frequently_le_setAverage x hx).and_eventually (Ioo_mem_nhdsGT hε)).mono
    fun r ⟨hr, hrε⟩ ↦ ?_
  rwa [h hx, setAverage_congr_fun measurableSet_ball
    (ae_of_all _ fun y hy ↦ h (hεU (ball_subset_ball hrε.2.le hy)))]

/-- Subharmonicity is a local property: a function subharmonic on `U ∩ V` for an open
neighbourhood `V` of each point of `U` is subharmonic on `U`. -/
theorem subharmonicOn_of_locally_subharmonicOn
    (h : ∀ x ∈ U, ∃ V, IsOpen V ∧ x ∈ V ∧ SubharmonicOn u (U ∩ V)) : SubharmonicOn u U := by
  refine ⟨continuousOn_of_locally_continuousOn fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨V, hV, hxV, hu⟩ := h x hx
    exact ⟨V, hV, hxV, hu.continuousOn⟩
  · obtain ⟨V, -, hxV, hu⟩ := h x hx
    exact hu.frequently_le_setAverage x ⟨hx, hxV⟩

/-- **A convex function is subharmonic.** If `g` is convex on the open set `U`, then `g` is
subharmonic on `U`; it is automatically continuous there, `E` being finite-dimensional. -/
theorem _root_.ConvexOn.subharmonicOn {g : E → ℝ} (hg : ConvexOn ℝ U g) (hU : IsOpen U) :
    SubharmonicOn g U := by
  have hgc := hg.continuousOn hU
  refine ⟨hgc, fun x hx ↦ ?_⟩
  obtain ⟨ε, hε, hεU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
  refine Eventually.frequently ?_
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  have hrU : closedBall x r ⊆ U := (closedBall_subset_closedBall hr.2.le).trans hεU
  -- Jensen's inequality on the ball, whose barycentre is its centre `x`.
  have hJ := (hg.subset hrU (convex_closedBall x r)).map_set_average_le (f := fun y ↦ y)
    (hgc.mono hrU) isClosed_closedBall (measure_ball_pos volume x hr.1).ne'
    measure_ball_lt_top.ne (ae_restrict_of_forall_mem measurableSet_ball
      fun y hy ↦ ball_subset_closedBall hy)
    ((continuous_id.continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set
      ball_subset_closedBall)
    (((hgc.mono hrU).integrableOn_compact (isCompact_closedBall x r)).mono_set
      ball_subset_closedBall)
  rwa [setAverage_ball_id (measure_ball_pos volume x hr.1).ne' measure_ball_lt_top.ne] at hJ

open Laplacian in
/-- **A `C²` function with nonnegative Laplacian is subharmonic.** If `u` is `C²` on the open set
`U` and `0 ≤ Δ u` on `U`, then `u` is subharmonic on `U`. -/
theorem _root_.ContDiffOn.subharmonicOn_of_laplacian_nonneg (hu : ContDiffOn ℝ 2 u U)
    (hU : IsOpen U) (hΔ : ∀ x ∈ U, 0 ≤ Δ u x) : SubharmonicOn u U := by
  refine ⟨hu.continuousOn, fun x hx ↦ ?_⟩
  obtain ⟨ε, hε, hεU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
  refine Eventually.frequently ?_
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  have hrU : closedBall x r ⊆ U := (closedBall_subset_closedBall hr.2.le).trans hεU
  -- The sub-mean-value inequality on the ball, divided by its positive volume.
  have h := mul_le_setIntegral_ball_of_laplacian_nonneg (μ := volume)
    (hu.mono (ball_subset_closedBall.trans hrU)) (hu.continuousOn.mono hrU)
    fun y hy ↦ hΔ y (hrU (ball_subset_closedBall hy))
  have hpos : 0 < volume.real (ball x r) :=
    ENNReal.toReal_pos (measure_ball_pos volume x hr.1).ne' measure_ball_lt_top.ne
  rw [setAverage_eq, smul_eq_mul, le_inv_mul_iff₀ hpos]
  exact h

/-- A function `w`, continuous on the open set `U`, that lies above a subharmonic function `v` on
`U` and touches it at `x ∈ U` satisfies the sub-mean-value inequality at `x`. -/
theorem SubharmonicOn.frequently_le_setAverage_of_le (hv : SubharmonicOn v U) (hU : IsOpen U)
    (hw : ContinuousOn w U) (hvw : ∀ y ∈ U, v y ≤ w y) {x : E} (hx : x ∈ U) (hwx : w x = v x) :
    ∃ᶠ r in 𝓝[>] 0, w x ≤ ⨍ y in ball x r, w y := by
  obtain ⟨ε, hε, hεU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
  refine ((hv.frequently_le_setAverage x hx).and_eventually (Ioo_mem_nhdsGT hε)).mono
    fun r ⟨_, hrε⟩ ↦ ?_
  have hrU : closedBall x r ⊆ U := (closedBall_subset_closedBall hrε.2.le).trans hεU
  have hint : ∀ f : E → ℝ, ContinuousOn f U → IntegrableOn f (ball x r) := fun f hf ↦
    ((hf.mono hrU).integrableOn_compact (isCompact_closedBall x r)).mono_set ball_subset_closedBall
  -- The average of `w - v ≥ 0` over the ball is at least one of its values.
  obtain ⟨y, hy, hle⟩ := exists_le_setAverage (measure_ball_pos volume x hrε.1).ne'
    measure_ball_lt_top.ne ((hint w hw).sub (hint v hv.continuousOn))
  rw [setAverage_sub (hint w hw) (hint v hv.continuousOn), Pi.sub_apply] at hle
  linarith [hvw y (hrU (ball_subset_closedBall hy))]

/-- The pointwise maximum of two subharmonic functions on an open set is subharmonic. -/
theorem SubharmonicOn.sup (hu : SubharmonicOn u U) (hv : SubharmonicOn v U) (hU : IsOpen U) :
    SubharmonicOn (u ⊔ v) U := by
  have huv : ContinuousOn (u ⊔ v) U := hu.continuousOn.sup hv.continuousOn
  -- At `x` the maximum is attained by `u` or by `v`, which lies below `u ⊔ v`.
  refine ⟨huv, fun x hx ↦ ?_⟩
  rcases le_total (v x) (u x) with h | h
  · exact hu.frequently_le_setAverage_of_le hU huv (fun _ _ ↦ le_sup_left) hx (sup_eq_left.2 h)
  · exact hv.frequently_le_setAverage_of_le hU huv (fun _ _ ↦ le_sup_right) hx (sup_eq_right.2 h)

/-- A nonnegative multiple of a subharmonic function is subharmonic. -/
theorem SubharmonicOn.const_smul (hu : SubharmonicOn u U) {c : ℝ} (hc : 0 ≤ c) :
    SubharmonicOn (c • u) U := by
  refine ⟨hu.continuousOn.const_smul c, fun x hx ↦ (hu.frequently_le_setAverage x hx).mono
    fun r hr ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, average_const_mul]
  exact mul_le_mul_of_nonneg_left hr hc

/-- Subtracting a harmonic function from a subharmonic function on an open set gives a
subharmonic function. -/
theorem SubharmonicOn.sub_harmonicOnNhd (hu : SubharmonicOn u U) (hh : HarmonicOnNhd h U)
    (hU : IsOpen U) : SubharmonicOn (u - h) U := by
  refine ⟨hu.continuousOn.sub hh.continuousOn, fun x hx ↦ ?_⟩
  obtain ⟨ε, hε, hεU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
  refine ((hu.frequently_le_setAverage x hx).and_eventually (Ioo_mem_nhdsGT hε)).mono
    fun r ⟨_, hrε⟩ ↦ ?_
  have hrU : closedBall x r ⊆ U := (closedBall_subset_closedBall hrε.2.le).trans hεU
  have hint : ∀ f : E → ℝ, ContinuousOn f U → IntegrableOn f (ball x r) := fun f hf ↦
    ((hf.mono hrU).integrableOn_compact (isCompact_closedBall x r)).mono_set ball_subset_closedBall
  rw [setAverage_sub (hint u hu.continuousOn) (hint h hh.continuousOn),
    (hh.mono hrU).setAverage_ball_eq hrε.1, Pi.sub_apply]
  linarith

variable [Nontrivial E]

/-- **The comparison principle for subharmonic functions.** Let `U` be a bounded open set, `u`
subharmonic and `h` harmonic on `U`, both continuous on `closure U`. If `u ≤ h` on `frontier U`,
then `u ≤ h` on `closure U`. -/
theorem SubharmonicOn.le_of_le_frontier (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hu : SubharmonicOn u U) (huc : ContinuousOn u (closure U)) (hh : HarmonicOnNhd h U)
    (hhc : ContinuousOn h (closure U)) (hle : ∀ x ∈ frontier U, u x ≤ h x) :
    ∀ x ∈ closure U, u x ≤ h x := by
  intro x hx
  by_contra! hlt
  set w := u - h
  have hwc : ContinuousOn w (closure U) := huc.sub hhc
  have hw := hu.sub_harmonicOnNhd hh hU
  -- The superlevel set `K = {w ≥ m}`, with `0 < m < w x`, is a compact subset of `U`.
  set m := w x / 2
  have hwx : 0 < w x := sub_pos.2 hlt
  have hm : 0 < m := half_pos hwx
  set K := closure U ∩ w ⁻¹' Ici m
  have hKc : IsCompact K := hUb.isCompact_closure.of_isClosed_subset
    (hwc.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici) inter_subset_left
  have hKU : K ⊆ U := fun y ⟨hyc, hym⟩ ↦ by
    by_contra hyU
    have : w y ≤ 0 := sub_nonpos.2 (hle y (hU.frontier_eq ▸ ⟨hyc, hyU⟩))
    simp only [mem_preimage, mem_Ici] at hym
    linarith
  have hxK : x ∈ K := ⟨hx, by simp only [mem_preimage, mem_Ici, m]; linarith⟩
  obtain ⟨z, hz, hzmax⟩ := hKc.exists_mem_frontier_isMaxOn_of_le_setAverage_ball (μ := volume)
    ⟨x, hxK⟩ (hwc.mono inter_subset_left)
    fun y hy ↦ hw.frequently_le_setAverage y (hKU (interior_subset hy))
  -- A maximum point `z` of `w` on `K` has `w z ≥ w x > m`, so a neighbourhood of `z` lies in
  -- `K`, contradicting `z ∈ frontier K`.
  have hzK : z ∈ K := hKc.isClosed.frontier_subset hz
  have hzm : m < w z := by
    have : w x ≤ w z := hzmax hxK
    simp only [m]
    linarith
  have hzU := hKU hzK
  have hnhds : K ∈ 𝓝 z := by
    filter_upwards [hU.mem_nhds hzU,
      (hw.continuousOn.continuousAt (hU.mem_nhds hzU)).eventually (lt_mem_nhds hzm)] with y hyU hy
    exact ⟨subset_closure hyU, hy.le⟩
  exact (disjoint_left.1 disjoint_interior_frontier (mem_interior_iff_mem_nhds.2 hnhds)) hz

open Laplacian in
/-- **Uniqueness for Poisson's equation on a bounded open set.** Let `U` be a bounded open set and
let `u`, `v` be of class `C²` on `U` and continuous on `closure U`. If `Δu = Δv` on `U` and
`u = v` on `frontier U`, then `u = v` on `closure U`. Unlike
`TauCeti.eqOn_of_laplacian_eqOn_of_eqOn_frontier`, nothing is assumed at points of
`interior (closure U)` outside `U`. -/
theorem eqOn_closure_of_laplacian_eq_of_eqOn_frontier (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U)
    (huc : ContinuousOn u (closure U)) (hvc : ContinuousOn v (closure U))
    (hΔ : ∀ x ∈ U, Δ u x = Δ v x) (hfr : EqOn u v (frontier U)) : EqOn u v (closure U) := by
  -- The difference `u - v` is harmonic on `U`, so the comparison principle against the zero
  -- function applies to `u - v` and to `v - u`.
  have hh : HarmonicOnNhd (u - v) U := fun x hx ↦ by
    refine ⟨(hu.contDiffAt (hU.mem_nhds hx)).sub (hv.contDiffAt (hU.mem_nhds hx)), ?_⟩
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [(hu.contDiffAt (hU.mem_nhds hy)).laplacian_sub (hv.contDiffAt (hU.mem_nhds hy)),
      hΔ y hy, sub_self, Pi.zero_apply]
  have h0 : HarmonicOnNhd (fun _ : E ↦ (0 : ℝ)) U := fun _ _ ↦ harmonicAt_const 0
  intro x hx
  have h₁ := hh.subharmonicOn.le_of_le_frontier hU hUb (huc.sub hvc) h0 continuousOn_const
    (fun y hy ↦ by simp [hfr hy]) x hx
  have h₂ := hh.neg.subharmonicOn.le_of_le_frontier hU hUb (huc.sub hvc).neg h0
    continuousOn_const (fun y hy ↦ by simp [hfr hy]) x hx
  simp only [Pi.sub_apply, Pi.neg_apply] at h₁ h₂
  linarith

/-- **The comparison principle on a ball.** A function subharmonic on `ball c r` and continuous
on `closedBall c r` lies below every function harmonic on `ball c r` and continuous on
`closedBall c r` that dominates it on `sphere c r`. -/
theorem SubharmonicOn.le_of_le_sphere {c : E} {r : ℝ} (hu : SubharmonicOn u (ball c r))
    (huc : ContinuousOn u (closedBall c r)) (hh : HarmonicOnNhd h (ball c r))
    (hhc : ContinuousOn h (closedBall c r)) (hle : ∀ x ∈ sphere c r, u x ≤ h x) :
    ∀ x ∈ closedBall c r, u x ≤ h x := by
  rcases le_or_gt r 0 with hr | hr
  · -- For `r ≤ 0` the closed ball is contained in the sphere.
    intro x hx
    exact hle x (mem_sphere.2 (le_antisymm (mem_closedBall.1 hx) (hr.trans dist_nonneg)))
  rw [← closure_ball c hr.ne'] at huc hhc ⊢
  exact hu.le_of_le_frontier isOpen_ball isBounded_ball huc hh hhc
    (by rwa [frontier_ball c hr.ne'])

/-- Let `u` be subharmonic on `ball c r` and continuous on `closedBall c r`, and let `H` be
harmonic on `ball c r`, continuous on `closedBall c r` and satisfying `u ≤ H` on `sphere c r`. Then
the function equal to `H` on the ball and `u` elsewhere is everywhere at least `u`. -/
theorem SubharmonicOn.le_piecewise_ball {u H : E → ℝ} {c : E} {r : ℝ}
    [∀ z, Decidable (z ∈ ball c r)] (hu : SubharmonicOn u (ball c r))
    (huc : ContinuousOn u (closedBall c r)) (hH : HarmonicOnNhd H (ball c r))
    (hHc : ContinuousOn H (closedBall c r)) (hle : ∀ y ∈ sphere c r, u y ≤ H y) :
    ∀ z, u z ≤ (ball c r).piecewise H u z := by
  intro z
  by_cases hz : z ∈ ball c r
  · rw [piecewise_eq_of_mem _ _ _ hz]
    exact hu.le_of_le_sphere huc hH hHc hle z (ball_subset_closedBall hz)
  · rw [piecewise_eq_of_notMem _ _ _ hz]

omit [Nontrivial E] in
/-- **Harmonic replacement in a ball preserves subharmonicity.** Let `u` be subharmonic on an open
set `Ω`, let `closedBall c r ⊆ Ω`, let `H` be harmonic on `ball c r` and continuous on
`closedBall c r`, and suppose that `H` and `u` agree on `sphere c r`. Then replacing `u` by `H`
inside `ball c r` leaves it subharmonic on `Ω`. -/
theorem SubharmonicOn.piecewise_ball {u H : E → ℝ} {c : E} {r : ℝ} {Ω : Set E}
    [∀ z, Decidable (z ∈ ball c r)]
    (hΩ : IsOpen Ω) (hu : SubharmonicOn u Ω) (hball : closedBall c r ⊆ Ω)
    (hH : HarmonicOnNhd H (ball c r))
    (hHc : ContinuousOn H (closedBall c r))
    (hHv : EqOn H u (sphere c r)) :
    SubharmonicOn ((ball c r).piecewise H u) Ω := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- In the trivial space every function is constant, hence harmonic and subharmonic.
    have := hE
    exact (harmonicOnNhd_const (s := Ω) ((ball c r).piecewise H u c)).subharmonicOn.congr hΩ
      fun x _ => by rw [Subsingleton.elim x c]
  · have := hE
    let L : E → ℝ := (ball c r).piecewise H u
    -- On the ball, `H` dominates `u` by the comparison principle on a sphere.
    have hle : ∀ z, u z ≤ L z :=
      (hu.mono (ball_subset_closedBall.trans hball)).le_piecewise_ball
        (hu.continuousOn.mono hball) hH hHc (fun y hy => (hHv hy).ge)
    -- The replacement is continuous on `Ω`, since `H` and `u` agree on the frontier sphere.
    have hL_cont : ContinuousOn L Ω := continuousOn_piecewise_ball hHc hHv hu.continuousOn
    refine ⟨hL_cont, fun x hx => ?_⟩
    by_cases hxball : x ∈ ball c r
    · -- Inside the ball, `L` agrees with the harmonic function `H` near `x`.
      have hL_ball : SubharmonicOn L (ball c r) :=
        hH.subharmonicOn.congr isOpen_ball fun z hz => by
          simp only [L]
          rw [piecewise_eq_of_mem _ _ _ hz]
      exact hL_ball.frequently_le_setAverage x hxball
    · -- Outside the ball, `L` agrees with `u` at `x` and dominates `u` on `Ω`.
      have hux : L x = u x := by
        simp only [L]
        rw [piecewise_eq_of_notMem _ _ _ hxball]
      exact hu.frequently_le_setAverage_of_le hΩ hL_cont (fun z _ => hle z) hx hux

/-- If `u` is subharmonic and `-w` is subharmonic on `ball c r`, both continuous on
`closedBall c r`, and `u - w` on `sphere c r` is at most its value at the centre, then `u - w` is
constant on `sphere c r`. The harmonic liftings of `u` and `-w` lie above them, and their sum is
harmonic, agrees with `u - w` on the sphere and attains its maximum at the centre. -/
private lemma SubharmonicOn.sub_eq_of_mem_sphere {c : E} {r : ℝ} (hr : 0 < r)
    (hu : SubharmonicOn u (ball c r)) (huc : ContinuousOn u (closedBall c r))
    (hw : SubharmonicOn (-w) (ball c r)) (hwc : ContinuousOn w (closedBall c r))
    (hle : ∀ x ∈ sphere c r, u x - w x ≤ u c - w c) :
    ∀ x ∈ sphere c r, u x - w x = u c - w c := by
  obtain ⟨H₁, hH₁, hH₁c, hH₁u⟩ :=
    exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
      (huc.mono sphere_subset_closedBall)
  obtain ⟨H₂, hH₂, hH₂c, hH₂w⟩ :=
    exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
      (hwc.neg.mono sphere_subset_closedBall)
  have hc : c ∈ closedBall c r := mem_closedBall_self hr.le
  have hH : ∀ x ∈ sphere c r, (H₁ + H₂) x = u x - w x := fun x hx ↦ by
    rw [Pi.add_apply, hH₁u hx, hH₂w hx, Pi.neg_apply, sub_eq_add_neg]
  -- The sum of the liftings is at most `u c - w c` on the closed ball, and at least at `c`.
  have hHle : ∀ x ∈ closedBall c r, (H₁ + H₂) x ≤ u c - w c :=
    (hH₁.add hH₂).subharmonicOn.le_of_le_sphere (hH₁c.add hH₂c) (harmonicOnNhd_const _)
      continuousOn_const fun x hx ↦ (hH x hx).trans_le (hle x hx)
  have hHc : u c - w c ≤ (H₁ + H₂) c := by
    have h₁ := hu.le_of_le_sphere huc hH₁ hH₁c (fun x hx ↦ (hH₁u hx).ge) c hc
    have h₂ := hw.le_of_le_sphere hwc.neg hH₂ hH₂c (fun x hx ↦ (hH₂w hx).ge) c hc
    rw [Pi.neg_apply] at h₂
    rw [Pi.add_apply]
    linarith
  -- By the strong maximum principle the sum is constant on the ball, hence on its closure.
  have hconst := (eqOn_const_of_harmonicOnNhd_of_isMaxOn_of_isOpen isOpen_ball
    (mem_ball_self hr) (convex_ball c r).isPreconnected (hH₁.add hH₂)
    (isMaxOn_iff.2 fun x hx ↦ (hHle x (ball_subset_closedBall hx)).trans hHc)).of_subset_closure
    (hH₁c.add hH₂c) continuousOn_const ball_subset_closedBall (closure_ball c hr.ne').ge
  intro x hx
  rw [← hH x hx, hconst (sphere_subset_closedBall hx), Function.const_apply]
  exact le_antisymm (hHle c hc) hHc

/-- **The comparison principle between a subharmonic and a superharmonic function.** Let `U` be
a bounded open set, `u` subharmonic on `U` and `w` superharmonic on `U` (that is, `-w` is
subharmonic), both continuous on `closure U`. If `u ≤ w` on `frontier U`, then `u ≤ w` on
`closure U`. -/
theorem SubharmonicOn.le_of_le_frontier_of_subharmonicOn_neg (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hu : SubharmonicOn u U) (huc : ContinuousOn u (closure U))
    (hw : SubharmonicOn (-w) U) (hwc : ContinuousOn w (closure U))
    (hle : ∀ x ∈ frontier U, u x ≤ w x) : ∀ x ∈ closure U, u x ≤ w x := by
  -- The sub-mean-value inequalities of `u` and `-w` may hold along different radii, so they
  -- cannot be added. Instead, near an interior maximum point of `u - w`, both functions are
  -- compared with their harmonic liftings in small balls (`sub_eq_of_mem_sphere`), and the
  -- strong maximum principle shows that the set of maximum points is open.
  by_contra! ⟨x, hx, hlt⟩
  have hfc : ContinuousOn (fun y ↦ u y - w y) (closure U) := huc.sub hwc
  obtain ⟨z, hz, hzmax⟩ := hUb.isCompact_closure.exists_isMaxOn ⟨x, hx⟩ hfc
  have hpos : 0 < u z - w z := (sub_pos.2 hlt).trans_le (hzmax hx)
  -- The set `S` of maximum points of `u - w` on `closure U` lies in `U`, and is closed.
  set S := closure U ∩ (fun y ↦ u y - w y) ⁻¹' {u z - w z}
  have hSU : S ⊆ U := fun y ⟨hyc, hy⟩ ↦ by
    by_contra hyU
    have := hle y (hU.frontier_eq ▸ ⟨hyc, hyU⟩)
    simp only [mem_preimage, mem_singleton_iff] at hy
    linarith
  have hSc : IsClosed S :=
    hfc.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton
  -- `S` is also open: around a point `y ∈ S`, `u - w` is constant on every small sphere.
  have hSo : IsOpen S := by
    refine isOpen_iff_mem_nhds.2 fun y hy ↦ ?_
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds (hSU hy))
    refine mem_of_superset (ball_mem_nhds y hr) fun y' hy' ↦ ?_
    rcases eq_or_ne y' y with rfl | hne
    · exact hy
    have hρ : 0 < dist y' y := dist_pos.2 hne
    have hρU : closedBall y (dist y' y) ⊆ U :=
      (closedBall_subset_ball (mem_ball.1 hy')).trans hrU
    have hmax : ∀ x ∈ sphere y (dist y' y), u x - w x ≤ u y - w y := fun x hx ↦ by
      have : u y - w y = u z - w z := hy.2
      rw [this]
      exact hzmax (subset_closure (hρU (sphere_subset_closedBall hx)))
    have heq := sub_eq_of_mem_sphere hρ (hu.mono (ball_subset_closedBall.trans hρU))
      (hu.continuousOn.mono hρU) (hw.mono (ball_subset_closedBall.trans hρU))
      (hwc.mono (hρU.trans subset_closure)) hmax y' (mem_sphere.2 rfl)
    exact ⟨subset_closure (hρU (mem_closedBall.2 le_rfl)), heq.trans hy.2⟩
  -- A nonempty bounded clopen subset of `E` cannot exist.
  have hS : S = univ := IsClopen.eq_univ ⟨hSc, hSo⟩ ⟨z, hz, rfl⟩
  exact NormedSpace.unbounded_univ ℝ E (hS ▸ hUb.subset hSU)

/-- **The comparison principle with boundary conditions in `limsup` form.** Let `u` be
subharmonic and `w` superharmonic on a bounded open set `U`. If, at every `z ∈ frontier U` and for
every `δ > 0`, eventually `u ≤ w + δ` as `x → z` within `U`, then `u ≤ w` on `U`. Neither function
needs to extend continuously to `closure U`. -/
theorem SubharmonicOn.le_of_forall_frontier_eventually_le (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hu : SubharmonicOn u U) (hw : SubharmonicOn (-w) U)
    (hle : ∀ z ∈ frontier U, ∀ δ > 0, ∀ᶠ x in 𝓝[U] z, u x ≤ w x + δ) :
    ∀ x ∈ U, u x ≤ w x := by
  intro x₀ hx₀
  by_contra! hlt
  set δ := (u x₀ - w x₀) / 2 with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  have hwc := hw.continuousOn_of_neg
  -- The superlevel set `V = {u - w > δ}` contains `x₀`, and its closure stays inside `U`.
  set V := U ∩ (fun x ↦ u x - w x) ⁻¹' Ioi δ
  have hVo : IsOpen V := (hu.continuousOn.sub hwc).isOpen_inter_preimage hU isOpen_Ioi
  have hVU : V ⊆ U := inter_subset_left
  have hx₀V : x₀ ∈ V := ⟨hx₀, by simp only [mem_preimage, mem_Ioi]; linarith⟩
  have hcl : closure V ⊆ U := fun z hz ↦ by
    by_contra hzU
    have hzf : z ∈ frontier U := hU.frontier_eq ▸ ⟨closure_mono hVU hz, hzU⟩
    have := mem_closure_iff_nhdsWithin_neBot.1 hz
    obtain ⟨x, hx, hxV⟩ := (((hle z hzf δ hδpos).filter_mono (nhdsWithin_mono z hVU)).and
      self_mem_nhdsWithin).exists
    have : δ < u x - w x := hxV.2
    linarith
  -- On `frontier V`, `u ≤ w + δ`; the comparison principle on `V` then contradicts `x₀ ∈ V`.
  have hfr : ∀ z ∈ frontier V, u z ≤ (w + fun _ : E ↦ δ) z := fun z hz ↦ by
    have hzV : z ∉ V := (hVo.frontier_eq ▸ hz).2
    have : ¬δ < u z - w z := fun h ↦ hzV ⟨hcl (frontier_subset_closure hz), h⟩
    simp only [Pi.add_apply]
    linarith [not_lt.1 this]
  have hwδ : SubharmonicOn (-(w + fun _ : E ↦ δ)) V := by
    have h := (hw.mono hVU).sub_harmonicOnNhd (harmonicOnNhd_const δ) hVo
    have heq : (-w) - (fun _ ↦ δ) = -(w + fun _ : E ↦ δ) := by
      ext x
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply]
      ring
    rwa [heq] at h
  have h := (hu.mono hVU).le_of_le_frontier_of_subharmonicOn_neg hVo (hUb.subset hVU)
    (hu.continuousOn.mono hcl) hwδ ((hwc.add continuousOn_const).mono hcl) hfr x₀
    (subset_closure hx₀V)
  have : δ < u x₀ - w x₀ := hx₀V.2
  simp only [Pi.add_apply] at h
  linarith

end TauCeti
