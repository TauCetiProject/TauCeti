/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.LogNorm
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic
public import TauCeti.Analysis.PDE.Perron.Basic
import TauCeti.Analysis.Complex.Inner
import TauCeti.Analysis.InnerProductSpace.HalfSpace
import TauCeti.Analysis.InnerProductSpace.Harmonic.Linear
import TauCeti.Topology.MetricSpace.Bounded

/-!
# Perron's method: barriers and boundary values

Let `Ω` be a bounded open subset of a finite-dimensional real inner product space `E`, and let
`g` be bounded on `frontier Ω`. Perron's theorem (`TauCeti.harmonicOnNhd_perronSolution`) makes
the Perron solution `u = TauCeti.perronSolution Ω g` harmonic in `Ω`, but says nothing about its
boundary values. This file shows that `u` takes the value `g ξ` continuously at every point `ξ`
where `g` is continuous along `frontier Ω` and a **barrier** exists: a superharmonic function `w`,
continuous on `closure Ω`, vanishing at `ξ` and positive on the rest of `closure Ω`. A boundary
point admitting a barrier is called *regular*.

If every boundary point is regular, the Perron solution of continuous boundary data is
therefore continuous on `closure Ω` and equal to `g` on `frontier Ω`, and so solves the Dirichlet
problem `Δu = 0` in `Ω`, `u = g` on `frontier Ω`.

## Exterior sphere condition

If a closed ball `closedBall y R` meets `closure Ω` only at `ξ`, the function
`G(ξ - y) - G(x - y)`, built from the Newtonian kernel `G = TauCeti.newtonianKernel n` with pole
at `y`, is a barrier at `ξ` in `ℝⁿ` for `n ≠ 2`. In a two-dimensional space the logarithmic
function `log ‖x - y‖ - log ‖ξ - y‖` plays the same role. In every dimension `n`, the Dirichlet
problem in `ℝⁿ` is therefore solvable on every bounded open set satisfying this exterior sphere
condition at each boundary point.

A ball `ball c r` satisfies the exterior sphere condition at each `ξ ∈ sphere c r`, with the pole
`y = Equiv.pointReflection ξ c = 2 ξ - c`, the reflection of the centre through `ξ`: see
`TauCeti.dist_lt_dist_pointReflection` in `TauCeti.Analysis.Convex.PointReflection`.

The supporting-hyperplane function `x ↦ R ^ 2 - ⟪q - c, x - c⟫_ℝ` is a barrier on any ball
`ball c R` in a finite-dimensional real inner product space at any point `q` of the boundary
sphere (`TauCeti.isBarrier_sq_sub_inner_sub`). In the plane, specializing to `E = ℂ` and
rescaling gives
the tangent-disc barrier `z ↦ z.im` at the origin on the disc `ball (r * I) r`
(`TauCeti.isBarrier_im_ball_ofReal_mul_I`).
The strict inequality it rests on is `TauCeti.inner_sub_lt_sq_of_mem_closedBall_of_ne` in
`TauCeti.Analysis.InnerProductSpace.HalfSpace`: any two distinct points `q` and `x` of
`closedBall c R` satisfy `⟪q - c, x - c⟫_ℝ < R ^ 2`.

## Main declarations

* `TauCeti.IsBarrier`: a barrier at a point relative to `Ω`.
* `TauCeti.IsBarrier.mono`: a barrier relative to `Ω` is a barrier relative to every subset.
* `TauCeti.IsBarrier.const_mul`: a positive multiple of a barrier is a barrier.
* `TauCeti.IsBarrier.eventually_forall_le`: the local upper barrier criterion, uniformly for a
  family of subharmonic functions.
* `TauCeti.IsBarrier.eventually_le`: the local upper barrier criterion.
* `TauCeti.isBarrier_ite_of_notMem_closure`: a point outside `closure Ω` admits a barrier.
* `TauCeti.tendsto_perronSolution_of_isBarrier`: at a point with a barrier where the boundary
  data is continuous, the Perron solution tends to the boundary value.
* `TauCeti.perronSolution_eq_of_isBarrier`: there the Perron solution equals the boundary value.
* `TauCeti.eqOn_frontier_perronSolution`: if every boundary point admits a barrier, the Perron
  solution of continuous boundary data equals the data on `frontier Ω`.
* `TauCeti.continuousOn_perronSolution`: if every boundary point admits a barrier, the Perron
  solution of continuous boundary data is continuous on `closure Ω`.
* `TauCeti.exists_harmonicOnNhd_continuousOn_closure_eqOn_frontier`: **the Dirichlet problem**
  is solvable when every boundary point admits a barrier.
* `TauCeti.isBarrier_sq_sub_inner_sub`: the supporting-hyperplane barrier on an arbitrary ball in
  a finite-dimensional real inner product space.
* `TauCeti.isBarrier_im_ball_ofReal_mul_I`: the tangent-disc barrier `z ↦ z.im` at the origin on
  the disc `ball (r * I) r`.
* `TauCeti.isBarrier_newtonianKernel_sub`: the exterior sphere barrier in `ℝⁿ`, `n ≠ 2`.
* `TauCeti.isBarrier_log_norm_sub`: the logarithmic exterior sphere barrier in two dimensions.
* `TauCeti.exists_harmonicOnNhd_continuousOn_closure_eqOn_frontier_of_exterior_sphere`: the
  Dirichlet problem is solvable on bounded open subsets of `ℝⁿ` satisfying the exterior sphere
  condition.

## References

* O. Perron, *Eine neue Behandlung der ersten Randwertaufgabe für Δu = 0*, Math. Z. 18 (1923).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Section 2.8, Lemma 2.13 and Theorem 2.14, and the exterior sphere barrier following it.
-/

public section

namespace TauCeti

open InnerProductSpace Metric Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Set E} {g w : E → ℝ} {ξ : E}

variable [MeasurableSpace E] [BorelSpace E]

/-- A **barrier** at the point `ξ` relative to `Ω`: a function `w` that is superharmonic on `Ω`
(`-w` is subharmonic), continuous on `closure Ω`, zero at `ξ` and positive at every other point
of `closure Ω`. A point of `frontier Ω` admitting a barrier is a *regular* boundary point. -/
structure IsBarrier (Ω : Set E) (ξ : E) (w : E → ℝ) : Prop where
  /-- A barrier is superharmonic on `Ω`. -/
  subharmonicOn_neg : SubharmonicOn (-w) Ω
  /-- A barrier is continuous on `closure Ω`. -/
  continuousOn : ContinuousOn w (closure Ω)
  /-- A barrier vanishes at its point. -/
  apply_self : w ξ = 0
  /-- A barrier is positive on `closure Ω` away from its point. -/
  pos : ∀ x ∈ closure Ω, x ≠ ξ → 0 < w x

/-- A barrier relative to `Ω` is a barrier relative to every subset of `Ω`. -/
theorem IsBarrier.mono {Ω' : Set E} (hw : IsBarrier Ω ξ w) (h : Ω' ⊆ Ω) : IsBarrier Ω' ξ w :=
  ⟨hw.subharmonicOn_neg.mono h, hw.continuousOn.mono (closure_mono h), hw.apply_self,
    fun x hx ↦ hw.pos x (closure_mono h hx)⟩

/-- Multiplying a barrier by a positive constant is a barrier. -/
theorem IsBarrier.const_mul {k : ℝ} (hk : 0 < k) (hw : IsBarrier Ω ξ w) :
    IsBarrier Ω ξ (fun x ↦ k * w x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hw.subharmonicOn_neg.const_smul hk.le
    have hfun : -(fun x : E ↦ k * w x) = k • (-w) := by
      funext x
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rwa [hfun]
  · have h := hw.continuousOn.const_smul k
    have hfun : (fun x : E ↦ k * w x) = k • w := by
      funext x
      simp [smul_eq_mul]
    rwa [hfun]
  · simp [hw.apply_self]
  · intro x hx hxp
    exact mul_pos hk (hw.pos x hx hxp)

open scoped Classical in
/-- **A point away from `closure Ω` admits a barrier.** At a point outside `closure Ω`, the
function equal to `0` there and to `1` elsewhere is a barrier relative to the open set `Ω`. -/
theorem isBarrier_ite_of_notMem_closure (hΩ : IsOpen Ω)
    (hξ : ξ ∉ closure Ω) : IsBarrier Ω ξ fun x ↦ if x = ξ then 0 else 1 := by
  have hne : ∀ x ∈ closure Ω, x ≠ ξ := fun x hx h ↦ hξ (h ▸ hx)
  have h1 : SubharmonicOn (fun _ : E ↦ (-1 : ℝ)) Ω := (harmonicOnNhd_const (-1 : ℝ)).subharmonicOn
  have h2 : ContinuousOn (fun _ : E ↦ (1 : ℝ)) (closure Ω) := continuousOn_const
  refine ⟨h1.congr hΩ fun x hx ↦ ?_, h2.congr fun x hx ↦ ?_, by simp, fun x hx _ ↦ ?_⟩
  · simp [hne x (subset_closure hx)]
  · simp [hne x hx]
  · simp [hne x hx]

/-- The function `c + k w`, for `k ≥ 0` and a barrier `w`, is superharmonic on the open set
`Ω`. -/
private lemma IsBarrier.subharmonicOn_neg_const_add_mul (hΩ : IsOpen Ω) (hw : IsBarrier Ω ξ w)
    (c : ℝ) {k : ℝ} (hk : 0 ≤ k) : SubharmonicOn (-fun x ↦ c + k * w x) Ω := by
  have h := (hw.subharmonicOn_neg.const_smul hk).sub_harmonicOnNhd (harmonicOnNhd_const c) hΩ
  have heq : (k • -w) - (fun _ ↦ c) = -fun x ↦ c + k * w x := by
    ext x
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  rwa [heq] at h

section Nontrivial

variable [Nontrivial E]

/-- Near a point `ξ` with a barrier `w`, where the boundary data `g` is continuous along
`frontier Ω`, the Perron solution is within `ε + k w` of `g ξ` on `closure Ω`, for some `k`. -/
private lemma exists_abs_perronSolution_sub_le (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : Bornology.IsBounded (g '' frontier Ω)) (hw : IsBarrier Ω ξ w)
    (hgξ : ContinuousWithinAt g (frontier Ω) ξ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k, ∀ x ∈ closure Ω, |perronSolution Ω g x - g ξ| ≤ ε + k * w x := by
  -- Choose `δ` with `|g x - g ξ| < ε` on boundary points within `δ` of `ξ`, and `k ≥ 0` with
  -- `k w ≥ |g ξ| + sup |g|` on `closure Ω` away from `ball ξ δ`. Then `g ξ - ε - k w` is a
  -- member of the Perron family, so lies below the Perron solution, while the superharmonic
  -- function `g ξ + ε + k w` lies above every member of the family by the comparison principle
  -- `SubharmonicOn.le_of_le_frontier_of_subharmonicOn_neg`, so above the Perron solution.
  obtain ⟨M, hM0, hM⟩ := hg.exists_pos_norm_le
  have hgM : ∀ x ∈ frontier Ω, |g x| ≤ M := fun x hx ↦ hM _ (mem_image_of_mem g hx)
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuousWithinAt_iff.1 hgξ ε hε
  -- On the compact set `closure Ω \ ball ξ δ`, the barrier is at least some `m > 0`.
  obtain ⟨m, hm, hmw⟩ :=
    (hb.isCompact_closure.diff (isOpen_ball (x := ξ) (ε := δ))).exists_forall_le'
    (hw.continuousOn.mono sdiff_subset) fun x hx ↦
      hw.pos x hx.1 fun h ↦ hx.2 (by rw [h]; exact mem_ball_self hδ)
  set k := (|g ξ| + M) / m
  have hk : 0 ≤ k := by positivity
  have hw0 : ∀ x ∈ closure Ω, 0 ≤ k * w x := fun x hx ↦ mul_nonneg hk <| by
    rcases eq_or_ne x ξ with rfl | hxξ
    · exact hw.apply_self.ge
    · exact (hw.pos x hx hxξ).le
  have hfar : ∀ x ∈ closure Ω, x ∉ ball ξ δ → |g ξ| + M ≤ k * w x := fun x hx hxδ ↦ by
    rw [div_mul_eq_mul_div, le_div_iff₀ hm]
    exact mul_le_mul_of_nonneg_left (hmw x ⟨hx, hxδ⟩) (by positivity)
  -- On `frontier Ω`, the boundary data lies within `ε + k w` of `g ξ`.
  have hfr : ∀ x ∈ frontier Ω, |g x - g ξ| ≤ ε + k * w x := fun x hx ↦ by
    have hxc : x ∈ closure Ω := frontier_subset_closure hx
    by_cases hxδ : x ∈ ball ξ δ
    · have := hδg hx hxδ
      rw [Real.dist_eq] at this
      linarith [hw0 x hxc]
    · have := hfar x hxc hxδ
      have := hgM x hx
      rw [abs_le] at *
      constructor <;> linarith [abs_nonneg (g ξ), le_abs_self (g ξ), neg_abs_le (g ξ)]
  -- The subharmonic function `g ξ - ε - k w` is a member of the Perron family.
  have hlow : (fun x ↦ (g ξ - ε) + -k * w x) ∈ perronFamily Ω g := by
    refine mem_perronFamily.2
      ⟨?_, continuousOn_const.add (hw.continuousOn.const_smul (-k)), fun x hx ↦ ?_⟩
    · have := hw.subharmonicOn_neg_const_add_mul hΩ (ε - g ξ) hk
      convert this using 2 with x
      simp only [Pi.neg_apply]
      ring
    · linarith [(abs_le.1 (hfr x hx)).1]
  refine ⟨k, fun x hx ↦ abs_le.2 ⟨?_, ?_⟩⟩
  · have := le_perronSolution hΩ hb hg.bddAbove hlow hx
    linarith
  -- The superharmonic function `g ξ + ε + k w` lies above every member of the Perron family.
  have hup : perronSolution Ω g x ≤ (g ξ + ε) + k * w x :=
    perronSolution_le_of_forall_le ⟨_, hlow⟩ fun v hv ↦
      have hv := mem_perronFamily.1 hv
      hv.1.le_of_le_frontier_of_subharmonicOn_neg hΩ hb hv.2.1
        (hw.subharmonicOn_neg_const_add_mul hΩ (g ξ + ε) hk)
        (continuousOn_const.add (hw.continuousOn.const_smul k))
        (fun y hy ↦ (hv.2.2 y hy).trans (by linarith [(abs_le.1 (hfr y hy)).2])) x hx
  linarith

/-- **Boundary values of the Perron solution.** Let `Ω` be a bounded open set and `g` bounded on
`frontier Ω`. At a point `ξ` admitting a barrier, where `g` is continuous along `frontier Ω`, the
Perron solution tends to `g ξ` as its argument tends to `ξ` within `closure Ω`. -/
theorem tendsto_perronSolution_of_isBarrier (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : Bornology.IsBounded (g '' frontier Ω)) (hw : IsBarrier Ω ξ w)
    (hgξ : ContinuousWithinAt g (frontier Ω) ξ) :
    Tendsto (perronSolution Ω g) (𝓝[closure Ω] ξ) (𝓝 (g ξ)) := by
  by_cases hξ : ξ ∉ closure Ω
  · rw [notMem_closure_iff_nhdsWithin_eq_bot.1 (by rwa [closure_closure])]
    exact tendsto_bot
  rw [not_not] at hξ
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨k, hk⟩ := exists_abs_perronSolution_sub_le hΩ hb hg hw hgξ (half_pos hε)
  -- The barrier tends to `w ξ = 0` at `ξ`.
  have hw0 : Tendsto (fun x ↦ k * w x) (𝓝[closure Ω] ξ) (𝓝 0) := by
    simpa [hw.apply_self] using ((hw.continuousOn ξ hξ).tendsto).const_mul k
  filter_upwards [self_mem_nhdsWithin, hw0.eventually (gt_mem_nhds (half_pos hε))] with x hx hkx
  rw [Real.dist_eq]
  linarith [hk x hx]

/-- **Uniform local upper barrier criterion.** If `b` is a barrier at `p`, every member of a family
`F` is subharmonic on the bounded open set `D`, continuous on `closure D`, bounded above by the
same `M` on `frontier D`, and bounded by `g` on `frontier D`, and `g` is continuous at `p` along
`frontier D`,
then for every `ε > 0`, near `p` all members of `F` are bounded by `g p + ε` along `closure D`. -/
theorem IsBarrier.eventually_forall_le {D : Set E} {p : E} {b : E → ℝ} (hb : IsBarrier D p b)
    (hD : IsOpen D) (hD_bdd : Bornology.IsBounded D) {F : Set (E → ℝ)} {g : E → ℝ} {M : ℝ}
    (hsub : ∀ v ∈ F, TauCeti.SubharmonicOn v D)
    (hcont : ∀ v ∈ F, ContinuousOn v (closure D))
    (hM : ∀ v ∈ F, ∀ x ∈ frontier D, v x ≤ M)
    (hle : ∀ v ∈ F, ∀ x ∈ frontier D, v x ≤ g x)
    (hg : ContinuousWithinAt g (frontier D) p) :
    ∀ ε > 0, ∀ᶠ x in 𝓝[closure D] p, ∀ v ∈ F, v x ≤ g p + ε := by
  intro ε hε
  -- Truncate the boundary data: `g'` keeps the value at `p` and dominates every member of `F`.
  let g' : E → ℝ := fun x ↦ max (g p) (min M (g x))
  have hg'p : g' p = g p := by
    simp only [g']
    rw [max_eq_left (min_le_right M (g p))]
  have hg'cont : ContinuousWithinAt g' (frontier D) p := by
    exact continuousWithinAt_const.max (continuousWithinAt_const.min hg)
  have hg'bdd : Bornology.IsBounded (g' '' frontier D) := by
    refine (Metric.isBounded_Icc (g p) (max (g p) M)).subset ?_
    rintro y ⟨x, _, rfl⟩
    simp only [g']
    exact mem_Icc.mpr ⟨le_max_left _ _, max_le (le_max_left _ _)
      ((min_le_left _ _).trans (le_max_right _ _))⟩
  -- Every member of the family belongs to the Perron family of the truncated data.
  have hmem : ∀ v ∈ F, v ∈ perronFamily D g' := fun v hv ↦
    mem_perronFamily.2 ⟨hsub v hv, hcont v hv, fun x hx ↦
      (le_min (hM v hv x hx) (hle v hv x hx)).trans (le_max_right _ _)⟩
  -- The Perron solution tends to `g' p = g p` at `p`.
  have htend : Tendsto (perronSolution D g') (𝓝[closure D] p) (𝓝 (g p)) := by
    simpa only [hg'p] using tendsto_perronSolution_of_isBarrier hD hD_bdd hg'bdd hb hg'cont
  have hev : ∀ᶠ x in 𝓝[closure D] p, perronSolution D g' x < g p + ε :=
    htend.eventually (Iio_mem_nhds (by linarith : g p < g p + ε))
  filter_upwards [hev, self_mem_nhdsWithin] with x hx hxcl
  intro v hv
  exact (le_perronSolution hD hD_bdd hg'bdd.bddAbove (hmem v hv) hxcl).trans hx.le

/-- **Local upper barrier criterion.** Let `D` be a bounded open set and `b` a barrier at `p` on
`D`. Let `u` be subharmonic on `D`, continuous on `closure D`, and bounded by the boundary data `g`
on `frontier D`. If `g` is continuous at `p` along `frontier D`, then `u` approaches at most
`g p` at `p` along `closure D`. -/
theorem IsBarrier.eventually_le {D : Set E} {p : E} {b : E → ℝ} (hb : IsBarrier D p b)
    (hD : IsOpen D) (hD_bdd : Bornology.IsBounded D) {u g : E → ℝ}
    (hu : TauCeti.SubharmonicOn u D) (huc : ContinuousOn u (closure D))
    (hle : ∀ x ∈ frontier D, u x ≤ g x) (hg : ContinuousWithinAt g (frontier D) p) :
    ∀ ε > 0, ∀ᶠ x in 𝓝[closure D] p, u x ≤ g p + ε := by
  intro ε hε
  -- The compact set `closure D` carries a uniform upper bound for `u`, hence so does `frontier D`.
  obtain ⟨M, hM⟩ := hD_bdd.isCompact_closure.bddAbove_image huc
  have hM' : ∀ x ∈ frontier D, u x ≤ M := fun x hx ↦
    hM ⟨x, frontier_subset_closure hx, rfl⟩
  have h := hb.eventually_forall_le (F := {u}) hD hD_bdd
    (by rintro _ rfl; exact hu)
    (by rintro _ rfl; exact huc)
    (by rintro _ rfl; exact hM')
    (by rintro _ rfl; exact hle)
    hg ε hε
  filter_upwards [h] with x hx
  exact hx u rfl

/-- At a point `ξ ∈ closure Ω` admitting a barrier, where the boundary data `g` (bounded on
`frontier Ω`) is continuous along `frontier Ω`, the Perron solution equals `g ξ`. -/
theorem perronSolution_eq_of_isBarrier (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : Bornology.IsBounded (g '' frontier Ω)) (hw : IsBarrier Ω ξ w)
    (hgξ : ContinuousWithinAt g (frontier Ω) ξ) (hξ : ξ ∈ closure Ω) :
    perronSolution Ω g ξ = g ξ :=
  tendsto_nhds_unique (tendsto_pure_nhds _ ξ)
    ((tendsto_perronSolution_of_isBarrier hΩ hb hg hw hgξ).mono_left (pure_le_nhdsWithin hξ))

/-- If every boundary point of the bounded open set `Ω` admits a barrier, the Perron solution of
boundary data `g` continuous on `frontier Ω` equals `g` on `frontier Ω`. -/
theorem eqOn_frontier_perronSolution (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hreg : ∀ ξ ∈ frontier Ω, ∃ w, IsBarrier Ω ξ w) (hg : ContinuousOn g (frontier Ω)) :
    EqOn (perronSolution Ω g) g (frontier Ω) := fun ξ hξ ↦ by
  obtain ⟨w, hw⟩ := hreg ξ hξ
  exact perronSolution_eq_of_isBarrier hΩ hb
    (hb.isCompact_frontier.image_of_continuousOn hg).isBounded hw (hg ξ hξ)
    (frontier_subset_closure hξ)

omit [Nontrivial E] in
/-- If every boundary point of the bounded open set `Ω` admits a barrier, the Perron solution of
boundary data `g` continuous on `frontier Ω` is continuous on `closure Ω`. -/
theorem continuousOn_perronSolution (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hreg : ∀ ξ ∈ frontier Ω, ∃ w, IsBarrier Ω ξ w) (hg : ContinuousOn g (frontier Ω)) :
    ContinuousOn (perronSolution Ω g) (closure Ω) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- In the trivial space every function is continuous.
    exact Set.subsingleton_of_subsingleton.continuousOn _
  have hgb := (hb.isCompact_frontier.image_of_continuousOn hg).isBounded
  intro x hx
  by_cases hxΩ : x ∈ Ω
  · exact ((harmonicOnNhd_perronSolution hΩ hb hgb.bddAbove (perronFamily_nonempty hgb.bddBelow)
      x hxΩ).1.continuousAt.continuousWithinAt)
  have hxf : x ∈ frontier Ω := hΩ.frontier_eq ▸ ⟨hx, hxΩ⟩
  obtain ⟨w, hw⟩ := hreg x hxf
  rw [ContinuousWithinAt, eqOn_frontier_perronSolution hΩ hb hreg hg hxf]
  exact tendsto_perronSolution_of_isBarrier hΩ hb hgb hw (hg x hxf)

end Nontrivial

/-- **Perron's solution of the Dirichlet problem.** Let `Ω` be a bounded open set every boundary
point of which admits a barrier. For boundary data `g` continuous on `frontier Ω`, there is a
function harmonic in `Ω`, continuous on `closure Ω` and equal to `g` on `frontier Ω`. In a
nontrivial space it is the Perron solution `TauCeti.perronSolution Ω g`. -/
theorem exists_harmonicOnNhd_continuousOn_closure_eqOn_frontier (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hreg : ∀ ξ ∈ frontier Ω, ∃ w, IsBarrier Ω ξ w)
    (hg : ContinuousOn g (frontier Ω)) :
    ∃ u, HarmonicOnNhd u Ω ∧ ContinuousOn u (closure Ω) ∧ EqOn u g (frontier Ω) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- In the trivial space every function is constant, hence harmonic and continuous.
    refine ⟨g, fun x _ ↦ ?_, ?_, eqOn_refl g _⟩
    · have hconst : g = fun _ ↦ g x := funext fun y ↦ congrArg g (Subsingleton.elim y x)
      rw [hconst]
      exact harmonicAt_const _
    · exact (continuous_of_const fun a b ↦ congrArg g (Subsingleton.elim a b)).continuousOn
  have hgb := (hb.isCompact_frontier.image_of_continuousOn hg).isBounded
  refine ⟨perronSolution Ω g, harmonicOnNhd_perronSolution hΩ hb hgb.bddAbove
    (perronFamily_nonempty hgb.bddBelow), continuousOn_perronSolution hΩ hb hreg hg,
    eqOn_frontier_perronSolution hΩ hb hreg hg⟩

/-! ### The supporting-hyperplane barrier of a ball -/

/-- The supporting affine function `x ↦ R ^ 2 - ⟪q - c, x - c⟫_ℝ` is harmonic on `ball c R`. -/
private lemma harmonicOnNhd_sq_sub_inner_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {c q : E} {R : ℝ} :
    InnerProductSpace.HarmonicOnNhd
      (fun x : E => R ^ 2 - ⟪q - c, x - c⟫_ℝ) (Metric.ball c R) := by
  have hsub : InnerProductSpace.HarmonicOnNhd (fun x : E => ⟪q - c, x - c⟫_ℝ)
      (Metric.ball c R) :=
    fun x _ => harmonicAt_comp_sub_right_iff.2 <| by
      simpa only [coe_innerSL_apply] using (innerSL ℝ (q - c)).harmonicAt (x - c)
  have hfun : (fun x : E => R ^ 2 - ⟪q - c, x - c⟫_ℝ) =
      (fun _ : E => R ^ 2) - fun x : E => ⟪q - c, x - c⟫_ℝ :=
    (Pi.sub_def (f := fun _ : E => R ^ 2)
      (g := fun x : E => ⟪q - c, x - c⟫_ℝ)).symm
  rw [hfun]
  exact (harmonicOnNhd_const (R ^ 2)).sub hsub

/-- The supporting-hyperplane barrier is continuous on the closed ball. -/
private lemma continuousOn_sq_sub_inner_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    {c q : E} {R : ℝ} :
    ContinuousOn (fun x : E => R ^ 2 - ⟪q - c, x - c⟫_ℝ) (closure (Metric.ball c R)) :=
  (continuous_const.sub (continuous_const.inner (continuous_id.sub continuous_const))).continuousOn

/-- **Concrete barrier on an arbitrary ball.** For `q` on the boundary sphere of `ball c R`, that
is, `‖q - c‖ = R`, the function `x ↦ R ^ 2 - ⟪q - c, x - c⟫_ℝ` is a barrier at `q` on `ball c R`.
The hypothesis `‖q - c‖ = R` already forces `0 ≤ R`. -/
theorem isBarrier_sq_sub_inner_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {c q : E} {R : ℝ} (hq : ‖q - c‖ = R) :
    IsBarrier (Metric.ball c R) q (fun x => R ^ 2 - ⟪q - c, x - c⟫_ℝ) := by
  refine ⟨(harmonicOnNhd_sq_sub_inner_sub (c := c) (q := q) (R := R)).neg.subharmonicOn,
    continuousOn_sq_sub_inner_sub, by rw [real_inner_self_eq_norm_sq, hq]; ring, ?_⟩
  have hq' : q ∈ Metric.closedBall c R := by
    simp [Metric.mem_closedBall, dist_eq_norm, hq]
  exact fun x hx hxq => sub_pos.2
    (inner_sub_lt_sq_of_mem_closedBall_of_ne hq'
      (Metric.closure_ball_subset_closedBall hx) hxq)

/-- **Concrete tangent-disc barrier.** For `r > 0`, the disc of radius `r` tangent to the real
axis at `0` and centred at `r * I` has `z ↦ z.im` as a barrier at `0`. -/
theorem isBarrier_im_ball_ofReal_mul_I {r : ℝ} (hr : 0 < r) :
    IsBarrier (Metric.ball ((r : ℂ) * Complex.I) r) 0 (fun z => z.im) := by
  have hq : ‖(0 : ℂ) - (r : ℂ) * Complex.I‖ = r := by
    rw [zero_sub, norm_neg]
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hfun : (fun z : ℂ => r ^ 2 - ⟪(0 : ℂ) - (r : ℂ) * Complex.I,
      z - (r : ℂ) * Complex.I⟫_ℝ) = fun z : ℂ => r * z.im := by
    funext z
    simp only [zero_sub, inner_neg_left, ← Complex.real_smul, real_inner_smul_left,
      Complex.real_inner_I_left, Complex.sub_im, Complex.smul_im, Complex.I_im]
    ring
  have hbase : IsBarrier (Metric.ball ((r : ℂ) * Complex.I) r) 0 (fun z : ℂ => r * z.im) := by
    simpa only [hfun] using
      isBarrier_sq_sub_inner_sub (E := ℂ) (c := (r : ℂ) * Complex.I) (q := 0) hq
  have hscaled := IsBarrier.const_mul (inv_pos.2 hr) hbase
  have hfun2 : (fun z : ℂ => r⁻¹ * (r * z.im)) = fun z => z.im := by
    funext z
    exact inv_mul_cancel_left₀ hr.ne' z.im
  simpa only [hfun2] using hscaled

/-! ### The exterior sphere condition -/

/-- **The exterior sphere barrier.** In `ℝⁿ` with `n ≠ 2`, suppose a closed ball centred at
`y ≠ ξ` meets `closure Ω` only at `ξ`, that is, every other point of `closure Ω` is farther from
`y` than `ξ`. Then `x ↦ G(ξ - y) - G(x - y)`, with `G = TauCeti.newtonianKernel n`, is a barrier
at `ξ` relative to `Ω`. -/
theorem isBarrier_newtonianKernel_sub {n : ℕ} (hn : n ≠ 2) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ξ y : EuclideanSpace ℝ (Fin n)} (hξy : ξ ≠ y)
    (h : ∀ x ∈ closure Ω, x ≠ ξ → dist ξ y < dist x y) :
    IsBarrier Ω ξ fun x ↦ newtonianKernel n (ξ - y) - newtonianKernel n (x - y) := by
  -- The pole `y` lies outside `closure Ω`, since `dist ξ y < dist y y = 0` is impossible.
  have hH := (harmonicOnNhd_newtonianKernel_sub n y).mono
    (subset_compl_singleton_iff.2 fun hy ↦ (h y hy hξy.symm).not_ge (by simp))
  refine ⟨?_, continuousOn_const.sub hH.continuousOn, by simp, fun x hx hxξ ↦ sub_pos.2 ?_⟩
  · have heq : -(fun x ↦ newtonianKernel n (ξ - y) - newtonianKernel n (x - y)) =
        (fun x ↦ newtonianKernel n (x - y)) - fun _ ↦ newtonianKernel n (ξ - y) := by
      ext x
      simp
    rw [heq]
    exact ((hH.mono subset_closure).sub (harmonicOnNhd_const _)).subharmonicOn
  · have := h x hx hxξ
    rw [dist_eq_norm, dist_eq_norm] at this
    exact newtonianKernel_lt_newtonianKernel_of_norm_lt n hn (sub_ne_zero.2 hξy) this

/-- **The planar exterior sphere barrier.** In a two-dimensional space, suppose a closed ball
centred at `y ≠ ξ` meets `closure Ω` only at `ξ`, that is, every other point of `closure Ω` is
farther from `y` than `ξ`. Then `x ↦ log ‖x - y‖ - log ‖ξ - y‖` is a barrier at `ξ` relative to
`Ω`. -/
theorem isBarrier_log_norm_sub (hE : Module.finrank ℝ E = 2) {y : E} (hξy : ξ ≠ y)
    (h : ∀ x ∈ closure Ω, x ≠ ξ → dist ξ y < dist x y) :
    IsBarrier Ω ξ fun x ↦ Real.log ‖x - y‖ - Real.log ‖ξ - y‖ := by
  -- The pole `y` lies outside `closure Ω`, since `dist ξ y < dist y y = 0` is impossible.
  have hH := (harmonicOnNhd_log_norm_sub_of_finrank_eq_two hE y).mono
    (subset_compl_singleton_iff.2 fun hy ↦ (h y hy hξy.symm).not_ge (by simp))
  refine ⟨?_, hH.continuousOn.sub continuousOn_const, sub_self _, fun x hx hxξ ↦ sub_pos.2 ?_⟩
  · have heq : -(fun x ↦ Real.log ‖x - y‖ - Real.log ‖ξ - y‖) =
        (fun _ ↦ Real.log ‖ξ - y‖) - fun x ↦ Real.log ‖x - y‖ := by
      ext x
      simp
    rw [heq]
    exact ((harmonicOnNhd_const _).sub (hH.mono subset_closure)).subharmonicOn
  · have := h x hx hxξ
    rw [dist_eq_norm, dist_eq_norm] at this
    exact Real.log_lt_log (norm_pos_iff.2 (sub_ne_zero.2 hξy)) this

/-- **The Dirichlet problem under the exterior sphere condition.** Let `Ω` be a bounded open
subset of `ℝⁿ` such that at every boundary point `ξ` some closed ball centred at a point `y ≠ ξ`
meets `closure Ω` only at `ξ`. For boundary data `g` continuous on `frontier Ω`, there is a
function harmonic in `Ω`, continuous on `closure Ω` and equal to `g` on `frontier Ω`. -/
theorem exists_harmonicOnNhd_continuousOn_closure_eqOn_frontier_of_exterior_sphere {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hext : ∀ ξ ∈ frontier Ω, ∃ y ≠ ξ, ∀ x ∈ closure Ω, x ≠ ξ → dist ξ y < dist x y)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContinuousOn g (frontier Ω)) :
    ∃ u, HarmonicOnNhd u Ω ∧ ContinuousOn u (closure Ω) ∧ EqOn u g (frontier Ω) := by
  refine exists_harmonicOnNhd_continuousOn_closure_eqOn_frontier hΩ hb (fun ξ hξ ↦ ?_) hg
  obtain ⟨y, hyξ, hy⟩ := hext ξ hξ
  rcases eq_or_ne n 2 with rfl | hn
  · exact ⟨_, isBarrier_log_norm_sub finrank_euclideanSpace_fin hyξ.symm hy⟩
  · exact ⟨_, isBarrier_newtonianKernel_sub hn hyξ.symm hy⟩

end TauCeti
