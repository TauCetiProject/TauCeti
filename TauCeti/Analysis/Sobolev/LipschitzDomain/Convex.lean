/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.Analysis.Convex.InnerApprox
import TauCeti.Analysis.Convex.LowerEnvelope
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.Analysis.InnerProductSpace.Reflection

/-!
# Convex domains are Lipschitz domains, with uniform charts

Let `Ω` be an open convex set in `WithLp 2 (ℝ × E)` with `ball x₀ ρ ⊆ Ω ⊆ closedBall x₀ R`, and let
`R < L * ρ`. At every frontier point of `Ω` there is a Lipschitz boundary chart with constant `L`
whose cylinder has the radii `ρ` and `ρ - R / L`
(`Convex.exists_isLipschitzChartWith_of_ball_subset_of_subset_closedBall`); in particular `Ω` is a
Lipschitz domain with constant `L`
(`Convex.isLipschitzDomainWith_of_ball_subset_of_subset_closedBall`). The constant and the radii
depend on `Ω` only through `ρ` and `R`, so a family of convex domains squeezed between two fixed
concentric balls has boundary charts of a common size and a common Lipschitz constant.

The chart at a frontier point `x` takes the direction `ν` from `x` towards `x₀` as its normal
coordinate. Along each line parallel to `ν` at distance less than `ρ` from the axis, `Ω` is an open
interval meeting `ball x₀ ρ`, and the lower ends of these intervals form the graph `φ` of the chart.
By the convexity of `Ω`, `φ` is a convex function on the disc of radius `ρ`, with values in an
interval of length `R`, so the Lipschitz bound for bounded convex functions
(`ConvexOn.lipschitzOnWith_of_abs_le`) makes `φ` an `L`-Lipschitz function on the disc of radius
`ρ - R / L`. As the chart is centred at the frontier point `x`, its graph passes through the
origin (`Set.IsLipschitzChart.apply_zero_of_mem_frontier`).

Combined with the smooth convex inner approximation `Convex.exists_contDiff_convex_inner_approx`,
this gives the uniform geometry of the approximating domains: the smooth convex sets `{g < 1}`
containing the points of `Ω` at distance more than `δ` from its complement can be chosen to contain
`ball x₀ (ρ - δ)`, and then, for every `L` with `R < L * (ρ - δ)`, their charts have the constant
`L` and the radii `ρ - δ` and `ρ - δ - R / L`
(`Convex.exists_contDiff_convex_inner_approx_isLipschitzDomainWith`). For `δ < ρ / 2` one may take
`L = 2 * R / ρ`, independently of `δ`; the tangential radius is then `ρ / 2 - δ`, so the charts also
have a common size when `δ` stays away from `ρ / 2` (for `δ ≤ ρ / 4` the radii are at least
`3 * ρ / 4` and `ρ / 4`). This is the uniformity needed to pass estimates proved on smooth convex
domains, such as the `H²` estimate for the Dirichlet problem, to an arbitrary convex domain.

## Main declarations

* `Convex.exists_isLipschitzChartWith_of_ball_subset_of_subset_closedBall`: boundary charts of
  uniform size and constant for an open convex set between two concentric balls.
* `Convex.isLipschitzDomainWith_of_ball_subset_of_subset_closedBall`: such a set is a Lipschitz
  domain with every constant `L > R / ρ`.
* `Convex.exists_contDiff_convex_inner_approx_isLipschitzDomainWith`: the smooth convex inner
  approximations contain `ball x₀ (ρ - δ)` and, for every `L` with `R < L * (ρ - δ)`, have
  boundary charts with constant `L` and radii depending only on `ρ`, `R`, `δ` and `L`.

## References

* P. Grisvard, *Elliptic Problems in Nonsmooth Domains*, Pitman, 1985, Chapter 1 (bounded convex
  open sets have Lipschitz boundaries, and their approximation by smooth convex domains).
-/

public section

noncomputable section

open Metric Set Filter Topology
open scoped NNReal ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E]

/-! ### The chart in normalized coordinates

The lemmas below describe a set `Ω` with `ball (s, 0) ρ ⊆ Ω ⊆ closedBall (s, 0) R` near a
frontier point placed at the origin, the first coordinate being the normal direction. -/

/-- The lower boundary of `Ω` along the line `{(t, v) | t ∈ ℝ}`: the infimum of the heights `t`
with `(t, v) ∈ Ω`. -/
private def lowerGraph (Ω : Set (WithLp 2 (ℝ × E))) (v : E) : ℝ :=
  sInf {t : ℝ | WithLp.toLp 2 (t, v) ∈ Ω}

/-- Points at height `s` and tangential distance less than `ρ` lie in `ball (s, 0) ρ`. -/
private theorem toLp_mem_of_norm_lt {Ω : Set (WithLp 2 (ℝ × E))} {s ρ : ℝ}
    (hball : ball (WithLp.toLp 2 (s, (0 : E))) ρ ⊆ Ω) {v : E} (hv : ‖v‖ < ρ) :
    WithLp.toLp 2 (s, v) ∈ Ω :=
  hball (by simpa [mem_ball, WithLp.prod_dist_eq_of_L2] using hv)

/-- Points of `Ω ⊆ closedBall (s, 0) R` lie at height at least `s - R`. -/
private theorem sub_le_of_toLp_mem {Ω : Set (WithLp 2 (ℝ × E))} {s R : ℝ}
    (hsub : Ω ⊆ closedBall (WithLp.toLp 2 (s, (0 : E))) R) {t : ℝ} {v : E}
    (h : WithLp.toLp 2 (t, v) ∈ Ω) : s - t ≤ R := by
  have hd := (WithLp.dist_fst_le _ _).trans (mem_closedBall.1 (hsub h))
  simp only [Real.dist_eq, WithLp.toLp_fst] at hd
  linarith [neg_abs_le (t - s)]

variable [InnerProductSpace ℝ E]

/-- Below the centre, the lower graph describes `Ω`: for `‖v‖ < ρ` and `t ≤ s`, the point
`(t, v)` lies in the open set `Ω ⊆ closedBall (s, 0) R` exactly when `lowerGraph Ω v < t`. -/
private theorem toLp_mem_iff_lowerGraph_lt {Ω : Set (WithLp 2 (ℝ × E))} (hc : Convex ℝ Ω)
    (ho : IsOpen Ω) {s ρ R : ℝ} (hball : ball (WithLp.toLp 2 (s, (0 : E))) ρ ⊆ Ω)
    (hsub : Ω ⊆ closedBall (WithLp.toLp 2 (s, (0 : E))) R) {t : ℝ} {v : E} (hv : ‖v‖ < ρ)
    (hts : t ≤ s) : WithLp.toLp 2 (t, v) ∈ Ω ↔ lowerGraph Ω v < t := by
  have hbdd : BddBelow {t : ℝ | WithLp.toLp 2 (t, v) ∈ Ω} :=
    ⟨s - R, fun t ht ↦ by linarith [sub_le_of_toLp_mem hsub ht]⟩
  constructor
  · intro h
    have hev : ∀ᶠ t' in 𝓝 t, WithLp.toLp 2 (t', v) ∈ Ω :=
      (ho.preimage (by fun_prop : Continuous fun t' : ℝ ↦ WithLp.toLp 2 (t', v))).mem_nhds h
    obtain ⟨t', ht', hmem⟩ := hev.exists_lt
    exact (csInf_le hbdd hmem).trans_lt ht'
  · intro h
    obtain ⟨t', ht'mem, ht't⟩ :=
      exists_lt_of_csInf_lt ⟨s, toLp_mem_of_norm_lt hball hv⟩ h
    -- The vertical slice of the convex set `Ω` through `v` is convex, hence order-connected.
    have hslice : Convex ℝ {t : ℝ | WithLp.toLp 2 (t, v) ∈ Ω} := fun t₁ h₁ t₂ h₂ a b ha hb hab ↦ by
      have h := hc h₁ h₂ ha hb hab
      rwa [← WithLp.toLp_smul, ← WithLp.toLp_smul, ← WithLp.toLp_add, Prod.smul_mk, Prod.smul_mk,
        Prod.mk_add_mk, ← add_smul, hab, one_smul] at h
    exact hslice.ordConnected.out ht'mem (toLp_mem_of_norm_lt hball hv) ⟨ht't.le, hts⟩

/-- The lower graph of a convex set `Ω` with `ball (s, 0) ρ ⊆ Ω ⊆ closedBall (s, 0) R` is a
convex function on the disc of radius `ρ`. -/
private theorem convexOn_lowerGraph {Ω : Set (WithLp 2 (ℝ × E))} (hc : Convex ℝ Ω) {s ρ R : ℝ}
    (hball : ball (WithLp.toLp 2 (s, (0 : E))) ρ ⊆ Ω)
    (hsub : Ω ⊆ closedBall (WithLp.toLp 2 (s, (0 : E))) R) :
    ConvexOn ℝ (ball 0 ρ) (lowerGraph Ω) :=
  (hc.linear_preimage (WithLp.linearEquiv 2 ℝ (ℝ × E)).symm.toLinearMap).convexOn_sInf_fiber
    (convex_ball 0 ρ) (fun v hv ↦ ⟨s, toLp_mem_of_norm_lt hball (mem_ball_zero_iff.1 hv)⟩)
    fun _ _ ↦ ⟨s - R, fun t ht ↦ by linarith [sub_le_of_toLp_mem hsub ht]⟩

/-- The lower graph of a convex set `Ω` with `ball (s, 0) ρ ⊆ Ω ⊆ closedBall (s, 0) R` is
`L`-Lipschitz on the disc of radius `ρ - R / L`: on the disc of radius `ρ` it is convex with
values in `[s - R, s]` (`ConvexOn.lipschitzOnWith_of_abs_le`). -/
private theorem lipschitzOnWith_lowerGraph {Ω : Set (WithLp 2 (ℝ × E))} (hc : Convex ℝ Ω)
    {s ρ R : ℝ} {L : ℝ≥0} (hball : ball (WithLp.toLp 2 (s, (0 : E))) ρ ⊆ Ω)
    (hsub : Ω ⊆ closedBall (WithLp.toLp 2 (s, (0 : E))) R) (hR : 0 < R) (hL : 0 < L) :
    LipschitzOnWith L (lowerGraph Ω) (ball 0 (ρ - R / L)) := by
  have hL' : (0 : ℝ) < L := NNReal.coe_pos.2 hL
  have hM : ∀ v : E, dist v 0 < ρ → |lowerGraph Ω v + -(s - R / 2)| ≤ R / 2 := by
    intro v hv
    rw [dist_zero_right] at hv
    have hv' := toLp_mem_of_norm_lt hball hv
    have hlo : s - R ≤ lowerGraph Ω v :=
      le_csInf ⟨s, hv'⟩ fun t ht ↦ by linarith [sub_le_of_toLp_mem hsub ht]
    have hhi : lowerGraph Ω v ≤ s :=
      csInf_le ⟨s - R, fun t ht ↦ by linarith [sub_le_of_toLp_mem hsub ht]⟩ hv'
    rw [abs_le]
    constructor <;> linarith
  have h := ConvexOn.lipschitzOnWith_of_abs_le
    ((convexOn_lowerGraph hc hball hsub).add_const (-(s - R / 2))) (div_pos hR hL') hM
  rw [show 2 * (R / 2) / (R / L) = (L : ℝ) by field_simp, Real.toNNReal_coe] at h
  refine LipschitzOnWith.of_dist_le_mul fun v₁ hv₁ v₂ hv₂ ↦ ?_
  simpa using h.dist_le_mul v₁ hv₁ v₂ hv₂

/-- **The chart of a convex domain in normalized coordinates.** Let `Ω` be an open convex set with
`ball c ρ ⊆ Ω ⊆ closedBall c R`, where `c = (s, 0)` with `ρ ≤ s`, and `0 < R`. Inside the
cylinder of radii `ρ` and `ρ - R / L` the set `Ω` is the region above an `L`-Lipschitz graph; the
cylinder is nonempty when `R < L * ρ`. -/
private theorem exists_lipschitzOnWith_graph {Ω : Set (WithLp 2 (ℝ × E))} (hc : Convex ℝ Ω)
    (ho : IsOpen Ω) {s ρ R : ℝ} {L : ℝ≥0} (hρs : ρ ≤ s) (hR : 0 < R) (hL0 : 0 < L)
    (hball : ball (WithLp.toLp 2 (s, (0 : E))) ρ ⊆ Ω)
    (hsub : Ω ⊆ closedBall (WithLp.toLp 2 (s, (0 : E))) R) :
    ∃ φ : E → ℝ, LipschitzOnWith L φ (ball 0 (ρ - R / L)) ∧
      ∀ z ∈ normalCylinder ρ (ρ - R / L), (z ∈ Ω ↔ φ z.snd < z.fst) := by
  refine ⟨lowerGraph Ω, lipschitzOnWith_lowerGraph hc hball hsub hR hL0, fun z hz ↦ ?_⟩
  rw [mem_normalCylinder] at hz
  have hv : ‖z.snd‖ < ρ := by linarith [hz.2.2, div_nonneg hR.le (NNReal.coe_nonneg L)]
  have hz' : WithLp.toLp 2 (z.fst, z.snd) = z := by
    rw [← WithLp.ofLp_fst, ← WithLp.ofLp_snd, Prod.mk.eta, WithLp.toLp_ofLp]
  rw [← hz']
  exact toLp_mem_iff_lowerGraph_lt hc ho hball hsub hv (by linarith [hz.2.1])

/-- **Charts of a convex domain with uniform radii.** Let `Ω` be an open convex set with
`ball x₀ ρ ⊆ Ω ⊆ closedBall x₀ R`, and `R < L * ρ`. At every frontier point `x` of `Ω` there is a
Lipschitz boundary chart centred at `x`, with constant `L` and with the cylinder radii `ρ` and
`ρ - R / L`; these depend only on `ρ`, `R` and `L`, not on `x` or on `Ω`. -/
theorem _root_.Convex.exists_isLipschitzChartWith_of_ball_subset_of_subset_closedBall
    {Ω : Set (WithLp 2 (ℝ × E))} (hc : Convex ℝ Ω) (ho : IsOpen Ω) {x₀ : WithLp 2 (ℝ × E)}
    {ρ R : ℝ} {L : ℝ≥0} (hball : ball x₀ ρ ⊆ Ω) (hsub : Ω ⊆ closedBall x₀ R)
    (hL : R < L * ρ) {x : WithLp 2 (ℝ × E)} (hx : x ∈ frontier Ω) :
    ∃ (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ),
      e x = 0 ∧ Ω.IsLipschitzChartWith L e φ ρ (ρ - R / L) := by
  -- The frontier point lies within distance `R` of the centre, so `L` and `ρ` are positive.
  have hxR : dist x x₀ ≤ R :=
    closure_minimal hsub isClosed_closedBall (frontier_subset_closure hx)
  obtain ⟨hL0, hρ⟩ := (pos_and_pos_or_neg_and_neg_of_mul_pos
    (dist_nonneg.trans_lt (hxR.trans_lt hL))).resolve_right fun h ↦ L.coe_nonneg.not_gt h.1
  have hRL : R / L < ρ := by rw [div_lt_iff₀ hL0]; linarith
  -- The frontier point is not in the open set `Ω`, so it lies outside `ball x₀ ρ`.
  have hρx : ρ ≤ dist x x₀ := not_lt.1 fun h ↦
    (eq_empty_iff_forall_notMem.1 ho.inter_frontier_eq) x ⟨hball (mem_ball.2 h), hx⟩
  -- Rigid coordinates sending `x` to `0` and `x₀` to `(dist x x₀, 0)`.
  obtain ⟨T, hT⟩ := exists_linearIsometryEquiv_apply_eq_of_norm_eq ℝ
    (v := x₀ - x) (w := WithLp.toLp 2 (dist x x₀, (0 : E))) (by
      rw [← dist_eq_norm, dist_comm, WithLp.prod_norm_eq_of_L2]
      simp [Real.sqrt_sq dist_nonneg])
  let e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E) :=
    (AffineIsometryEquiv.vaddConst ℝ x).symm.trans T.toAffineIsometryEquiv
  have he : ∀ y, e y = T (y - x) := fun y ↦ by simp [e]
  have hex : e x = 0 := by rw [he, sub_self, map_zero]
  have hsymm : e.symm (WithLp.toLp 2 (dist x x₀, 0)) = x₀ := by
    rw [e.symm_apply_eq, he, hT]
  -- In these coordinates `Ω` is the region above a Lipschitz graph.
  obtain ⟨φ, hφ, hgraph⟩ := exists_lipschitzOnWith_graph (Ω := e.symm ⁻¹' Ω)
    (hc.affine_preimage e.symm.toAffineEquiv.toAffineMap) (ho.preimage e.symm.continuous)
    hρx (hρ.trans_le (hρx.trans hxR)) (NNReal.coe_pos.1 hL0)
    (fun z hz ↦ hball (by rwa [mem_ball, ← hsymm, e.symm.dist_map]))
    (fun z hz ↦ by
      have := hsub hz
      rwa [mem_closedBall, ← hsymm, e.symm.dist_map] at this)
  -- A global Lipschitz extension of the graph gives a chart, centred at the frontier point `x`.
  obtain ⟨ψ, hψ, heq⟩ := hφ.extend_real
  have hch : Ω.IsLipschitzChart e ψ L ρ (ρ - R / L) :=
    isLipschitzChart_of_forall_mem_iff hρ (sub_pos.2 hRL) hψ fun z hz ↦ by
      rw [← heq (mem_ball_zero_iff.2 (mem_normalCylinder.1 hz).2.2)]
      exact hgraph z hz
  exact ⟨e, ψ, hex, hch.isLipschitzChartWith (hch.apply_zero_of_mem_frontier hx hex)⟩

/-- **Convex domains are Lipschitz domains.** An open convex set `Ω` with
`ball x₀ ρ ⊆ Ω ⊆ closedBall x₀ R` is a Lipschitz domain with every constant `L` such that
`R < L * ρ`. The constant depends only on the ratio `R / ρ`, and so do the chart radii, up to the
scale `ρ` (`Convex.exists_isLipschitzChartWith_of_ball_subset_of_subset_closedBall`). -/
theorem _root_.Convex.isLipschitzDomainWith_of_ball_subset_of_subset_closedBall
    {Ω : Set (WithLp 2 (ℝ × E))} (hc : Convex ℝ Ω) (ho : IsOpen Ω) {x₀ : WithLp 2 (ℝ × E)}
    {ρ R : ℝ} {L : ℝ≥0} (hball : ball x₀ ρ ⊆ Ω) (hsub : Ω ⊆ closedBall x₀ R)
    (hL : R < L * ρ) : Ω.IsLipschitzDomainWith L := by
  refine (Set.isLipschitzDomainWith_iff Ω L).2 ⟨ho, fun x hx ↦ ?_⟩
  obtain ⟨e, φ, hex, hφ⟩ :=
    hc.exists_isLipschitzChartWith_of_ball_subset_of_subset_closedBall ho hball hsub hL hx
  exact (Set.isLipschitzDomainAtWith_iff _ _ _).2 ⟨e, φ, ρ, ρ - R / L, hex, hφ⟩

/-- **Uniform geometry of the smooth convex inner approximations.** Let `Ω` be a convex set with
`ball x₀ ρ ⊆ Ω ⊆ closedBall x₀ R` in `WithLp 2 (ℝ × E)`, `E` finite-dimensional, and `δ > 0`.
There is a smooth convex function `g` with nonvanishing derivative on the level set `{g = 1}`
whose sublevel set `{g < 1}` lies in `Ω` and contains both the points of `Ω` at distance more
than `δ` from the complement and the ball `ball x₀ (ρ - δ)`. This one sublevel set is, for every
`L` with `R < L * (ρ - δ)`, a Lipschitz domain with constant `L`, with a chart at each frontier
point whose cylinder radii are `ρ - δ` and `ρ - δ - R / L`. These bounds depend only on `ρ`, `R`,
`δ` and `L`. For `δ < ρ / 2` one may take `L = 2 * R / ρ` for every `δ`; the tangential radius is
then `ρ / 2 - δ`, so the chart size is uniform only for `δ` bounded away from `ρ / 2` (for
`δ ≤ ρ / 4` the radii are at least `3 * ρ / 4` and `ρ / 4`). -/
theorem _root_.Convex.exists_contDiff_convex_inner_approx_isLipschitzDomainWith
    [FiniteDimensional ℝ E] {Ω : Set (WithLp 2 (ℝ × E))} (hc : Convex ℝ Ω)
    {x₀ : WithLp 2 (ℝ × E)} {ρ R δ : ℝ} (hball : ball x₀ ρ ⊆ Ω)
    (hsub : Ω ⊆ closedBall x₀ R) (hδ : 0 < δ) :
    ∃ g : WithLp 2 (ℝ × E) → ℝ, ContDiff ℝ ∞ g ∧ ConvexOn ℝ univ g ∧
      (∀ x, g x = 1 → fderiv ℝ g x ≠ 0) ∧
      {x | x ∈ Ω ∧ δ < infDist x Ωᶜ} ⊆ {x | g x < 1} ∧ {x | g x < 1} ⊆ Ω ∧
      ball x₀ (ρ - δ) ⊆ {x | g x < 1} ∧ ∀ L : ℝ≥0, R < L * (ρ - δ) →
        {x | g x < 1}.IsLipschitzDomainWith L ∧
        ∀ x ∈ frontier {x | g x < 1}, ∃ (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E))
          (φ : E → ℝ), e x = 0 ∧
            {x | g x < 1}.IsLipschitzChartWith L e φ (ρ - δ) (ρ - δ - R / L) := by
  have hb : Bornology.IsBounded Ω := isBounded_closedBall.subset hsub
  obtain ⟨g, hg, hgc, hgd, hin, hout⟩ := hc.exists_contDiff_convex_inner_approx hb hδ
  -- The points of `ball x₀ (ρ - δ)` are at distance more than `δ` from the complement of `Ω`.
  have hdeep : ball x₀ (ρ - δ) ⊆ {x | g x < 1} := by
    intro y hy
    rw [mem_ball] at hy
    refine hin ⟨hball (mem_ball.2 (by linarith)), ?_⟩
    have hne : Ωᶜ.Nonempty := nonempty_compl.2 fun h ↦
      NormedSpace.unbounded_univ ℝ (WithLp 2 (ℝ × E)) (h ▸ hb)
    refine lt_of_lt_of_le (by linarith : δ < ρ - dist y x₀) ((le_infDist hne).2 fun z hz ↦ ?_)
    have hzρ : ρ ≤ dist z x₀ := not_lt.1 fun h ↦ hz (hball (mem_ball.2 h))
    linarith [dist_triangle z y x₀, dist_comm y z]
  have hU : Convex ℝ {x | g x < 1} := by simpa using hgc.convex_lt 1
  have hUo : IsOpen {x | g x < 1} := isOpen_lt hg.continuous continuous_const
  refine ⟨g, hg, hgc, hgd, hin, hout, hdeep, fun L hL ↦
    ⟨hU.isLipschitzDomainWith_of_ball_subset_of_subset_closedBall hUo hdeep (hout.trans hsub) hL,
      fun x hx ↦ ?_⟩⟩
  exact hU.exists_isLipschitzChartWith_of_ball_subset_of_subset_closedBall hUo hdeep
    (hout.trans hsub) hL hx

end TauCeti
