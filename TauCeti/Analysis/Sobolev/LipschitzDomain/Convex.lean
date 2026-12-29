/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.Analysis.Convex.InnerApprox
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
If `(t₁, v₁)` lies in `Ω`, the convex hull of this point and of `ball x₀ ρ` contains every point
`(t₂, v₂)` below the centre with `t₂ - t₁ > L ‖v₂ - v₁‖`, as soon as `‖v₁‖ + R / L ≤ ρ`; this cone
condition makes `φ` an `L`-Lipschitz function on the disc of radius `ρ - R / L`. The interior and
exterior cones at `x` give `φ 0 = 0`.

Combined with the smooth convex inner approximation `Convex.exists_contDiff_convex_inner_approx`,
this gives the uniform geometry of the approximating domains: the smooth convex sets `{g < 1}`
containing the points of `Ω` at distance more than `δ` from its complement can be chosen to contain
`ball x₀ (ρ - δ)`, and then their charts have the constant `L` and the radii `ρ - δ` and
`ρ - δ - R / L` whenever `R < L * (ρ - δ)`
(`Convex.exists_contDiff_convex_inner_approx_isLipschitzDomainWith`). For `δ < ρ / 2` one may take
`L = 2 * R / ρ`, independently of `δ`. This is the uniformity needed to pass estimates proved on
smooth convex domains, such as the `H²` estimate for the Dirichlet problem, to an arbitrary convex
domain.

## Main declarations

* `Convex.exists_isLipschitzChartWith_of_ball_subset_of_subset_closedBall`: boundary charts of
  uniform size and constant for an open convex set between two concentric balls.
* `Convex.isLipschitzDomainWith_of_ball_subset_of_subset_closedBall`: such a set is a Lipschitz
  domain with every constant `L > R / ρ`.
* `Convex.exists_contDiff_convex_inner_approx_isLipschitzDomainWith`: the smooth convex inner
  approximations contain a fixed ball and have boundary charts of uniform size and constant.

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

/-- Linear combinations in `WithLp 2 (ℝ × E)` in coordinates. -/
private theorem smul_toLp_add_smul_toLp (a b t t' : ℝ) (v v' : E) :
    a • WithLp.toLp 2 (t, v) + b • WithLp.toLp 2 (t', v') =
      WithLp.toLp 2 (a * t + b * t', a • v + b • v') := by
  rw [← WithLp.toLp_smul, ← WithLp.toLp_smul, ← WithLp.toLp_add]
  simp

/-- **The cone condition.** If `(t₁, v₁) ∈ Ω`, then `(t₂, v₂) ∈ Ω` for `t₁ < t₂ ≤ s` as soon as
`‖v₁‖ + (s - t₁) ‖v₂ - v₁‖ / (t₂ - t₁) < ρ`: the point `(t₂, v₂)` lies on the segment from
`(t₁, v₁)` to a point of `ball (s, 0) ρ` at height `s`. -/
private theorem toLp_mem_of_cone {Ω : Set (WithLp 2 (ℝ × E))} (hc : Convex ℝ Ω) {s ρ : ℝ}
    (hball : ball (WithLp.toLp 2 (s, (0 : E))) ρ ⊆ Ω) {t₁ t₂ : ℝ} {v₁ v₂ : E}
    (h₁ : WithLp.toLp 2 (t₁, v₁) ∈ Ω) (ht₁₂ : t₁ < t₂) (ht₂ : t₂ ≤ s)
    (hv : ‖v₁‖ + (s - t₁) * ‖v₂ - v₁‖ / (t₂ - t₁) < ρ) : WithLp.toLp 2 (t₂, v₂) ∈ Ω := by
  have ht : 0 < t₂ - t₁ := sub_pos.2 ht₁₂
  have hst : 0 < s - t₁ := by linarith
  set θ := (t₂ - t₁) / (s - t₁) with hθ
  have hθ0 : 0 < θ := div_pos ht hst
  have hθ1 : θ ≤ 1 := (div_le_one hst).2 (by linarith)
  set w : E := v₁ + θ⁻¹ • (v₂ - v₁) with hw
  have hwρ : ‖w‖ < ρ := by
    refine lt_of_le_of_lt ((norm_add_le _ _).trans_eq ?_) hv
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hθ0.le), hθ, inv_div, mul_div_right_comm]
  have hcomb := hc h₁ (toLp_mem_of_norm_lt hball hwρ) (sub_nonneg.2 hθ1) hθ0.le (by ring)
  rw [smul_toLp_add_smul_toLp] at hcomb
  convert hcomb using 3
  · rw [hθ]
    field_simp
    ring
  · rw [hw, smul_add, smul_inv_smul₀ hθ0.ne']
    module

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
    exact toLp_mem_of_cone hc hball ht'mem ht't hts (by simpa using hv)

/-- The lower graph passes through the frontier point `0`: the axis meets `Ω` in an interval
whose lower end is `0`, by the interior and exterior cones at `0`. -/
private theorem lowerGraph_zero {Ω : Set (WithLp 2 (ℝ × E))} (hc : Convex ℝ Ω) (ho : IsOpen Ω)
    (h0 : (0 : WithLp 2 (ℝ × E)) ∈ frontier Ω) {s ρ : ℝ} (hs : 0 < s)
    (hball : ball (WithLp.toLp 2 (s, (0 : E))) ρ ⊆ Ω) (hρ : 0 < ρ) : lowerGraph Ω 0 = 0 := by
  have hzero : (0 : WithLp 2 (ℝ × E)) = WithLp.toLp 2 (0, 0) := by
    rw [Prod.mk_zero_zero, WithLp.toLp_zero]
  have hc0 := toLp_mem_of_norm_lt hball (v := 0) (by simpa using hρ)
  -- Below `0` the axis misses `Ω`, as `0` would otherwise lie on a segment inside `Ω`.
  have hout : ∀ t ≤ 0, WithLp.toLp 2 (t, (0 : E)) ∉ Ω := by
    intro t ht h
    have hst : 0 < s - t := by linarith
    have hcomb := hc h hc0 (div_nonneg hs.le hst.le) (div_nonneg (neg_nonneg.2 ht) hst.le)
      (by field_simp; ring)
    rw [smul_toLp_add_smul_toLp] at hcomb
    refine (eq_empty_iff_forall_notMem.1 ho.inter_frontier_eq) 0 ⟨?_, h0⟩
    convert hcomb using 1
    rw [hzero]
    congr 1
    ext
    · simp only
      field_simp
      ring
    · simp
  -- Between `0` and the centre the axis lies in `Ω`.
  have hin : ∀ t ∈ Ioo 0 s, WithLp.toLp 2 (t, (0 : E)) ∈ Ω := by
    rintro t ⟨ht0, hts⟩
    have hseg := hc.openSegment_closure_interior_subset_interior (frontier_subset_closure h0)
      (ho.interior_eq.symm ▸ hc0)
    rw [ho.interior_eq] at hseg
    refine hseg ⟨1 - t / s, t / s, by rw [sub_pos, div_lt_one hs]; exact hts,
      div_pos ht0 hs, by ring, ?_⟩
    rw [hzero, smul_toLp_add_smul_toLp]
    congr 1
    ext
    · simp only
      field_simp
      ring
    · simp
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨s / 2, hin _ ⟨by positivity, by linarith⟩⟩
    (fun t ht ↦ ?_) (fun w hw ↦ ⟨min w s / 2, hin _ ⟨by positivity, ?_⟩, ?_⟩)
  · by_contra! h
    exact hout t h.le ht
  · linarith [min_le_right w s]
  · linarith [min_le_left w s]

/-- The lower graph of `ball (s, 0) ρ ⊆ Ω ⊆ closedBall (s, 0) R` is `L`-Lipschitz on the disc of
radius `ρ - R / L`, by the cone condition. -/
private theorem lipschitzOnWith_lowerGraph {Ω : Set (WithLp 2 (ℝ × E))} (hc : Convex ℝ Ω)
    {s ρ R : ℝ} {L : ℝ≥0} (hball : ball (WithLp.toLp 2 (s, (0 : E))) ρ ⊆ Ω)
    (hsub : Ω ⊆ closedBall (WithLp.toLp 2 (s, (0 : E))) R) (hL : 0 < L) :
    LipschitzOnWith L (lowerGraph Ω) (ball 0 (ρ - R / L)) := by
  have hL' : (0 : ℝ) < L := hL
  rcases lt_or_ge R 0 with hR | hR
  · -- For `R < 0` the set `Ω` is empty and its lower graph is the constant `sInf ∅ = 0`.
    have hΩ : Ω = ∅ := subset_empty_iff.1 (hsub.trans (closedBall_eq_empty.2 hR).subset)
    have h0 : lowerGraph Ω = fun _ ↦ 0 := by
      funext v
      simp [lowerGraph, hΩ]
    rw [h0]
    exact (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.weaken zero_le
  have hRL : 0 ≤ R / L := div_nonneg hR hL'.le
  have hbdd : ∀ v : E, BddBelow {t : ℝ | WithLp.toLp 2 (t, v) ∈ Ω} := fun v ↦
    ⟨s - R, fun t ht ↦ by linarith [sub_le_of_toLp_mem hsub ht]⟩
  refine LipschitzOnWith.of_le_add_mul L fun v₂ hv₂ v₁ hv₁ ↦ ?_
  rw [mem_ball_zero_iff] at hv₁ hv₂
  -- It suffices to bound `lowerGraph Ω v₂` by `t₁ + L * d` for every point `(t₁, v₁)` of `Ω`.
  suffices h : ∀ t₁ ∈ {t : ℝ | WithLp.toLp 2 (t, v₁) ∈ Ω},
      lowerGraph Ω v₂ - L * dist v₂ v₁ ≤ t₁ by
    have := le_csInf ⟨s, toLp_mem_of_norm_lt hball (by linarith)⟩ h
    simp only [lowerGraph] at this ⊢
    linarith
  intro t₁ ht₁
  rw [sub_le_iff_le_add]
  refine le_of_forall_gt_imp_ge_of_dense fun t₂ ht₂ ↦ ?_
  rcases le_or_gt s t₂ with hst₂ | hst₂
  · exact (csInf_le (hbdd v₂) (toLp_mem_of_norm_lt hball (by linarith))).trans hst₂
  have hLd : L * dist v₂ v₁ < t₂ - t₁ := by linarith
  have ht₁₂ : 0 < t₂ - t₁ := lt_of_le_of_lt (by positivity) hLd
  refine csInf_le (hbdd v₂) (toLp_mem_of_cone hc hball ht₁ (by linarith) hst₂.le ?_)
  -- The slope bound `‖v₂ - v₁‖ / (t₂ - t₁) < 1 / L` and `s - t₁ ≤ R` give the cone condition.
  have hst₁ := sub_le_of_toLp_mem hsub ht₁
  have : (s - t₁) * ‖v₂ - v₁‖ / (t₂ - t₁) ≤ R / L := by
    rw [div_le_div_iff₀ ht₁₂ hL', ← dist_eq_norm]
    nlinarith [dist_nonneg (x := v₂) (y := v₁)]
  linarith

/-- **The chart of a convex domain in normalized coordinates.** Let `Ω` be an open convex set with
`0` on its frontier and `ball c ρ ⊆ Ω ⊆ closedBall c R`, where `c = (s, 0)` with `s ≥ 0`. Inside
the cylinder of radii `ρ` and `ρ - R / L` the set `Ω` is the region above an `L`-Lipschitz graph
through `0`; the cylinder is nonempty when `R < L * ρ`. -/
private theorem exists_lipschitzOnWith_graph {Ω : Set (WithLp 2 (ℝ × E))} (hc : Convex ℝ Ω)
    (ho : IsOpen Ω) (h0 : (0 : WithLp 2 (ℝ × E)) ∈ frontier Ω) {s ρ R : ℝ} {L : ℝ≥0}
    (hs : 0 ≤ s) (hρ : 0 < ρ) (hL0 : 0 < L)
    (hball : ball (WithLp.toLp 2 (s, (0 : E))) ρ ⊆ Ω)
    (hsub : Ω ⊆ closedBall (WithLp.toLp 2 (s, (0 : E))) R) :
    ∃ φ : E → ℝ, φ 0 = 0 ∧ LipschitzOnWith L φ (ball 0 (ρ - R / L)) ∧
      ∀ z ∈ normalCylinder ρ (ρ - R / L), (z ∈ Ω ↔ φ z.snd < z.fst) := by
  have hR : 0 ≤ R := by
    simpa using mem_closedBall.1 (hsub (toLp_mem_of_norm_lt hball (v := 0) (by simpa using hρ)))
  -- The centre is at distance at least `ρ` from the frontier point `0`, which is not in `Ω`.
  have hρs : ρ ≤ s := by
    by_contra! h
    refine (eq_empty_iff_forall_notMem.1 ho.inter_frontier_eq) 0 ⟨hball ?_, h0⟩
    rw [mem_ball, ← WithLp.toLp_zero, ← Prod.mk_zero_zero, WithLp.prod_dist_eq_of_L2]
    simpa [Real.sqrt_sq hs] using h
  refine ⟨lowerGraph Ω, lowerGraph_zero hc ho h0 (hρ.trans_le hρs) hball hρ,
    lipschitzOnWith_lowerGraph hc hball hsub hL0, fun z hz ↦ ?_⟩
  rw [mem_normalCylinder] at hz
  have hv : ‖z.snd‖ < ρ := by linarith [hz.2.2, div_nonneg hR (NNReal.coe_nonneg L)]
  have hz' : WithLp.toLp 2 (z.fst, z.snd) = z := WithLp.toLp_ofLp (p := 2) z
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
  -- Rigid coordinates sending `x` to `0` and `x₀` to `(dist x x₀, 0)`.
  obtain ⟨T, hT⟩ := exists_linearIsometryEquiv_apply_eq_of_norm_eq ℝ
    (v := x₀ - x) (w := WithLp.toLp 2 (dist x x₀, (0 : E))) (by
      rw [← dist_eq_norm, dist_comm, WithLp.prod_norm_eq_of_L2]
      simp [Real.sqrt_sq dist_nonneg])
  let e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E) :=
    (AffineIsometryEquiv.vaddConst ℝ x).symm.trans T.toAffineIsometryEquiv
  have he : ∀ y, e y = T (y - x) := fun y ↦ rfl
  have hex : e x = 0 := by rw [he, sub_self, map_zero]
  have hsymm : e.symm (WithLp.toLp 2 (dist x x₀, 0)) = x₀ := by
    rw [e.symm_apply_eq, he, hT]
  -- In these coordinates `Ω` is the region above a Lipschitz graph.
  obtain ⟨φ, hφ0, hφ, hgraph⟩ := exists_lipschitzOnWith_graph (Ω := e.symm ⁻¹' Ω)
    (hc.affine_preimage e.symm.toAffineEquiv.toAffineMap) (ho.preimage e.symm.continuous)
    (by
      rw [← AffineIsometryEquiv.coe_toHomeomorph, ← Homeomorph.preimage_frontier,
        mem_preimage, AffineIsometryEquiv.coe_toHomeomorph, ← hex, e.symm_apply_apply]
      exact hx)
    dist_nonneg hρ hL0
    (fun z hz ↦ hball (by rwa [mem_ball, ← hsymm, e.symm.dist_map]))
    (fun z hz ↦ by
      have := hsub hz
      rwa [mem_closedBall, ← hsymm, e.symm.dist_map] at this)
  obtain ⟨ψ, -, hψ⟩ := exists_isLipschitzChartWith_of_lipschitzOnWith hρ (sub_pos.2 hRL) hφ0 hφ
    hgraph
  exact ⟨e, ψ, hex, hψ⟩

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
than `δ` from the complement and the ball `ball x₀ (ρ - δ)`. For every `L` with
`R < L * (ρ - δ)`, this sublevel set is a Lipschitz domain with constant `L`, with a chart at each
frontier point whose cylinder radii are `ρ - δ` and `ρ - δ - R / L`. These bounds depend only on
`ρ`, `R`, `δ` and `L`; for `δ < ρ / 2` one may take `L = 2 * R / ρ` for every `δ`. -/
theorem _root_.Convex.exists_contDiff_convex_inner_approx_isLipschitzDomainWith
    [FiniteDimensional ℝ E] {Ω : Set (WithLp 2 (ℝ × E))} (hc : Convex ℝ Ω)
    {x₀ : WithLp 2 (ℝ × E)} {ρ R δ : ℝ} {L : ℝ≥0} (hball : ball x₀ ρ ⊆ Ω)
    (hsub : Ω ⊆ closedBall x₀ R) (hδ : 0 < δ) (hL : R < L * (ρ - δ)) :
    ∃ g : WithLp 2 (ℝ × E) → ℝ, ContDiff ℝ ∞ g ∧ ConvexOn ℝ univ g ∧
      (∀ x, g x = 1 → fderiv ℝ g x ≠ 0) ∧
      {x | x ∈ Ω ∧ δ < infDist x Ωᶜ} ⊆ {x | g x < 1} ∧ {x | g x < 1} ⊆ Ω ∧
      ball x₀ (ρ - δ) ⊆ {x | g x < 1} ∧ {x | g x < 1}.IsLipschitzDomainWith L ∧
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
  refine ⟨g, hg, hgc, hgd, hin, hout, hdeep,
    hU.isLipschitzDomainWith_of_ball_subset_of_subset_closedBall hUo hdeep (hout.trans hsub) hL,
    fun x hx ↦ ?_⟩
  exact hU.exists_isLipschitzChartWith_of_ball_subset_of_subset_closedBall hUo hdeep
    (hout.trans hsub) hL hx

end TauCeti
