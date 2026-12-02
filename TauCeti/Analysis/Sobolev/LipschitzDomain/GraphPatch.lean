/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.GraphPatch
public import TauCeti.Analysis.InnerProductSpace.LinearIsometry
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Graph patches over hyperplanes are Lipschitz charts

Let `F` be a real inner product space, `ν ≠ 0` a vector of `F` and `γ : F → ℝ` a Lipschitz
function invariant under translation along `ν`. Near a point `x`, a set `Ω ⊆ F` has a *graph
patch* when

`ball x r ∩ Ω = ball x r ∩ {z | γ z < ⟪z, ν⟫}`,

that is, near `x` the set `Ω` is the region above the graph of a function over the hyperplane
`ν^⊥`. This is how domains with `C^k` boundary are described in the Schauder theory: graphs over
hyperplanes of `F` itself, with no separate coordinate space. This file shows that such a patch
is a Lipschitz boundary chart in the sense of `Set.IsLipschitzChart`, in the coordinates
`z ↦ (⟪z - x, ν⟫, z - x projected to ν^⊥)` for unit `ν`, so that a set with a graph patch at every
frontier point is a Lipschitz domain. The analysis of Lipschitz domains (segment chains, Hölder
bounds from derivative bounds, the Sobolev theory) then applies to it.

## Main declarations

* `TauCeti.exists_isLipschitzChart_of_ball_inter_eq`: a graph patch around `x` over the
  hyperplane `ν^⊥` of a unit vector `ν` is a Lipschitz chart centred at `x`, modelled on any space
  linearly isometric to `ν^⊥`.
* `TauCeti.isLipschitzDomain_of_forall_ball_inter_eq`: a set in an inner product space of
  dimension `n + 1` with a graph patch at every frontier point is a Lipschitz domain modelled on
  `EuclideanSpace ℝ (Fin n)`.
* `Set.HasLipschitzGraphBoundary.isLipschitzDomain`: in particular, so is a set with Lipschitz
  graph boundary, for instance a set with `C¹` graph boundary
  (`Set.HasC1GraphBoundary.hasLipschitzGraphBoundary`) or with `C^{2,α}` boundary
  (`Set.HasC2HolderBoundary.hasLipschitzGraphBoundary`).
* `TauCeti.exists_affineIsometryEquiv_of_mem_frontier_preimage`: boundary charts with
  differentiable graphs and locally Lipschitz derivatives transport along linear isometries.
* `TauCeti.exists_chart_of_ball_inter_eq_of_differentiable`: a graph patch of a differentiable
  function gives a chart whose graph is differentiable, with derivative read off that of the
  patch.
* `Set.HasC11GraphBoundary.exists_chart_of_mem_frontier`: a set with `C^{1,1}` graph boundary
  has, at each frontier point, a chart whose graph is differentiable with Lipschitz derivative.
-/

public section

namespace TauCeti

open Metric Set Module
open scoped NNReal InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A graph patch is a Lipschitz chart.** Let `ν` be a unit vector of a real inner product
space `F`, identified on its orthogonal hyperplane `ν^⊥` with a normed space `E` by a linear
isometry `ψ`, and let `γ : F → ℝ` be `G`-Lipschitz and invariant under translation along `ν`. If
`ball x r ∩ Ω = ball x r ∩ {z | γ z < ⟪z, ν⟫}` with `r > 0`, then `Ω` has a Lipschitz chart centred
at `x`, with constant `G`, on the cylinder of half-height `r / 2` and radius `r / 2`. Its graph is
the function `w ↦ γ (x + ψ⁻¹ w) - ⟪x, ν⟫` on `E`, so that the regularity of `γ` passes to it. -/
theorem exists_isLipschitzChart_of_ball_inter_eq {Ω : Set F} {x ν : F} {γ : F → ℝ} {G : ℝ≥0}
    {r : ℝ} (ψ : (ℝ ∙ ν)ᗮ ≃ₗᵢ[ℝ] E) (hν : ‖ν‖ = 1) (hγ : LipschitzWith G γ)
    (hγν : ∀ z (t : ℝ), γ (z + t • ν) = γ z) (hr : 0 < r)
    (hΩ : ball x r ∩ Ω = ball x r ∩ {z | γ z < ⟪z, ν⟫_ℝ}) :
    ∃ e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E), e x = 0 ∧
      Ω.IsLipschitzChart e (fun w => γ (x + ψ.symm w) - ⟪x, ν⟫_ℝ) G (r / 2) (r / 2) := by
  -- The coordinates `z ↦ (⟪z - x, ν⟫, ψ (z - x projected to ν^⊥))`, inverse to
  -- `(t, w) ↦ x + ψ⁻¹ w + t ν`, and the graph `φ` over `ν^⊥`.
  set L : F ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E) := (orthogonalLineIsometry ν hν).symm.trans
    ((LinearIsometryEquiv.withLpProdComm 2 ℝ _ _).trans
      (LinearIsometryEquiv.withLpProdCongr 2 (.refl ℝ ℝ) ψ))
  set e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E) :=
    (AffineIsometryEquiv.vaddConst ℝ x).symm.trans L.toAffineIsometryEquiv
  have hex : e x = 0 := by simp [e]
  have he : ∀ w, e.symm w = ((ψ.symm w.snd : (ℝ ∙ ν)ᗮ) : F) + w.fst • ν + x := fun w => by
    have hL : L.symm w = ((ψ.symm w.snd : (ℝ ∙ ν)ᗮ) : F) + w.fst • ν := by
      -- Write `w` as the pair of its two coordinates.
      obtain ⟨⟨t, y⟩⟩ := w
      rw [LinearIsometryEquiv.symm_apply_eq, ← orthogonalLineIsometry_apply ν hν]
      simp only [L, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply,
        LinearIsometryEquiv.withLpProdComm_apply, LinearIsometryEquiv.withLpProdCongr_apply,
        WithLp.toLp_fst, WithLp.toLp_snd, LinearIsometryEquiv.coe_refl, id_eq,
        LinearIsometryEquiv.apply_symm_apply]
    rw [AffineIsometryEquiv.symm_apply_eq, ← hL]
    simp [e]
  set φ : E → ℝ := fun w => γ (x + ψ.symm w) - ⟪x, ν⟫_ℝ
  have hφ : LipschitzWith G φ := LipschitzWith.of_dist_le_mul fun w w' => by
    simp only [φ, Real.dist_eq, sub_sub_sub_cancel_right]
    rw [← Real.dist_eq]
    refine (hγ.dist_le_mul _ _).trans_eq ?_
    rw [dist_add_left, ← Subtype.dist_eq, LinearIsometryEquiv.dist_map]
  refine ⟨e, hex, isLipschitzChart_of_forall_mem_iff (half_pos hr) (half_pos hr) hφ
    fun w hw => ?_⟩
  -- A point of the cylinder lies in `ball x r`, where `Ω` is the region above the graph.
  rw [mem_normalCylinder] at hw
  have hball : e.symm w ∈ ball x r := by
    rw [mem_ball, ← e.symm_apply_eq.2 hex.symm, e.symm.dist_map, dist_zero_right]
    have h1 : ‖w‖ ^ 2 < r ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg w.snd]
    exact lt_of_pow_lt_pow_left₀ 2 hr.le h1
  have hmem : e.symm w ∈ Ω ↔ γ (e.symm w) < ⟪e.symm w, ν⟫_ℝ := by
    simpa only [mem_inter_iff, hball, true_and, mem_ofPred_eq] using Set.ext_iff.1 hΩ (e.symm w)
  -- `γ` is invariant along `ν`, and the `ν`-coordinate of `e.symm w - x` is `w.fst`.
  have hγw : γ (((ψ.symm w.snd : (ℝ ∙ ν)ᗮ) : F) + w.fst • ν + x) = γ (x + ψ.symm w.snd) := by
    rw [show ((ψ.symm w.snd : (ℝ ∙ ν)ᗮ) : F) + w.fst • ν + x = x + ψ.symm w.snd + w.fst • ν by
      abel, hγν]
  have hinner : ⟪((ψ.symm w.snd : (ℝ ∙ ν)ᗮ) : F) + w.fst • ν + x, ν⟫_ℝ = w.fst + ⟪x, ν⟫_ℝ := by
    rw [inner_add_left, real_inner_comm ν, inner_add_smul ν hν]
  rw [hmem, he, hγw, hinner]
  simp only [φ]
  constructor <;> intro h <;> linarith

/-- **Graph patches make a Lipschitz domain.** Let `F` be a real inner product space of dimension
`n + 1` and `Ω ⊆ F` a set such that near each point `x` of its frontier it is the region above a
Lipschitz graph over a hyperplane: `ball x r ∩ Ω = ball x r ∩ {z | γ z < ⟪z, ν⟫}` for some `r > 0`,
some `ν ≠ 0` and some Lipschitz `γ : F → ℝ` invariant under translation along `ν`. Then `Ω` is a
Lipschitz domain modelled on `EuclideanSpace ℝ (Fin n)`. -/
theorem isLipschitzDomain_of_forall_ball_inter_eq {n : ℕ} (hF : finrank ℝ F = n + 1) {Ω : Set F}
    (h : ∀ x ∈ frontier Ω, ∃ (ν : F) (γ : F → ℝ) (G : ℝ≥0) (r : ℝ), ν ≠ 0 ∧
      LipschitzWith G γ ∧ (∀ z (t : ℝ), γ (z + t • ν) = γ z) ∧ 0 < r ∧
      ball x r ∩ Ω = ball x r ∩ {z | γ z < ⟪z, ν⟫_ℝ}) :
    Ω.IsLipschitzDomain (EuclideanSpace ℝ (Fin n)) := by
  have : Fact (finrank ℝ F = n + 1) := ⟨hF⟩
  refine Set.isLipschitzDomain_iff_exists_mem_normalCylinder.2 fun x hx => ?_
  obtain ⟨ν, γ, G, r, hν, hγ, hγν, hr, hΩ⟩ := h x hx
  -- Normalize `ν` to the unit vector `ν' = ‖ν‖⁻¹ • ν`, and `γ` accordingly.
  set c : ℝ := ‖ν‖⁻¹
  have hc : 0 < c := inv_pos.2 (norm_pos_iff.2 hν)
  have hν' : ‖c • ν‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg hc.le, inv_mul_cancel₀ (norm_ne_zero_iff.2 hν)]
  obtain ⟨e, hex, hchart⟩ := exists_isLipschitzChart_of_ball_inter_eq (γ := fun z => c * γ z)
    (OrthonormalBasis.fromOrthogonalSpanSingleton n (norm_ne_zero_iff.1 (by simp [hν']))).repr
    hν' ((lipschitzWith_smul c).comp hγ) (fun z t => by rw [smul_smul, hγν]) hr (by
      ext z
      simp only [mem_inter_iff, mem_ofPred_eq, inner_smul_right, mul_lt_mul_iff_right₀ hc]
      exact Set.ext_iff.1 hΩ z)
  exact ⟨e, _, _, _, _, hchart, hex ▸ zero_mem_normalCylinder hchart.height_pos hchart.radius_pos⟩

/-- **Transport of `C^{1,1}` boundary charts along a linear isometry.** Let `Ω ⊆ D` be a subset of a
real normed space with, at each frontier point `x`, a chart `e : D ≃ ℝ × E` with `e x = 0` in
which `Ω` is the region above the graph of a differentiable function `φ` with `φ 0 = 0` and
locally Lipschitz derivative. Then for every linear isometry `g : G ≃ D`, the preimage `g⁻¹(Ω)`
has such charts at each frontier point, namely `g` followed by the charts of `Ω`, with the same
graphs. -/
theorem exists_affineIsometryEquiv_of_mem_frontier_preimage {D G : Type*} [NormedAddCommGroup D]
    [NormedSpace ℝ D] [NormedAddCommGroup G] [NormedSpace ℝ G] {g : G ≃ₗᵢ[ℝ] D} {Ω : Set D}
    (hbdry : ∀ x ∈ frontier Ω, ∃ (e : D ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ) (h₀ r₀ : ℝ),
      e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ φ 0 = 0 ∧ Differentiable ℝ φ ∧ LocallyLipschitz (fderiv ℝ φ) ∧
        ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Ω ↔ φ z.snd < z.fst))
    {y : G} (hy : y ∈ frontier (g ⁻¹' Ω)) :
    ∃ (e : G ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ) (h₀ r₀ : ℝ),
      e y = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ φ 0 = 0 ∧ Differentiable ℝ φ ∧ LocallyLipschitz (fderiv ℝ φ) ∧
        ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ g ⁻¹' Ω ↔ φ z.snd < z.fst) := by
  have hy' : g y ∈ frontier Ω := by
    have h := g.toHomeomorph.preimage_frontier Ω
    rw [LinearIsometryEquiv.coe_toHomeomorph] at h
    rw [← mem_preimage, h]
    exact hy
  obtain ⟨e, φ, h₀, r₀, hey, hh₀, hr₀, hφ0, hφ, hDφ, hgraph⟩ := hbdry _ hy'
  refine ⟨g.toAffineIsometryEquiv.trans e, φ, h₀, r₀, hey, hh₀, hr₀, hφ0, hφ, hDφ,
    fun z hz => ?_⟩
  rw [← hgraph z hz]
  exact iff_of_eq (congrArg (· ∈ Ω) (g.toAffineIsometryEquiv.apply_symm_apply _))

/-- **Differentiable graph patches give charts with differentiable graphs.** Let `F` be a real
inner product space of dimension `n + 1`, `ν` a unit vector and `γ : F → ℝ` differentiable,
`G`-Lipschitz and invariant under translation along `ν`, with
`ball x r ∩ Ω = ball x r ∩ {z | γ z < ⟪z, ν⟫}` at a frontier point `x` of `Ω`, `r > 0`. Then there
are an affine isometry `e : F ≃ ℝ × ℝⁿ` with `e x = 0` and a linear map `L : ℝⁿ → F` such that on
the cylinder of half-height and radius `r / 2`, `e` maps `Ω` onto the region above the graph of
`φ w = γ (x + L w) - ⟪x, ν⟫`. This graph passes through `0`, its derivative at `w` is
`Dγ (x + L w) ∘ L`, and `w ↦ x + L w` is `1`-Lipschitz, so that the regularity of `Dγ` passes to
`Dφ`. -/
theorem exists_chart_of_ball_inter_eq_of_differentiable {n : ℕ} (hF : finrank ℝ F = n + 1)
    {Ω : Set F} {x ν : F} {γ : F → ℝ} {G : ℝ≥0} {r : ℝ} (hx : x ∈ frontier Ω) (hν : ‖ν‖ = 1)
    (hγ : Differentiable ℝ γ) (hγL : LipschitzWith G γ) (hγν : ∀ z (t : ℝ), γ (z + t • ν) = γ z)
    (hr : 0 < r) (hΩ : ball x r ∩ Ω = ball x r ∩ {z | γ z < ⟪z, ν⟫_ℝ}) :
    ∃ (e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)))
      (L : EuclideanSpace ℝ (Fin n) →L[ℝ] F), e x = 0 ∧ ⟪x, ν⟫_ℝ = γ x ∧
        LipschitzWith 1 (fun w => x + L w) ∧
        (∀ w, HasFDerivAt (fun w => γ (x + L w) - ⟪x, ν⟫_ℝ) ((fderiv ℝ γ (x + L w)).comp L) w) ∧
        ∀ z ∈ normalCylinder (r / 2) (r / 2),
          (e.symm z ∈ Ω ↔ γ (x + L z.snd) - ⟪x, ν⟫_ℝ < z.fst) := by
  have : Fact (finrank ℝ F = n + 1) := ⟨hF⟩
  have hν0 : ν ≠ 0 := norm_ne_zero_iff.1 (by rw [hν]; exact one_ne_zero)
  set ψ := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n hν0).repr
  obtain ⟨e, hex, hchart⟩ := exists_isLipschitzChart_of_ball_inter_eq ψ hν hγL hγν hr hΩ
  -- The graph `w ↦ γ (x + L w) - ⟪x, ν⟫` is `γ` composed with the affine isometry
  -- `w ↦ x + ψ⁻¹ w`, written through `L`.
  set L : EuclideanSpace ℝ (Fin n) →L[ℝ] F :=
    ((ℝ ∙ ν)ᗮ.subtypeₗᵢ.comp ψ.symm.toLinearIsometry).toContinuousLinearMap
  have hL : ∀ w, L w = (ψ.symm w : F) := fun w => by simp [L]
  -- `x` lies on the graph of `γ`, so the graph passes through `0`.
  have hx0 : ⟪x, ν⟫_ℝ = γ x := by
    have hmem : x ∈ ball x r ∩ frontier Ω := ⟨mem_ball_self hr, hx⟩
    rw [inter_frontier_eq_inter_setOf_inner_eq isOpen_ball hν0 hγL.continuous.continuousOn hγν
      hΩ] at hmem
    exact hmem.2
  refine ⟨e, L, hex, hx0, LipschitzWith.of_dist_le_mul fun w w' => by
      simp [hL, dist_add_left, ← Subtype.dist_eq],
    fun w => ((hγ _).hasFDerivAt.comp w ((L.hasFDerivAt).const_add x)).sub_const _,
    fun z hz => ?_⟩
  have hz' : e (e.symm z) ∈ normalCylinder (r / 2) (r / 2) := by rwa [e.apply_symm_apply]
  rw [hchart.mem_iff hz', e.apply_symm_apply]
  simp only [hL]

end TauCeti

namespace Set

open Module
open scoped NNReal InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **A set with Lipschitz graph boundary is a Lipschitz domain.** In a real inner product space of
dimension `n + 1`, a set which near each frontier point is the region above the graph of a
Lipschitz function over a hyperplane (`Set.HasLipschitzGraphBoundary`) is a Lipschitz domain
modelled on `EuclideanSpace ℝ (Fin n)`. This applies to a set with `C¹` graph boundary through
`Set.HasC1GraphBoundary.hasLipschitzGraphBoundary`, and to a set with `C^{2,α}` boundary through
`Set.HasC2HolderBoundary.hasLipschitzGraphBoundary`. -/
theorem HasLipschitzGraphBoundary.isLipschitzDomain {n : ℕ} (hF : finrank ℝ F = n + 1)
    {Ω : Set F} (h : Ω.HasLipschitzGraphBoundary) :
    Ω.IsLipschitzDomain (EuclideanSpace ℝ (Fin n)) :=
  TauCeti.isLipschitzDomain_of_forall_ball_inter_eq hF fun x hx => by
    obtain ⟨ν, γ, G, r, hν, hγ, hγν, hr, hΩx⟩ := hasLipschitzGraphBoundary_iff.1 h x hx
    exact ⟨ν, γ, G, r, norm_ne_zero_iff.1 (by rw [hν]; exact one_ne_zero), hγ, hγν, hr, hΩx⟩

/-- **Graph charts of a domain with `C^{1,1}` graph boundary.** Let `F` be a real inner product
space of dimension `n + 1` and let `Ω ⊆ F` have `C^{1,1}` graph boundary
(`Set.HasC11GraphBoundary`). For every frontier point `x` there are an affine isometry
`e : F ≃ ℝ × ℝⁿ` with `e x = 0`, a differentiable function `γ` on `ℝⁿ` with `γ 0 = 0` and Lipschitz
derivative, and a cylinder of half-height `h₀ > 0` and radius `r₀ > 0` around `0` on which `e` maps
`Ω` onto the region above the graph of `γ`. These are the boundary charts in which the `W^{2,p}`
theory of the Dirichlet problem on `C^{1,1}` domains is stated. -/
theorem HasC11GraphBoundary.exists_chart_of_mem_frontier {n : ℕ} (hF : finrank ℝ F = n + 1)
    {Ω : Set F} (h : Ω.HasC11GraphBoundary) {x : F} (hx : x ∈ frontier Ω) :
    ∃ (e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)))
      (γ : EuclideanSpace ℝ (Fin n) → ℝ) (h₀ r₀ : ℝ) (K : ℝ≥0), e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧
        γ 0 = 0 ∧ Differentiable ℝ γ ∧ LipschitzWith K (fderiv ℝ γ) ∧
          ∀ z ∈ TauCeti.normalCylinder h₀ r₀, (e.symm z ∈ Ω ↔ γ z.snd < z.fst) := by
  obtain ⟨ν, γ, G, M, r, hν, hγ, hγν, hG, hM, hr, hpatch⟩ := hasC11GraphBoundary_iff.1 h x hx
  obtain ⟨e, L, hex, hx0, hTL, hφ, hmem⟩ :=
    TauCeti.exists_chart_of_ball_inter_eq_of_differentiable hF hx hν hγ
      (lipschitzWith_of_nnNorm_fderiv_le hγ fun z => hG z) hγν hr hpatch
  -- The derivative `w ↦ Dγ (x + L w) ∘ L` is Lipschitz, as `Dγ` is and `w ↦ x + L w` is an
  -- isometry.
  have hD : LipschitzWith (‖(ContinuousLinearMap.compL ℝ _ F ℝ).flip L‖₊ * (M * 1))
      (fderiv ℝ fun w => γ (x + L w) - ⟪x, ν⟫_ℝ) := by
    rw [show fderiv ℝ (fun w => γ (x + L w) - ⟪x, ν⟫_ℝ) =
        (fun N : F →L[ℝ] ℝ => N.comp L) ∘ (fderiv ℝ γ ∘ fun w => x + L w) from
      funext fun w => (hφ w).fderiv]
    exact ((ContinuousLinearMap.compL ℝ _ F ℝ).flip L).lipschitzWith.comp (hM.comp hTL)
  exact ⟨e, fun w => γ (x + L w) - ⟪x, ν⟫_ℝ, r / 2, r / 2, _, hex, half_pos hr, half_pos hr,
    by simp [hx0], fun w => (hφ w).differentiableAt, hD, hmem⟩

end Set
