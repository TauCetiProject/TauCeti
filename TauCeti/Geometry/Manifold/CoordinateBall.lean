/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.FiberBundle.Basic
public import Mathlib.Topology.Sets.OpenCover
public import TauCeti.Topology.OpenPartialHomeomorph.ChartOpens
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import TauCeti.Topology.OpenPartialHomeomorph.Constructions

/-!
# Coordinate balls in charted spaces

Around any point `x` of an open set `U` in a space `X` charted on a real seminormed space `E`,
reparametrizing a coordinate ball inside `U` by `OpenPartialHomeomorph.univBall` gives an open
embedding `E → U` sending `0` to `x`. Restricted to a closed ball it is an embedding of the closed
unit ball of any normed space isomorphic to `E`, with the open unit ball going to an open set.

Let `X` be a Hausdorff space charted on a real normed space `E`. Finitely many points of `X` have
pairwise disjoint coordinate balls about them: for a finite `S ⊆ X` and `r > 0`, there is an open
embedding of `S × ball 0 r` into `X` sending `(s, 0)` to `s`. The proof builds each slice as the
inverse of the chart at `s` precomposed with an affine rescaling, and sends distinct slices into
the disjoint open sets given by `Set.Finite.t2_separation`.

A compact space charted on a pseudometric space is covered by finitely many coordinate balls
`(e i).preimageBall (c i) (r i)` of atlas charts, with `closedBall (c i) (K * r i)` in the chart
target for a prescribed factor `K` and its image under `(e i).symm` inside a member of any given
open cover; for `1 ≤ K` the coordinate balls therefore refine that cover. When `X` is
Hausdorff and the model space is proper, `OpenPartialHomeomorph.isCompact_closure_preimageBall`
and `OpenPartialHomeomorph.closure_preimageBall_subset` show that for radii `ρ < σ ≤ K * r i` the
coordinate ball of radius `ρ` has compact closure inside that of radius `σ`. For `K = 3`, the radii
`r i`, `2 * r i` and `3 * r i` give three nested finite covers, each closure compact in the next;
such nested covers carry compact restriction maps between Čech cochain spaces. For a fibre bundle
over `X`, the coordinate balls of radius at most `K * r i` can be taken inside the base set of a
single trivialization, so that the bundle is trivial over each of the nested covers.

## Main results

* `IsOpen.exists_isOpenEmbedding_apply_zero_eq`: an open embedding `E → U` sending `0` to a given
  point of an open set `U`.
* `IsOpen.exists_isEmbedding_closedBall`: an embedding of a closed ball in an open set `U`, centred
  at a given point.
* `Set.Finite.exists_isOpenEmbedding_prod_ball`: the open embedding of `S × ball 0 r`.
* `TauCeti.exists_finite_preimageBall_cover`: the finite cover by coordinate balls.
* `TauCeti.exists_finite_preimageBall_cover_baseSet`: for a fibre bundle over `X`, the finite
  cover by coordinate balls whose concentric balls of radius at most `K * r i` lie in the base set
  of a trivialization.
-/

public section

open Metric Set Topology

namespace IsOpen

/-- **Coordinate-ball open embedding into an open set.** Around any point `x` of an open set `U` in
a space `X` charted on a real seminormed space `E`, there is an open embedding `κ : E → U` sending
`0` to `x`. -/
theorem exists_isOpenEmbedding_apply_zero_eq {E X : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X] {U : Set X} (hU : IsOpen U)
    {x : X} (hx : x ∈ U) :
    ∃ κ : E → U, IsOpenEmbedding κ ∧ (κ 0 : X) = x := by
  let e := chartAt E x
  have hxe : x ∈ e.source := mem_chart_source E x
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (e.imageOpens ⟨U, hU⟩).isOpen (e x)
    (e.map_mem_imageOpens hxe hx)
  let b := OpenPartialHomeomorph.univBall (e x) r
  have hb (v : E) : b v ∈ e.target ∧ e.symm (b v) ∈ U :=
    e.mem_imageOpens.1 <| hball <| OpenPartialHomeomorph.univBall_target (e x) hr ▸
      b.map_source (OpenPartialHomeomorph.univBall_source (e x) r ▸ mem_univ v)
  have hκX : IsOpenEmbedding (e.symm ∘ b) :=
    e.symm.isOpenEmbedding_comp
      (b.isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)) <| by
        rintro _ ⟨v, rfl⟩
        exact e.symm_source ▸ (hb v).1
  let κ : E → U := fun v ↦ ⟨e.symm (b v), (hb v).2⟩
  exact ⟨κ, (hU.isOpenEmbedding_subtypeVal.of_comp_iff κ).1 hκX, by
    simp [κ, b, OpenPartialHomeomorph.univBall_apply_zero, e.left_inv hxe]⟩

/-- **Embedded closed coordinate balls.** Let `X` be a space charted on a real normed space `E`, and
let `G` be a real normed space isomorphic to `E`. Around any point `x` of an open set `U` of `X`
there is an embedding of the closed unit ball of `G` in `X`, with image in `U`, sending `0` to `x`
and the open unit ball to an open set. -/
theorem exists_isEmbedding_closedBall {E G X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (e : G ≃L[ℝ] E) [TopologicalSpace X]
    [ChartedSpace E X] {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) :
    ∃ φ : closedBall (0 : G) 1 → X, IsEmbedding φ ∧ IsOpen (φ '' {v | ‖(v : G)‖ < 1}) ∧
      range φ ⊆ U ∧ φ ⟨0, mem_closedBall_self zero_le_one⟩ = x := by
  obtain ⟨κ, hκ, hκx⟩ := hU.exists_isOpenEmbedding_apply_zero_eq (E := E) hx
  have hκ' : IsOpenEmbedding fun v : G ↦ (κ (e v) : X) :=
    hU.isOpenEmbedding_subtypeVal.comp (hκ.comp e.toHomeomorph.isOpenEmbedding)
  refine ⟨fun v ↦ κ (e v), hκ'.isEmbedding.comp .subtypeVal, ?_, ?_, by simpa using hκx⟩
  · have hball : (fun v : closedBall (0 : G) 1 ↦ (κ (e v) : X)) '' {v | ‖(v : G)‖ < 1} =
        (fun v : G ↦ (κ (e v) : X)) '' ball 0 1 := by
      ext y
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨v, mem_ball_zero_iff.2 hv, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨⟨v, ball_subset_closedBall hv⟩, mem_ball_zero_iff.1 hv, rfl⟩
    exact hball ▸ hκ'.isOpenMap _ isOpen_ball
  · rintro _ ⟨v, rfl⟩
    exact (κ (e v)).property

end IsOpen

namespace Set.Finite

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] {S : Set X}

/-- **Disjoint coordinate balls about finitely many points.** For a finite set `S` and `r > 0`,
there is an open embedding of `S × ball 0 r` into `X` sending `(s, 0)` to `s`. -/
theorem exists_isOpenEmbedding_prod_ball (hS : S.Finite) {r : ℝ} (hr : 0 < r) :
    ∃ F : S × ball (0 : E) r → X, IsOpenEmbedding F ∧
      ∀ s, F (s, ⟨0, mem_ball_self hr⟩) = s := by
  have := hS.to_subtype
  obtain ⟨W, hW, hWd⟩ := hS.t2_separation
  -- In the chart at `s`, a ball of radius `ε s` about `s` lies in the target and maps into `W s`.
  have hε (s : S) : ∃ ε > 0, ball (chartAt E (s : X) s) ε ⊆
      (chartAt E (s : X)).target ∩ (chartAt E (s : X)).symm ⁻¹' W s :=
    isOpen_iff.1 ((chartAt E (s : X)).isOpen_inter_preimage_symm (hW s).2) _
      ⟨(chartAt E (s : X)).map_source (mem_chart_source E _), by
        simpa [(chartAt E (s : X)).left_inv (mem_chart_source E _)] using (hW s).1⟩
  choose ε hε₀ hεW using hε
  have hc (s : S) : ε s / r ≠ 0 := (div_pos (hε₀ s) hr).ne'
  -- The rescaling `z ↦ c s + (ε s / r) • z` sends `ball 0 r` into `ball (c s) (ε s)`.
  have hball (s : S) {z : E} (hz : z ∈ ball (0 : E) r) :
      chartAt E (s : X) s + (ε s / r) • z ∈ ball (chartAt E (s : X) s) (ε s) := by
    rw [mem_ball_zero_iff] at hz
    rw [mem_ball, dist_self_add_left, norm_smul]
    calc ‖ε s / r‖ * ‖z‖ < ‖ε s / r‖ * r := by gcongr; exact norm_pos_iff.2 (hc s)
      _ = ε s := by rw [Real.norm_of_nonneg (div_pos (hε₀ s) hr).le]; field_simp
  let g (s : S) (z : E) : X := (chartAt E (s : X)).symm (chartAt E (s : X) s + (ε s / r) • z)
  refine ⟨fun p ↦ g p.1 p.2, .of_continuous_injective_isOpenMap
    (continuous_prod_of_discrete_left.2 fun s ↦ ((chartAt E (s : X)).continuousOn_symm.comp
      (by fun_prop) fun z hz ↦ (hεW s (hball s hz)).1).comp_continuous continuous_subtypeVal
        fun z ↦ z.property) (fun p q h ↦ ?_) (isOpenMap_prod_of_discrete_left.2 fun s U hU ↦ ?_),
    fun s ↦ by simp [g, (chartAt E (s : X)).left_inv (mem_chart_source E _)]⟩
  · -- The common value lies in `W p.1 ∩ W q.1`, so `p.1 = q.1`; charts are injective.
    obtain ⟨⟨s, hsS⟩, z, hz⟩ := p
    obtain ⟨⟨s', hs'S⟩, z', hz'⟩ := q
    have h₁ : g ⟨s, hsS⟩ z ∈ W s := (hεW ⟨s, hsS⟩ (hball ⟨s, hsS⟩ hz)).2
    have h₂ : g ⟨s', hs'S⟩ z' ∈ W s' := (hεW ⟨s', hs'S⟩ (hball _ hz')).2
    simp only at h
    obtain rfl : s = s' := hWd.elim hsS hs'S <| not_disjoint_iff.2 ⟨_, h₁, h ▸ h₂⟩
    have := (chartAt E s).symm.injOn (hεW ⟨s, hsS⟩ (hball _ hz)).1
      (hεW ⟨s, hsS⟩ (hball _ hz')).1 h
    simpa using smul_right_injective E (hc ⟨s, hsS⟩) (add_left_cancel this)
  · -- On a slice the map is a chart inverse after an affine homeomorphism of `E`.
    rw [← image_image (g s), ← image_image (chartAt E (s : X)).symm]
    exact (chartAt E (s : X)).isOpen_image_symm_of_subset_target
      (((isOpenMap_add_left _).comp (isOpenMap_smul₀ (hc s))) _
        (isOpen_ball.isOpenMap_subtypeVal U hU))
      (by rintro _ ⟨_, ⟨z, -, rfl⟩, rfl⟩; exact (hεW s (hball s z.property)).1)

end Set.Finite

namespace TauCeti

open TopologicalSpace

universe u

variable {H : Type*} {X : Type u} [PseudoMetricSpace H] [TopologicalSpace X] [ChartedSpace H X]

/-- **Finite covers by coordinate balls.** A compact charted space is covered by finitely many
coordinate balls `(e i).preimageBall (c i) (r i)` of atlas charts with
`closedBall (c i) (K * r i) ⊆ (e i).target`, each with `(e i).symm '' closedBall (c i) (K * r i)`
inside a member of the given open cover `V`. -/
theorem exists_finite_preimageBall_cover [CompactSpace X] (K : ℝ) {κ : Type*} {V : κ → Opens X}
    (hV : IsOpenCover V) :
    ∃ (ι : Type u) (_ : Finite ι) (e : ι → OpenPartialHomeomorph X H) (c : ι → H) (r : ι → ℝ),
      (∀ i, e i ∈ atlas H X) ∧ (∀ i, 0 < r i) ∧
        (∀ i, closedBall (c i) (K * r i) ⊆ (e i).target) ∧
          (∀ i, ∃ k, (e i).symm '' closedBall (c i) (K * r i) ⊆ V k) ∧
            ⨆ i, (e i).preimageBall (c i) (r i) = ⊤ := by
  choose k hk using hV.exists_mem
  -- In the chart at `x`, a ball of radius `ε x` lies in the target and maps into `V (k x)`.
  have hε (x : X) : ∃ ε > 0, ball (chartAt H x x) ε ⊆
      (chartAt H x).target ∩ (chartAt H x).symm ⁻¹' V (k x) :=
    isOpen_iff.1 ((chartAt H x).isOpen_inter_preimage_symm (V (k x)).isOpen) _
      ⟨mem_chart_target H x, by simpa [(chartAt H x).left_inv (mem_chart_source H x)] using hk x⟩
  choose ε hε₀ hεV using hε
  -- The radius `ε x / (max K 1 + 1)` keeps `closedBall (K * r)` inside `ball (ε x)`.
  set r : X → ℝ := fun x ↦ ε x / (max K 1 + 1)
  have hr (x : X) : 0 < r x := div_pos (hε₀ x) (by positivity)
  have hKr (x : X) : closedBall (chartAt H x x) (K * r x) ⊆ ball (chartAt H x x) (ε x) := by
    refine closedBall_subset_ball ?_
    have hεr : ε x = (max K 1 + 1) * r x := by
      simp only [r]; field_simp
    nlinarith [le_max_left K 1, hr x]
  let D : X → Opens X := fun x ↦ (chartAt H x).preimageBall (chartAt H x x) (r x)
  have hD : IsOpenCover D := .mk <| eq_top_iff.2 fun x _ ↦
    Opens.mem_iSup.2 ⟨x, OpenPartialHomeomorph.mem_preimageBall.2
      ⟨mem_chart_source H x, mem_ball_self (hr x)⟩⟩
  obtain ⟨s, hs⟩ := hD.exists_finite_of_compactSpace
  exact ⟨s, inferInstance, fun i ↦ chartAt H i.val, fun i ↦ chartAt H i.val i.val, fun i ↦ r i.val,
    fun i ↦ chart_mem_atlas H i.val, fun i ↦ hr i.val,
    fun i ↦ (hKr i.val).trans fun z hz ↦ (hεV i.val hz).1,
    fun i ↦ ⟨k i.val, by rintro _ ⟨z, hz, rfl⟩; exact (hεV i.val (hKr i.val hz)).2⟩, hs.iSup_eq_top⟩

/-- **Finite covers by coordinate balls inside trivializations.** A compact charted space carrying
a fibre bundle is covered by finitely many coordinate balls `(e i).preimageBall (c i) (r i)` of
atlas charts with `closedBall (c i) (K * r i) ⊆ (e i).target`, whose concentric coordinate balls of
radius `a * r i`, for `a ≤ K`, lie in the base set of the trivialization at a point `k i`. -/
theorem exists_finite_preimageBall_cover_baseSet [CompactSpace X] (K : ℝ)
    {F : Type*} [TopologicalSpace F] {V : X → Type*} [TopologicalSpace (Bundle.TotalSpace F V)]
    [∀ x, TopologicalSpace (V x)] [FiberBundle F V] :
    ∃ (ι : Type u) (_ : Finite ι) (e : ι → OpenPartialHomeomorph X H) (c : ι → H) (r : ι → ℝ)
      (k : ι → X), (∀ i, e i ∈ atlas H X) ∧ (∀ i, 0 < r i) ∧
        (∀ i, closedBall (c i) (K * r i) ⊆ (e i).target) ∧
        (∀ i, ∀ a ≤ K, (e i).source ∩ e i ⁻¹' eball (c i) (.ofReal (a * r i)) ⊆
          (trivializationAt F V (k i)).baseSet) ∧
        ⨆ i, (e i).preimageBall (c i) (r i) = ⊤ := by
  let T : X → Opens X := fun x ↦ ⟨(trivializationAt F V x).baseSet,
    (trivializationAt F V x).open_baseSet⟩
  have hT : IsOpenCover T := .mk <| eq_top_iff.2 fun x _ ↦
    Opens.mem_iSup.2 ⟨x, FiberBundle.mem_baseSet_trivializationAt' x⟩
  obtain ⟨ι, _, e, c, r, hatlas, hr, hK, hKT, hcov⟩ :=
    exists_finite_preimageBall_cover (H := H) K hT
  choose k hk using hKT
  refine ⟨ι, inferInstance, e, c, r, k, hatlas, hr, hK, fun i a ha x ⟨hx, hxB⟩ ↦ ?_, hcov⟩
  rw [mem_preimage, eball_ofReal] at hxB
  have hxB' : e i x ∈ closedBall (c i) (K * r i) :=
    closedBall_subset_closedBall (mul_le_mul_of_nonneg_right ha (hr i).le)
      (ball_subset_closedBall hxB)
  have := hk i ⟨e i x, hxB', rfl⟩
  rw [(e i).left_inv hx] at this
  exact this

end TauCeti
