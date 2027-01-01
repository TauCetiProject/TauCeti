/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.Topology.ClusterSet
public import TauCeti.Topology.Connected.FiniteComponents
import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Analysis.Convex.ClusterSet
import TauCeti.Analysis.Sobolev.LipschitzDomain.Epigraph
import TauCeti.Topology.Connected.Basic
import TauCeti.Topology.Connected.Complement
import TauCeti.Topology.MetricSpace.Bounded

/-!
# Connected components of a Lipschitz domain

A Lipschitz domain with compact frontier, in particular a bounded Lipschitz domain in a proper
space such as `ℝⁿ`, has only finitely many connected components
(`Set.IsLipschitzDomain.finite_connectedComponents`,
`Set.IsLipschitzDomain.finite_connectedComponents_of_isBounded`). This is what makes the kernel
of the Neumann Laplacian, the locally constant functions on the domain, finite-dimensional, with
dimension the number of components.

The local input is that the domain is connected near each of its frontier points: inside the
cylinder of a chart centred at a frontier point, after shrinking the radius so that the graph
stays below the top of the cylinder, the domain is the region between the graph and the top,
which is connected (`TauCeti.isPreconnected_setOf_lt_fst_inter_normalCylinder`,
`Set.IsLipschitzDomain.isPreconnectedApproachAt`). Each component other than the
whole space reaches the frontier, so it contains the part of the domain in one of the finitely
many chart cylinders covering the compact frontier
(`IsCompact.finite_connectedComponents_of_frontier`).

Some boundary regularity is needed: the union of the disjoint open discs of radius `4⁻⁽ᵏ⁺¹⁾`
centred at `(2⁻ᵏ, 0)`, `k ∈ ℕ`, in the plane is bounded with infinitely many components; it is not
a Lipschitz domain at the origin, where the discs accumulate.

## Main declarations

* `TauCeti.isPreconnected_setOf_lt_fst_inter_normalCylinder`: the part of a normal cylinder
  above a continuous graph which stays below the top of the cylinder is preconnected.
* `Set.IsLipschitzDomain.isPreconnectedApproachAt`: arbitrarily small
  neighbourhoods with preconnected intersection with the domain.
* `Set.IsLipschitzDomain.finite_connectedComponents`: a Lipschitz domain with compact frontier
  has finitely many connected components.
* `Set.IsLipschitzDomain.finite_connectedComponents_of_isBounded`: so does a bounded Lipschitz
  domain in a proper space.
* `Set.IsLipschitzDomain.isPreconnected_of_isPreconnected_frontier`,
  `Set.IsLipschitzDomain.isPreconnected_compl_closure`: a Lipschitz domain with connected boundary
  is connected, and so is its exterior.
-/

public section

open Metric Set Topology TauCeti

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The region above a graph in a cylinder is connected.** If `γ : E → ℝ` is continuous on the
ball of radius `r` and stays below the height `h` there, then the part of the normal cylinder
`normalCylinder h r` strictly above the graph of `γ` is preconnected. -/
theorem isPreconnected_setOf_lt_fst_inter_normalCylinder {γ : E → ℝ} {h r : ℝ}
    (hγ : ContinuousOn γ (ball 0 r)) (hlt : ∀ y ∈ ball (0 : E) r, γ y < h) :
    IsPreconnected ({x : WithLp 2 (ℝ × E) | γ x.snd < x.fst} ∩ normalCylinder h r) := by
  rcases le_or_gt h 0 with hh | hh
  · -- The cylinder is empty.
    convert isPreconnected_empty
    refine eq_empty_of_forall_notMem fun x hx ↦ ?_
    rw [mem_inter_iff, mem_normalCylinder] at hx
    linarith [hx.2.1, hx.2.2.1]
  -- The region is the image of the convex set `ball 0 r ×ˢ Ioo 0 1` under the map `φ` sending
  -- `(y, s)` to the point at relative height `s` of the vertical fibre `(b y, h)` over `y`, whose
  -- bottom `b y` lies below its top `h`.
  set b : E → ℝ := fun y ↦ max (γ y) (-h)
  have hbh : ∀ y ∈ ball (0 : E) r, b y < h := fun y hy ↦ max_lt (hlt y hy) (by linarith)
  set φ : E × ℝ → WithLp 2 (ℝ × E) := fun q ↦ WithLp.toLp 2 (b q.1 + q.2 * (h - b q.1), q.1)
  have himage : {x : WithLp 2 (ℝ × E) | γ x.snd < x.fst} ∩ normalCylinder h r =
      φ '' (ball 0 r ×ˢ Ioo 0 1) := by
    ext x
    constructor
    · rintro ⟨hx, hxC⟩
      rw [mem_normalCylinder] at hxC
      have hy : x.snd ∈ ball (0 : E) r := mem_ball_zero_iff.2 hxC.2.2
      have hbx : b x.snd < x.fst := max_lt hx hxC.1
      have hpos := sub_pos.2 (hbh _ hy)
      refine ⟨(x.snd, (x.fst - b x.snd) / (h - b x.snd)),
        ⟨hy, div_pos (sub_pos.2 hbx) hpos, (div_lt_one hpos).2 (by linarith)⟩, ?_⟩
      exact WithLp.ofLp_injective 2 (by simp [φ, Prod.ext_iff, div_mul_cancel₀ _ hpos.ne'])
    · rintro ⟨⟨y, s⟩, ⟨hy, hs0, hs1⟩, rfl⟩
      have hpos := sub_pos.2 (hbh y hy)
      have h1 := le_max_left (γ y) (-h)
      have h2 := le_max_right (γ y) (-h)
      have h3 : 0 < s * (h - b y) := mul_pos hs0 hpos
      have h4 : s * (h - b y) < h - b y := mul_lt_of_lt_one_left hpos hs1
      refine ⟨?_, ?_⟩
      · simp only [φ, mem_ofPred_eq, WithLp.toLp_fst, WithLp.toLp_snd]
        linarith
      · rw [mem_normalCylinder]
        simp only [φ, WithLp.toLp_fst, WithLp.toLp_snd]
        exact ⟨by linarith, by linarith, mem_ball_zero_iff.1 hy⟩
  have hb : ContinuousOn (fun q : E × ℝ ↦ b q.1) (ball 0 r ×ˢ Ioo 0 1) :=
    (hγ.comp continuousOn_fst fun _ hq ↦ (mem_prod.1 hq).1).sup continuousOn_const
  rw [himage]
  exact ((convex_ball 0 r).prod (convex_Ioo 0 1)).isPreconnected.image φ <|
    (WithLp.prod_continuous_toLp 2 ℝ E).comp_continuousOn
      ((hb.add (continuousOn_snd.mul (continuousOn_const.sub hb))).prodMk continuousOn_fst)

end TauCeti

/-- For a centred chart the region inside the entire cylinder can be disconnected.
Here the graph `1 - |y - 1|` meets the ceiling at `y = 1`, separating the sections over
`0` and `2`. Consequently no continuous image of the cube can equal this chart region. -/
theorem Set.IsLipschitzChartWith.exists_not_isPreconnected_inter_normalCylinder :
    ∃ (s : Set (WithLp 2 (ℝ × ℝ))) (φ : ℝ → ℝ), s.IsLipschitzDomainWith 1 ∧
      s.IsLipschitzChartWith 1 (AffineIsometryEquiv.refl ℝ _) φ 1 3 ∧
      ¬ IsPreconnected (s ∩ normalCylinder 1 3) := by
  let φ : ℝ → ℝ := fun y ↦ 1 - dist y 1
  have hφ : LipschitzWith 1 φ := by
    intro x y
    simpa [φ] using LipschitzWith.dist_left (1 : ℝ) x y
  let g : C(ℝ, ℝ) := ⟨φ, hφ.continuous⟩
  refine ⟨normalEpigraph g, φ, hφ.isLipschitzDomainWith_normalEpigraph (φ := g), ?_, ?_⟩
  · rw [coe_normalEpigraph]
    exact (isLipschitzChart_refl_setOf_lt_fst hφ zero_lt_one (by norm_num)).isLipschitzChartWith
      (by norm_num [φ, Real.dist_eq])
  · rw [coe_normalEpigraph]
    intro hc
    have hmem (y : ℝ) (hy : y = 0 ∨ y = 2) :
        WithLp.toLp 2 ((1 : ℝ) / 2, y) ∈
          {x : WithLp 2 (ℝ × ℝ) | g x.snd < x.fst} ∩ normalCylinder 1 3 := by
      rcases hy with rfl | rfl <;> norm_num [g, φ, Real.dist_eq]
    obtain ⟨x, ⟨hx, hx'⟩, hx1⟩ := hc.intermediate_value (hmem 0 (.inl rfl))
      (hmem 2 (.inr rfl)) (WithLp.prod_continuous_ofLp 2 ℝ ℝ).snd.continuousOn
      (by norm_num : (1 : ℝ) ∈ Icc _ _)
    have hs : x.snd = 1 := hx1
    have htop : 1 < x.fst := by simpa [g, φ, hs] using hx
    exact htop.not_ge (mem_normalCylinder.mp hx').2.1.le

namespace Set.IsLipschitzDomain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Set F}

/-- Every point has arbitrarily small neighbourhoods whose intersection with a Lipschitz
domain is preconnected. In particular the neighbourhood can avoid any prescribed closed set
missing the point, even at a boundary point of the domain. -/
theorem isPreconnectedApproachAt (hΩ : Ω.IsLipschitzDomain E) (x : F) :
    IsPreconnectedApproachAt Ω x := by
  by_cases hcl : x ∈ closure Ω
  case neg => exact isPreconnectedApproachAt_of_notMem_closure hcl
  by_cases hi : x ∈ interior Ω
  · rw [← univ_inter Ω]
    exact (isPreconnectedApproachAt_inter_of_mem_nhds (mem_interior_iff_mem_nhds.1 hi)).2
      (convex_univ.isPreconnectedApproachAt x)
  rw [isPreconnectedApproachAt_def]
  intro V hV
  have hx : x ∈ frontier Ω := ⟨hcl, hi⟩
  obtain ⟨e₀, γ₀, K, h₀, r₀, hc₀, hxC⟩ :=
    isLipschitzDomain_iff_exists_mem_normalCylinder.1 hΩ x hx
  obtain ⟨e, γ, _, _, hchart, hex⟩ := hc₀.exists_isLipschitzChart_eq_zero hxC
  obtain ⟨h, hc, hsub⟩ := hchart.exists_preimage_normalCylinder_subset hex hV
  have hγ0 := hc.apply_zero_of_mem_frontier hx hex
  -- Take `N` to be the cylinder of a chart centred at `x`, shrunk to a radius `r' ≤ h / (K + 1)`
  -- so that `γ y ≤ K ‖y‖ < h` on the ball of radius `r'`: the graph stays below the top.
  set r' := min h (h / (K + 1))
  have hr' : 0 < r' := lt_min hc.radius_pos (by have := hc.height_pos; positivity)
  have hc' := hc.mono hc.height_pos hr' le_rfl (min_le_left _ _)
  refine ⟨e ⁻¹' normalCylinder h r', ((isOpen_normalCylinder h r').preimage e.continuous).mem_nhds
    (by simpa [hex] using zero_mem_normalCylinder (E := E) hc.height_pos hr'),
    (preimage_mono (normalCylinder_mono le_rfl (min_le_left _ _))).trans hsub, ?_⟩
  rw [← e.toHomeomorph.isPreconnected_image, AffineIsometryEquiv.coe_toHomeomorph,
    image_inter_preimage, hc'.image_inter_normalCylinder]
  refine isPreconnected_setOf_lt_fst_inter_normalCylinder hc.lipschitzWith.continuous.continuousOn
    fun y hy ↦ ?_
  have hy' : (K + 1) * ‖y‖ < h := by
    have := (lt_min_iff.1 (mem_ball_zero_iff.1 hy)).2
    rwa [lt_div_iff₀ (by positivity), mul_comm] at this
  nlinarith [le_abs_self (γ y), norm_nonneg y, (Real.norm_eq_abs _).symm.trans_le
    (hc.lipschitzWith.norm_le_mul hγ0 y)]

/-- **A Lipschitz domain with compact frontier has finitely many connected components.** This
includes exterior domains, whose frontier is compact although they are unbounded. -/
theorem finite_connectedComponents (hΩ : Ω.IsLipschitzDomain E) (hc : IsCompact (frontier Ω)) :
    Finite (ConnectedComponents Ω) := by
  apply hc.finite_connectedComponents_of_frontier
  intro x _
  obtain ⟨N, hN, -, hpre⟩ :=
    isPreconnectedApproachAt_def.1 (hΩ.isPreconnectedApproachAt x) _ Filter.univ_mem
  rw [inter_comm] at hpre
  have : PreconnectedSpace (N ∩ Ω : Set F) := Subtype.preconnectedSpace hpre
  exact ⟨N, hN, inferInstance⟩

/-- **A bounded Lipschitz domain has finitely many connected components**, in a proper space such
as `ℝⁿ`. -/
theorem finite_connectedComponents_of_isBounded [ProperSpace F] (hΩ : Ω.IsLipschitzDomain E)
    (hb : Bornology.IsBounded Ω) : Finite (ConnectedComponents Ω) :=
  hΩ.finite_connectedComponents hb.isCompact_frontier

/-- **A Lipschitz domain with connected boundary is connected.** The closure of `Ω` is the
complement of the exterior, an open set with the same frontier, so it is preconnected; and `Ω` is
connected near each of its frontier points.

The disc without a diameter has connected boundary and two components; it is not a Lipschitz domain,
since it lies on both sides of the diameter. -/
theorem isPreconnected_of_isPreconnected_frontier (hΩ : Ω.IsLipschitzDomain E)
    (hf : IsPreconnected (frontier Ω)) : IsPreconnected Ω := by
  have hcl : IsPreconnected (closure Ω) := by
    rw [← compl_compl (closure Ω)]
    exact isClosed_closure.isOpen_compl.isPreconnected_compl_of_isPreconnected_frontier
      (by rwa [frontier_compl, hΩ.frontier_closure])
  refine hcl.of_subset_closure_of_isPreconnected_inter subset_closure Subset.rfl fun x _ ↦ ?_
  obtain ⟨N, hN, -, hpre⟩ :=
    isPreconnectedApproachAt_def.1 (hΩ.isPreconnectedApproachAt x) _ Filter.univ_mem
  exact ⟨N, hN, inter_comm Ω N ▸ hpre⟩

/-- **The exterior of a Lipschitz domain with connected boundary is connected.** For an annulus,
whose boundary is disconnected, it is not. -/
theorem isPreconnected_compl_closure (hΩ : Ω.IsLipschitzDomain E)
    (hf : IsPreconnected (frontier Ω)) : IsPreconnected (closure Ω)ᶜ :=
  hΩ.compl_closure.isPreconnected_of_isPreconnected_frontier
    (by rwa [frontier_compl, hΩ.frontier_closure])

end Set.IsLipschitzDomain
