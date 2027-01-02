/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Dynamics.Flow.Section
public import TauCeti.Topology.JordanCurve.Sides
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Algebra.GroupWithZero
import TauCeti.Analysis.Complex.PlaneSeparation.Sides
import TauCeti.Geometry.Manifold.Connected
import TauCeti.Topology.JordanCurve.Product
import TauCeti.Topology.Separation.CompletelyRegular

/-!
# Sections of flows on surfaces are arcs

A section of a real flow (`Flow.IsSection`) can be very far from an arc: for the translation flow
on `ℝ × C`, with `C` the Cantor set, the slice `{0} × C` is a section. On a surface this cannot
happen. If `S` is a section through a point `p` of a locally path connected Hausdorff space, some
neighbourhood of `p` has Jordan separation, and `p` has arbitrarily small neighbourhoods `V`
with `V \ {p}` preconnected, then `S` contains an arc through `p`, with `p` not an endpoint, whose
interior is open in `S` (`Flow.IsSection.exists_arc`). Both conditions hold at every point of a
surface, so every point of a surface that is not fixed lies on a section that is an embedded open
interval (`Flow.exists_isSection_arc`). These arcs are the transversals along which the
Poincaré–Bendixson theory follows the successive returns of an orbit.

The proof shrinks the section until its flow box, which is homeomorphic to `(-ε, ε) × S` and hence
to `ℝ × S`, lies in the neighbourhood with Jordan separation. Then `ℝ × S` has Jordan separation,
and the section is locally path connected as the image of the flow box under the projection to
`S`. The punctured neighbourhoods of `p` show that `p` is not isolated in `S`: otherwise the orbit
segment through `p` would be a neighbourhood of `p` homeomorphic to an interval. The rest is the
topology of `TauCeti.exists_injective_path_isOpen_image_Ioo_of_hasJordanSeparation_prod`.

## Main results

* `Flow.IsSection.exists_arc`: **sections are arcs.** A section through a point `p` contains an
  arc through `p`, with `p` not an endpoint, whose interior is open in the section.
* `Flow.exists_isSection_arc`: **sections of flows on surfaces are arcs.** Through every point of
  a surface that is not fixed there is a section that is the image of an embedded open interval.

## References

* O. Hájek, *Sections of dynamical systems in E²*, Czechoslovak Math. J. 15 (1965), 205–211,
  Theorem 1, p. 207, for locally connected continuum sections on a 2-manifold, proved there by a
  different argument.
-/

public section

open Function Set Topology TauCeti

namespace Flow

variable {X : Type*} [TopologicalSpace X] {φ : Flow ℝ X} {S : Set X} {ε : ℝ}

namespace IsSection

/-- A section of a flow on a locally path connected space is locally path connected. -/
theorem locallyPathConnectedSpace [LocallyPathConnectedSpace X] (h : φ.IsSection S ε) :
    LocallyPathConnectedSpace S := by
  have : LocallyPathConnectedSpace (Ioo (-ε) ε × S) := h.isOpenEmbedding.locallyPathConnectedSpace
  have : Nonempty (Ioo (-ε) ε) := ⟨⟨0, neg_neg_of_pos h.pos, h.pos⟩⟩
  exact (isQuotientMap_snd (X := Ioo (-ε) ε)).locallyPathConnectedSpace

/-- If the flow box of a section `S` lies in a set with Jordan separation, then `ℝ × S` has
Jordan separation, being homeomorphic to `Ioo (-ε) ε × S` and hence to the flow box. -/
theorem hasJordanSeparation_prod (h : φ.IsSection S ε) {O : Set X} [HasJordanSeparation O]
    (hSO : image2 φ (Ioo (-ε) ε) S ⊆ O) : HasJordanSeparation (ℝ × S) := by
  obtain ⟨hR⟩ : Nonempty (ℝ ≃ₜ Ioo (-ε) ε) := by
    refine ⟨(orderIsoIooNegOneOne ℝ).toHomeomorph.trans
      ((Homeomorph.mulLeft₀ ε h.pos.ne').subtype fun x ↦ ?_)⟩
    simp only [mem_Ioo, Homeomorph.coe_mulLeft₀]
    have := h.pos
    exact ⟨fun h ↦ ⟨by nlinarith [h.1], by nlinarith [h.2]⟩,
      fun h ↦ ⟨by nlinarith [h.1], by nlinarith [h.2]⟩⟩
  -- The flow box map, as a map into `O`, is an open embedding, since the flow box is open.
  have hmem : ∀ q : Ioo (-ε) ε × S, φ q.1 q.2 ∈ O := fun q ↦
    hSO (mem_image2_of_mem q.1.property q.2.property)
  have heO : IsOpenEmbedding (codRestrict (fun q : Ioo (-ε) ε × S ↦ φ q.1 q.2) O hmem) := by
    refine ⟨h.isOpenEmbedding.isEmbedding.codRestrict _ hmem,
      isOpen_induced_iff.2 ⟨_, h.isOpenEmbedding.isOpen_range, ?_⟩⟩
    ext ⟨y, hy⟩
    simp
  exact .of_isOpenEmbedding (heO.comp (hR.prodCongr (Homeomorph.refl S)).isOpenEmbedding)

/-- A point `p` of a section `S` is not isolated in `S` if every neighbourhood of `p` contains a
neighbourhood `V` of `p` with `V \ {p}` preconnected. -/
theorem not_isOpen_singleton (h : φ.IsSection S ε) {p : X} (hp : p ∈ S)
    (hpunct : ∀ U ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ U ∧ IsPreconnected (V \ {p})) :
    ¬IsOpen ({⟨p, hp⟩} : Set S) := by
  intro hopen
  obtain ⟨τ, hτc, hτ⟩ := h.exists_continuousOn_hittingTime
  have h₀ : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_neg_of_pos h.pos, h.pos⟩
  -- If `p` were isolated, the orbit segment through `p` would be a neighbourhood of `p`.
  have hU : image2 φ (Ioo (-ε) ε) {p} ∈ 𝓝 p := by
    refine Filter.mem_of_superset ((h.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod hopen)).mem_nhds
      ⟨(⟨0, h₀⟩, ⟨p, hp⟩), ⟨mem_univ _, rfl⟩, by simp⟩) ?_
    rintro _ ⟨⟨t, s⟩, ⟨-, rfl⟩, rfl⟩
    exact mem_image2_of_mem t.property rfl
  obtain ⟨V, hV, hVU, hVpre⟩ := hpunct _ hU
  have hbox : image2 φ (Ioo (-ε) ε) {p} ⊆ image2 φ (Ioo (-ε) ε) S :=
    image2_subset_left (singleton_subset_iff.2 hp)
  -- Along the orbit segment, the hitting time of `S` is minus the time from `p`.
  have hτt : ∀ t ∈ Ioo (-ε) ε, τ (φ t p) = -t := fun t ht ↦ by
    have hneg : -t ∈ Ioo (-ε) ε := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine (((hτ _ (hbox (mem_image2_of_mem ht rfl))).2 (-t) hneg).1 ?_).symm
    rwa [← map_add, neg_add_cancel, map_zero_apply]
  -- So `τ` maps the preconnected set `V \ {p}` to a set of reals that omits `0` and contains
  -- numbers of both signs.
  have hcont : ContinuousAt (fun t : ℝ ↦ φ t p) 0 :=
    (φ.continuous continuous_id continuous_const).continuousAt
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 (hcont.preimage_mem_nhds (by rwa [map_zero_apply]))
  have hmem : ∀ t ∈ Ioo (-ε) ε, |t| < r → t ≠ 0 → -t ∈ τ '' (V \ {p}) := fun t ht htr ht₀ ↦
    ⟨φ t p, ⟨hrV (by simpa [Real.dist_eq] using htr), h.apply_ne_self hp ht ht₀⟩, hτt t ht⟩
  set t₀ := min r ε / 2
  have ht₀ : 0 < t₀ := half_pos (lt_min hr h.pos)
  have ht₀r : t₀ < r := (half_lt_self (lt_min hr h.pos)).trans_le (min_le_left _ _)
  have ht₀ε : t₀ < ε := (half_lt_self (lt_min hr h.pos)).trans_le (min_le_right _ _)
  have himg := hVpre.image τ (hτc.mono (sdiff_subset.trans (hVU.trans hbox)))
  obtain ⟨y, ⟨hyV, hyp⟩, hy₀⟩ := himg.Icc_subset
    (hmem t₀ ⟨by linarith, ht₀ε⟩ (by rwa [abs_of_pos ht₀]) ht₀.ne')
    (hmem (-t₀) ⟨by linarith, by linarith⟩ (by rwa [abs_neg, abs_of_pos ht₀]) (by linarith))
    (show (0 : ℝ) ∈ Icc (-t₀) (- -t₀) from ⟨by linarith, by linarith⟩)
  obtain ⟨t, ht, q, rfl : q = p, rfl⟩ := hVU hyV
  rw [hτt t ht, neg_eq_zero] at hy₀
  exact hyp (by rw [hy₀, map_zero_apply]; exact mem_singleton _)

/-- **Sections are arcs.** Let `S` be a section of a real flow `φ` through a point `p` of a locally
path connected Hausdorff space. Suppose that some neighbourhood of `p` has Jordan separation
and that every neighbourhood of `p` contains a neighbourhood `V` of `p` with `V \ {p}`
preconnected. Then `S` contains an arc `κ` through `p`, with `p = κ t₀` for some `0 < t₀ < 1`,
whose interior `κ '' Ioo 0 1` is open in `S`. -/
theorem exists_arc [T2Space X] [LocallyPathConnectedSpace X] (hS : φ.IsSection S ε) {p : X}
    (hp : p ∈ S) (hO : ∃ O ∈ 𝓝 p, HasJordanSeparation O)
    (hpunct : ∀ U ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ U ∧ IsPreconnected (V \ {p})) :
    ∃ (x y : X) (κ : Path x y) (t₀ : unitInterval), Injective κ ∧ range κ ⊆ S ∧ κ t₀ = p ∧
      0 < t₀ ∧ t₀ < 1 ∧ ∃ G, IsOpen G ∧ G ∩ S = κ '' Ioo 0 1 := by
  obtain ⟨O, hO, hJO⟩ := hO
  -- Cut the section down to `S ∩ G₀`, with flow box in `O`, and find the arc there.
  obtain ⟨G₀, hG₀o, hpG₀, δ, -, hS', hsub⟩ :=
    hS.exists_isSection_inter_image2_subset hO
  have := hS'.hasJordanSeparation_prod hsub
  have := hS'.locallyPathConnectedSpace
  obtain ⟨x, y, κ, hκ, ⟨t₀, ht₀, hκt₀⟩, hκo⟩ :=
    exists_injective_path_isOpen_image_Ioo_of_hasJordanSeparation_prod
      (hS'.not_isOpen_singleton ⟨hp, hpG₀⟩ hpunct)
  -- Carry the arc back to `X`.
  obtain ⟨G, hGo, hG⟩ := isOpen_induced_iff.1 hκo
  refine ⟨x, y, κ.map continuous_subtypeVal, t₀, Subtype.val_injective.comp hκ, ?_,
    congrArg Subtype.val hκt₀, ht₀.1, ht₀.2, G ∩ G₀, hGo.inter hG₀o, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact (κ t).property.1
  · rw [Path.map_coe, image_comp]
    ext z
    constructor
    · rintro ⟨⟨hzG, hzG₀⟩, hzS⟩
      have hz : (⟨z, hzS, hzG₀⟩ : ↥(S ∩ G₀)) ∈ κ '' Ioo 0 1 := hG ▸ hzG
      exact ⟨_, hz, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨(hG ▸ hw : w ∈ Subtype.val ⁻¹' G), w.property.2⟩, w.property.1⟩

end IsSection

/-- **Sections of flows on surfaces are arcs.** Let `φ` be a real flow on a surface: a Hausdorff
space charted on a real normed space of dimension two. Through every point `p` that is not fixed
there is a section of `φ` that is the image of the open interval `(0, 1)` under an embedding. -/
theorem exists_isSection_arc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : Module.finrank ℝ E = 2) [T2Space X] [ChartedSpace E X] (φ : Flow ℝ X) {p : X}
    (hp : ∃ t, φ t p ≠ p) :
    ∃ (κ : ℝ → X) (ε : ℝ), p ∈ κ '' Ioo 0 1 ∧ IsEmbedding (fun s : Ioo (0 : ℝ) 1 ↦ κ s) ∧
      φ.IsSection (κ '' Ioo 0 1) ε := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  have : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace E X
  obtain ⟨S, ε, hpS, hS⟩ := φ.exists_isSection_of_not_fixed hp
  -- A chart domain has Jordan separation, and punctured small neighbourhoods are connected.
  have hO : HasJordanSeparation (chartAt E p).source := by
    have := hasJordanSeparation_of_finrank_eq_two hE
    have := (chartAt E p).open_target.hasJordanSeparation
    exact (chartAt E p).toHomeomorphSourceTarget.hasJordanSeparation_iff.2 ‹_›
  have hrank : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank, hE]
    exact Nat.one_lt_ofNat
  obtain ⟨x, y, κ, t₀, hκ, hκS, hκt₀, ht₀, ht₀', G, hGo, hGS⟩ := hS.exists_arc hpS
    ⟨_, (chartAt E p).open_source.mem_nhds (mem_chart_source E p), hO⟩ fun U hU ↦
      (exists_mem_nhds_subset_isConnected_sdiff_singleton hrank p hU).imp
        fun _ ⟨hV, hVU, hc⟩ ↦ ⟨hV, hVU, hc.isPreconnected⟩
  have himage : κ.extend '' Ioo 0 1 = κ '' Ioo 0 1 := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, Ioo_subset_Icc_self ht⟩, ⟨ht.1, ht.2⟩, (κ.extend_extends' _).symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ⟨ht.1, ht.2⟩, κ.extend_extends' t⟩
  refine ⟨κ.extend, ε, himage ▸ ⟨t₀, ⟨ht₀, ht₀'⟩, hκt₀⟩, ?_, himage ▸ hS.mono ?_ ?_ hS.pos le_rfl⟩
  · have : (fun s : Ioo (0 : ℝ) 1 ↦ κ.extend s) = κ ∘ inclusion Ioo_subset_Icc_self := by
      ext s
      exact κ.extend_extends' (inclusion Ioo_subset_Icc_self s)
    rw [this]
    exact (κ.continuous.isClosedEmbedding hκ).isEmbedding.comp
      (IsEmbedding.inclusion Ioo_subset_Icc_self)
  · exact (image_subset_range _ _).trans hκS
  · rw [← hGS, preimage_inter, Subtype.coe_preimage_self, inter_univ]
    exact hGo.preimage continuous_subtypeVal

end Flow
