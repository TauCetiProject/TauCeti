/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Global
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.ProjIcc

/-!
# The arc along a collar

Let `B` be a discrete subset of a space `S` whose inclusion is collared
(`TauCeti.IsCollared`), and `Φ : S → Y` a continuous injective map that is open on `Bᶜ`. Following
the collar from a point `u ∈ B` to depth `1/2` and applying `Φ` gives an arc in `Y` from `Φ u`
that is injective on `[0, 1/2]`, leaves `Φ '' B` at positive depth, has open image of `(0, 1/2)`,
and whose image of `[0, 1/2)` contains the image of an open neighbourhood of `u`. These are the
properties of an arc that `TauCeti.exists_openPartialHomeomorph_real_mem_source_of_arcs` asks for,
so two such arcs leaving a common point in different directions chart `Y` there by `ℝ`.

## Main results

* `TauCeti.exists_arc_of_isCollared`: the arc along a collar.
-/

public section

open Set

namespace TauCeti

/-- The depth `projIcc 0 (1/2) t` in the collar parameter `[0, 1)`, which is `t` on `[0, 1/2]`. -/
private noncomputable def collarDepth (t : ℝ) : Ico (0 : ℝ) 1 :=
  ⟨projIcc 0 (1 / 2) (by norm_num) t, (projIcc 0 (1 / 2) _ t).property.1,
    (projIcc 0 (1 / 2) _ t).property.2.trans_lt (by norm_num)⟩

private theorem continuous_collarDepth : Continuous collarDepth :=
  (continuous_subtypeVal.comp continuous_projIcc).subtype_mk _

private theorem coe_collarDepth {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    (collarDepth t : ℝ) = t := by
  simp only [collarDepth, projIcc_of_mem _ ht]

private theorem collarDepth_zero : collarDepth 0 = ⟨0, by norm_num, by norm_num⟩ :=
  Subtype.ext (coe_collarDepth ⟨le_rfl, by norm_num⟩)

/-- **The arc along a collar.** Let `B` be a discrete collared subset of `S`, `u ∈ B`, and
`Φ : S → Y` a continuous injective map that is open on `Bᶜ`. Following the collar from `u` and
applying `Φ` is an arc `α` from `Φ u`, injective on `[0, 1/2]`, landing in `Φ '' Bᶜ` at positive
depth, with open image of `(0, 1/2)`, and whose image of `[0, 1/2)` contains `Φ '' O` for an open
neighbourhood `O` of `u`. -/
theorem exists_arc_of_isCollared {S Y : Type*} [TopologicalSpace S] [TopologicalSpace Y]
    {B : Set S} [DiscreteTopology B] (hB : IsCollared (Subtype.val : B → S)) {u : S} (hu : u ∈ B)
    {Φ : S → Y} (hΦc : Continuous Φ) (hΦi : Function.Injective Φ)
    (hΦo : IsOpenMap (Bᶜ.domRestrict Φ)) :
    ∃ α : ℝ → Y, Continuous α ∧ α 0 = Φ u ∧ InjOn α (Icc 0 (1 / 2)) ∧
      (∀ s ∈ Ioc (0 : ℝ) (1 / 2), α s ∈ Φ '' Bᶜ) ∧ IsOpen (α '' Ioo 0 (1 / 2)) ∧
      ∃ O : Set S, IsOpen O ∧ u ∈ O ∧ Φ '' O ⊆ α '' Ico 0 (1 / 2) := by
  obtain ⟨κ, hκ⟩ := isCollared_iff.1 hB
  -- Points of positive depth in the collar lie off `B`.
  have hκB {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) (1 / 2)) : κ (⟨u, hu⟩, collarDepth t) ∉ B := fun hB ↦
    ht.1.ne' ((coe_collarDepth (Ioc_subset_Icc_self ht)).symm.trans
      (hκ.apply_mem_range_iff.1 ⟨⟨_, hB⟩, rfl⟩))
  have hT : IsOpen {s : Ico (0 : ℝ) 1 | (s : ℝ) ∈ Ioo 0 (1 / 2)} :=
    isOpen_Ioo.preimage continuous_subtypeVal
  refine ⟨fun t ↦ Φ (κ (⟨u, hu⟩, collarDepth t)),
    hΦc.comp (hκ.isOpenEmbedding.continuous.comp (continuous_const.prodMk continuous_collarDepth)),
    by simp only [collarDepth_zero, hκ.apply_zero], fun s hs t ht hst ↦ ?_,
    fun s hs ↦ ⟨_, hκB hs, rfl⟩, ?_,
    κ '' ({⟨u, hu⟩} ×ˢ {s : Ico (0 : ℝ) 1 | (s : ℝ) < 1 / 2}), hκ.isOpenEmbedding.isOpenMap _
      ((isOpen_discrete _).prod (isOpen_lt continuous_subtypeVal continuous_const)),
    ⟨(⟨u, hu⟩, ⟨0, by norm_num⟩), ⟨rfl, by norm_num⟩, hκ.apply_zero _⟩, ?_⟩
  · -- Injectivity: `Φ` and the collar are injective.
    have h₂ := congrArg Subtype.val (Prod.mk.inj (hκ.isOpenEmbedding.injective (hΦi hst))).2
    rwa [coe_collarDepth hs, coe_collarDepth ht] at h₂
  · -- The open piece: the image under `Φ`, open on `Bᶜ`, of an open piece of the collar off `B`.
    convert hΦo _ ((hκ.isOpenEmbedding.isOpenMap _ ((isOpen_discrete {⟨u, hu⟩}).prod hT)).preimage
      continuous_subtypeVal) using 1
    ext q
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨_, hκB (Ioo_subset_Ioc_self ht)⟩, ⟨(⟨u, hu⟩, collarDepth t), ⟨rfl, by
        rw [mem_ofPred_eq, coe_collarDepth (Ioo_subset_Icc_self ht)]; exact ht⟩, rfl⟩, rfl⟩
    · rintro ⟨⟨_, -⟩, ⟨⟨u', s⟩, ⟨hu', hs⟩, rfl⟩, rfl⟩
      rw [mem_singleton_iff] at hu'
      subst hu'
      have hs' : collarDepth s = s := Subtype.ext (coe_collarDepth (Ioo_subset_Icc_self hs))
      exact ⟨s, hs, by simp only [hs', domRestrict_apply]⟩
  · -- The neighbourhood: the collar of depth less than `1/2` above `u`.
    rintro _ ⟨_, ⟨⟨u', s⟩, ⟨hu', hs⟩, rfl⟩, rfl⟩
    rw [mem_singleton_iff] at hu'
    subst hu'
    have hs' : collarDepth s = s := Subtype.ext (coe_collarDepth ⟨s.property.1, hs.le⟩)
    exact ⟨s, ⟨s.property.1, hs⟩, by simp only [hs']⟩

end TauCeti
