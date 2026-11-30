/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.TubularNeighborhood.Riemannian.NormalCollar.Sides
public import Mathlib.Topology.Connected.PathConnected

/-!
# Pushing paths off a normal collar band

A path in the complement of a compact collared subspace can be pushed away from a smaller
closed band by clamping its depth separately on the two sides of the collar.
-/

public section

open Set Topology

namespace TauCeti.NormalCollar

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {c : OpenPartialHomeomorph (M × ℝ) N} {ε r : ℝ} {f : M → N}

private noncomputable def clampDepth (r t : ℝ) : ℝ :=
  if 0 < t then max r t else min (-r) t

private theorem continuousOn_clampDepth (r : ℝ) : ContinuousOn (clampDepth r) ({0}ᶜ : Set ℝ) := by
  rw [show ({0}ᶜ : Set ℝ) = Ioi 0 ∪ Iio 0 by
    ext t
    simp only [mem_compl_iff, mem_singleton_iff, mem_union, mem_Ioi, mem_Iio]
    exact ne_iff_lt_or_gt.trans or_comm]
  rw [continuousOn_union_iff_of_isOpen isOpen_Ioi isOpen_Iio]
  exact ⟨(continuous_const.max continuous_id).continuousOn.congr (fun t ht ↦
    ite_eq_left (show 0 < t from ht)),
    (continuous_const.min continuous_id).continuousOn.congr (fun t ht ↦
    ite_eq_right (not_lt_of_ge (show t < 0 from ht).le))⟩

private theorem clampDepth_mem (hr : r < ε) (ht : t ∈ Ioo (-ε) ε) :
    clampDepth r t ∈ Ioo (-ε) ε := by
  by_cases h : 0 < t
  · simpa only [clampDepth, ite_eq_left h] using
      (show max r t ∈ Ioo (-ε) ε from ⟨ht.1.trans_le (le_max_right r t), max_lt hr ht.2⟩)
  · simpa only [clampDepth, ite_eq_right h] using
      (show min (-r) t ∈ Ioo (-ε) ε from
        ⟨lt_min (neg_lt_neg hr) ht.1, (min_le_right _ _).trans_lt ht.2⟩)

private theorem clampDepth_eq_self (hr : 0 ≤ r) {t : ℝ}
    (ht : t ≤ -r ∨ r ≤ t) : clampDepth r t = t := by
  unfold clampDepth
  split
  · rename_i h
    exact max_eq_right (ht.resolve_left (by linarith))
  · rename_i h
    apply min_eq_right
    rcases ht with ht | ht
    · exact ht
    · have : t = 0 := le_antisymm (not_lt.mp h) (hr.trans ht)
      linarith

private theorem clampDepth_notMem_band (hs : s < r) {t : ℝ} :
    clampDepth r t ∉ Icc (-s) s := by
  unfold clampDepth
  split
  · exact fun h ↦ (hs.trans_le (le_max_left r t)).not_ge h.2
  · exact fun h ↦ ((min_le_left (-r) t).trans_lt (neg_lt_neg hs)).not_ge h.1

private noncomputable def pushOffBand (c : OpenPartialHomeomorph (M × ℝ) N)
    (r : ℝ) (y : N) : N := by
  classical
  exact if y ∈ c.target then c ((c.symm y).1, clampDepth r (coordinate c y)) else y

private theorem pushOffBand_target (hy : y ∈ c.target) :
    pushOffBand c r y = c ((c.symm y).1, clampDepth r (coordinate c y)) := by
  classical
  simp only [pushOffBand, ite_eq_left hy]

private theorem pushOffBand_eq_self (hr : 0 ≤ r) (hy : y ∈ c.target)
    (ht : coordinate c y ≤ -r ∨ r ≤ coordinate c y) : pushOffBand c r y = y := by
  rw [pushOffBand_target hy, clampDepth_eq_self hr ht, coordinate_def]
  exact c.right_inv hy

private theorem clampCollar_mem_source (hc : c.source = univ ×ˢ Ioo (-ε) ε) (hre : r < ε)
    (hy : y ∈ c.target) : ((c.symm y).1, clampDepth r (coordinate c y)) ∈ c.source := by
  rw [hc]
  exact ⟨mem_univ _, clampDepth_mem hre (coordinate_mem_Ioo hc hy)⟩

/-- The clamping map is locally the collar formula or the identity, with agreement off the band. -/
private theorem continuousOn_pushOffBand
    (hc : c.source = univ ×ˢ Ioo (-ε) ε) (hr : 0 ≤ r) (hre : r < ε)
    (hc0 : ∀ x, c (x, 0) = f x)
    (hD : IsOpen (range f)ᶜ) (hB : IsClosed (c '' (univ ×ˢ Icc (-r) r)))
    (hBT : c '' (univ ×ˢ Icc (-r) r) ⊆ c.target)
    (hFB : range f ⊆ c '' (univ ×ˢ Icc (-r) r)) :
    ContinuousOn (pushOffBand c r) (range f)ᶜ := by
  let B := c '' (univ ×ˢ Icc (-r) r)
  let T := c.target
  have hDbc : (range f)ᶜ = ((range f)ᶜ ∩ T) ∪ Bᶜ := by
    ext y
    constructor
    · intro hy
      by_cases hyB : y ∈ B
      · exact Or.inl ⟨hy, hBT hyB⟩
      · exact Or.inr hyB
    · exact fun h ↦ h.elim And.left (fun hy hf ↦ hy (hFB hf))
  rw [hDbc, continuousOn_union_iff_of_isOpen (hD.inter c.open_target) hB.isOpen_compl]
  constructor
  · have hcoord : ContinuousOn (coordinate c) T :=
      (continuous_snd.comp_continuousOn c.symm.continuousOn).congr (fun y _ ↦ coordinate_def y)
    have hp : ContinuousOn (fun y : N ↦ ((c.symm y).1, clampDepth r (coordinate c y)))
        ((range f)ᶜ ∩ T) := by
      refine (continuous_fst.comp_continuousOn c.symm.continuousOn).mono inter_subset_right
        |>.prodMk ((continuousOn_clampDepth r).comp (hcoord.mono inter_subset_right) ?_)
      exact fun y hy ↦ fun hz ↦ hy.1 ((mem_range_iff hc hc0 hy.2).2 hz)
    exact (c.continuousOn.comp hp (fun _ hy ↦ clampCollar_mem_source hc hre hy.2)).congr
      (fun _ hy ↦ pushOffBand_target hy.2)
  · refine continuous_id.continuousOn.congr fun y hy ↦ ?_
    by_cases ht : y ∈ T
    · have hnot : coordinate c y ∉ Icc (-r) r := fun h ↦
        hy ⟨c.symm y, ⟨mem_univ _, by simpa only [coordinate_def] using h⟩, c.right_inv ht⟩
      simp only [mem_Icc, not_and_or, not_le] at hnot
      exact pushOffBand_eq_self hr ht (hnot.imp le_of_lt le_of_lt)
    · classical
      simp only [pushOffBand, ite_eq_right (show y ∉ c.target from ht), id_eq]

private theorem exists_pushOffBand [CompactSpace M] [T2Space N]
    (hc : c.source = univ ×ˢ Ioo (-ε) ε) (hr : 0 < r) (hre : r < ε)
    (hc0 : ∀ x, c (x, 0) = f x) {s : ℝ} (hs : s < r) :
    ∃ R : N → N, ContinuousOn R (range f)ᶜ ∧
      MapsTo R (range f)ᶜ (c '' (univ ×ˢ Icc (-s) s))ᶜ ∧
      ∀ x, R (c (x, r)) = c (x, r) ∧ R (c (x, -r)) = c (x, -r) := by
  classical
  let B := c '' (univ ×ˢ Icc (-r) r)
  have Hsub := band_subset_source hc (neg_lt_neg hre) hre
  have hB : IsClosed B := isClosed_image_band hc (neg_lt_neg hre) hre
  have hBT : B ⊆ c.target := image_band_subset_target hc (neg_lt_neg hre) hre
  have hFB : range f ⊆ B := by
    rintro _ ⟨x, rfl⟩
    exact ⟨(x, 0), ⟨mem_univ _, neg_nonpos.mpr hr.le, hr.le⟩, hc0 x⟩
  have hf : Continuous f := by
    rw [← continuousOn_univ]
    exact (c.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun x _ ↦ Hsub ⟨mem_univ _, neg_nonpos.mpr hr.le, hr.le⟩)).congr
      (fun x _ ↦ (hc0 x).symm)
  have hD : IsOpen (range f)ᶜ := (isCompact_range hf).isClosed.isOpen_compl
  refine ⟨pushOffBand c r, continuousOn_pushOffBand hc hr.le hre hc0 hD hB hBT hFB, ?_,
    fun x ↦ ?_⟩
  · intro y _
    by_cases ht : y ∈ c.target
    · rw [pushOffBand_target ht]
      rintro ⟨p, hp, heq⟩
      have hp' : p ∈ c.source := Hsub
        ⟨hp.1, (neg_le_neg hs.le).trans hp.2.1, hp.2.2.trans hs.le⟩
      have he := c.injOn hp' (clampCollar_mem_source hc hre ht) heq
      exact clampDepth_notMem_band hs (congrArg Prod.snd he ▸ hp.2)
    · simp only [pushOffBand, ite_eq_right ht]
      rintro ⟨p, hp, rfl⟩
      exact ht (hBT ⟨p, ⟨hp.1, (neg_le_neg hs.le).trans hp.2.1, hp.2.2.trans hs.le⟩, rfl⟩)
  · have hp := mem_source_of_abs_lt hc x ((abs_of_pos hr).symm ▸ hre)
    have hm := mem_source_of_abs_lt hc x (by rwa [abs_neg, abs_of_pos hr])
    exact ⟨pushOffBand_eq_self hr.le (c.map_source hp) (Or.inr (coordinate_apply hp).ge),
      pushOffBand_eq_self hr.le (c.map_source hm) (Or.inl (coordinate_apply hm).le)⟩

/-- A path between two opposite collar points in the complement of the zero slice can be
pushed off any closed thinner collar band, keeping these endpoints fixed. -/
theorem joinedIn_compl_band [CompactSpace M] [T2Space N]
    (hc : c.source = univ ×ˢ Ioo (-ε) ε) (hc0 : ∀ x, c (x, 0) = f x)
    (hr : 0 < r) (hre : r < ε) {s : ℝ} (hs : s < r) (x : M)
    (h : JoinedIn (range f)ᶜ (c (x, r)) (c (x, -r))) :
    JoinedIn (c '' (univ ×ˢ Icc (-s) s))ᶜ (c (x, r)) (c (x, -r)) := by
  obtain ⟨R, hcont, hR, hfix⟩ := exists_pushOffBand hc hr hre hc0 hs
  obtain ⟨γ, hγ⟩ := h
  let p := γ.map' (hcont.mono (range_subset_iff.2 hγ))
  refine ⟨p.cast (hfix x).1.symm (hfix x).2.symm, fun t ↦ ?_⟩
  exact hR (hγ t)

open scoped ContDiff Manifold in
/-- The path push-off lemma for a smooth collar, with its radii and endpoints unchanged. -/
theorem joinedIn_compl_band_partialDiffeomorph
    {E V H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace H] [TopologicalSpace G]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V G}
    [ChartedSpace H M] [ChartedSpace G N] [CompactSpace M] [T2Space N] {n : ℕ∞ω}
    {c : PartialDiffeomorph (I.prod 𝓘(ℝ, ℝ)) J (M × ℝ) N n}
    (hc : c.source = univ ×ˢ Ioo (-ε) ε) (hc0 : ∀ x, c (x, 0) = f x)
    (hr : 0 < r) (hre : r < ε) {s : ℝ} (hs : s < r) (x : M)
    (h : JoinedIn (range f)ᶜ (c (x, r)) (c (x, -r))) :
    JoinedIn (c '' (univ ×ˢ Icc (-s) s))ᶜ (c (x, r)) (c (x, -r)) :=
  joinedIn_compl_band (c := c.toOpenPartialHomeomorph) hc hc0 hr hre hs x h

end TauCeti.NormalCollar
