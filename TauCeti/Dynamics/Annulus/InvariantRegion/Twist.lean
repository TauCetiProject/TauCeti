/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Annulus.InvariantRegion.Verticals
public import TauCeti.Dynamics.TwistMap.DeviatesRight
import Mathlib.Topology.Algebra.Group.Order
import Mathlib.Topology.Order.DenselyOrdered
import TauCeti.Logic.Equiv.Set
import TauCeti.Order.Hom.OrdConnected
import TauCeti.Topology.Order.OrderEmbedding

/-!
# Regions of the strip invariant under a map deviating the verticals

Let `F` be a homeomorphism of the strip `ℝ × Y`, where `Y` is an interval of `ℝ` with a least
element, that deviates the verticals to the right (`TauCeti.DeviatesRight`), and let `U` be a region
with separating verticals (`TauCeti.HasSeparatingVerticals`) with `F⁻¹(U) = U`. This file proves the
central step of A. Fathi's proof of Birkhoff's theorem on invariant regions: `F` maps the right part
of `U` into its own interior (`TauCeti.DeviatesRight.mapsTo_rightPart_interior`), and `F⁻¹` does the
same for the left part (`TauCeti.DeviatesRight.mapsTo_symm_leftPart_interior`). These two results
need that `Y` has no greatest element; the next one does not. Suppose now that `U` has neither a
right nor a left part, so that `U` contains with each point the vertical segment below it. The file
also proves that if `(x₀, y₀)` is outside `U` and `y₀ < y`, then `(x, y)` is outside `U` for all `x`
close to `x₀` (`TauCeti.DeviatesRight.eventually_notMem`). If moreover every vertical has a point
outside `U`, then `U` is the region below the graph of a function, and this says that the function
is upper semicontinuous: a jump would produce a vertical segment of the frontier of `U` all of whose
images are frontier points, but the images of the neighbouring verticals pass above it.

As in `TauCeti.Dynamics.Annulus.InvariantRegion.Verticals`, the interval is a linear order `Y` with
its order topology and an order embedding `j : Y ↪o ℝ` with order-connected range.

## References

* M. R. Herman, *Sur les courbes invariantes par les difféomorphismes de l'anneau*, Vol. 1,
  Astérisque 103-104, 1983, Appendice au Chapitre I (A. Fathi), Théorème de Birkhoff.
-/

public section

open Function Set Filter
open scoped Topology

namespace TauCeti

variable {Y : Type*} [LinearOrder Y] [TopologicalSpace Y] [OrderBot Y] {F : ℝ × Y ≃ₜ ℝ × Y}

variable [OrderTopology Y] {j : Y ↪o ℝ} {U : Set (ℝ × Y)} {p : ℝ × Y}

/-- Let `β` be an arc going to the left, with `β y ∈ U` for `y ≤ w`. If `β y₀` is in the column at
`c` for some parameter `y₀ < w`, then `β w` is not on the right of every column at `x < c`. -/
private theorem arc_not_forall_mem_rightSide (hU : HasSeparatingVerticals U)
    (hj : (range j).OrdConnected) {β : Y → ℝ × Y} (hβ : Continuous β)
    (hanti : StrictAnti fun y ↦ (β y).1) {w y₀ : Y} {c : ℝ}
    (hβU : ∀ y ≤ w, β y ∈ U) (hy₀ : y₀ < w) (hy₀c : β y₀ ∈ verticalColumn U c) :
    ¬ ∀ x < c, β w ∈ rightSide U x := by
  -- Just after `y₀` the arc is in columns at two abscissas `x₂ < x₁ < c`, and from the second one
  -- on it stays on the left of the first one.
  intro hlt
  obtain ⟨hy₀V, hy₀x⟩ := mem_verticalColumn_iff.1 hy₀c
  have hdo := j.denselyOrdered_of_ordConnected hj
  have : (𝓝[>] y₀).NeBot := nhdsGT_neBot_of_exists_gt ⟨_, hy₀⟩
  have hev : ∀ᶠ y in 𝓝[>] y₀, β y ∈ verticalPart U ∧ y ∈ Ioo y₀ w :=
    ((hβ.continuousAt.eventually ((isOpen_verticalPart hj hU.isOpen).mem_nhds hy₀V)).filter_mono
      nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hy₀)
  obtain ⟨y₂, hy₂V, hy₂⟩ := hev.exists
  obtain ⟨y₁, ⟨-, hy₁⟩, hy₁₂⟩ := (hev.and (Ioo_mem_nhdsGT hy₂.1)).exists
  refine disjoint_left.1 (hU.disjoint_sides (β y₁).1) (subset_leftSide
    ((j.isPreconnected_of_ordConnected hj (ordConnected_Icc (a := y₂) (b := w))).image _
      hβ.continuousOn) ?_ (mem_image_of_mem β ⟨le_rfl, hy₂.2.le⟩)
    (hU.mem_leftSide_of_mem_verticalPart hj hy₂V (hanti hy₁₂.2))
    (mem_image_of_mem β ⟨hy₂.2.le, le_rfl⟩)) (hlt _ (hy₀x ▸ hanti hy₁.1))
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨hβU y hy.2, fun h ↦ (hanti (hy₁₂.2.trans_le hy.1)).ne (mem_verticalColumn_iff.1 h).2⟩

/-- An arc of `U` that starts on the bottom line and goes to the left does not reach the right
part. -/
private theorem arc_notMem_rightPart (hU : HasSeparatingVerticals U) (hj : (range j).OrdConnected)
    {β : Y → ℝ × Y} (hβ : Continuous β) (hanti : StrictAnti fun y ↦ (β y).1)
    (hbot : (β ⊥).2 = ⊥) {w : Y} (hβU : ∀ y ≤ w, β y ∈ U) : β w ∉ rightPart U := by
  intro hp
  obtain ⟨-, hpV, c, hc, hlt⟩ := mem_rightPart_iff.1 hp
  have hd (x : ℝ) : β w ∈ leftSide U x → β w ∉ rightSide U x :=
    fun h ↦ disjoint_left.1 (hU.disjoint_sides x) h
  have hbot' : β ⊥ = ((β ⊥).1, ⊥) := Prod.ext rfl hbot
  have hβc : IsPreconnected (β '' Iic w) :=
    (j.isPreconnected_of_ordConnected hj ordConnected_Iic).image _ hβ.continuousOn
  have h₀ : β ⊥ ∈ β '' Iic w := mem_image_of_mem β (mem_Iic.2 bot_le)
  have hw : β w ∈ β '' Iic w := mem_image_of_mem β self_mem_Iic
  rcases lt_or_ge (β ⊥).1 c with hbc | hcb
  · -- An arc starting on the left of the column at `c` misses the columns between its foot and `c`.
    obtain ⟨x, hbx, hxc⟩ := exists_between hbc
    refine hd x (subset_leftSide hβc ?_ h₀ (hbot' ▸ hU.mk_bot_mem_leftSide hbx) hw) (hlt x hxc)
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨hβU y hy, fun h ↦ ((hanti.antitone bot_le).trans_lt hbx).ne
      (mem_verticalColumn_iff.1 h).2⟩
  -- Otherwise the arc crosses the column at `c`.
  obtain ⟨y₀, hy₀, hy₀c⟩ : ∃ y₀ ≤ w, β y₀ ∈ verticalColumn U c := by
    by_contra! h
    have hbc : c < (β ⊥).1 := lt_of_le_of_ne hcb fun h' ↦ h ⊥ bot_le
      (mem_verticalColumn_iff.2 ⟨hbot' ▸ hU.mk_bot_mem_verticalPart _, h'.symm⟩)
    refine hd c hc (subset_rightSide hβc ?_ h₀ (hbot' ▸ hU.mk_bot_mem_rightSide hbc) hw)
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨hβU y hy, h y hy⟩
  exact arc_not_forall_mem_rightSide hU hj hβ hanti hβU
    (lt_of_le_of_ne hy₀ (by rintro rfl; exact hpV (mem_verticalColumn_iff.1 hy₀c).1)) hy₀c hlt

namespace DeviatesRight

variable (hF : DeviatesRight F) (hU : HasSeparatingVerticals U) (hj : (range j).OrdConnected)
  (hFU : ∀ p, F p ∈ U ↔ p ∈ U)

omit [OrderTopology Y] [OrderBot Y] [LinearOrder Y] in
/-- The reflected region is invariant under the reflected inverse. -/
private theorem reflected_apply_mem_iff (hFU : ∀ p, F p ∈ U ↔ p ∈ U) (p : ℝ × Y) :
    (stripReflection Y).trans (F.symm.trans (stripReflection Y)) p ∈ stripReflection Y ⁻¹' U ↔
      p ∈ stripReflection Y ⁻¹' U := by
  simpa using F.toEquiv.symm_apply_mem_iff_of_forall_apply_mem_iff hFU (stripReflection Y p)

include hF hU hj hFU

/-- **The right part is not mapped into the vertical part.** Let `F` deviate the verticals to the
right, and let `U` be a region with separating verticals such that `F p ∈ U ↔ p ∈ U`. If `p` is in
the right part of `U`, then `F p` is not in the vertical part of `U`. -/
theorem apply_notMem_verticalPart_of_mem_rightPart (hp : p ∈ rightPart U) :
    F p ∉ verticalPart U := by
  intro hFp
  -- The image under `F⁻¹` of the vertical segment from the bottom line to `F p` ends at `p`. It
  -- goes to the left from the bottom line, so it cannot enter the right part.
  refine arc_notMem_rightPart hU hj (β := fun y ↦ F.symm ((F p).1, y)) (by fun_prop)
    (hF.strictAnti_fst_symm_apply (F p).1) (hF.snd_symm_apply_bot _) (w := (F p).2)
    (fun y hy ↦ (F.toEquiv.symm_apply_mem_iff_of_forall_apply_mem_iff hFU _).2
      (mem_verticalPart_iff.1 hFp y hy)) ?_
  simpa using hp

/-- **The left part is not mapped into the vertical part by the inverse**, the mirror image of
`TauCeti.DeviatesRight.apply_notMem_verticalPart_of_mem_rightPart`. -/
theorem symm_apply_notMem_verticalPart_of_mem_leftPart (hp : p ∈ leftPart U) :
    F.symm p ∉ verticalPart U := by
  have h := hF.symm_conj_stripReflection.apply_notMem_verticalPart_of_mem_rightPart
    hU.preimage_stripReflection hj (reflected_apply_mem_iff hFU) (p := stripReflection Y p)
    (by simpa using hp)
  simpa using h

/-- Let `p` be in the right part. The points of the vertical through `p` close enough to `p` are
mapped into a given neighbourhood of `F p`, and not into the vertical part. -/
private theorem eventually_apply_mk_mem_and_notMem_verticalPart (hp : p ∈ rightPart U)
    {B : Set (ℝ × Y)} (hB : B ∈ 𝓝 (F p)) :
    ∀ᶠ y in 𝓝 p.2, F (p.1, y) ∈ B ∧ F (p.1, y) ∉ verticalPart U := by
  obtain ⟨B', hB', h⟩ := hU.exists_nhds_of_mem_rightPart hj hp
  have hmid : ∀ q ∈ B', p.1 ≤ q.1 → q ∈ rightPart U :=
    h.elim (fun h q hq _ ↦ h hq) fun h ↦ h.2
  filter_upwards [(Continuous.prodMk_right p.1).continuousAt.eventually
    ((eventually_mem_set.2 hB').and (F.continuous.continuousAt.eventually_mem hB))]
    with y ⟨hyB', hyB⟩
  exact ⟨hyB, hF.apply_notMem_verticalPart_of_mem_rightPart hU hj hFU (hmid _ hyB' le_rfl)⟩

/-- If `Y` has no greatest element, the set of points of the right part mapped to the left part is
open. -/
private theorem isOpen_rightPart_inter_preimage_leftPart [NoMaxOrder Y] :
    IsOpen (rightPart U ∩ F ⁻¹' leftPart U) := by
  refine isOpen_iff_mem_nhds.2 fun p ⟨hp, hFp⟩ ↦ ?_
  obtain ⟨B, hB, h⟩ := hU.exists_nhds_of_mem_rightPart hj hp
  have hnV : ∀ q ∈ B, q ∉ verticalPart U → q ∈ rightPart U := by
    rcases h with h | h
    · exact fun q hq _ ↦ h hq
    · exact fun q hq hqV ↦ (le_or_gt p.1 q.1).elim (h.2 q hq) fun hlt ↦ absurd (h.1 q hq hlt) hqV
  obtain ⟨B', hB', hB'l⟩ : ∃ B' ∈ 𝓝 (F p), B' ⊆ leftPart U := by
    obtain ⟨B', hB', h' | ⟨h', -⟩⟩ := hU.exists_nhds_of_mem_leftPart hj hFp
    · exact ⟨B', hB', h'⟩
    -- A point just above `p` is mapped to the right of `F p`.
    have := j.denselyOrdered_of_ordConnected hj
    obtain ⟨y, hy, hyB', hyV⟩ :=
      (hF.eventually_apply_mk_mem_and_notMem_verticalPart hU hj hFU hp hB').exists_gt
    exact absurd (h' _ hyB' (hF.strictMono_fst_apply p.1 hy)) hyV
  refine mem_of_superset (inter_mem hB (F.continuous.continuousAt hB')) fun q ⟨hq, hFq⟩ ↦
    ⟨hnV q hq ?_, hB'l hFq⟩
  simpa using hF.symm_apply_notMem_verticalPart_of_mem_leftPart hU hj hFU (hB'l hFq)

/-- If `Y` has no greatest element, the right part is mapped into itself. -/
private theorem mapsTo_rightPart [NoMaxOrder Y] : MapsTo F (rightPart U) (rightPart U) := by
  -- Otherwise the points of the right part mapped to the left part form a nonempty relatively
  -- clopen subset `Z` of `U`.
  have hZo := hF.isOpen_rightPart_inter_preimage_leftPart hU hj hFU
  set Z := rightPart U ∩ F ⁻¹' leftPart U
  intro p hp
  refine (hU.mem_rightPart_or_mem_leftPart hj ((hFU p).2 (rightPart_subset hp))
    (hF.apply_notMem_verticalPart_of_mem_rightPart hU hj hFU hp)).resolve_right fun hFp ↦ ?_
  have hcover : U ⊆ Z ∪ (U \ rightPart U ∪ F ⁻¹' (U \ leftPart U)) := by
    intro q hq
    by_cases h : q ∈ rightPart U
    · by_cases h' : F q ∈ leftPart U
      · exact .inl ⟨h, h'⟩
      · exact .inr (.inr ⟨(hFU q).2 hq, h'⟩)
    · exact .inr (.inl ⟨hq, h⟩)
  have hUZ := hU.isPreconnected.subset_left_of_subset_union hZo
    ((hU.isOpen_sdiff_rightPart hj).union ((hU.isOpen_sdiff_leftPart hj).preimage F.continuous))
    (disjoint_left.2 fun q hq h ↦ h.elim (fun h ↦ h.2 hq.1) fun h ↦ h.2 hq.2) hcover
    ⟨p, rightPart_subset hp, hp, hFp⟩
  exact disjoint_left.1 disjoint_rightPart_verticalPart (hUZ (hU.mk_bot_mem 0)).1
    (hU.mk_bot_mem_verticalPart 0)

/-- **The right part is mapped into its interior.** Suppose that `Y` has no greatest element. Let
`F` deviate the verticals to the right, and let `U` be a region with separating verticals such that
`F p ∈ U ↔ p ∈ U`. Then `F` maps the right part of `U` into the interior of the right part. -/
theorem mapsTo_rightPart_interior [NoMaxOrder Y] :
    MapsTo F (rightPart U) (interior (rightPart U)) := by
  intro p hp
  obtain ⟨B', hB', h' | ⟨h', -⟩⟩ := hU.exists_nhds_of_mem_rightPart hj
    (hF.mapsTo_rightPart hU hj hFU hp)
  · exact mem_interior_iff_mem_nhds.2 (mem_of_superset hB' h')
  -- A point just below `p` is mapped to the left of `F p`.
  have hpb : p.2 ≠ ⊥ := fun h ↦ disjoint_left.1 disjoint_rightPart_verticalPart hp (by
    rw [← Prod.mk.eta (p := p), h]
    exact hU.mk_bot_mem_verticalPart _)
  have := j.denselyOrdered_of_ordConnected hj
  have : (𝓝[<] p.2).NeBot := nhdsLT_neBot_of_exists_lt ⟨⊥, bot_lt_iff_ne_bot.2 hpb⟩
  obtain ⟨y, hy, hyB', hyV⟩ :=
    (hF.eventually_apply_mk_mem_and_notMem_verticalPart hU hj hFU hp hB').exists_lt
  exact absurd (h' _ hyB' (hF.strictMono_fst_apply p.1 hy)) hyV

/-- **The left part is mapped into its interior by the inverse**, the mirror image of
`TauCeti.DeviatesRight.mapsTo_rightPart_interior`. Suppose that `Y` has no greatest element. Let `F`
deviate the verticals to the right, and let `U` be a region with separating verticals such that
`F p ∈ U ↔ p ∈ U`. Then `F⁻¹` maps the left part of `U` into the interior of the left part. -/
theorem mapsTo_symm_leftPart_interior [NoMaxOrder Y] :
    MapsTo F.symm (leftPart U) (interior (leftPart U)) := by
  intro p hp
  have h := hF.symm_conj_stripReflection.mapsTo_rightPart_interior
    hU.preimage_stripReflection hj (reflected_apply_mem_iff hFU) (x := stripReflection Y p)
    (by simpa using hp)
  rw [rightPart_preimage_stripReflection, ← (stripReflection Y).preimage_interior] at h
  simpa using h

omit hU in
/-- **No jump from the left.** Let `F` deviate the verticals to the right, and let `U` be a set with
`F p ∈ U ↔ p ∈ U` that contains with each point the vertical segment below it, that is, equal to
its vertical part. Such a set may contain whole verticals. If `(x₀, y₀)` is outside `U` and
`y₀ < y`, then `(x, y)` is outside `U` for every `x` close enough to `x₀` on its left. -/
theorem eventually_nhdsLT_notMem (hUV : U ⊆ verticalPart U) {x₀ : ℝ} {y₀ y : Y}
    (hy₀ : (x₀, y₀) ∉ U) (hy : y₀ < y) : ∀ᶠ x in 𝓝[<] x₀, (x, y) ∉ U := by
  have := j.denselyOrdered_of_ordConnected hj
  -- Otherwise the image of the vertical segment below `(x, y)` lies in `U` and passes above the
  -- image of a point `(x₀, y₁)` with `y₀ < y₁ < y`, which is outside `U`.
  obtain ⟨y₁, h₀₁, h₁⟩ := exists_between hy
  have hy₁ : (x₀, y₁) ∉ U := fun h ↦ hy₀ (mem_verticalPart_iff.1 (hUV h) y₀ h₀₁.le)
  have hc (z : Y) : Tendsto (fun x ↦ (F (x, z)).1) (𝓝[<] x₀) (𝓝 (F (x₀, z)).1) :=
    ((by fun_prop : Continuous fun x : ℝ ↦ (F (x, z)).1).tendsto x₀).mono_left nhdsWithin_le_nhds
  filter_upwards [(hc y₀).eventually_lt_const (hF.strictMono_fst_apply x₀ h₀₁),
    (hc y).eventually_const_lt (hF.strictMono_fst_apply x₀ h₁), self_mem_nhdsWithin]
    with x hx₀ hx hxx₀ hxU
  -- The image of the vertical at `x` meets the vertical through `F (x₀, y₁)`.
  obtain ⟨z, hz, hzu⟩ := (j.isPreconnected_of_ordConnected hj
    (ordConnected_Icc (a := y₀) (b := y))).intermediate_value ⟨le_rfl, hy.le⟩ ⟨hy.le, le_rfl⟩
    (by fun_prop : Continuous fun y : Y ↦ (F (x, y)).1).continuousOn ⟨hx₀.le, hx.le⟩
  have hzU : F (x, z) ∈ U := (hFU _).2 (mem_verticalPart_iff.1 (hUV hxU) z hz.2)
  refine hy₁ ((hFU _).1 ?_)
  have h := mem_verticalPart_iff.1 (hUV hzU) _
    (hF.snd_lt_snd (p := (x, z)) (q := (x₀, y₁)) hxx₀ hzu).le
  simp only at hzu
  rwa [hzu] at h

omit hU in
/-- **No jump from the right**, the mirror image of
`TauCeti.DeviatesRight.eventually_nhdsLT_notMem`. Let `F` deviate the verticals to the right, and
let `U` be a set with `F p ∈ U ↔ p ∈ U` that is equal to its vertical part. If `(x₀, y₀)` is outside
`U` and `y₀ < y`, then `(x, y)` is outside `U` for every `x` close enough to `x₀` on its right. -/
theorem eventually_nhdsGT_notMem (hUV : U ⊆ verticalPart U) {x₀ : ℝ} {y₀ y : Y}
    (hy₀ : (x₀, y₀) ∉ U) (hy : y₀ < y) : ∀ᶠ x in 𝓝[>] x₀, (x, y) ∉ U := by
  have h := hF.symm_conj_stripReflection.eventually_nhdsLT_notMem hj (reflected_apply_mem_iff hFU)
    (by simpa using hUV) (x₀ := -x₀) (y₀ := y₀) (by simpa using hy₀) hy
  have ht : Tendsto (fun x : ℝ ↦ -x) (𝓝[>] x₀) (𝓝[<] (-x₀)) :=
    tendsto_neg_nhdsGT
  filter_upwards [ht.eventually h] with x hx
  simpa using hx

omit hU in
/-- **Upper semicontinuity.** Let `F` deviate the verticals to the right, and let `U` be a set with
`F p ∈ U ↔ p ∈ U` that is equal to its vertical part. If `(x₀, y₀)` is outside `U` and `y₀ < y`,
then `(x, y)` is outside `U` for every `x` close enough to `x₀`. -/
theorem eventually_notMem (hUV : U ⊆ verticalPart U) {x₀ : ℝ} {y₀ y : Y}
    (hy₀ : (x₀, y₀) ∉ U) (hy : y₀ < y) : ∀ᶠ x in 𝓝 x₀, (x, y) ∉ U := by
  rw [← nhdsLT_sup_nhdsGE, ← insert_Ioi, nhdsWithin_insert]
  exact eventually_sup.2 ⟨hF.eventually_nhdsLT_notMem hj hFU hUV hy₀ hy,
    eventually_sup.2 ⟨eventually_pure.2 fun h ↦ hy₀ (mem_verticalPart_iff.1 (hUV h) y₀ hy.le),
      hF.eventually_nhdsGT_notMem hj hFU hUV hy₀ hy⟩⟩

end DeviatesRight

end TauCeti
