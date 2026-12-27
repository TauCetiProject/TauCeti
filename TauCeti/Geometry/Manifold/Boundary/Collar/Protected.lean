/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Connected
public import TauCeti.Geometry.Manifold.Boundary.Interior
import TauCeti.Geometry.Manifold.Connected
import TauCeti.Geometry.Manifold.ModelWithCorners.Perfect
import TauCeti.Topology.Connected.DiscComplement
import TauCeti.Topology.Perfect

/-!
# The interior left after protecting a collar, discs and marks

On a connected manifold of real dimension greater than one with compact boundary,
remove a closed boundary collar, finitely many pairwise disjoint closed coordinate
discs and a closed discrete set of marks. The remaining open region is connected.
Only the discs themselves have to miss the collar. The larger coordinate neighborhoods
can overlap, and the marks may already lie in the protected sets.

The collar complement and the disc deletion theorem
`IsPreconnected.sdiff_iUnion_image_closedBall` apply in the ambient space. We delete
the marks in the boundaryless interior, where punctured balls are connected.
-/

public section

open Set Metric Topology

namespace TauCeti.IsCollar

variable {E H M κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]

variable [Finite κ] [CompactSpace (I.boundary M)]
  {c : I.boundary M × Ico (0 : ℝ) 1 → M} {s : ℝ} {e : κ → E → M} {P : Set M}

variable
  (hc : IsCollar Subtype.val c) (hdim : 1 < Module.rank ℝ E) (hs : s ∈ Ico (0 : ℝ) 1)
  (he : ∀ j, IsOpenEmbedding (e j)) (a : κ → E) (r : κ → ℝ)
  (hd : Pairwise fun i j ↦ Disjoint (e i '' closedBall (a i) (r i))
    (e j '' closedBall (a j) (r j)))
  (hec : ∀ j, e j '' closedBall (a j) (r j) ⊆ (c '' {p | (p.2 : ℝ) ≤ s})ᶜ)
  (hP : IsClosed P) (hPd : IsDiscrete P)

include hc hs hdim he hd hec hP hPd

/-- The common complement of the closed collar band, protected discs and marks is an open
preconnected subset of `M` contained in `I.interior M`. -/
theorem isOpen_isPreconnected_compl_image_le_sdiff_discs_and_marks
    [PreconnectedSpace M] :
    let U := ((c '' {p | (p.2 : ℝ) ≤ s})ᶜ \ ⋃ j, e j '' closedBall (a j) (r j)) \ P
    U ⊆ I.interior M ∧ IsOpen U ∧ IsPreconnected U := by
  let V := (c '' {p | (p.2 : ℝ) ≤ s})ᶜ \ ⋃ j, e j '' closedBall (a j) (r j)
  have ho := (hc.isCompact_image_le hs.2).isClosed.isOpen_compl
  have hV : IsOpen V := ho.sdiff_iUnion_image_closedBall (fun j ↦ (he j).continuous) a r
  have hVc : IsPreconnected V :=
    (hc.isPreconnected_compl_image_le hs.2).sdiff_iUnion_image_closedBall hdim he a r hd
      (fun j ↦ by rw [ho.interior_eq]; exact hec j)
  have hVi : V ⊆ I.interior M := by
    rw [← I.compl_boundary]
    exact fun x hx hxB ↦ hx.1 ⟨(⟨x, hxB⟩, ⟨0, by norm_num⟩), hs.1, hc.apply_zero ⟨x, hxB⟩⟩
  have hUi : V \ P ⊆ I.interior M := sdiff_subset.trans hVi
  refine ⟨hUi, hV.sdiff hP, ?_⟩
  have hUc : IsPreconnected ((Subtype.val : I.interior M → M) ⁻¹' (V \ P)) := by
    rw [preimage_sdiff]
    exact isPreconnected_sdiff_of_isOpen_of_isDiscrete_of_one_lt_rank hdim
      (hV.preimage continuous_subtypeVal)
      (hVc.preimage_of_isOpenMap Subtype.val_injective
        (I.isOpen_interior_of_finiteDimensional M).isOpenEmbedding_subtypeVal.isOpenMap
        (by rwa [Subtype.range_coe]))
      (hP.preimage continuous_subtypeVal)
      (hPd.preimage continuous_subtypeVal.continuousOn Subtype.val_injective)
  have him := hUc.image Subtype.val continuous_subtypeVal.continuousOn
  rwa [image_preimage_eq_of_subset (by rwa [Subtype.range_coe])] at him

/-- Removing the closed collar band, the protected discs and the marks leaves a
nonempty connected subset of the ambient manifold. -/
theorem isConnected_compl_image_le_sdiff_discs_and_marks [ConnectedSpace M] :
    IsConnected (((c '' {p | (p.2 : ℝ) ≤ s})ᶜ \ ⋃ j, e j '' closedBall (a j) (r j)) \ P) := by
  obtain ⟨-, -, hUc⟩ :=
    hc.isOpen_isPreconnected_compl_image_le_sdiff_discs_and_marks
      hdim hs he a r hd hec hP hPd
  refine ⟨?_, hUc⟩
  have : Nontrivial E := rank_pos_iff_nontrivial.mp (zero_lt_one.trans hdim)
  have : PerfectSpace M := I.perfectSpace M
  have ho := (hc.isCompact_image_le hs.2).isClosed.isOpen_compl
  have hV := ho.sdiff_iUnion_image_closedBall (fun j ↦ (he j).continuous) a r
  have hVc := (hc.isConnected_compl_image_le hs.2).sdiff_iUnion_image_closedBall
    hdim he a r hd (fun j ↦ by rw [ho.interior_eq]; exact hec j)
  exact (hVc.nonempty.mono (hV.subset_closure_sdiff_of_isDiscrete
    (hPd.mono inter_subset_right))).of_closure

end TauCeti.IsCollar
