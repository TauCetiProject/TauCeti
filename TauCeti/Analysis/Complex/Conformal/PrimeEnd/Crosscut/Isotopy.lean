/-
Copyright (c) 2026 The Tau Ceti contributors, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.PrimeEnd.Crosscut.Basic
public import TauCeti.Topology.FilledHull
public import TauCeti.Topology.Homotopy.Isotopy.Basic
public import TauCeti.Topology.JordanCurve.Basic
import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
import TauCeti.Analysis.Complex.Conformal.PrimeEnd.Crosscut.Decomposition
import TauCeti.Data.Set.Intersection
import TauCeti.Topology.ContinuousMap.Glue.ClosedEmbeddings
import TauCeti.Topology.Homeomorph.SetCongr
import TauCeti.Topology.Homotopy.AmbientIsotopyConj
import TauCeti.Topology.Homotopy.Isotopy.Alexander

/-!
# Boundary-fixed isotopy of crosscuts in a planar Jordan disc

Two crosscuts with the same ordered endpoints cut the disc into corresponding halves. On each
half, the boundary homeomorphism fixes the original boundary arc and matches the crosscuts at
equal parameters. Schoenflies extends the boundary homeomorphisms to the closed halves, which
glue along the crosscut. Alexander's trick gives the boundary-fixed isotopy of the unit disc.
Transport by a Schoenflies homeomorphism gives the isotopy of an arbitrary planar Jordan disc.
Taking the Jordan curve to be a circle gives the isotopy for crosscuts of any round disc.

## Main results

* `TauCeti.IsJordanCurve.exists_ambientIsotopy_filledHull_of_proper_arcs` gives the isotopy of the
  filled hull of a planar Jordan curve, with pointwise agreement at the original arc parameters.
* `Path.IsCrosscut.exists_ambientIsotopy_closedBall` gives the isotopy for crosscuts of any open
  disc, fixing the boundary circle and matching the original crosscut parameters.

## References

* D. B. A. Epstein, *Curves on 2-manifolds and isotopies*, Theorem 3.1, for the surface isotopy
  theorem to which this planar disc case is related. [DOI](https://doi.org/10.1007/BF02392203).
* The construction follows the PaperLib contributors' proofs in
  [PlanarSchoenflies.lean](https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/Topology/SurfaceMappingClass/PlanarSchoenflies.lean#L820-L1007)
  and [PlanarBigon.lean](https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/Topology/SurfaceMappingClass/PlanarBigon.lean#L51-L91),
  distributed under the [Apache License 2.0](https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/LICENSE).
  The public lean-low-dimensional-topology adaptation supplies the
  [source notice](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/PaperLib/NOTICE.md).
-/

public section

open Function Metric Set Topology TauCeti
open scoped unitInterval

/-- Match the two crosscuts and fix a common frontier arc on a pair of closed halves. -/
private theorem exists_homeomorph_filledHull_range_union_range
    {x y : ℂ} {α β δ : Path x y} {U : Set ℂ}
    (hα : α.IsCrosscut U) (hβ : β.IsCrosscut U) (hU : IsOpen U)
    (hδ : range δ ⊆ frontier U) (hJ : IsJordanCurve (range α ∪ range δ)) :
    ∃ e : filledHull (range α ∪ range δ) ≃ₜ filledHull (range β ∪ range δ),
      (∀ t : I, (e ⟨α t, subset_filledHull (Or.inl (mem_range_self t))⟩ : ℂ) = β t) ∧
      (∀ z : range δ, (e ⟨z, subset_filledHull (Or.inr z.property)⟩ : ℂ) = z) := by
  let eα := (α.continuous.isClosedEmbedding hα.injective).isEmbedding.toHomeomorph
  let eβ := (β.continuous.isClosedEmbedding hβ.injective).isEmbedding.toHomeomorph
  let eαβ := eα.symm.trans eβ
  have heαβ (t : I) : (eαβ ⟨α t, mem_range_self t⟩ : ℂ) = β t := by
    simp only [eαβ, eα, eβ, Homeomorph.trans_apply, IsEmbedding.toHomeomorph_symm_apply,
      IsEmbedding.toHomeomorph_apply_coe]
  have eq_on_common_endpoints {γ γ' : Path x y} (hγ : γ.IsCrosscut U) {t : I} {z : range δ}
      (hz : γ t = z) : γ' t = z := by
    have h : γ t ∈ ({x, y} : Set ℂ) := (hγ.range_inter_range_eq_pair hU hδ).subset
      ⟨mem_range_self t, hz.symm ▸ z.property⟩
    rcases h with hs | ht
    · have h0 := hγ.injective (hs.trans γ.source.symm)
      simpa only [h0, Path.source] using hz
    · have h1 := hγ.injective (ht.trans γ.target.symm)
      simpa only [h1, Path.target] using hz
  have hglue (u : range α) (v : range δ) :
      (u : ℂ) = (v : ℂ) ↔ (eαβ u : ℂ) = (Homeomorph.refl (range δ) v : ℂ) := by
    obtain ⟨_, t, rfl⟩ := u
    rw [heαβ, Homeomorph.refl_apply]
    exact ⟨eq_on_common_endpoints hα, eq_on_common_endpoints hβ⟩
  have hδc := (isCompact_range δ.continuous).isClosed
  let φ := Homeomorph.unionOfIsClosed (isCompact_range α.continuous).isClosed hδc
    (isCompact_range β.continuous).isClosed hδc eαβ (Homeomorph.refl _) hglue
  obtain ⟨e, he⟩ := φ.exists_homeomorph_filledHull_of_boundary hJ
  refine ⟨e, fun t ↦ ?_, ?_⟩
  · have ht := he (inclusion subset_union_left ⟨α t, mem_range_self t⟩)
    simp only [φ, Homeomorph.unionOfIsClosed_apply_left, coe_inclusion, heαβ] at ht
    simpa only [inclusion_mk] using ht
  · rintro ⟨z, hz⟩
    have hz' := he (inclusion subset_union_right ⟨z, hz⟩)
    simp only [φ, Homeomorph.unionOfIsClosed_apply_right, coe_inclusion, Homeomorph.refl_apply,
      id_eq] at hz'
    simpa only [inclusion_mk] using hz'

/-- Glue the corresponding pairs of closed halves to match the crosscuts in the whole disc. -/
private theorem exists_homeomorph_closedBall_of_crosscuts {x y : ℂ} {α β : Path x y}
    (hα : α.IsCrosscut (ball (0 : ℂ) 1)) (hβ : β.IsCrosscut (ball (0 : ℂ) 1)) :
    ∃ f : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1,
      (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → f z = z) ∧
      ∀ t : I, ∃ ht : α t ∈ closedBall (0 : ℂ) 1,
        (f ⟨α t, ht⟩ : ℂ) = β t := by
  obtain ⟨δ₁, δ₂, hδ₁, hδ₂, hS, hδI, hJα₁, hJα₂, hUα, hIα⟩ :=
    hα.exists_filledHull_union_filledHull_eq_closedBall
  have hδ₁S : range δ₁ ⊆ sphere (0 : ℂ) 1 := subset_union_left.trans hS.subset
  have hδ₂S : range δ₂ ⊆ sphere (0 : ℂ) 1 := subset_union_right.trans hS.subset
  have hfr := frontier_ball (0 : ℂ) one_ne_zero
  have hJβ₁ := hβ.isJordanCurve_range_union_range_of_subset_sphere hδ₁ hδ₁S
  have hJβ₂ := hβ.isJordanCurve_range_union_range_of_subset_sphere hδ₂ hδ₂S
  have hUβ := hβ.filledHull_union_filledHull_eq_closedBall hδ₁ hδ₂ hδ₁S hδ₂S hδI
  have hIβ := hβ.filledHull_inter_filledHull_eq_range_of_subset_sphere hδ₁ hδ₂ hδ₁S hδ₂S hδI
  obtain ⟨e₁, he₁α, he₁δ⟩ :=
    exists_homeomorph_filledHull_range_union_range hα hβ isOpen_ball (hfr.symm ▸ hδ₁S) hJα₁
  obtain ⟨e₂, he₂α, he₂δ⟩ :=
    exists_homeomorph_filledHull_range_union_range hα hβ isOpen_ball (hfr.symm ▸ hδ₂S) hJα₂
  let e := Homeomorph.unionOfIsClosed
    hJα₁.isClosed.isClosed_filledHull hJα₂.isClosed.isClosed_filledHull
    hJβ₁.isClosed.isClosed_filledHull hJβ₂.isClosed.isClosed_filledHull e₁ e₂
    (Set.coe_eq_iff_apply_coe_eq_of_inter_subset_range hIα hIβ.subset e₁ e₂
      e₁.injective e₂.injective he₁α he₂α)
  let f : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
    ((Homeomorph.setCongr hUα).symm.trans e).trans (Homeomorph.setCongr hUβ)
  have hf (z : ↥(filledHull (range α ∪ range δ₁) ∪ filledHull (range α ∪ range δ₂))) :
      (f ⟨z, hUα.subset z.property⟩ : ℂ) = e z := by
    unfold f
    rw [← Homeomorph.setCongr_apply hUα z, Homeomorph.trans_apply, Homeomorph.trans_apply,
      Homeomorph.symm_apply_apply, Homeomorph.setCongr_apply]
  refine ⟨f, fun z hz ↦ ?_, fun t ↦ ?_⟩
  · have hzS : (z : ℂ) ∈ range δ₁ ∪ range δ₂ := hS.symm ▸ mem_sphere_zero_iff_norm.mpr hz
    apply Subtype.ext
    rcases hzS with hz₁ | hz₂
    · simpa only [e, Homeomorph.unionOfIsClosed_apply_left, coe_inclusion, he₁δ ⟨z, hz₁⟩] using
        hf (inclusion subset_union_left ⟨z, subset_filledHull (Or.inr hz₁)⟩)
    · simpa only [e, Homeomorph.unionOfIsClosed_apply_right, coe_inclusion, he₂δ ⟨z, hz₂⟩] using
        hf (inclusion subset_union_right ⟨z, subset_filledHull (Or.inr hz₂)⟩)
  · have ht : α t ∈ filledHull (range α ∪ range δ₁) :=
      subset_filledHull (Or.inl (mem_range_self t))
    refine ⟨hUα.subset (Or.inl ht), ?_⟩
    simpa only [e, Homeomorph.unionOfIsClosed_apply_left, coe_inclusion, he₁α] using
      hf (inclusion subset_union_left ⟨α t, ht⟩)

/-- Two crosscuts of the open unit disc with the same ordered endpoints are joined by an ambient
isotopy of the closed disc. It fixes the unit circle throughout and matches the crosscut
parametrizations pointwise at time one. -/
private theorem exists_ambientIsotopy_unitDisc_of_crosscuts {x y : ℂ} {α β : Path x y}
    (hα : α.IsCrosscut (ball (0 : ℂ) 1)) (hβ : β.IsCrosscut (ball (0 : ℂ) 1)) :
    ∃ Φ : AmbientIsotopy (closedBall (0 : ℂ) 1),
      (∀ s : I, ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∈ sphere (0 : ℂ) 1 →
        Φ.toContinuousMap (s, z) = z) ∧
      ∀ t : I, ∃ ht : α t ∈ closedBall (0 : ℂ) 1,
        (Φ.finalHomeomorph ⟨α t, ht⟩ : ℂ) = β t := by
  obtain ⟨f, hfix, hmatch⟩ := exists_homeomorph_closedBall_of_crosscuts hα hβ
  refine ⟨f.alexanderIsotopyClosedBall hfix, fun s z hz ↦
    f.alexanderIsotopyClosedBall_apply_of_norm_eq_one hfix s z
      (mem_sphere_zero_iff_norm.mp hz), fun t ↦ ?_⟩
  obtain ⟨ht, heq⟩ := hmatch t
  refine ⟨ht, ?_⟩
  rw [AmbientIsotopy.finalHomeomorph_apply, f.alexanderIsotopyClosedBall_final hfix]
  exact heq

namespace TauCeti

/-- In a planar Jordan disc, two continuous injective arcs with the same ordered endpoints on the
boundary and interiors inside the disc are joined by an ambient isotopy of the disc. It fixes the
boundary throughout and sends `α t` to `β t` at time one for every parameter `t`. -/
theorem IsJordanCurve.exists_ambientIsotopy_filledHull_of_proper_arcs {C : Set ℂ}
    (hC : IsJordanCurve C) {α β : I → ℂ}
    (hαc : Continuous α) (hαi : Injective α) (hβc : Continuous β) (hβi : Injective β)
    (h₀ : α 0 = β 0) (h₁ : α 1 = β 1) (hx : α 0 ∈ C) (hy : α 1 ∈ C)
    (hα : MapsTo α (Ioo (0 : I) 1) (filledHull C \ C))
    (hβ : MapsTo β (Ioo (0 : I) 1) (filledHull C \ C)) :
    ∃ Φ : AmbientIsotopy (filledHull C),
      (∀ s : I, ∀ z : filledHull C, (z : ℂ) ∈ C → Φ.toContinuousMap (s, z) = z) ∧
      ∀ t : I, ∃ ht : α t ∈ filledHull C, (Φ.finalHomeomorph ⟨α t, ht⟩ : ℂ) = β t := by
  let p : Path (α 0) (α 1) := ⟨⟨α, hαc⟩, rfl, rfl⟩
  let q : Path (α 0) (α 1) := ⟨⟨β, hβc⟩, h₀.symm, h₁.symm⟩
  have hfr := hC.frontier_filledHull_sdiff
  have hp : p.IsCrosscut (filledHull C \ C) :=
    Path.isCrosscut_def.mpr ⟨hαi, hfr.symm ▸ hx, hfr.symm ▸ hy, hα⟩
  have hq : q.IsCrosscut (filledHull C \ C) :=
    Path.isCrosscut_def.mpr ⟨hβi, hfr.symm ▸ hx, hfr.symm ▸ hy, hβ⟩
  obtain ⟨g, hgS, hgB, hgD⟩ := hC.exists_homeomorph_image_sphere
  have hB : g.symm '' (filledHull C \ C) = ball (0 : ℂ) 1 := by
    rw [← hgB, g.image_symm, g.preimage_image]
  have hpB : (p.map g.symm.continuous).IsCrosscut (ball (0 : ℂ) 1) :=
    hB ▸ hp.map_homeomorph g.symm
  have hqB : (q.map g.symm.continuous).IsCrosscut (ball (0 : ℂ) 1) :=
    hB ▸ hq.map_homeomorph g.symm
  obtain ⟨Φ, hfix, hmatch⟩ := exists_ambientIsotopy_unitDisc_of_crosscuts hpB hqB
  let gD : closedBall (0 : ℂ) 1 ≃ₜ filledHull C := g.sets (by rw [← hgD, g.preimage_image])
  have hgDcoe (z : closedBall (0 : ℂ) 1) : (gD z : ℂ) = g z := by
    simp only [gD, Homeomorph.subtype_apply_coe]
  have hgDsymm (z : filledHull C) : (gD.symm z : ℂ) = g.symm z := by
    simp only [gD, Homeomorph.subtype_symm_apply_coe]
  refine ⟨Φ.transport gD, fun s z hz ↦ ?_, fun t ↦ ?_⟩
  · have hzS : (gD.symm z : ℂ) ∈ sphere (0 : ℂ) 1 := by
      rwa [hgDsymm, ← mem_preimage, ← g.image_eq_preimage_symm, hgS]
    rw [AmbientIsotopy.transport_apply, hfix s (gD.symm z) hzS, gD.apply_symm_apply]
  · obtain ⟨ht, h⟩ := hmatch t
    have hpmap : (p.map g.symm.continuous) t = g.symm (α t) := by
      simp only [Path.map_coe, Function.comp_apply, p, Path.coe_mk_mk]
    have hqmap : (q.map g.symm.continuous) t = g.symm (β t) := by
      simp only [Path.map_coe, Function.comp_apply, q, Path.coe_mk_mk]
    have htD : α t ∈ filledHull C := by
      rw [← hgD, g.image_eq_preimage_symm, mem_preimage, ← hpmap]
      exact ht
    have hin : gD.symm ⟨α t, htD⟩ = ⟨(p.map g.symm.continuous) t, ht⟩ := by
      apply Subtype.ext
      simpa only [hgDsymm, Subtype.coe_mk] using hpmap.symm
    refine ⟨htD, ?_⟩
    rw [AmbientIsotopy.finalHomeomorph_transport, Homeomorph.trans_apply, Homeomorph.trans_apply,
      hgDcoe, hin, h, hqmap, g.apply_symm_apply]

end TauCeti

namespace Path

/-- Two crosscuts of `ball c r` with the same ordered endpoints are joined by an ambient isotopy
of `closedBall c r`. It fixes `sphere c r` throughout and sends `α t` to `β t` at time one for
every parameter `t`. -/
theorem IsCrosscut.exists_ambientIsotopy_closedBall {c x y : ℂ} {r : ℝ} {α β : Path x y}
    (hα : α.IsCrosscut (ball c r)) (hβ : β.IsCrosscut (ball c r)) :
    ∃ Φ : AmbientIsotopy (closedBall c r),
      (∀ s : I, ∀ z : closedBall c r, (z : ℂ) ∈ sphere c r → Φ.toContinuousMap (s, z) = z) ∧
      ∀ t : I, ∃ ht : α t ∈ closedBall c r, (Φ.finalHomeomorph ⟨α t, ht⟩ : ℂ) = β t := by
  have hr := hα.radius_pos
  have hfr := frontier_ball c hr.ne'
  have hD := filledHull_sphere c hr.le
  have hB : filledHull (sphere c r) \ sphere c r = ball c r := by
    rw [hD, closedBall_sdiff_sphere]
  rw [← hD]
  exact (isJordanCurve_sphere c hr).exists_ambientIsotopy_filledHull_of_proper_arcs
    α.continuous hα.injective β.continuous hβ.injective
    (α.source.trans β.source.symm) (α.target.trans β.target.symm)
    (by simpa only [α.source, hfr] using hα.source_mem_frontier)
    (by simpa only [α.target, hfr] using hα.target_mem_frontier)
    (hB.symm ▸ hα.mapsTo_interior) (hB.symm ▸ hβ.mapsTo_interior)

end Path
