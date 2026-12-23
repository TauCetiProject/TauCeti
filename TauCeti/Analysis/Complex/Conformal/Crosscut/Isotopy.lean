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
import TauCeti.Topology.ContinuousMap.Glue.ClosedEmbeddings
import TauCeti.Topology.Homotopy.AmbientIsotopyConj
import TauCeti.Topology.Homotopy.Isotopy.Alexander

/-!
# Boundary-fixed isotopy of crosscuts in a planar Jordan disc

Two crosscuts with the same ordered endpoints cut the disc into corresponding halves. On each
half, the boundary homeomorphism fixes the original boundary arc and matches the crosscuts at
equal parameters. Schoenflies extends the boundary homeomorphisms to the closed halves, which
glue along the crosscut. Alexander's trick gives the boundary-fixed isotopy of the unit disc.
Transport by a Schoenflies homeomorphism gives the isotopy of an arbitrary planar Jordan disc.

## Main results

* `Path.IsCrosscut.exists_ambientIsotopy_closedBall` gives the isotopy of the closed unit disc.
* `TauCeti.IsJordanCurve.exists_ambientIsotopy_filledHull_of_proper_arcs` gives the isotopy of the
  filled hull of a planar Jordan curve, with pointwise agreement at the original arc parameters.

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

/-- Apply gluing by closed embeddings to the inclusions into two unions. -/
private theorem exists_homeomorph_union_of_closed {X : Type*}
    [TopologicalSpace X] {A₁ A₂ B₁ B₂ : Set X}
    (hA₁ : IsClosed A₁) (hA₂ : IsClosed A₂) (hB₁ : IsClosed B₁) (hB₂ : IsClosed B₂)
    (e₁ : A₁ ≃ₜ B₁) (e₂ : A₂ ≃ₜ B₂)
    (h : ∀ u : A₁, ∀ v : A₂, (u : X) = (v : X) ↔ (e₁ u : X) = (e₂ v : X)) :
    ∃ e : ↥(A₁ ∪ A₂) ≃ₜ ↥(B₁ ∪ B₂),
      (∀ u : A₁, (e (inclusion subset_union_left u) : X) = e₁ u) ∧
      (∀ v : A₂, (e (inclusion subset_union_right v) : X) = e₂ v) := by
  have cover (S T : Set X) :
      range (inclusion (subset_union_left : S ⊆ S ∪ T)) ∪
        range (inclusion (subset_union_right : T ⊆ S ∪ T)) = univ := by
    rw [range_inclusion, range_inclusion]
    exact eq_univ_of_forall fun z ↦ z.property
  have hi₁ : IsClosedEmbedding (inclusion (subset_union_left : A₁ ⊆ A₁ ∪ A₂)) :=
    .inclusion _ (hA₁.preimage continuous_subtypeVal)
  have hi₂ : IsClosedEmbedding (inclusion (subset_union_right : A₂ ⊆ A₁ ∪ A₂)) :=
    .inclusion _ (hA₂.preimage continuous_subtypeVal)
  have hj₁ : IsClosedEmbedding (inclusion (subset_union_left : B₁ ⊆ B₁ ∪ B₂) ∘ e₁) :=
    (IsClosedEmbedding.inclusion _ (hB₁.preimage continuous_subtypeVal)).comp e₁.isClosedEmbedding
  have hj₂ : IsClosedEmbedding (inclusion (subset_union_right : B₂ ⊆ B₁ ∪ B₂) ∘ e₂) :=
    (IsClosedEmbedding.inclusion _ (hB₂.preimage continuous_subtypeVal)).comp e₂.isClosedEmbedding
  let e := Homeomorph.ofIsClosedEmbeddings hi₁ hi₂ (cover A₁ A₂) hj₁ hj₂ (by
    rw [e₁.surjective.range_comp, e₂.surjective.range_comp]
    exact cover B₁ B₂) (fun u v ↦ by
    rw [Subtype.ext_iff, Subtype.ext_iff]
    exact h u v)
  refine ⟨e, fun u ↦ ?_, fun v ↦ ?_⟩
  · simp only [e, Homeomorph.ofIsClosedEmbeddings_apply_left]
    rfl
  · simp only [e, Homeomorph.ofIsClosedEmbeddings_apply_right]
    rfl

/-- Extend a prescribed boundary homeomorphism to the filled hulls. -/
private theorem exists_homeomorph_filledHull_of_boundary {C₁ C₂ : Set ℂ}
    (hC₁ : IsJordanCurve C₁) (φ : C₁ ≃ₜ C₂) :
    ∃ e : filledHull C₁ ≃ₜ filledHull C₂,
      ∀ u : C₁, (e (inclusion subset_filledHull u) : ℂ) = φ u := by
  obtain ⟨g, hgS, -, hgD⟩ := hC₁.exists_homeomorph_image_sphere
  let gS : sphere (0 : ℂ) 1 ≃ₜ C₁ := g.sets (by rw [← hgS, g.preimage_image])
  obtain ⟨f, hfS, -, -, hfD⟩ := (gS.trans φ).exists_homeomorph_sphere_eq
  let gD : closedBall (0 : ℂ) 1 ≃ₜ filledHull C₁ := g.sets (by rw [← hgD, g.preimage_image])
  let fD : closedBall (0 : ℂ) 1 ≃ₜ filledHull C₂ := f.sets (by rw [← hfD, f.preimage_image])
  refine ⟨gD.symm.trans fD, fun u ↦ ?_⟩
  obtain ⟨w, rfl⟩ := gS.surjective u
  have hw : gD (inclusion sphere_subset_closedBall w) = inclusion subset_filledHull (gS w) := rfl
  rw [← hw, Homeomorph.trans_apply, gD.symm_apply_apply]
  exact hfS w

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
    change (eβ (eα.symm (eα t)) : ℂ) = β t
    rw [eα.symm_apply_apply]
    rfl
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
      (u : ℂ) = (v : ℂ) ↔ (eαβ u : ℂ) = (v : ℂ) := by
    obtain ⟨t, ht⟩ := u.property
    rw [show u = ⟨α t, mem_range_self t⟩ from Subtype.ext ht.symm]
    change α t = v ↔ (eαβ ⟨α t, mem_range_self t⟩ : ℂ) = v
    rw [heαβ]
    exact ⟨eq_on_common_endpoints hα, eq_on_common_endpoints hβ⟩
  have hδc := (isCompact_range δ.continuous).isClosed
  obtain ⟨φ, hφα, hφδ⟩ :=
    exists_homeomorph_union_of_closed (isCompact_range α.continuous).isClosed hδc
      (isCompact_range β.continuous).isClosed hδc eαβ (Homeomorph.refl _) hglue
  obtain ⟨e, he⟩ := exists_homeomorph_filledHull_of_boundary hJ φ
  refine ⟨e, fun t ↦ ?_, fun z ↦ ?_⟩
  · exact (he ⟨α t, Or.inl (mem_range_self t)⟩).trans
      ((hφα ⟨α t, mem_range_self t⟩).trans (heαβ t))
  · exact (he ⟨z, Or.inr z.property⟩).trans (hφδ z)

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
  -- The two maps identify exactly the same pairs of points along the common crosscut.
  have hglue (u : filledHull (range α ∪ range δ₁)) (v : filledHull (range α ∪ range δ₂)) :
      (u : ℂ) = (v : ℂ) ↔ (e₁ u : ℂ) = (e₂ v : ℂ) := by
    constructor
    · intro h
      have hu : (u : ℂ) ∈ range α := hIα.subset ⟨u.property, h.symm ▸ v.property⟩
      obtain ⟨t, ht⟩ := hu
      have hu' : u = ⟨α t, subset_filledHull (Or.inl (mem_range_self t))⟩ := Subtype.ext ht.symm
      have hv' : v = ⟨α t, subset_filledHull (Or.inl (mem_range_self t))⟩ :=
        Subtype.ext (ht.trans h).symm
      rw [hu', hv', he₁α, he₂α]
    · intro h
      have hu : (e₁ u : ℂ) ∈ range β :=
        hIβ.subset ⟨(e₁ u).property, h.symm ▸ (e₂ v).property⟩
      obtain ⟨t, ht⟩ := hu
      have hu' : u = ⟨α t, subset_filledHull (Or.inl (mem_range_self t))⟩ :=
        e₁.injective (Subtype.ext (ht.symm.trans (he₁α t).symm))
      have hv' : v = ⟨α t, subset_filledHull (Or.inl (mem_range_self t))⟩ :=
        e₂.injective (Subtype.ext ((ht.trans h).symm.trans (he₂α t).symm))
      rw [hu', hv']
  obtain ⟨e, he₁, he₂⟩ := exists_homeomorph_union_of_closed
    hJα₁.isClosed.isClosed_filledHull hJα₂.isClosed.isClosed_filledHull
    hJβ₁.isClosed.isClosed_filledHull hJβ₂.isClosed.isClosed_filledHull e₁ e₂ hglue
  let f : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
    ((Homeomorph.setCongr hUα.symm).trans e).trans (Homeomorph.setCongr hUβ)
  refine ⟨f, fun z hz ↦ ?_, fun t ↦ ?_⟩
  · have hzS : (z : ℂ) ∈ range δ₁ ∪ range δ₂ := hS.symm ▸ mem_sphere_zero_iff_norm.mpr hz
    apply Subtype.ext
    rcases hzS with hz₁ | hz₂
    · exact (he₁ ⟨z, subset_filledHull (Or.inr hz₁)⟩).trans (he₁δ ⟨z, hz₁⟩)
    · exact (he₂ ⟨z, subset_filledHull (Or.inr hz₂)⟩).trans (he₂δ ⟨z, hz₂⟩)
  · have ht : α t ∈ filledHull (range α ∪ range δ₁) :=
      subset_filledHull (Or.inl (mem_range_self t))
    exact ⟨hUα.subset (Or.inl ht), (he₁ ⟨α t, ht⟩).trans (he₁α t)⟩

namespace Path

/-- Two crosscuts of the open unit disc with the same ordered endpoints are joined by an ambient
isotopy of the closed disc. It fixes the unit circle throughout and matches the crosscut
parametrizations pointwise at time one. -/
theorem IsCrosscut.exists_ambientIsotopy_closedBall {x y : ℂ} {α β : Path x y}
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

end Path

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
  obtain ⟨Φ, hfix, hmatch⟩ := hpB.exists_ambientIsotopy_closedBall hqB
  let gD : closedBall (0 : ℂ) 1 ≃ₜ filledHull C := g.sets (by rw [← hgD, g.preimage_image])
  refine ⟨Φ.transport gD, fun s z hz ↦ ?_, fun t ↦ ?_⟩
  · have hzS : (gD.symm z : ℂ) ∈ sphere (0 : ℂ) 1 := by
      change g.symm (z : ℂ) ∈ sphere (0 : ℂ) 1
      rwa [← mem_preimage, ← g.image_eq_preimage_symm, hgS]
    rw [AmbientIsotopy.transport_apply, hfix s (gD.symm z) hzS, gD.apply_symm_apply]
  · obtain ⟨ht, h⟩ := hmatch t
    change g.symm (α t) ∈ closedBall (0 : ℂ) 1 at ht
    have htD : α t ∈ filledHull C := by
      rw [← hgD, g.image_eq_preimage_symm]
      exact ht
    refine ⟨htD, ?_⟩
    rw [AmbientIsotopy.finalHomeomorph_transport]
    change g (Φ.finalHomeomorph ⟨g.symm (α t), ht⟩ : ℂ) = β t
    change (Φ.finalHomeomorph ⟨g.symm (α t), ht⟩ : ℂ) = g.symm (β t) at h
    rw [h, g.apply_symm_apply]

end TauCeti
