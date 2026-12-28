/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Frontier
public import TauCeti.Topology.Category.TopCat.Pushout
public import TauCeti.Topology.ContinuousMap.Glue.ClosedEmbeddings
import TauCeti.Topology.Category.TopCat.ClosedEmbedding

/-!
# Heegaard splittings from gluing maps

A Heegaard splitting `TauCeti.HeegaardSplitting M` records two handlebodies inside `M`, without a
gluing map. This file relates the two descriptions of a closed `3`-manifold with a splitting of
genus `g`: as a space covered by two handlebodies meeting in their boundary, and as the space
obtained from two copies of the standard handlebody `TauCeti.handlebody g` by gluing their
boundary surfaces, the frontier of `TauCeti.handlebody g` in `ℂ × ℝ`, along a homeomorphism `φ`.

The glued space `TauCeti.handlebodyGluing φ` is the pushout in `TopCat` of the boundary inclusion
and its composite with `φ`: a boundary point `x` of the first copy is identified with the point
`φ x` of the second. Its two copies form a Heegaard splitting of genus `g`
(`TauCeti.HeegaardSplitting.ofHandlebodyGluing`); that they meet in the frontier of each uses that
the handlebody is the closure of its interior (`TauCeti.closure_interior_handlebody`).

Conversely, let `s` be a Heegaard splitting of a manifold `M` without boundary charted on a
three-dimensional real normed space, with homeomorphisms `eL` and `eR` of its two sides onto the
standard handlebody. By invariance of domain both send the points where the sides meet onto the
boundary surface (`TauCeti.HeegaardSplitting.coe_mem_right_iff`), so reading a boundary point
through `eL` and back through `eR` is a homeomorphism of the boundary surface, the gluing map
`TauCeti.HeegaardSplitting.gluingMap`. The manifold is homeomorphic to the space glued along it
(`TauCeti.HeegaardSplitting.handlebodyGluingHomeomorph`), and this homeomorphism carries the glued
splitting to `s` (`TauCeti.HeegaardSplitting.ofHandlebodyGluing_transHomeomorph`). So the
splitting is recovered, up to homeomorphism, from its gluing map.

The gluing maps here are homeomorphisms of the topological boundary surface; orientations are not
recorded, so the statement that the gluing map of a splitting of an oriented manifold reverses the
boundary orientations is not part of this file.

## Main definitions

* `TauCeti.handlebodyBoundaryInclusion g`: the inclusion of the boundary surface of the standard
  handlebody.
* `TauCeti.handlebodyGluing φ`: two copies of the standard handlebody glued along a homeomorphism
  `φ` of the boundary surface, with its two inclusions `TauCeti.handlebodyGluing.inl` and
  `TauCeti.handlebodyGluing.inr`.
* `TauCeti.HeegaardSplitting.ofHandlebodyGluing φ`: the Heegaard splitting of the glued space.
* `TauCeti.HeegaardSplitting.gluingMap`: the gluing map of a Heegaard splitting of a `3`-manifold.
* `TauCeti.HeegaardSplitting.handlebodyGluingHomeomorph`: the homeomorphism from the space glued
  along the gluing map of a splitting onto the manifold.

## Main results

* `TauCeti.handlebodyGluing.inl_eq_inr_iff`: the points of the two copies identified in the glued
  space are the boundary points `x` and `φ x`.
* `TauCeti.HeegaardSplitting.ofHandlebodyGluing_transHomeomorph`: a Heegaard splitting of a
  `3`-manifold is recovered from its gluing map.
* `TauCeti.HeegaardSplitting.exists_transHomeomorph_ofHandlebodyGluing_eq`: every Heegaard
  splitting of a `3`-manifold is, up to homeomorphism, the splitting of two handlebodies glued
  along a homeomorphism of their boundary surface.

## References

* J. Hempel, *3-Manifolds*, Annals of Mathematics Studies 86, Princeton University Press (1976),
  Chapter 2.
* M. Scharlemann, *Heegaard splittings of compact 3-manifolds*, in *Handbook of Geometric
  Topology*, North-Holland (2002), Section 2.
-/

public section

noncomputable section

open CategoryTheory Limits Module Set Topology

namespace TauCeti

variable {g : ℕ}

variable (g) in
/-- The inclusion of the boundary surface of the standard handlebody of genus `g`, its frontier in
`ℂ × ℝ`, into the handlebody. -/
def handlebodyBoundaryInclusion : C(frontier (handlebody g), handlebody g) :=
  ContinuousMap.inclusion (isClosed_handlebody g).frontier_subset

/-- The boundary inclusion does not move points. -/
@[simp]
theorem coe_handlebodyBoundaryInclusion_apply (x : frontier (handlebody g)) :
    (handlebodyBoundaryInclusion g x : ℂ × ℝ) = x :=
  (rfl)

/-- A point of the handlebody lying on its boundary surface is the image of that boundary point. -/
@[simp]
theorem handlebodyBoundaryInclusion_mk_coe (z : handlebody g)
    (hz : (z : ℂ × ℝ) ∈ frontier (handlebody g)) : handlebodyBoundaryInclusion g ⟨z, hz⟩ = z :=
  (rfl)

/-- The boundary surface is a closed subspace of the handlebody. -/
theorem isClosedEmbedding_handlebodyBoundaryInclusion :
    IsClosedEmbedding (handlebodyBoundaryInclusion g) :=
  .inclusion (isClosed_handlebody g).frontier_subset isClosed_frontier.preimage_val

/-- **Two handlebodies glued along their boundary.** The space glued from two copies of the
standard handlebody of genus `g` by identifying each boundary point `x` of the first copy with the
point `φ x` of the second, for a homeomorphism `φ` of the boundary surface: the pushout in `TopCat`
of the boundary inclusion and its composite with `φ`. -/
def handlebodyGluing (φ : frontier (handlebody g) ≃ₜ frontier (handlebody g)) : TopCat.{0} :=
  pushout (TopCat.ofHom (handlebodyBoundaryInclusion g))
    (TopCat.ofHom ((handlebodyBoundaryInclusion g).comp φ.toContinuousMap))

namespace handlebodyGluing

variable (φ : frontier (handlebody g) ≃ₜ frontier (handlebody g))

/-- The inclusion of the first copy of the handlebody into the glued space. -/
def inl : C(handlebody g, handlebodyGluing φ) :=
  (pushout.inl (TopCat.ofHom (handlebodyBoundaryInclusion g))
    (TopCat.ofHom ((handlebodyBoundaryInclusion g).comp φ.toContinuousMap))).hom

/-- The inclusion of the second copy of the handlebody into the glued space. -/
def inr : C(handlebody g, handlebodyGluing φ) :=
  (pushout.inr (TopCat.ofHom (handlebodyBoundaryInclusion g))
    (TopCat.ofHom ((handlebodyBoundaryInclusion g).comp φ.toContinuousMap))).hom

/-- The glued space is the pushout of the boundary inclusion and its composite with `φ`, with the
inclusions of the two copies as its legs. -/
theorem isPushout : IsPushout (TopCat.ofHom (handlebodyBoundaryInclusion g))
    (TopCat.ofHom ((handlebodyBoundaryInclusion g).comp φ.toContinuousMap)) (TopCat.ofHom (inl φ))
    (TopCat.ofHom (inr φ)) :=
  IsPushout.of_hasPushout _ _

/-- A boundary point `x` of the first copy is glued to the point `φ x` of the second. -/
theorem inl_handlebodyBoundaryInclusion (x : frontier (handlebody g)) :
    inl φ (handlebodyBoundaryInclusion g x) = inr φ (handlebodyBoundaryInclusion g (φ x)) :=
  (isPushout φ).w_apply x

/-- **The identifications of the glued space.** A point of the first copy and a point of the second
are identified exactly when they are a boundary point `b` and its image `φ b`. -/
theorem inl_eq_inr_iff {x y : handlebody g} :
    inl φ x = inr φ y ↔
      ∃ b, handlebodyBoundaryInclusion g b = x ∧ handlebodyBoundaryInclusion g (φ b) = y :=
  TauCeti.TopCat.inl_eq_inr_iff_of_isPushout (isPushout φ)
    isClosedEmbedding_handlebodyBoundaryInclusion.injective x y

/-- The first copy is a closed subspace of the glued space. -/
theorem isClosedEmbedding_inl : IsClosedEmbedding (inl φ) :=
  TauCeti.TopCat.isClosedEmbedding_of_isPushout (isPushout φ)
    (isClosedEmbedding_handlebodyBoundaryInclusion.comp φ.isClosedEmbedding)

/-- The second copy is a closed subspace of the glued space. -/
theorem isClosedEmbedding_inr : IsClosedEmbedding (inr φ) :=
  TauCeti.TopCat.isClosedEmbedding_of_isPushout (isPushout φ).flip
    isClosedEmbedding_handlebodyBoundaryInclusion

/-- The two copies cover the glued space. -/
theorem range_inl_union_range_inr : range (inl φ) ∪ range (inr φ) = univ :=
  TauCeti.TopCat.range_union_range_of_isPushout (isPushout φ)

instance : CompactSpace (handlebodyGluing φ) :=
  have : CompactSpace (handlebody g) := isCompact_iff_compactSpace.1 (isCompact_handlebody g)
  TauCeti.TopCat.compactSpace_of_isPushout (isPushout φ)

end handlebodyGluing

namespace HeegaardSplitting

open handlebodyGluing

/-- A continuous map out of the standard handlebody sends each point into the closure of the
complement of a set `T` as soon as it sends the interior points of the handlebody outside `T`. -/
private theorem apply_mem_closure_compl {Y : Type*} [TopologicalSpace Y] {f : handlebody g → Y}
    (hf : Continuous f) {T : Set Y}
    (hT : ∀ y : handlebody g, (y : ℂ × ℝ) ∈ interior (handlebody g) → f y ∉ T)
    (y : handlebody g) : f y ∈ closure Tᶜ := by
  have hy : y ∈ closure (((↑) : handlebody g → ℂ × ℝ) ⁻¹' interior (handlebody g)) := by
    rw [closure_subtype, Subtype.image_preimage_coe, inter_eq_right.2 interior_subset,
      closure_interior_handlebody]
    exact y.property
  have := image_closure_subset_closure_image hf (mem_image_of_mem f hy)
  exact closure_mono (by rintro _ ⟨y, hy, rfl⟩; exact hT y hy) this

/-- **The Heegaard splitting of two handlebodies glued along their boundary.** The two copies of
the standard handlebody of genus `g` form a Heegaard splitting of genus `g` of the space
`TauCeti.handlebodyGluing φ` glued from them. -/
def ofHandlebodyGluing (φ : frontier (handlebody g) ≃ₜ frontier (handlebody g)) :
    HeegaardSplitting (handlebodyGluing φ) :=
  ofIsClosed g (isClosedEmbedding_inl φ).isClosed_range (isClosedEmbedding_inr φ).isClosed_range
    (range_inl_union_range_inr φ)
    (by
      rintro _ ⟨-, y, rfl⟩
      refine apply_mem_closure_compl (inr φ).continuous (fun y hy hx ↦ ?_) y
      obtain ⟨x, hx⟩ := hx
      obtain ⟨b, -, rfl⟩ := (inl_eq_inr_iff φ).1 hx
      exact disjoint_left.1 disjoint_interior_frontier hy (φ b).property)
    (by
      rintro _ ⟨⟨x, rfl⟩, -⟩
      refine apply_mem_closure_compl (inl φ).continuous (fun x hx hy ↦ ?_) x
      obtain ⟨y, hy⟩ := hy
      obtain ⟨b, rfl, -⟩ := (inl_eq_inr_iff φ).1 hy.symm
      exact disjoint_left.1 disjoint_interior_frontier hx b.property)
    ⟨(isClosedEmbedding_inl φ).isEmbedding.toHomeomorph.symm⟩
    ⟨(isClosedEmbedding_inr φ).isEmbedding.toHomeomorph.symm⟩

@[simp]
theorem ofHandlebodyGluing_genus (φ : frontier (handlebody g) ≃ₜ frontier (handlebody g)) :
    (ofHandlebodyGluing φ).genus = g :=
  ofIsClosed_genus _ _ _ _ _ _ _ _

@[simp]
theorem ofHandlebodyGluing_left (φ : frontier (handlebody g) ≃ₜ frontier (handlebody g)) :
    (ofHandlebodyGluing φ).left = range (inl φ) :=
  ofIsClosed_left _ _ _ _ _ _ _ _

@[simp]
theorem ofHandlebodyGluing_right (φ : frontier (handlebody g) ≃ₜ frontier (handlebody g)) :
    (ofHandlebodyGluing φ).right = range (inr φ) :=
  ofIsClosed_right _ _ _ _ _ _ _ _

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] (s : HeegaardSplitting M) (hE : finrank ℝ E = 3)
  (eL : s.left ≃ₜ handlebody s.genus) (eR : s.right ≃ₜ handlebody s.genus)

/-- The function underlying `TauCeti.HeegaardSplitting.gluingMap`: a boundary point of the
standard handlebody, read in a subset `A` of `M` through `eA`, read back in `B` through `eB`. -/
private def transferFun {A B : Set M} (eA : A ≃ₜ handlebody g) (eB : B ≃ₜ handlebody g)
    (hA : ∀ x : frontier (handlebody g), (eA.symm (handlebodyBoundaryInclusion g x) : M) ∈ B)
    (hB : ∀ y : B, (y : M) ∈ A → (eB y : ℂ × ℝ) ∈ frontier (handlebody g))
    (x : frontier (handlebody g)) : frontier (handlebody g) :=
  ⟨eB ⟨eA.symm (handlebodyBoundaryInclusion g x), hA x⟩, hB _ (eA.symm _).property⟩

private theorem continuous_transferFun {A B : Set M} (eA : A ≃ₜ handlebody g)
    (eB : B ≃ₜ handlebody g) (hA hB) : Continuous (transferFun eA eB hA hB) := by
  unfold transferFun
  fun_prop

private theorem transferFun_transferFun {A B : Set M} (eA : A ≃ₜ handlebody g)
    (eB : B ≃ₜ handlebody g) (hA hB hA' hB') (x : frontier (handlebody g)) :
    transferFun eB eA hA' hB' (transferFun eA eB hA hB x) = x := by
  simp [transferFun]

/-- **The gluing map of a Heegaard splitting.** For a Heegaard splitting of a manifold without
boundary charted on a three-dimensional real normed space, and homeomorphisms `eL` and `eR` of its
two handlebodies onto the standard one, the homeomorphism of the boundary surface of the standard
handlebody which reads a boundary point through `eL` and back through `eR`. -/
def gluingMap : frontier (handlebody s.genus) ≃ₜ frontier (handlebody s.genus) where
  toFun := transferFun eL eR (fun _ ↦ (s.coe_mem_right_iff hE eL _).2 (by simp))
    fun y ↦ (s.coe_mem_left_iff hE eR y).1
  invFun := transferFun eR eL (fun _ ↦ (s.coe_mem_left_iff hE eR _).2 (by simp))
    fun y ↦ (s.coe_mem_right_iff hE eL y).1
  left_inv := transferFun_transferFun _ _ _ _ _ _
  right_inv := transferFun_transferFun _ _ _ _ _ _
  continuous_toFun := continuous_transferFun _ _ _ _
  continuous_invFun := continuous_transferFun _ _ _ _

/-- The gluing map reads a boundary point in the first handlebody through `eL` and back in the
second through `eR`: both parametrizations send corresponding points to the same point of `M`. -/
@[simp]
theorem coe_symm_handlebodyBoundaryInclusion_gluingMap (x : frontier (handlebody s.genus)) :
    (eR.symm (handlebodyBoundaryInclusion _ (s.gluingMap hE eL eR x)) : M) =
      eL.symm (handlebodyBoundaryInclusion _ x) := by
  simp [gluingMap, transferFun]

/-- A point of `M` read in both handlebodies of the splitting: the boundary point read in the
first is sent to the one read in the second by the gluing map. -/
theorem coe_symm_eq_coe_symm_iff (x y : handlebody s.genus) :
    (eL.symm x : M) = eR.symm y ↔
      ∃ b, handlebodyBoundaryInclusion _ b = x ∧
        handlebodyBoundaryInclusion _ (s.gluingMap hE eL eR b) = y := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hx : (x : ℂ × ℝ) ∈ frontier (handlebody s.genus) := by
      simpa using (s.coe_mem_right_iff hE eL (eL.symm x)).1 (h ▸ (eR.symm y).property)
    refine ⟨⟨x, hx⟩, by simp, eR.symm.injective (Subtype.ext ?_)⟩
    rw [coe_symm_handlebodyBoundaryInclusion_gluingMap, handlebodyBoundaryInclusion_mk_coe, h]
  · rintro ⟨b, rfl, rfl⟩
    exact (coe_symm_handlebodyBoundaryInclusion_gluingMap s hE eL eR b).symm

/-- **A Heegaard splitting is the gluing of its two handlebodies.** A `3`-manifold with a Heegaard
splitting is homeomorphic to the space glued from two copies of the standard handlebody along the
gluing map of the splitting, by the homeomorphism which is `eL⁻¹` on the first copy and `eR⁻¹` on
the second. -/
def handlebodyGluingHomeomorph : handlebodyGluing (s.gluingMap hE eL eR) ≃ₜ M :=
  Homeomorph.ofIsClosedEmbeddings (isClosedEmbedding_inl _) (isClosedEmbedding_inr _)
    (range_inl_union_range_inr _)
    (s.isClosed_left.isClosedEmbedding_subtypeVal.comp eL.symm.isClosedEmbedding)
    (s.isClosed_right.isClosedEmbedding_subtypeVal.comp eR.symm.isClosedEmbedding)
    (by rw [range_comp, range_comp, eL.symm.range_coe, eR.symm.range_coe, image_univ, image_univ,
      Subtype.range_coe, Subtype.range_coe, s.union_eq_univ])
    fun x y ↦ (inl_eq_inr_iff _).trans (s.coe_symm_eq_coe_symm_iff hE eL eR x y).symm

/-- On the first copy, `TauCeti.HeegaardSplitting.handlebodyGluingHomeomorph` is `eL⁻¹`. -/
@[simp]
theorem handlebodyGluingHomeomorph_inl (x : handlebody s.genus) :
    s.handlebodyGluingHomeomorph hE eL eR (inl _ x) = eL.symm x :=
  Homeomorph.ofIsClosedEmbeddings_apply_left _ _ _ _ _ _ _ x

/-- On the second copy, `TauCeti.HeegaardSplitting.handlebodyGluingHomeomorph` is `eR⁻¹`. -/
@[simp]
theorem handlebodyGluingHomeomorph_inr (y : handlebody s.genus) :
    s.handlebodyGluingHomeomorph hE eL eR (inr _ y) = eR.symm y :=
  Homeomorph.ofIsClosedEmbeddings_apply_right _ _ _ _ _ _ _ y

/-- On the first side of the splitting, the inverse of
`TauCeti.HeegaardSplitting.handlebodyGluingHomeomorph` is `eL` followed by the first copy. -/
@[simp]
theorem handlebodyGluingHomeomorph_symm_apply_left (x : handlebody s.genus) :
    (s.handlebodyGluingHomeomorph hE eL eR).symm (eL.symm x) = inl _ x :=
  Homeomorph.ofIsClosedEmbeddings_symm_apply_left _ _ _ _ _ _ _ x

/-- On the second side of the splitting, the inverse of
`TauCeti.HeegaardSplitting.handlebodyGluingHomeomorph` is `eR` followed by the second copy. -/
@[simp]
theorem handlebodyGluingHomeomorph_symm_apply_right (y : handlebody s.genus) :
    (s.handlebodyGluingHomeomorph hE eL eR).symm (eR.symm y) = inr _ y :=
  Homeomorph.ofIsClosedEmbeddings_symm_apply_right _ _ _ _ _ _ _ y

/-- **A Heegaard splitting is recovered from its gluing map.** Transported along
`TauCeti.HeegaardSplitting.handlebodyGluingHomeomorph`, the splitting of the space glued along the
gluing map of `s` is `s`. -/
@[simp]
theorem ofHandlebodyGluing_transHomeomorph :
    (ofHandlebodyGluing (s.gluingMap hE eL eR)).transHomeomorph
      (s.handlebodyGluingHomeomorph hE eL eR) = s := by
  refine HeegaardSplitting.ext (by simp) ?_ ?_
  · rw [transHomeomorph_left, ofHandlebodyGluing_left, ← range_comp]
    exact (congrArg range (funext (s.handlebodyGluingHomeomorph_inl hE eL eR))).trans
      ((eL.symm.surjective.range_comp _).trans Subtype.range_coe)
  · rw [transHomeomorph_right, ofHandlebodyGluing_right, ← range_comp]
    exact (congrArg range (funext (s.handlebodyGluingHomeomorph_inr hE eL eR))).trans
      ((eR.symm.surjective.range_comp _).trans Subtype.range_coe)

include hE in
/-- **Every Heegaard splitting of a `3`-manifold comes from a gluing.** For a Heegaard splitting of
a manifold without boundary charted on a three-dimensional real normed space, there is a
homeomorphism `φ` of the boundary surface of the standard handlebody such that the manifold is
homeomorphic to the space glued from two handlebodies along `φ`, by a homeomorphism carrying the
two glued handlebodies to the two sides of the splitting. -/
theorem exists_transHomeomorph_ofHandlebodyGluing_eq :
    ∃ (φ : frontier (handlebody s.genus) ≃ₜ frontier (handlebody s.genus))
      (e : handlebodyGluing φ ≃ₜ M), (ofHandlebodyGluing φ).transHomeomorph e = s := by
  obtain ⟨eL⟩ := s.nonempty_homeomorph_left
  obtain ⟨eR⟩ := s.nonempty_homeomorph_right
  exact ⟨_, _, s.ofHandlebodyGluing_transHomeomorph hE eL eR⟩

end HeegaardSplitting

end TauCeti
