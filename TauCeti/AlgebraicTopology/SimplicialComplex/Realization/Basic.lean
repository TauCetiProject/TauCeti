/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Topology.UniformSpace.Real
public import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Topology.Separation.Hausdorff
public import TauCeti.AlgebraicTopology.SimplicialComplex.Cell
import Mathlib.Geometry.Convex.ConvexSpace.Defs

/-!
# Geometric realization of an abstract simplicial complex

This file realizes an abstract simplicial complex in the real vector space of finitely supported
functions on its vertices. A vertex `v` is represented by the coordinate vector
`Finsupp.single v 1`; the realization is the union of the convex hulls of the images of the faces.
Thus points of the realization are precisely finite barycentric combinations supported on a face.

The construction uses `Geometry.SimplicialComplex.onFinsupp` from Mathlib, which proves that the
standard coordinate vectors are affinely independent and that their convex hulls intersect along
common faces. The polyhedron carries the weak topology: the final topology for the inclusions of
all its closed simplices. This avoids a finiteness or local-finiteness hypothesis on `K`.

The resulting space is the polyhedron `|K|` of the abstract simplicial complex `K`. It is the
space used in the definition of a triangulation (`TauCeti.IsTriangulable`).

## Main definitions

* `AbstractSimplicialComplex.standardGeometricComplex`: the standard geometric complex of `K`.
* `AbstractSimplicialComplex.Realization`: the topological space underlying its polyhedron.
* `AbstractSimplicialComplex.faceBarycenter`: the barycenter of a face in standard coordinates.
* `AbstractSimplicialComplex.RealizationCell.barycenter`: the barycentre of a cell, as a point of
  the realization.

## Main results

* `mem_standardGeometricComplex_faces_iff`: the geometric faces are exactly the coordinate images
  of the abstract faces.
* `mem_realization_iff`: a finitely supported function belongs to the polyhedron exactly when it
  lies in the convex hull of the coordinate image of some abstract face.
* `faceBarycenter_mem`: a face barycenter belongs to its closed simplex.
* `Finset.range_linearCombination_standardSimplex`: the combinations of a family with weights in
  a closed coordinate simplex form its convex hull.
* `mem_range_faceInclusion_carrier`, `iUnion_range_faceInclusion`: closed faces cover the
  realization, with each point in the face of its carrier.
* `isClosedEmbedding_faceInclusion`: every closed simplex is closed embedded in the realization.
* `isQuotientMap_sigma_faceInclusion`: the closed faces present the realization as a quotient.
  By Mathlib's `compactlyGeneratedSpace_of_coinduced`, the realization is compactly generated.
* `isClosedMap_of_locallyFinite_faceInclusion`: a continuous map into a Hausdorff space is closed
  when the images of the closed simplices form a locally finite family.
* `vertex`: the canonical point of the realization corresponding to a vertex.
* `realizationBotHomeomorph`: the realization of the bottom complex is its discrete vertex space.
* `RealizationCell.sum_apply_vertexEmbedding_eq_one`: the coordinates of a point of the closed
  simplex of a cell sum to one over the vertices of the cell.
-/

public section

noncomputable section

open Set TauCeti.SetLike

namespace AbstractSimplicialComplex

variable {ι : Type*}

attribute [local instance] Classical.decEq

/-- The standard geometric simplicial complex associated to an abstract simplicial complex.

Each vertex is sent to its coordinate vector in `ι →₀ ℝ`. This is Mathlib's
`Geometry.SimplicialComplex.onFinsupp` construction. -/
noncomputable def standardGeometricComplex (K : AbstractSimplicialComplex ι) :
    Geometry.SimplicialComplex ℝ (ι →₀ ℝ) :=
  Geometry.SimplicialComplex.onFinsupp K.toPreAbstractSimplicialComplex

/-- The carrier of the geometric realization (polyhedron) of an abstract simplicial complex. -/
noncomputable abbrev Realization (K : AbstractSimplicialComplex ι) : Type _ :=
  (standardGeometricComplex K).space

/-- The closed simplex spanned by a finite vertex set, in standard barycentric coordinates. -/
noncomputable abbrev StandardSimplex (σ : Finset ι) : Type _ :=
  convexHull ℝ (σ.image (fun v => Finsupp.single v (1 : ℝ)) : Set (ι →₀ ℝ))

/-- The barycenter of a nonempty face, expressed in the standard barycentric coordinates of the
realization. -/
noncomputable def faceBarycenter (K : AbstractSimplicialComplex ι) (σ : Face K) : ι →₀ ℝ :=
  (σ.val.image fun v => Finsupp.single v (1 : ℝ)).centroid ℝ id

/-- The barycenter of a face belongs to the closed simplex spanned by that face. -/
theorem faceBarycenter_mem (K : AbstractSimplicialComplex ι) (σ : Face K) :
    faceBarycenter K σ ∈
      convexHull ℝ (σ.val.image (fun v => Finsupp.single v (1 : ℝ)) : Set (ι →₀ ℝ)) := by
  apply Finset.centroid_mem_convexHull
  exact (K.isRelLowerSet_faces.prop_of_mem σ.property).image _

/-- The barycenter of a face has equal coordinates on its vertices and vanishes elsewhere. -/
@[simp]
theorem faceBarycenter_apply (K : AbstractSimplicialComplex ι) (σ : Face K) (v : ι) :
    faceBarycenter K σ v = if v ∈ σ.val then (σ.val.card : ℝ)⁻¹ else 0 := by
  have hinj : Function.Injective (fun w : ι => Finsupp.single w (1 : ℝ)) :=
    Finsupp.single_left_injective (M := ℝ) one_ne_zero
  have hne := (K.isRelLowerSet_faces.prop_of_mem σ.property).image
    (fun w => Finsupp.single w (1 : ℝ))
  have hweights : ∑ y ∈ σ.val.image (fun w => Finsupp.single w (1 : ℝ)),
      (σ.val.image fun w => Finsupp.single w (1 : ℝ)).centroidWeights ℝ y = 1 :=
    Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ hne
  rw [faceBarycenter, Finset.centroid_eq_centerMass _ hne,
    (σ.val.image fun w => Finsupp.single w (1 : ℝ)).centerMass_eq_of_sum_1 _ hweights,
    sum_apply]
  simp only [Finset.centroidWeights_apply, id_eq, smul_apply, smul_eq_mul]
  rw [Finset.card_image_of_injOn hinj.injOn, Finset.sum_image hinj.injOn]
  simp [Finsupp.single_apply]

/-- The support of the barycenter of a face is that face. -/
@[simp]
theorem support_faceBarycenter (K : AbstractSimplicialComplex ι) (σ : Face K) :
    (faceBarycenter K σ).support = σ.val := by
  ext v
  by_cases hv : v ∈ σ.val
  · have hcard : (σ.val.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hv)
    simp [Finsupp.mem_support_iff, hv, hcard]
  · simp [Finsupp.mem_support_iff, hv]

/-- The coordinates of the barycenter of a face `σ` sum to one over every finite set containing
`σ`. -/
theorem sum_faceBarycenter_eq_one_of_subset (K : AbstractSimplicialComplex ι) (σ : Face K)
    {s : Finset ι} (hσs : σ.val ⊆ s) : ∑ v ∈ s, faceBarycenter K σ v = 1 := by
  have hcard : (σ.val.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (K.isRelLowerSet_faces.prop_of_mem σ.property).card_pos.ne'
  simp only [faceBarycenter_apply]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hσs, Finset.sum_const, nsmul_eq_mul,
    mul_inv_cancel₀ hcard]

/-- Pushing the barycenter of a face `σ` forward along a vertex map `f` injective on `σ` gives the
barycenter of the image face. -/
theorem mapDomain_faceBarycenter (K : AbstractSimplicialComplex ι) {κ : Type*} [DecidableEq κ]
    {L : AbstractSimplicialComplex κ} {f : ι → κ} (σ : Face K) (τ : Face L)
    (hf : Set.InjOn f σ.val) (hτ : τ.val = σ.val.image f) :
    Finsupp.mapDomain f (faceBarycenter K σ) = faceBarycenter L τ := by
  ext w
  by_cases hw : w ∈ τ.val
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (hτ ▸ hw)
    rw [Finsupp.mapDomain_apply' σ.val _ (by rw [support_faceBarycenter]) hf hv]
    simp only [faceBarycenter_apply, hv, ↓reduceIte, hτ, Finset.mem_image_of_mem f hv,
      Finset.card_image_of_injOn hf]
  · rw [faceBarycenter_apply, ite_eq_right hw, ← Finsupp.notMem_support_iff]
    intro h
    have := Finsupp.mapDomain_support h
    rw [support_faceBarycenter, ← hτ] at this
    exact hw this

/-- The topology induced by the coordinatewise topology on `ι → ℝ`. These are the domain
topologies used to define the weak topology on the whole realization. -/
instance (σ : Finset ι) : TopologicalSpace (StandardSimplex σ) :=
  TopologicalSpace.induced (fun x : StandardSimplex σ => (x.val : ι → ℝ)) inferInstance

/-- Closed coordinate simplices are Hausdorff, including on an infinite vertex type. -/
instance instT2SpaceStandardSimplex (σ : Finset ι) : T2Space (StandardSimplex σ) :=
  (Topology.IsEmbedding.induced
    (fun _ _ h => Subtype.ext (Finsupp.ext fun v => congrFun h v))).t2Space

/-- Every closed coordinate simplex is compact, even in an infinite vertex set. -/
instance instCompactSpaceStandardSimplex (σ : Finset ι) : CompactSpace (StandardSimplex σ) := by
  let c := Finsupp.lcoeFun (R := ℝ) (α := ι) (M := ℝ)
  have hc : IsCompact
      (c '' convexHull ℝ (σ.image (fun v => Finsupp.single v (1 : ℝ)) : Set (ι →₀ ℝ))) := by
    rw [c.image_convexHull]
    exact ((σ.image (fun v => Finsupp.single v (1 : ℝ))).finite_toSet.image c).isCompact_convexHull
      ℝ
  have hind : Topology.IsInducing (fun x : StandardSimplex σ => (x.val : ι → ℝ)) :=
    Topology.IsInducing.induced _
  have hr : range (fun x : StandardSimplex σ => (x.val : ι → ℝ)) =
      c '' convexHull ℝ (σ.image (fun v => Finsupp.single v (1 : ℝ)) : Set (ι →₀ ℝ)) := by
    have hcoe : (fun x : StandardSimplex σ => (x.val : ι → ℝ)) = ⇑c ∘ Subtype.val :=
      funext fun x => by simp [c]
    rw [hcoe]
    exact (range_comp c Subtype.val).trans (congrArg (fun s => c '' s) Subtype.range_coe)
  refine ⟨hind.isCompact_iff.mpr ?_⟩
  rw [image_univ, hr]
  exact hc

/-- A geometric face is exactly the image of an abstract face under the coordinate embedding. -/
theorem mem_standardGeometricComplex_faces_iff (K : AbstractSimplicialComplex ι)
    (τ : Finset (ι →₀ ℝ)) :
    τ ∈ (standardGeometricComplex K).faces ↔
      ∃ σ ∈ K, σ.image (fun v => Finsupp.single v (1 : ℝ)) = τ := by
  classical
  simp only [standardGeometricComplex, Geometry.SimplicialComplex.onFinsupp,
    Geometry.SimplicialComplex.ofAffineIndependent, PreAbstractSimplicialComplex.map,
    Set.mem_image]
  aesop

/-- The underlying precomplex of the standard geometric complex is the coordinate relabeling
of the original precomplex. -/
theorem toPreAbstractSimplicialComplex_standardGeometricComplex [DecidableEq (ι →₀ ℝ)]
    (K : AbstractSimplicialComplex ι) :
    K.standardGeometricComplex.toPreAbstractSimplicialComplex =
      K.toPreAbstractSimplicialComplex.map (fun v => Finsupp.single v (1 : ℝ)) := by
  apply SetLike.ext
  intro τ
  simpa only [PreAbstractSimplicialComplex.mem_faces, PreAbstractSimplicialComplex.mem_map_iff,
    mem_toPreAbstractSimplicialComplex,
    ← Finset.coe_inj, Finset.coe_image] using mem_standardGeometricComplex_faces_iff K τ

/-- Include the realization of a face into the whole polyhedron. -/
noncomputable def faceInclusion (K : AbstractSimplicialComplex ι) (σ : Face K) :
    StandardSimplex σ.val → Realization K :=
  Set.inclusion (Geometry.SimplicialComplex.convexHull_subset_space
    (K := standardGeometricComplex K)
      ((mem_standardGeometricComplex_faces_iff K _).2 ⟨σ.val, σ.property, rfl⟩))

/-- A face inclusion does not change the underlying barycentric coordinates. -/
@[simp]
theorem faceInclusion_val (K : AbstractSimplicialComplex ι) (σ : Face K)
    (x : StandardSimplex σ.val) :
    (faceInclusion K σ x : ι →₀ ℝ) = x := by
  exact Set.coe_inclusion
    (Geometry.SimplicialComplex.convexHull_subset_space
      ((mem_standardGeometricComplex_faces_iff K _).2 ⟨σ.val, σ.property, rfl⟩)) x

/-- The weak topology on a realization, final with respect to all face inclusions. -/
instance (K : AbstractSimplicialComplex ι) : TopologicalSpace (Realization K) :=
  ⨆ σ : Face K, TopologicalSpace.coinduced (faceInclusion K σ) inferInstance

/-- Every face inclusion is continuous for the weak topology on the realization. -/
theorem continuous_faceInclusion (K : AbstractSimplicialComplex ι) (σ : Face K) :
    Continuous (faceInclusion K σ) :=
  continuous_iff_coinduced_le.2 (le_iSup (fun τ : Face K =>
    TopologicalSpace.coinduced (faceInclusion K τ) inferInstance) σ)

/-- A subset of a weak realization is closed exactly when its inverse image in every closed
simplex is closed. -/
theorem isClosed_iff_faceInclusion {K : AbstractSimplicialComplex ι} {s : Set (Realization K)} :
    IsClosed s ↔ ∀ σ : Face K, IsClosed (faceInclusion K σ ⁻¹' s) := by
  -- The realization topology is the supremum of the coinduced face topologies.
  simp only [isClosed_iSup_iff, isClosed_coinduced]

/-- A map out of a realization is continuous exactly when its restriction to every face is
continuous. -/
theorem continuous_iff_faceInclusion {K : AbstractSimplicialComplex ι}
    {X : Type*} [TopologicalSpace X] {f : Realization K → X} :
    Continuous f ↔ ∀ σ : Face K, Continuous (f ∘ faceInclusion K σ) := by
  rw [continuous_iSup_dom]
  exact forall_congr' fun _ => continuous_coinduced_dom

/-- Barycentric coordinates are continuous for the weak topology, for any vertex type. -/
theorem continuous_realization_coe (K : AbstractSimplicialComplex ι) :
    Continuous (fun x : Realization K => (x.val : ι → ℝ)) := by
  apply continuous_iff_faceInclusion.mpr
  intro σ
  exact continuous_induced_dom.congr fun x => by
    exact congrArg (fun y : ι →₀ ℝ => (y : ι → ℝ)) (faceInclusion_val K σ x).symm

/-- Distinct realization points have distinct barycentric coordinates. -/
theorem injective_realization_coe (K : AbstractSimplicialComplex ι) :
    Function.Injective (fun x : Realization K => (x.val : ι → ℝ)) :=
  fun _ _ h => Subtype.ext (Finsupp.ext fun v => congrFun h v)

/-- The weak realization is Hausdorff: distinct points have distinct continuous
barycentric coordinates. -/
instance instT2SpaceRealization (K : AbstractSimplicialComplex ι) : T2Space (Realization K) :=
  T2Space.of_injective_continuous
    (injective_realization_coe K) (continuous_realization_coe K)

/-- A face inclusion is injective: it does not change barycentric coordinates. -/
theorem faceInclusion_injective (K : AbstractSimplicialComplex ι) (σ : Face K) :
    Function.Injective (faceInclusion K σ) := fun x y hxy =>
  Subtype.ext <| by simpa only [faceInclusion_val] using congrArg Subtype.val hxy

/-- Every closed simplex is closed embedded in the weak realization, since it is compact and the
realization is Hausdorff. -/
theorem isClosedEmbedding_faceInclusion (K : AbstractSimplicialComplex ι) (σ : Face K) :
    Topology.IsClosedEmbedding (faceInclusion K σ) :=
  (continuous_faceInclusion K σ).isClosedEmbedding (faceInclusion_injective K σ)

/-- The coordinate image of every abstract face is a face of the geometric complex. -/
theorem image_single_mem_standardGeometricComplex_faces {K : AbstractSimplicialComplex ι}
    {σ : Finset ι} (hσ : σ ∈ K) :
    σ.image (fun v => Finsupp.single v (1 : ℝ)) ∈ (standardGeometricComplex K).faces :=
  (mem_standardGeometricComplex_faces_iff K _).2 ⟨σ, hσ, rfl⟩

/-- A point belongs to the standard polyhedron exactly when it lies in the convex hull of the
coordinate image of some abstract face. -/
theorem mem_realization_iff {K : AbstractSimplicialComplex ι} {x : ι →₀ ℝ} :
    x ∈ (standardGeometricComplex K).space ↔
      ∃ σ ∈ K, x ∈
        convexHull ℝ (σ.image (fun v => Finsupp.single v (1 : ℝ)) : Set (ι →₀ ℝ)) := by
  rw [Geometry.SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨τ, hτ, hx⟩
    obtain ⟨σ, hσ, rfl⟩ := (mem_standardGeometricComplex_faces_iff K τ).1 hτ
    exact ⟨σ, hσ, hx⟩
  · rintro ⟨σ, hσ, hx⟩
    exact ⟨σ.image (fun v => Finsupp.single v (1 : ℝ)),
      image_single_mem_standardGeometricComplex_faces hσ, hx⟩

/-- Barycentric coordinates in a standard simplex are nonnegative. -/
theorem StandardSimplex.nonneg {σ : Finset ι} (x : StandardSimplex σ) (v : ι) :
    0 ≤ x.val v := by
  -- View the coordinate inequality as membership in a convex half-space.
  change x.val ∈ {y : ι →₀ ℝ | 0 ≤ y v}
  exact convexHull_min (by
      intro y hy
      simp only [Finset.coe_image, Set.mem_image] at hy
      obtain ⟨w, _, rfl⟩ := hy
      by_cases h : w = v <;> simp [h])
    (by
      intro y hy z hz a b ha hb _
      simp only [Set.mem_ofPred_eq, add_apply, smul_apply] at hy hz ⊢
      exact add_nonneg (mul_nonneg ha hy) (mul_nonneg hb hz))
    x.property

/-- The barycentric coordinates in a standard simplex sum to one. -/
theorem StandardSimplex.sum_eq_one {σ : Finset ι} (x : StandardSimplex σ) :
    x.val.sum (fun _ r => r) = 1 := by
  -- Use the linear-map form of coordinate summation required by the convexity API.
  change x.val.sum (fun _ => LinearMap.id (R := ℝ) (M := ℝ)) = 1
  change x.val ∈
    {y : ι →₀ ℝ | y.sum (fun _ => LinearMap.id (R := ℝ) (M := ℝ)) = 1}
  exact convexHull_min (by
      intro y hy
      simp only [Finset.coe_image, Set.mem_image] at hy
      obtain ⟨v, _, rfl⟩ := hy
      simp)
    (by
      intro y hy z hz a b _ _ hab
      simp only [Set.mem_ofPred_eq] at hy hz ⊢
      rw [Finsupp.sum_add_index]
      · rw [Finsupp.sum_smul_index_linearMap', Finsupp.sum_smul_index_linearMap', hy, hz]
        simpa [smul_eq_mul] using hab
      all_goals simp)
    x.property

/-- The support of a point in a standard simplex is contained in its vertex set. -/
theorem StandardSimplex.support_subset {σ : Finset ι} (x : StandardSimplex σ) :
    x.val.support ⊆ σ := by
  -- Express support containment as membership in the standard supported submodule.
  change (x.val.support : Set ι) ⊆ (σ : Set ι)
  change x.val ∈ Finsupp.supported ℝ ℝ (σ : Set ι)
  exact convexHull_min (by
    intro y hy
    simp only [Finset.coe_image, Set.mem_image] at hy
    obtain ⟨v, hv, rfl⟩ := hy
    simpa [Finsupp.mem_supported] using hv) (Finsupp.supported ℝ ℝ (σ : Set ι)).convex x.property

/-- Membership in a standard simplex in terms of barycentric coordinates. -/
@[simp]
theorem mem_standardSimplex_iff {σ : Finset ι} {x : ι →₀ ℝ} :
    x ∈ convexHull ℝ
        ((fun v => Finsupp.single v (1 : ℝ)) '' (σ : Set ι)) ↔
      (∀ v, 0 ≤ x v) ∧ x.sum (fun _ r => r) = 1 ∧ x.support ⊆ σ := by
  constructor
  · intro hx
    rw [← Finset.coe_image] at hx
    let x' : StandardSimplex σ := ⟨x, hx⟩
    exact ⟨StandardSimplex.nonneg x', StandardSimplex.sum_eq_one x',
      StandardSimplex.support_subset x'⟩
  · rintro ⟨hnonneg, hsum, hsupp⟩
    have hsum' :
        x.sum (fun _ => LinearMap.id (R := ℝ) (M := ℝ)) = 1 := by
      -- Put the coordinate-sum hypothesis in the linear-map form required by `Convex.sum_mem`.
      change x.sum (fun _ r => r) = 1
      exact hsum
    have hx := (convex_convexHull ℝ
        (σ.image (fun v => Finsupp.single v (1 : ℝ)) : Set (ι →₀ ℝ))).sum_mem
      (fun v _ => hnonneg v) hsum'
      (fun v hv => subset_convexHull ℝ _ (Finset.mem_coe.2 <|
        Finset.mem_image.2 ⟨v, hsupp hv, rfl⟩))
    have heq : (∑ i ∈ x.support, x i • Finsupp.single i (1 : ℝ)) = x := by
      simpa [Finsupp.sum] using x.sum_single
    rw [heq] at hx
    rw [Finset.coe_image] at hx
    exact hx

/-- The range of the map from the closed coordinate simplex sending barycentric coordinates to the
corresponding linear combination of a family `p` is the convex hull of `p`. -/
theorem _root_.Finset.range_linearCombination_standardSimplex {E : Type*} [AddCommMonoid E]
    [Module ℝ E] {σ : Finset ι} (p : σ → E) :
    range (fun y : StandardSimplex σ => Fintype.linearCombination ℝ p fun a => y.val a) =
      convexHull ℝ (range p) := by
  -- Extend `p` by zero; on the closed simplex the combination only involves the vertices of `σ`.
  let q : ι → E := fun v => if h : v ∈ σ then p ⟨v, h⟩ else 0
  have hy (y : StandardSimplex σ) :
      Fintype.linearCombination ℝ p (fun a => y.val a) = Finsupp.linearCombination ℝ q y.val := by
    rw [Fintype.linearCombination_apply,
      Finsupp.linearCombination_apply_of_mem_supported ℝ (StandardSimplex.support_subset y),
      ← Finset.sum_coe_sort σ]
    exact Finset.sum_congr rfl fun a _ => by simp only [q, a.property, dite_true]
  simp_rw [hy]
  rw [← image_eq_range, LinearMap.image_convexHull, Finset.coe_image, ← image_comp]
  congr 1
  ext x
  simp only [mem_image, Finset.mem_coe, Function.comp_apply, Finsupp.linearCombination_single,
    one_smul, mem_range, Subtype.exists]
  constructor <;> rintro ⟨v, hv, rfl⟩ <;> exact ⟨v, hv, by simp only [q, hv, dite_true]⟩

/-- A point of a standard simplex lies in the simplex spanned by its support. -/
theorem StandardSimplex.mem_convexHull_support {σ : Finset ι} (x : StandardSimplex σ) :
    x.val ∈ convexHull ℝ
      (x.val.support.image (fun v => Finsupp.single v (1 : ℝ)) : Set (ι →₀ ℝ)) := by
  have hx := (convex_convexHull ℝ _).sum_mem
    (fun v _ => StandardSimplex.nonneg x v)
    (by
      -- Return from the linear-map form expected by `Convex.sum_mem` to scalar summation.
      change x.val.sum (fun _ r => r) = 1
      exact StandardSimplex.sum_eq_one x)
    (fun v hv => subset_convexHull ℝ _ (by
      -- Re-express set membership in the finite image so `Finset.mem_image` applies.
      change Finsupp.single v 1 ∈
        (x.val.support.image (fun w => Finsupp.single w (1 : ℝ)) : Finset (ι →₀ ℝ))
      exact Finset.mem_image.2 ⟨v, hv, rfl⟩))
  have heq : (∑ i ∈ x.val.support, x.val i • Finsupp.single i (1 : ℝ)) = x.val := by
    simpa [Finsupp.sum] using x.val.sum_single
  rw [heq] at hx
  exact hx

/-- Moving a point of a closed simplex towards a vertex stays in the enlarged simplex. -/
theorem StandardSimplex.smul_add_single_mem [DecidableEq ι] {σ : Finset ι} (x : StandardSimplex σ)
    (v : ι) (t : unitInterval) :
    (1 - (t : ℝ)) • x.val + (t : ℝ) • Finsupp.single v 1 ∈
      convexHull ℝ ((insert v σ).image (fun w => Finsupp.single w (1 : ℝ)) :
        Set (ι →₀ ℝ)) := by
  apply (convex_convexHull ℝ _)
  · exact convexHull_mono (Finset.coe_subset.mpr
      (Finset.image_mono _ (Finset.subset_insert v σ))) (by
        -- Set images remove the equality-instance choice in the finite image of `σ`.
        simpa only [Finset.coe_image] using x.property)
  · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨v, Finset.mem_insert_self v σ, rfl⟩))
  · exact sub_nonneg.mpr t.property.2
  · exact t.property.1
  · ring

/-- The point at parameter `t ∈ [0, 1]` of the segment from `b` to `x` in a closed simplex. -/
noncomputable def StandardSimplex.lineMap {σ : Finset ι} (b x : StandardSimplex σ)
    (t : unitInterval) : StandardSimplex σ :=
  ⟨AffineMap.lineMap (b : ι →₀ ℝ) x (t : ℝ), (convex_convexHull ℝ _).lineMap_mem b.property
      x.property t.property⟩

/-- A point of a segment in a closed simplex has the affine-combination coordinates. -/
@[simp]
theorem StandardSimplex.coe_lineMap {σ : Finset ι} (b x : StandardSimplex σ) (t : unitInterval) :
    (StandardSimplex.lineMap b x t : ι →₀ ℝ) = AffineMap.lineMap (b : ι →₀ ℝ) x (t : ℝ) :=
  (rfl)

/-- The segment from `b` to `x` in a closed simplex starts at `b`. -/
@[simp]
theorem StandardSimplex.lineMap_zero {σ : Finset ι} (b x : StandardSimplex σ) :
    StandardSimplex.lineMap b x 0 = b :=
  Subtype.ext (by simp)

/-- The segment from `b` to `x` in a closed simplex ends at `x`. -/
@[simp]
theorem StandardSimplex.lineMap_one {σ : Finset ι} (b x : StandardSimplex σ) :
    StandardSimplex.lineMap b x 1 = x :=
  Subtype.ext (by simp)

/-- The segment from `b` to itself in a closed simplex is constant. -/
@[simp]
theorem StandardSimplex.lineMap_same {σ : Finset ι} (b : StandardSimplex σ) (t : unitInterval) :
    StandardSimplex.lineMap b b t = b :=
  Subtype.ext (by simp)

/-- The coordinates of a point of a segment in a closed simplex. -/
theorem StandardSimplex.lineMap_apply {σ : Finset ι} (b x : StandardSimplex σ) (t : unitInterval)
    (w : ι) : (StandardSimplex.lineMap b x t : ι →₀ ℝ) w = (1 - t) * b.val w + t * x.val w := by
  simp [AffineMap.lineMap_apply_module]

/-- The segment between two points of a closed coordinate simplex is continuous in its
parameter. -/
theorem StandardSimplex.continuous_lineMap {σ : Finset ι} (b x : StandardSimplex σ) :
    Continuous (StandardSimplex.lineMap b x) := by
  refine continuous_induced_rng.2 (continuous_pi fun w ↦ ?_)
  simp only [Function.comp_apply, StandardSimplex.lineMap_apply]
  fun_prop

/-- The support of a realization point is an abstract face. -/
theorem support_mem (K : AbstractSimplicialComplex ι) (x : Realization K) : x.val.support ∈ K := by
  obtain ⟨σ, hσ, hx⟩ := mem_realization_iff.1 x.property
  let hx' : StandardSimplex σ := ⟨x.val, hx⟩
  have hs : x.val.support ⊆ σ := by
    simpa [hx'] using StandardSimplex.support_subset hx'
  apply K.isRelLowerSet_faces.mem_of_le hσ
    hs
  exact
    (Finsupp.support_nonempty_iff.mpr <| by
      intro h
      have hs := StandardSimplex.sum_eq_one hx'
      have hs' : x.val.sum (fun _ r => r) = 1 := by
        simpa [hx'] using hs
      rw [h] at hs'
      simp at hs')

/-- The support of a realization point is nonempty. -/
theorem support_nonempty (K : AbstractSimplicialComplex ι) (x : Realization K) :
    x.val.support.Nonempty :=
  K.isRelLowerSet_faces.prop_of_mem (support_mem K x)

/-- The minimal abstract face carrying a point of the realization. -/
noncomputable def carrier (K : AbstractSimplicialComplex ι) (x : Realization K) : Face K :=
  ⟨x.val.support, support_mem K x⟩

/-- A face of `K` is the support of a point of `|K|`, namely its barycenter. -/
theorem exists_support_eq {K : AbstractSimplicialComplex ι} {σ : Finset ι} (hσ : σ ∈ K) :
    ∃ x : Realization K, x.val.support = σ :=
  ⟨⟨faceBarycenter K ⟨σ, hσ⟩, mem_realization_iff.2 ⟨σ, hσ, faceBarycenter_mem K ⟨σ, hσ⟩⟩⟩,
    support_faceBarycenter K ⟨σ, hσ⟩⟩

/-- The vertices of the carrier are exactly the nonzero barycentric coordinates. -/
@[simp]
theorem carrier_val (K : AbstractSimplicialComplex ι) (x : Realization K) :
    (carrier K x).val = x.val.support :=
  (rfl)

/-- A realization point belongs to the closed simplex spanned by its carrier. -/
theorem mem_convexHull_carrier (K : AbstractSimplicialComplex ι) (x : Realization K) :
    x.val ∈ convexHull ℝ
      ((carrier K x).val.image (fun v => Finsupp.single v (1 : ℝ)) : Set (ι →₀ ℝ)) := by
  obtain ⟨σ, _, hx⟩ := mem_realization_iff.1 x.property
  rw [carrier_val]
  exact StandardSimplex.mem_convexHull_support ⟨x.val, hx⟩

/-- The barycentric coordinates of a point of the realization are nonnegative. -/
theorem Realization.nonneg (K : AbstractSimplicialComplex ι) (x : Realization K) (v : ι) :
    0 ≤ x.val v :=
  StandardSimplex.nonneg (σ := (carrier K x).val) ⟨x.val, mem_convexHull_carrier K x⟩ v

/-- The barycentric coordinates of a realization point sum to one. -/
@[simp]
theorem Realization.sum_eq_one (K : AbstractSimplicialComplex ι) (x : Realization K) :
    x.val.sum (fun _ r => r) = 1 :=
  StandardSimplex.sum_eq_one ⟨x.val, mem_convexHull_carrier K x⟩

/-- A complex on an empty vertex type has empty realization: its points would have barycentric
coordinates summing to one. -/
instance instIsEmptyRealization [IsEmpty ι] (K : AbstractSimplicialComplex ι) :
    IsEmpty (Realization K) :=
  ⟨fun x => by simpa [Subsingleton.elim x.val 0] using Realization.sum_eq_one K x⟩

/-- The barycentric coordinates of a realization point sum to one over every finite set containing
its support. -/
theorem Realization.sum_eq_one_of_support_subset (K : AbstractSimplicialComplex ι)
    (x : Realization K) {s : Finset ι} (hx : x.val.support ⊆ s) : ∑ v ∈ s, x.val v = 1 := by
  rw [← Realization.sum_eq_one K x, Finsupp.sum_of_support_subset _ hx _ fun _ _ => rfl]

/-- The barycentric coordinates of a realization point sum to one over every list without
duplicates containing its support. -/
theorem Realization.sum_map_eq_one_of_forall_mem (K : AbstractSimplicialComplex ι)
    (x : Realization K) {l : List ι} (hl : l.Nodup) (hx : ∀ v ∈ x.val.support, v ∈ l) :
    (l.map x.val).sum = 1 := by
  classical
  rw [← List.sum_toFinset _ hl]
  exact Realization.sum_eq_one_of_support_subset K x fun v hv ↦ List.mem_toFinset.2 (hx v hv)

/-- The segment between two points of `|K|` whose supports together span a face of `K` lies
in `|K|`. -/
theorem lineMap_mem_realization [DecidableEq ι] {K : AbstractSimplicialComplex ι}
    {x y : Realization K} (h : x.val.support ∪ y.val.support ∈ K) (t : unitInterval) :
    AffineMap.lineMap x.val y.val (t : ℝ) ∈ (standardGeometricComplex K).space := by
  have hmem (z : Realization K) (hz : z.val.support ⊆ x.val.support ∪ y.val.support) :
      z.val ∈ convexHull ℝ ((fun v => Finsupp.single v (1 : ℝ)) ''
        ((x.val.support ∪ y.val.support : Finset ι) : Set ι)) :=
    mem_standardSimplex_iff.2 ⟨Realization.nonneg K z, Realization.sum_eq_one K z, hz⟩
  refine mem_realization_iff.2 ⟨_, h, ?_⟩
  convert (convex_convexHull ℝ _).lineMap_mem (hmem x Finset.subset_union_left)
    (hmem y Finset.subset_union_right) t.property using 2
  ext
  simp

/-- Every barycentric coordinate of a realization point is at most one. -/
theorem Realization.le_one (K : AbstractSimplicialComplex ι) (x : Realization K) (v : ι) :
    x.val v ≤ 1 :=
  Convexity.StdSimplex.weights_apply_le_one
    ⟨x.val, Realization.nonneg K x, Realization.sum_eq_one K x⟩ v

/-- The barycentric coordinates of a realization point are positive on its support. -/
theorem Realization.pos_of_mem_support (K : AbstractSimplicialComplex ι) (x : Realization K)
    {v : ι} (hv : v ∈ x.val.support) : 0 < x.val v :=
  (Realization.nonneg K x v).lt_of_ne' (Finsupp.mem_support_iff.mp hv)

/-- A realization point lies in the closed simplex of every finite vertex set containing its
support. -/
theorem Realization.mem_convexHull_of_support_subset (K : AbstractSimplicialComplex ι)
    (x : Realization K) {σ : Finset ι} (hx : x.val.support ⊆ σ) :
    x.val ∈ convexHull ℝ (σ.image (fun v => Finsupp.single v (1 : ℝ)) : Set (ι →₀ ℝ)) := by
  rw [Finset.coe_image]
  exact mem_standardSimplex_iff.mpr ⟨Realization.nonneg K x, Realization.sum_eq_one K x, hx⟩

/-- A realization point lying in the closed simplex of a face is the image under the face
inclusion of its own barycentric coordinates. With `mem_convexHull_carrier`, every point lies in
the closed simplex of its carrier. -/
@[simp]
theorem faceInclusion_mk_val (K : AbstractSimplicialComplex ι) (σ : Face K) (x : Realization K)
    (hx : x.val ∈ convexHull ℝ (σ.val.image (fun v => Finsupp.single v (1 : ℝ)) :
      Set (ι →₀ ℝ))) :
    faceInclusion K σ ⟨x.val, hx⟩ = x :=
  Subtype.ext (faceInclusion_val K σ _)

/-- A point lies in a closed face exactly when its barycentric support lies in that face. -/
theorem mem_range_faceInclusion_iff (K : AbstractSimplicialComplex ι) (σ : Face K)
    (x : Realization K) :
    x ∈ Set.range (faceInclusion K σ) ↔ x.val.support ⊆ σ.val := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [faceInclusion_val]
    exact StandardSimplex.support_subset y
  · intro hx
    exact ⟨_, faceInclusion_mk_val K σ x (Realization.mem_convexHull_of_support_subset K x hx)⟩

/-- Every point of the realization lies in the closed simplex of its carrier. -/
theorem mem_range_faceInclusion_carrier (K : AbstractSimplicialComplex ι) (x : Realization K) :
    x ∈ range (faceInclusion K (carrier K x)) :=
  ⟨_, faceInclusion_mk_val K _ x (mem_convexHull_carrier K x)⟩

/-- The closed simplices cover the realization. -/
theorem iUnion_range_faceInclusion (K : AbstractSimplicialComplex ι) :
    ⋃ σ : Face K, range (faceInclusion K σ) = univ := by
  apply eq_univ_of_forall
  intro x
  exact mem_iUnion.mpr ⟨carrier K x, mem_range_faceInclusion_carrier K x⟩

/-- The closed simplices present the weak realization as a quotient of their disjoint union. -/
theorem isQuotientMap_sigma_faceInclusion (K : AbstractSimplicialComplex ι) :
    Topology.IsQuotientMap
      (fun p : Σ σ : Face K, StandardSimplex σ.val => faceInclusion K p.1 p.2) := by
  apply Topology.isQuotientMap_iff_isClosed.mpr
  refine ⟨?_, fun s => ?_⟩
  · intro x
    obtain ⟨y, hy⟩ := mem_range_faceInclusion_carrier K x
    exact ⟨⟨carrier K x, y⟩, hy⟩
  · rw [isClosed_iff_faceInclusion, isClosed_sigma_iff]
    simp only [preimage_preimage]

/-- Every weak realization is compactly generated as a quotient of its closed simplices. -/
instance : CompactlyGeneratedSpace (Realization K) := by
  have h := isQuotientMap_sigma_faceInclusion K
  exact compactlyGeneratedSpace_of_coinduced h.continuous h.isCoinducing.eq_coinduced

/-- A continuous map from the realization into a Hausdorff space is closed when the images of the
closed simplices form a locally finite family: the image of a closed set is the locally finite
union of the compact images of its traces on the closed simplices. -/
theorem isClosedMap_of_locallyFinite_faceInclusion {K : AbstractSimplicialComplex ι}
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f : Realization K → Y} (hf : Continuous f)
    (hK : LocallyFinite fun σ : Face K => range (f ∘ faceInclusion K σ)) : IsClosedMap f := by
  intro C hC
  have hC' : f '' C = ⋃ σ : Face K, (f ∘ faceInclusion K σ) '' (faceInclusion K σ ⁻¹' C) := by
    simp only [image_comp, image_preimage_eq_range_inter, ← image_iUnion, ← iUnion_inter,
      iUnion_range_faceInclusion, univ_inter]
  rw [hC']
  exact (hK.subset fun σ => image_subset_range _ _).isClosed_iUnion fun σ =>
    ((isClosed_iff_faceInclusion.mp hC σ).isCompact.image
      (hf.comp (continuous_faceInclusion K σ))).isClosed

/-- The carrier is contained in every finite vertex set whose closed simplex contains the point. -/
theorem carrier_minimal (K : AbstractSimplicialComplex ι) (x : Realization K) {σ : Finset ι}
    (hx : x.val ∈ convexHull ℝ (σ.image (fun v => Finsupp.single v (1 : ℝ)) : Set (ι →₀ ℝ))) :
    (carrier K x).val ⊆ σ :=
  by
    rw [carrier_val]
    exact StandardSimplex.support_subset ⟨x.val, hx⟩

/-- The standard coordinate vector of every vertex belongs to the geometric realization. -/
theorem single_mem_standardGeometricComplex_space (K : AbstractSimplicialComplex ι) (v : ι) :
    Finsupp.single v 1 ∈ (standardGeometricComplex K).space := by
  apply Geometry.SimplicialComplex.vertices_subset_space
  rw [Geometry.SimplicialComplex.mem_vertices]
  simpa using image_single_mem_standardGeometricComplex_faces (K.singleton_mem v)

/-- The canonical point of the geometric realization corresponding to a vertex. -/
noncomputable def vertex (K : AbstractSimplicialComplex ι) (v : ι) : Realization K :=
  ⟨Finsupp.single v 1, single_mem_standardGeometricComplex_space K v⟩

/-- The underlying finitely supported function of a realization vertex is its coordinate vector. -/
@[simp]
theorem vertex_val (K : AbstractSimplicialComplex ι) (v : ι) :
    (vertex K v : ι →₀ ℝ) = Finsupp.single v 1 :=
  (rfl)

/-- The barycentric support of a realization vertex is its singleton vertex set. -/
-- Simplify the support before vertex_val rewrites the vertex's coordinates.
@[simp↓]
theorem support_vertex (K : AbstractSimplicialComplex ι) (v : ι) :
    (vertex K v : ι →₀ ℝ).support = {v} := by
  rw [vertex_val, Finsupp.support_single _ one_ne_zero]

/-- A realization point is a vertex exactly when its coordinate at that vertex is one. -/
@[simp]
theorem Realization.eq_vertex_iff (K : AbstractSimplicialComplex ι) (x : Realization K) (v : ι) :
    x = vertex K v ↔ x.val v = 1 := by
  constructor
  · rintro rfl
    simp
  · intro hv
    have hsum := Finsupp.add_sum_erase' x.val v (fun _ r => r) (fun _ => rfl)
    rw [Realization.sum_eq_one, hv] at hsum
    have he : (x.val.erase v).sum (fun _ r => r) = 0 := by linarith
    have hzero : ∀ w ∈ (x.val.erase v).support, (x.val.erase v) w = 0 := by
      apply (Finset.sum_eq_zero_iff_of_nonneg ?_).mp he
      intro w _
      by_cases h : w = v
      · simp [h]
      · simpa [Finsupp.erase_ne h] using Realization.nonneg K x w
    apply Subtype.ext
    rw [vertex_val, Finsupp.eq_single_iff]
    refine ⟨?_, hv⟩
    intro w hw
    by_contra h
    have hw' : w ∈ (x.val.erase v).support := by
      simp only [Finsupp.support_erase, Finset.mem_erase]
      exact ⟨by simpa only [Finset.mem_singleton] using h, hw⟩
    exact (Finsupp.mem_support_iff.mp hw') (hzero w hw')

/-- A realization point supported on a singleton is the corresponding vertex. -/
theorem Realization.eq_vertex_of_support_eq (K : AbstractSimplicialComplex ι)
    (x : Realization K) {v : ι} (h : x.val.support = {v}) : x = vertex K v := by
  apply Subtype.ext
  rw [vertex_val]
  let w : Convexity.StdSimplex ℝ ι :=
    ⟨x.val, Realization.nonneg K x, Realization.sum_eq_one K x⟩
  exact congrArg Convexity.StdSimplex.weights
    ((Convexity.StdSimplex.support_weights_eq_singleton (w := w)).mp h)

/-- Distinct vertices give distinct points in the geometric realization. -/
theorem vertex_injective (K : AbstractSimplicialComplex ι) :
    Function.Injective (vertex K) := by
  intro v w h
  have hvw : Finsupp.single v (1 : ℝ) = Finsupp.single w 1 := congrArg Subtype.val h
  classical
  exact Finsupp.single_left_injective (M := ℝ) one_ne_zero hvw

/-- The canonical map from vertices to the realization. -/
noncomputable def vertexEmbedding (K : AbstractSimplicialComplex ι) : ι ↪ Realization K :=
  ⟨vertex K, vertex_injective K⟩

/-- The vertex embedding sends a vertex to its canonical point in the realization. -/
@[simp]
theorem vertexEmbedding_apply (K : AbstractSimplicialComplex ι) (v : ι) :
    vertexEmbedding K v = vertex K v := by
  simp [vertexEmbedding]

/-- The vertices exhaust the realization of the bottom abstract simplicial complex. -/
theorem vertex_bot_surjective :
    Function.Surjective (vertex (⊥ : AbstractSimplicialComplex ι)) := by
  classical
  intro x
  obtain ⟨v, hv⟩ := (carrier (⊥ : AbstractSimplicialComplex ι) x).property
  refine ⟨v, Subtype.ext ?_⟩
  have hx := mem_convexHull_carrier (⊥ : AbstractSimplicialComplex ι) x
  have hx' : x.val = Finsupp.single v 1 := by
    simpa only [hv, Finset.image_singleton, Finset.coe_singleton, convexHull_singleton,
      mem_singleton_iff] using hx
  rw [vertex_val]
  exact hx'.symm

/-- The weak topology on the realization of the bottom abstract simplicial complex is discrete. -/
instance realizationBotDiscreteTopology :
    DiscreteTopology (Realization (⊥ : AbstractSimplicialComplex ι)) := by
  classical
  rw [discreteTopology_iff_forall_isOpen]
  intro s
  rw [isOpen_iSup_iff]
  intro σ
  rw [isOpen_coinduced]
  obtain ⟨v, hv⟩ := σ.property
  have : Subsingleton (StandardSimplex σ.val) := by
    constructor
    intro x y
    apply Subtype.ext
    have hx : x.val = Finsupp.single v 1 := by
      simpa only [hv, Finset.image_singleton, Finset.coe_singleton, convexHull_singleton,
        mem_singleton_iff] using x.property
    have hy : y.val = Finsupp.single v 1 := by
      simpa only [hv, Finset.image_singleton, Finset.coe_singleton, convexHull_singleton,
        mem_singleton_iff] using y.property
    exact hx.trans hy.symm
  exact isOpen_discrete _

private noncomputable def vertexEquivBot :
    ι ≃ Realization (⊥ : AbstractSimplicialComplex ι) :=
  Equiv.ofBijective (vertex (⊥ : AbstractSimplicialComplex ι))
    ⟨vertex_injective _, vertex_bot_surjective⟩

/-- The realization of the bottom abstract simplicial complex is canonically homeomorphic to its
vertex type equipped with a discrete topology. -/
noncomputable def realizationBotHomeomorph [TopologicalSpace ι] [DiscreteTopology ι] :
    Realization (⊥ : AbstractSimplicialComplex ι) ≃ₜ ι :=
  (Homeomorph.ofDiscrete vertexEquivBot).symm

/-- Under the canonical homeomorphism for the bottom complex, the inverse sends a vertex to its
standard barycentric point. -/
@[simp]
theorem realizationBotHomeomorph_symm_apply [TopologicalSpace ι] [DiscreteTopology ι] (v : ι) :
    (realizationBotHomeomorph (ι := ι)).symm v =
      vertex (⊥ : AbstractSimplicialComplex ι) v :=
  by
    rw [realizationBotHomeomorph, Homeomorph.symm_symm]
    calc
      (Homeomorph.ofDiscrete vertexEquivBot) v = vertexEquivBot v := rfl
      _ = vertex (⊥ : AbstractSimplicialComplex ι) v :=
        Equiv.ofBijective_apply _ ⟨vertex_injective _, vertex_bot_surjective⟩ v

/-- The canonical homeomorphism sends the barycentric point of a vertex back to that vertex. -/
@[simp]
theorem realizationBotHomeomorph_apply_vertex [TopologicalSpace ι] [DiscreteTopology ι] (v : ι) :
    realizationBotHomeomorph (vertex (⊥ : AbstractSimplicialComplex ι) v) = v := by
  rw [← realizationBotHomeomorph_symm_apply]
  exact Homeomorph.apply_symm_apply _ _

/-- Inclusion of abstract complexes induces inclusion of their standard polyhedra. -/
theorem standardGeometricComplex_space_mono {K L : AbstractSimplicialComplex ι} (hKL : K ≤ L) :
    (standardGeometricComplex K).space ⊆ (standardGeometricComplex L).space := by
  intro x hx
  rw [mem_realization_iff] at hx ⊢
  obtain ⟨σ, hσ, hx⟩ := hx
  exact ⟨σ, hKL hσ, hx⟩

/-- The continuous map of realizations induced by an inclusion of abstract complexes. -/
noncomputable def realizationMap {K L : AbstractSimplicialComplex ι} (hKL : K ≤ L) :
    Realization K → Realization L :=
  Set.inclusion (standardGeometricComplex_space_mono hKL)

/-- An induced map of realizations does not change the underlying barycentric coordinates. -/
@[simp]
theorem realizationMap_val {K L : AbstractSimplicialComplex ι} (hKL : K ≤ L) (x : Realization K) :
    (realizationMap hKL x : ι →₀ ℝ) = x := by
  exact Set.coe_inclusion (standardGeometricComplex_space_mono hKL) x

/-- The map of realizations induced by an inclusion is injective. -/
theorem realizationMap_injective {K L : AbstractSimplicialComplex ι} (hKL : K ≤ L) :
    Function.Injective (realizationMap hKL) :=
  Set.inclusion_injective (standardGeometricComplex_space_mono hKL)

/-- An inclusion map restricted to a face is the corresponding face inclusion in the larger
complex. -/
@[simp]
theorem realizationMap_comp_faceInclusion {K L : AbstractSimplicialComplex ι} (hKL : K ≤ L)
    (σ : Face K) :
    realizationMap hKL ∘ faceInclusion K σ = faceInclusion L ⟨σ.val, hKL σ.property⟩ := by
  funext x
  exact Subtype.ext rfl

/-- The map of realizations induced by an inclusion is continuous. -/
theorem continuous_realizationMap {K L : AbstractSimplicialComplex ι} (hKL : K ≤ L) :
    Continuous (realizationMap hKL) := by
  apply continuous_iff_faceInclusion.2
  intro σ
  rw [realizationMap_comp_faceInclusion]
  exact continuous_faceInclusion L ⟨σ.val, hKL σ.property⟩

/-- The map induced by the reflexive inclusion is the identity. -/
@[simp]
theorem realizationMap_refl (K : AbstractSimplicialComplex ι) :
    realizationMap (le_refl K) = id :=
  Set.inclusion_eq_id (standardGeometricComplex_space_mono (le_refl K))

/-- Maps induced by inclusions compose according to transitivity of inclusion. -/
theorem realizationMap_trans {K L M : AbstractSimplicialComplex ι} (hKL : K ≤ L) (hLM : L ≤ M) :
    realizationMap (hKL.trans hLM) = realizationMap hLM ∘ realizationMap hKL := by
  exact (Set.inclusion_comp_inclusion (standardGeometricComplex_space_mono hKL)
    (standardGeometricComplex_space_mono hLM)).symm

namespace RealizationCell

variable {K : AbstractSimplicialComplex ι} {n : ℕ}

/-- The barycentre of a cell, as a point of the realization. -/
def barycenter (c : RealizationCell K n) : Realization K :=
  ⟨faceBarycenter K c.val, mem_realization_iff.2 ⟨_, c.val.property, faceBarycenter_mem K c.val⟩⟩

/-- The barycentre of a cell is the barycentre of its face, in standard coordinates. -/
theorem val_barycenter (c : RealizationCell K n) :
    (c.barycenter : ι →₀ ℝ) = faceBarycenter K c.val :=
  (rfl)

/-- The barycentre of a cell lies in its open simplex. -/
@[simp]
theorem support_barycenter (c : RealizationCell K n) : c.barycenter.val.support = c.val.val :=
  support_faceBarycenter K c.val

/-- The barycentre of an `n`-cell has coordinate `1 / (n + 1)` at each vertex of the cell and
vanishes elsewhere. -/
theorem barycenter_apply (c : RealizationCell K n) (v : ι) :
    c.barycenter.val v = if v ∈ c.val.val then ((n : ℝ) + 1)⁻¹ else 0 := by
  simp [val_barycenter, c.property]

variable [LinearOrder ι]

/-- Every barycentric coordinate of the barycentre of an `n`-cell at one of its vertices is
`1 / (n + 1)`. -/
@[simp]
theorem barycenter_apply_vertexEmbedding (c : RealizationCell K n) (i : Fin (n + 1)) :
    c.barycenter.val (c.vertexEmbedding i) = ((n : ℝ) + 1)⁻¹ := by
  simp [barycenter_apply]

/-- The coordinates of a point supported on the vertices of `c`, summed over those vertices, give
`1`. -/
theorem sum_apply_vertexEmbedding_eq_one (c : RealizationCell K n) {y : Realization K}
    (hy : y.val.support ⊆ c.val.val) : ∑ j, y.val (c.vertexEmbedding j) = 1 := by
  rw [← Realization.sum_eq_one_of_support_subset K y hy, ← c.image_vertexEmbedding]
  convert (Finset.sum_image fun _ _ _ _ h ↦ c.vertexEmbedding.injective h).symm

end RealizationCell

end AbstractSimplicialComplex
