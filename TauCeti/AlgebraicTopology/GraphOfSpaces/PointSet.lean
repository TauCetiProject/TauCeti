/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.GraphOfSpaces.TotalSpace
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Compactness.Compact

/-!
# Point-set topology of the total space of a graph of spaces

The total space of a graph of spaces carries the quotient topology of the disjoint union of the
vertex spaces and the dart cylinders, so a set is open or closed exactly when its traces on all
the pieces are. We use this to describe how the pieces sit inside the total space.

* `TauCeti.GraphOfSpaces.isClosedEmbedding_vertexIncl`: every vertex space is a closed subspace.
  More generally a set of vertex points is closed as soon as its traces on the vertex spaces are,
  so the union of all vertex spaces is closed.
* `TauCeti.GraphOfSpaces.isOpenEmbedding_openCylinder`: each dart cylinder with its two ends
  removed is an open subspace. Its image is disjoint from every vertex space and from the open
  cylinders of all darts other than the dart and its reverse, while the two darts of a geometric
  edge have the same open cylinder.
* `TauCeti.GraphOfSpaces.thickening`: the thickening of width `ε` of a set of vertex points
  extends it into the attached cylinders. For width `0 < ε ≤ 1` it is open when the set has open
  traces on the vertex spaces, and thickenings of width at most one half of disjoint sets are
  disjoint.
* The total space is `T₁` when all pieces are, Hausdorff when all pieces are, and compact over a
  finite graph when all pieces are compact. For Hausdorff pieces, two vertex points are separated
  by thickenings of disjoint open sets of the vertex spaces, and an interior point of a cylinder is
  separated from the vertex spaces by a band of the cylinder around it.

These are the basic facts behind the open cover of the total space by thickened vertex spaces and
open cylinders, which is used to compute its fundamental group.
-/

public section

open Set Topology unitInterval

namespace TauCeti.GraphOfSpaces

universe u v w x

variable {Γ : SerreGraph.{u, v}} (X : GraphOfSpaces.{u, v, w, x} Γ)

namespace TotalSpace

variable {X}

/-- A set in the total space is open exactly when its traces on the vertex spaces and on the
dart cylinders are open. -/
theorem isOpen_iff {S : Set X.TotalSpace} :
    IsOpen S ↔ (∀ a, IsOpen (X.vertexIncl a ⁻¹' S)) ∧ ∀ e, IsOpen (X.cylinder e ⁻¹' S) := by
  rw [← (isQuotientMap_quotientMap X).isOpen_preimage, isOpen_sum_iff, isOpen_sigma_iff,
    isOpen_sigma_iff]
  simp only [preimage, mem_ofPred_eq, quotientMap_inl, quotientMap_inr]

/-- A set in the total space is closed exactly when its traces on the vertex spaces and on the
dart cylinders are closed. -/
theorem isClosed_iff {S : Set X.TotalSpace} :
    IsClosed S ↔ (∀ a, IsClosed (X.vertexIncl a ⁻¹' S)) ∧ ∀ e, IsClosed (X.cylinder e ⁻¹' S) := by
  rw [← (isQuotientMap_quotientMap X).isClosed_preimage, isClosed_sum_iff, isClosed_sigma_iff,
    isClosed_sigma_iff]
  simp only [preimage, mem_ofPred_eq, quotientMap_inl, quotientMap_inr]

end TotalSpace

/-! ### Vertex spaces -/

/-- Distinct points of a vertex space stay distinct in the total space. -/
theorem vertexIncl_injective (a : Γ.V) : Function.Injective (X.vertexIncl a) :=
  fun _ _ h => sigma_mk_injective (X.vertexIncl_eq_vertexIncl_iff.mp h)

/-- The vertex spaces of distinct vertices have disjoint images. -/
theorem disjoint_range_vertexIncl {a b : Γ.V} (h : a ≠ b) :
    Disjoint (range (X.vertexIncl a)) (range (X.vertexIncl b)) :=
  disjoint_range_iff.mpr fun _ _ hpq =>
    h (congrArg Sigma.fst (X.vertexIncl_eq_vertexIncl_iff.mp hpq))

/-- A set of points of one vertex space has empty trace on every other vertex space. -/
theorem preimage_vertexIncl_image_vertexIncl_of_ne {a b : Γ.V} (h : a ≠ b)
    (s : Set (X.vertexSpace a)) : X.vertexIncl b ⁻¹' (X.vertexIncl a '' s) = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun q hq => by
    obtain ⟨p, -, hpq⟩ := hq
    exact (X.disjoint_range_vertexIncl h).ne_of_mem ⟨p, rfl⟩ ⟨q, rfl⟩ hpq

/-- Every vertex space lies in the union of all vertex spaces. -/
theorem preimage_vertexIncl_iUnion_range_vertexIncl (a : Γ.V) :
    X.vertexIncl a ⁻¹' ⋃ b, range (X.vertexIncl b) = univ :=
  eq_univ_of_forall fun p => mem_preimage.mpr (mem_iUnion_of_mem a (mem_range_self p))

/-- A point of a dart cylinder lies in a vertex space exactly when it is one of the two ends. -/
theorem cylinder_mem_iUnion_range_vertexIncl_iff (e : Γ.E) (p : X.edgeSpace (Γ.toGeomEdge e))
    (t : I) : X.cylinder e (p, t) ∈ ⋃ a, range (X.vertexIncl a) ↔ t = 0 ∨ t = 1 := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨a, q, hq⟩ := mem_iUnion.mp h
    exact ((X.cylinder_eq_vertexIncl_iff e p t a q).mp hq.symm).imp And.left And.left
  · rintro (rfl | rfl)
    · exact mem_iUnion.mpr ⟨_, _, (X.cylinder_zero e p).symm⟩
    · exact mem_iUnion.mpr ⟨_, _, (X.cylinder_one e p).symm⟩

/-- A point of a dart cylinder lies in a set of vertex points exactly when it is an end of the
cylinder whose attached vertex point lies in that set. -/
theorem cylinder_mem_iff_of_subset_iUnion_range_vertexIncl {S : Set X.TotalSpace}
    (hS : S ⊆ ⋃ a, range (X.vertexIncl a)) (e : Γ.E) (p : X.edgeSpace (Γ.toGeomEdge e)) (t : I) :
    X.cylinder e (p, t) ∈ S ↔
      t = 0 ∧ X.vertexIncl (Γ.src e) (X.α e p) ∈ S ∨
        t = 1 ∧ X.vertexIncl (Γ.tgt e) (X.ω e p) ∈ S := by
  refine ⟨fun h => ?_, ?_⟩
  · rcases (X.cylinder_mem_iUnion_range_vertexIncl_iff e p t).mp (hS h) with rfl | rfl
    · exact Or.inl ⟨rfl, by rwa [← X.cylinder_zero]⟩
    · exact Or.inr ⟨rfl, by rwa [← X.cylinder_one]⟩
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · rwa [X.cylinder_zero]
    · rwa [X.cylinder_one]

/-- A set of vertex points is closed exactly when its trace on every vertex space is closed. -/
theorem isClosed_iff_of_subset_iUnion_range_vertexIncl {S : Set X.TotalSpace}
    (hS : S ⊆ ⋃ a, range (X.vertexIncl a)) :
    IsClosed S ↔ ∀ a, IsClosed (X.vertexIncl a ⁻¹' S) := by
  refine ⟨fun h a => h.preimage (X.vertexIncl a).continuous,
    fun h => TotalSpace.isClosed_iff.mpr ⟨h, fun e => ?_⟩⟩
  have hS' : X.cylinder e ⁻¹' S =
      {q | q.2 = 0 ∧ q.1 ∈ X.α e ⁻¹' (X.vertexIncl (Γ.src e) ⁻¹' S)} ∪
        {q | q.2 = 1 ∧ q.1 ∈ X.ω e ⁻¹' (X.vertexIncl (Γ.tgt e) ⁻¹' S)} := by
    ext ⟨p, t⟩
    exact X.cylinder_mem_iff_of_subset_iUnion_range_vertexIncl hS e p t
  rw [hS']
  exact ((isClosed_eq continuous_snd continuous_const).inter
      ((h _).preimage ((X.α e).continuous.comp continuous_fst))).union
    ((isClosed_eq continuous_snd continuous_const).inter
      ((h _).preimage ((X.ω e).continuous.comp continuous_fst)))

/-- The union of all vertex spaces is a closed subset of the total space. -/
theorem isClosed_iUnion_range_vertexIncl : IsClosed (⋃ a, range (X.vertexIncl a)) := by
  refine (X.isClosed_iff_of_subset_iUnion_range_vertexIncl subset_rfl).mpr fun a => ?_
  rw [preimage_vertexIncl_iUnion_range_vertexIncl]
  exact isClosed_univ

/-- The image of a closed set of a vertex space is closed in the total space. -/
theorem isClosedMap_vertexIncl (a : Γ.V) : IsClosedMap (X.vertexIncl a) := by
  intro s hs
  refine (X.isClosed_iff_of_subset_iUnion_range_vertexIncl
    ((image_subset_range _ _).trans (subset_iUnion_of_subset a subset_rfl))).mpr fun b => ?_
  rcases eq_or_ne a b with rfl | hab
  · rwa [(X.vertexIncl_injective a).preimage_image]
  · rw [X.preimage_vertexIncl_image_vertexIncl_of_ne hab]
    exact isClosed_empty

/-- Every vertex space is a closed subspace of the total space. -/
theorem isClosedEmbedding_vertexIncl (a : Γ.V) : IsClosedEmbedding (X.vertexIncl a) :=
  .of_continuous_injective_isClosedMap (X.vertexIncl a).continuous (X.vertexIncl_injective a)
    (X.isClosedMap_vertexIncl a)

/-! ### Open cylinders -/

/-- The open cylinder of a dart: its cylinder with the two ends removed. -/
def openCylinder (e : Γ.E) : C(X.edgeSpace (Γ.toGeomEdge e) × Ioo (0 : I) 1, X.TotalSpace) :=
  (X.cylinder e).comp ((ContinuousMap.id _).prodMap ⟨Subtype.val, continuous_subtypeVal⟩)

@[simp] theorem openCylinder_apply (e : Γ.E) (q : X.edgeSpace (Γ.toGeomEdge e) × Ioo (0 : I) 1) :
    X.openCylinder e q = X.cylinder e (q.1, q.2) := (rfl)

/-- Distinct points of an open cylinder stay distinct in the total space. -/
theorem openCylinder_injective (e : Γ.E) : Function.Injective (X.openCylinder e) := by
  rintro ⟨p, s⟩ ⟨q, t⟩ h
  have := (X.cylinder_eq_cylinder_iff_of_ne_endpoints s.property.1.ne' s.property.2.ne).mp h
  simp only [Prod.mk.injEq] at this
  exact Prod.ext this.1 (Subtype.ext this.2)

/-- An open cylinder does not meet any vertex space. -/
theorem disjoint_range_vertexIncl_range_openCylinder (a : Γ.V) (e : Γ.E) :
    Disjoint (range (X.vertexIncl a)) (range (X.openCylinder e)) := by
  refine disjoint_range_iff.mpr fun p q h => ?_
  rw [openCylinder_apply, eq_comm, X.cylinder_eq_vertexIncl_iff] at h
  rcases h with ⟨h, -⟩ | ⟨h, -⟩
  · exact q.2.property.1.ne' h
  · exact q.2.property.2.ne h

/-- The open cylinders of darts of distinct geometric edges are disjoint. -/
theorem disjoint_range_openCylinder {e f : Γ.E} (h : Γ.toGeomEdge e ≠ Γ.toGeomEdge f) :
    Disjoint (range (X.openCylinder e)) (range (X.openCylinder f)) := by
  refine disjoint_range_iff.mpr fun p q hpq => h ?_
  rw [openCylinder_apply, openCylinder_apply, X.cylinder_eq_cylinder_iff_of_interior
    p.2.property.1.ne' p.2.property.2.ne] at hpq
  rcases hpq with hpq | hpq
  · exact congrArg (fun z => Γ.toGeomEdge z.1) hpq
  · exact (Γ.toGeomEdge_rev e).symm.trans (congrArg (fun z => Γ.toGeomEdge z.1) hpq)

private theorem range_openCylinder_rev_subset (e : Γ.E) :
    range (X.openCylinder (Γ.rev e)) ⊆ range (X.openCylinder e) := by
  rintro _ ⟨⟨p, t, ht⟩, rfl⟩
  refine ⟨((X.edgeCast e).symm p, ⟨σ t, ?_⟩), ?_⟩
  · exact ⟨by simpa using symm_lt_symm.mpr ht.2, by simpa using symm_lt_symm.mpr ht.1⟩
  · rw [openCylinder_apply, openCylinder_apply, ← X.cylinder_rev e, Homeomorph.apply_symm_apply,
      symm_symm]

/-- The two darts of a geometric edge have the same open cylinder. -/
@[simp] theorem range_openCylinder_rev (e : Γ.E) :
    range (X.openCylinder (Γ.rev e)) = range (X.openCylinder e) := by
  refine (X.range_openCylinder_rev_subset e).antisymm ?_
  have := X.range_openCylinder_rev_subset (Γ.rev e)
  rwa [Γ.rev_rev] at this

/-- The range of an open cylinder depends only on the geometric edge. -/
theorem range_openCylinder_eq_of_toGeomEdge_eq {e f : Γ.E}
    (h : Γ.toGeomEdge e = Γ.toGeomEdge f) :
    range (X.openCylinder e) = range (X.openCylinder f) := by
  rcases Γ.toGeomEdge_eq_toGeomEdge_iff.mp h with rfl | rfl
  · rfl
  · exact (X.range_openCylinder_rev e).symm

/-- The open cylinder of the chosen dart of the geometric edge of `e` is that of `e`. -/
theorem range_openCylinder_out (e : Γ.E) :
    range (X.openCylinder (SerreGraph.GeomEdge.out Γ (Γ.toGeomEdge e))) =
      range (X.openCylinder e) :=
  X.range_openCylinder_eq_of_toGeomEdge_eq (Γ.toGeomEdge_out _)

/-- The points of the disjoint union of the pieces lying over a set of points of an open
cylinder: their representatives in the cylinder of the dart and in that of its reverse. -/
private theorem preimage_quotientMap_image_openCylinder (e : Γ.E)
    (U : Set (X.edgeSpace (Γ.toGeomEdge e) × Ioo (0 : I) 1)) :
    TotalSpace.quotientMap X ⁻¹' (X.openCylinder e '' U) =
      Sum.inr '' ((fun q => (⟨e, q.1, q.2⟩ : Σ d, X.edgeSpace (Γ.toGeomEdge d) × I)) '' U ∪
        (fun q => (⟨Γ.rev e, X.edgeCast e q.1, σ q.2⟩ :
          Σ d, X.edgeSpace (Γ.toGeomEdge d) × I)) '' U) := by
  ext (⟨a, p⟩ | ⟨f, r⟩)
  · simp only [mem_preimage, TotalSpace.quotientMap_inl, mem_image, reduceCtorEq, and_false,
      exists_false, iff_false, not_exists, not_and]
    intro q _ hq
    exact (X.disjoint_range_vertexIncl_range_openCylinder a e).ne_of_mem ⟨p, rfl⟩ ⟨q, rfl⟩
      hq.symm
  · simp only [mem_preimage, TotalSpace.quotientMap_inr, mem_image, Sum.inr.injEq,
      exists_eq_right, mem_union]
    refine ⟨fun ⟨q, hq, h⟩ => ?_, ?_⟩
    · rw [openCylinder_apply, X.cylinder_eq_cylinder_iff_of_interior
        q.2.property.1.ne' q.2.property.2.ne] at h
      exact h.imp (fun h => ⟨q, hq, h⟩) (fun h => ⟨q, hq, h⟩)
    · rintro (⟨q, hq, h⟩ | ⟨q, hq, h⟩)
      · cases h
        exact ⟨q, hq, rfl⟩
      · cases h
        exact ⟨q, hq, (X.cylinder_rev e q.1 q.2).symm⟩

/-- The image of an open set of an open cylinder is open in the total space. -/
theorem isOpenMap_openCylinder (e : Γ.E) : IsOpenMap (X.openCylinder e) := by
  intro U hU
  rw [← (TotalSpace.isQuotientMap_quotientMap X).isOpen_preimage,
    X.preimage_quotientMap_image_openCylinder e U]
  have hval : IsOpenMap (Prod.map id Subtype.val :
      X.edgeSpace (Γ.toGeomEdge e) × Ioo (0 : I) 1 → X.edgeSpace (Γ.toGeomEdge e) × I) :=
    IsOpenMap.id.prodMap isOpen_Ioo.isOpenMap_subtypeVal
  refine isOpenMap_inr _ (IsOpen.union ?_ ?_)
  · exact (isOpenMap_sigmaMk.comp hval) U hU
  · exact (isOpenMap_sigmaMk.comp
      (((X.edgeCast e).prodCongr symmHomeomorph).isOpenMap.comp hval)) U hU

/-- Every open cylinder is an open subspace of the total space. -/
theorem isOpenEmbedding_openCylinder (e : Γ.E) : IsOpenEmbedding (X.openCylinder e) :=
  .of_continuous_injective_isOpenMap (X.openCylinder e).continuous (X.openCylinder_injective e)
    (X.isOpenMap_openCylinder e)

/-- Every point of the total space lies in a vertex space or in an open cylinder. -/
theorem mem_iUnion_range_vertexIncl_or_exists_mem_range_openCylinder (z : X.TotalSpace) :
    z ∈ ⋃ a, range (X.vertexIncl a) ∨ ∃ e, z ∈ range (X.openCylinder e) := by
  induction z using TotalSpace.ind with
  | vertex a p => exact Or.inl (mem_iUnion_of_mem a (mem_range_self p))
  | edge e q =>
    obtain ⟨p, t⟩ := q
    by_cases h₀ : t = 0
    · exact Or.inl ((X.cylinder_mem_iUnion_range_vertexIncl_iff e p t).mpr (Or.inl h₀))
    by_cases h₁ : t = 1
    · exact Or.inl ((X.cylinder_mem_iUnion_range_vertexIncl_iff e p t).mpr (Or.inr h₁))
    exact Or.inr ⟨e, (p, ⟨t, unitInterval.pos_iff_ne_zero.mpr h₀,
      unitInterval.lt_one_iff_ne_one.mpr h₁⟩), rfl⟩

/-! ### Thickenings -/

/-- The thickening of width `ε` of a set `S` of points of the total space: `S` together with the
points at parameter less than `ε` of every dart cylinder whose end at zero lies in `S`. For a set
of vertex points and `0 < ε ≤ 1` this thickens `S` into the attached cylinders from both ends
(`TauCeti.GraphOfSpaces.cylinder_mem_thickening_iff`). -/
def thickening (ε : ℝ) (S : Set X.TotalSpace) : Set X.TotalSpace :=
  S ∪ ⋃ e, X.cylinder e '' {q | (q.2 : ℝ) < ε ∧ X.cylinder e (q.1, 0) ∈ S}

/-- A point lies in the thickening of width `ε` of `S` exactly when it lies in `S` or is the point
at a parameter less than `ε` of a dart cylinder whose end at zero lies in `S`. -/
theorem mem_thickening_iff {ε : ℝ} {S : Set X.TotalSpace} {z : X.TotalSpace} :
    z ∈ X.thickening ε S ↔
      z ∈ S ∨ ∃ e q, (q.2 : ℝ) < ε ∧ X.cylinder e (q.1, 0) ∈ S ∧ X.cylinder e q = z := by
  simp only [thickening, mem_union, mem_iUnion, mem_image, mem_ofPred_eq, and_assoc]

/-- A set lies in each of its thickenings. -/
theorem self_subset_thickening (ε : ℝ) (S : Set X.TotalSpace) : S ⊆ X.thickening ε S :=
  subset_union_left

/-- A thickening of nonpositive width is the set itself. -/
theorem thickening_eq_self_of_nonpos {ε : ℝ} (hε : ε ≤ 0) (S : Set X.TotalSpace) :
    X.thickening ε S = S :=
  union_eq_left.mpr (iUnion_subset fun _ => by
    rintro _ ⟨q, ⟨hq, -⟩, rfl⟩
    exact absurd hq (not_lt.mpr (hε.trans (unitInterval.nonneg q.2))))

/-- A vertex point lies in a thickening of width at most one exactly when it lies in the set. -/
theorem vertexIncl_mem_thickening_iff {ε : ℝ} (hε : ε ≤ 1) {S : Set X.TotalSpace} (a : Γ.V)
    (p : X.vertexSpace a) : X.vertexIncl a p ∈ X.thickening ε S ↔ X.vertexIncl a p ∈ S := by
  refine ⟨fun h => ?_, fun h => X.self_subset_thickening ε S h⟩
  rcases h with h | h
  · exact h
  obtain ⟨e, ⟨q, t⟩, ⟨ht, hq⟩, hz⟩ := mem_iUnion.mp h
  rcases (X.cylinder_eq_vertexIncl_iff e q t a p).mp hz with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · rwa [← hz]
  · simp only [Icc.coe_one] at ht
    linarith

/-- A point of a dart cylinder lies in the thickening of width `0 < ε ≤ 1` of a set of vertex
points exactly when it is within `ε` of an end of the cylinder lying in that set. -/
theorem cylinder_mem_thickening_iff {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) {S : Set X.TotalSpace}
    (hS : S ⊆ ⋃ a, range (X.vertexIncl a)) (e : Γ.E) (p : X.edgeSpace (Γ.toGeomEdge e))
    (t : I) :
    X.cylinder e (p, t) ∈ X.thickening ε S ↔
      (t : ℝ) < ε ∧ X.cylinder e (p, 0) ∈ S ∨ 1 - (t : ℝ) < ε ∧ X.cylinder e (p, 1) ∈ S := by
  have hS' (h : X.cylinder e (p, t) ∈ S) :
      (t : ℝ) < ε ∧ X.cylinder e (p, 0) ∈ S ∨ 1 - (t : ℝ) < ε ∧ X.cylinder e (p, 1) ∈ S := by
    rcases (X.cylinder_mem_iUnion_range_vertexIncl_iff e p t).mp (hS h) with rfl | rfl
    · exact Or.inl ⟨by simpa using hε₀, h⟩
    · exact Or.inr ⟨by simpa using hε₀, h⟩
  refine ⟨fun h => ?_, ?_⟩
  · rcases h with h | h
    · exact hS' h
    obtain ⟨f, ⟨q, s⟩, ⟨hs, hq⟩, hz⟩ := mem_iUnion.mp h
    by_cases hs₀ : s = 0
    · subst hs₀
      exact hS' (hz ▸ hq)
    have hs₁ : s ≠ 1 := by
      rintro rfl
      simp only [Icc.coe_one] at hs
      linarith
    rcases (X.cylinder_eq_cylinder_iff_of_interior hs₀ hs₁).mp hz with h' | h'
    · -- the point comes from the cylinder of the same dart
      obtain ⟨⟩ := h'
      exact Or.inl ⟨hs, hq⟩
    · -- the point comes from the cylinder of the reversed dart
      obtain ⟨⟩ := h'
      refine Or.inr ⟨?_, ?_⟩
      · rw [coe_symm_eq]
        linarith
      · rwa [← symm_zero, X.cylinder_rev]
  · rintro (⟨ht, hp⟩ | ⟨ht, hp⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨e, (p, t), ⟨ht, hp⟩, rfl⟩)
    · refine Or.inr (mem_iUnion.mpr ⟨Γ.rev e, (X.edgeCast e p, σ t), ⟨?_, ?_⟩,
        X.cylinder_rev e p t⟩)
      · rwa [coe_symm_eq]
      · rwa [← symm_one, X.cylinder_rev]

/-- The thickening of positive width at most one of a set of vertex points is open when the traces
of the set on the vertex spaces are open. -/
theorem isOpen_thickening {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) {S : Set X.TotalSpace}
    (hS : S ⊆ ⋃ a, range (X.vertexIncl a)) (hSo : ∀ a, IsOpen (X.vertexIncl a ⁻¹' S)) :
    IsOpen (X.thickening ε S) := by
  refine TotalSpace.isOpen_iff.mpr ⟨fun a => ?_, fun e => ?_⟩
  · have hv : X.vertexIncl a ⁻¹' X.thickening ε S = X.vertexIncl a ⁻¹' S := by
      ext p
      exact X.vertexIncl_mem_thickening_iff hε₁ a p
    rw [hv]
    exact hSo a
  · have hc : X.cylinder e ⁻¹' X.thickening ε S =
        {q | (q.2 : ℝ) < ε ∧ q.1 ∈ X.α e ⁻¹' (X.vertexIncl (Γ.src e) ⁻¹' S)} ∪
          {q | 1 - (q.2 : ℝ) < ε ∧ q.1 ∈ X.ω e ⁻¹' (X.vertexIncl (Γ.tgt e) ⁻¹' S)} := by
      ext ⟨p, t⟩
      rw [mem_preimage, X.cylinder_mem_thickening_iff hε₀ hε₁ hS, cylinder_zero, cylinder_one]
      simp only [mem_union, mem_ofPred_eq, mem_preimage]
    have ht : Continuous fun q : X.edgeSpace (Γ.toGeomEdge e) × I => (q.2 : ℝ) :=
      continuous_subtypeVal.comp continuous_snd
    rw [hc]
    exact ((isOpen_lt ht continuous_const).inter
        ((hSo _).preimage ((X.α e).continuous.comp continuous_fst))).union
      ((isOpen_lt (continuous_const.sub ht) continuous_const).inter
        ((hSo _).preimage ((X.ω e).continuous.comp continuous_fst)))

/-- Thickenings of width at most one half of disjoint sets of vertex points are disjoint. -/
theorem disjoint_thickening {ε : ℝ} (hε : ε ≤ 1 / 2) {S T : Set X.TotalSpace}
    (hS : S ⊆ ⋃ a, range (X.vertexIncl a)) (hT : T ⊆ ⋃ a, range (X.vertexIncl a))
    (h : Disjoint S T) : Disjoint (X.thickening ε S) (X.thickening ε T) := by
  rcases le_or_gt ε 0 with hε₀ | hε₀
  · rwa [X.thickening_eq_self_of_nonpos hε₀, X.thickening_eq_self_of_nonpos hε₀]
  have hε₁ : ε ≤ 1 := by linarith
  refine disjoint_left.mpr fun z hzS hzT => ?_
  induction z using TotalSpace.ind with
  | vertex a p =>
    rw [X.vertexIncl_mem_thickening_iff hε₁] at hzS hzT
    exact disjoint_left.mp h hzS hzT
  | edge e q =>
    obtain ⟨p, t⟩ := q
    rw [X.cylinder_mem_thickening_iff hε₀ hε₁ hS] at hzS
    rw [X.cylinder_mem_thickening_iff hε₀ hε₁ hT] at hzT
    rcases hzS with ⟨hs, hzS⟩ | ⟨hs, hzS⟩ <;> rcases hzT with ⟨ht, hzT⟩ | ⟨ht, hzT⟩
    · exact disjoint_left.mp h hzS hzT
    · linarith
    · linarith
    · exact disjoint_left.mp h hzS hzT

/-! ### Separation and compactness -/

/-- The trace of an open set of one vertex space on every vertex space is open. -/
theorem isOpen_preimage_vertexIncl_image {a : Γ.V} {s : Set (X.vertexSpace a)}
    (hs : IsOpen s) (b : Γ.V) : IsOpen (X.vertexIncl b ⁻¹' (X.vertexIncl a '' s)) := by
  rcases eq_or_ne a b with rfl | hab
  · rwa [(X.vertexIncl_injective a).preimage_image]
  · rw [X.preimage_vertexIncl_image_vertexIncl_of_ne hab]
    exact isOpen_empty

/-- Distinct points of `T₂` vertex spaces have disjoint open neighbourhoods in the total space:
thickenings of disjoint open sets of the vertex spaces. -/
private theorem exists_separation_vertexIncl [∀ a, T2Space (X.vertexSpace a)] {a b : Γ.V}
    {p : X.vertexSpace a} {q : X.vertexSpace b} (h : X.vertexIncl a p ≠ X.vertexIncl b q) :
    ∃ U V : Set X.TotalSpace, IsOpen U ∧ IsOpen V ∧ X.vertexIncl a p ∈ U ∧
      X.vertexIncl b q ∈ V ∧ Disjoint U V := by
  obtain ⟨A, B, hA, hB, hpA, hqB, hAB⟩ : ∃ (A : Set (X.vertexSpace a))
      (B : Set (X.vertexSpace b)), IsOpen A ∧ IsOpen B ∧ p ∈ A ∧ q ∈ B ∧
        Disjoint (X.vertexIncl a '' A) (X.vertexIncl b '' B) := by
    rcases eq_or_ne a b with rfl | hab
    · obtain ⟨A, B, hA, hB, hpA, hqB, hAB⟩ := t2_separation fun hpq => h (congrArg _ hpq)
      exact ⟨A, B, hA, hB, hpA, hqB, (disjoint_image_iff (X.vertexIncl_injective a)).mpr hAB⟩
    · exact ⟨univ, univ, isOpen_univ, isOpen_univ, mem_univ p, mem_univ q,
        (X.disjoint_range_vertexIncl hab).mono (image_subset_range _ _)
          (image_subset_range _ _)⟩
  have hsub (c : Γ.V) (C : Set (X.vertexSpace c)) :
      X.vertexIncl c '' C ⊆ ⋃ a, range (X.vertexIncl a) :=
    (image_subset_range _ _).trans (subset_iUnion_of_subset c subset_rfl)
  exact ⟨_, _, X.isOpen_thickening (by norm_num) (by norm_num) (hsub a A)
      (X.isOpen_preimage_vertexIncl_image hA),
    X.isOpen_thickening (by norm_num) (by norm_num) (hsub b B)
      (X.isOpen_preimage_vertexIncl_image hB),
    X.self_subset_thickening _ _ (mem_image_of_mem _ hpA),
    X.self_subset_thickening _ _ (mem_image_of_mem _ hqB),
    X.disjoint_thickening le_rfl (hsub a A) (hsub b B) hAB⟩

/-- A vertex point and a point of an open cylinder have disjoint open neighbourhoods: a
thickening of all vertex spaces and a band in the open cylinder. -/
private theorem exists_separation_openCylinder {z : X.TotalSpace}
    (hz : z ∈ ⋃ a, range (X.vertexIncl a)) (e : Γ.E)
    (q : X.edgeSpace (Γ.toGeomEdge e) × Ioo (0 : I) 1) :
    ∃ U V : Set X.TotalSpace, IsOpen U ∧ IsOpen V ∧ z ∈ U ∧ X.openCylinder e q ∈ V ∧
      Disjoint U V := by
  obtain ⟨p, t, ht₀, ht₁⟩ := q
  have ht₀' : (0 : ℝ) < t := unitInterval.coe_pos.mpr ht₀
  have ht₁' : (t : ℝ) < 1 := unitInterval.coe_lt_one.mpr ht₁
  set ε : ℝ := min (t : ℝ) (1 - t) / 2 with hε
  have hmin₁ := min_le_left (t : ℝ) (1 - t)
  have hmin₂ := min_le_right (t : ℝ) (1 - t)
  have hε₀ : 0 < ε := half_pos (lt_min ht₀' (by linarith))
  have hε₁ : ε ≤ 1 := by linarith
  have hband : IsOpen {r : X.edgeSpace (Γ.toGeomEdge e) × Ioo (0 : I) 1 |
      ε < (r.2 : ℝ) ∧ ε < 1 - (r.2 : ℝ)} := by
    have hr : Continuous fun r : X.edgeSpace (Γ.toGeomEdge e) × Ioo (0 : I) 1 => (r.2 : ℝ) :=
      continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_snd)
    exact (isOpen_lt continuous_const hr).inter (isOpen_lt continuous_const
      (continuous_const.sub hr))
  refine ⟨X.thickening ε (⋃ a, range (X.vertexIncl a)), _,
    X.isOpen_thickening hε₀ hε₁ subset_rfl fun a => ?_,
    X.isOpenMap_openCylinder e _ hband, X.self_subset_thickening ε _ hz,
    ⟨(p, ⟨t, ht₀, ht₁⟩), ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
  · rw [preimage_vertexIncl_iUnion_range_vertexIncl]
    exact isOpen_univ
  · refine disjoint_right.mpr ?_
    rintro _ ⟨⟨r, s⟩, ⟨hs, hs'⟩, rfl⟩ hmem
    rw [openCylinder_apply, X.cylinder_mem_thickening_iff hε₀ hε₁ subset_rfl] at hmem
    rcases hmem with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith

namespace TotalSpace

variable {X}

/-- The total space of a graph of `T₁` spaces is `T₁`. -/
instance instT1Space [∀ a, T1Space (X.vertexSpace a)] [∀ y, T1Space (X.edgeSpace y)] :
    T1Space X.TotalSpace := by
  refine ⟨fun z => ?_⟩
  rcases X.mem_iUnion_range_vertexIncl_or_exists_mem_range_openCylinder z with h | ⟨e, q, rfl⟩
  · obtain ⟨a, p, rfl⟩ := mem_iUnion.mp h
    rw [← image_singleton]
    exact X.isClosedMap_vertexIncl a _ isClosed_singleton
  have hσ (d : Γ.E) (y : X.edgeSpace (Γ.toGeomEdge d) × I) :
      IsClosed ({⟨d, y⟩} : Set (Σ d, X.edgeSpace (Γ.toGeomEdge d) × I)) := by
    have h : IsClosed (Sigma.mk d '' {y} : Set (Σ d, X.edgeSpace (Γ.toGeomEdge d) × I)) :=
      isClosedMap_sigmaMk _ isClosed_singleton
    rwa [image_singleton] at h
  rw [← image_singleton, ← (isQuotientMap_quotientMap X).isClosed_preimage,
    X.preimage_quotientMap_image_openCylinder e, image_singleton, image_singleton]
  exact isClosedMap_inr _ ((hσ _ _).union (hσ _ _))

/-- The total space of a graph of Hausdorff spaces is Hausdorff. -/
instance instT2Space [∀ a, T2Space (X.vertexSpace a)] [∀ y, T2Space (X.edgeSpace y)] :
    T2Space X.TotalSpace := by
  refine ⟨fun z₁ z₂ hz => ?_⟩
  rcases X.mem_iUnion_range_vertexIncl_or_exists_mem_range_openCylinder z₁ with
    h₁ | ⟨e, q₁, rfl⟩ <;>
    rcases X.mem_iUnion_range_vertexIncl_or_exists_mem_range_openCylinder z₂ with
      h₂ | ⟨f, q₂, rfl⟩
  · obtain ⟨a, p, rfl⟩ := mem_iUnion.mp h₁
    obtain ⟨b, q, rfl⟩ := mem_iUnion.mp h₂
    exact X.exists_separation_vertexIncl hz
  · exact X.exists_separation_openCylinder h₁ f q₂
  · obtain ⟨U, V, hU, hV, h₁, h₂, hUV⟩ := X.exists_separation_openCylinder h₂ e q₁
    exact ⟨V, U, hV, hU, h₂, h₁, hUV.symm⟩
  by_cases hef : Γ.toGeomEdge e = Γ.toGeomEdge f
  · -- both points lie in the open cylinder of `e`, which is a Hausdorff open subspace
    obtain ⟨q₂', hq⟩ : X.openCylinder f q₂ ∈ range (X.openCylinder e) := by
      rw [X.range_openCylinder_eq_of_toGeomEdge_eq hef]
      exact mem_range_self _
    rw [← hq] at hz ⊢
    obtain ⟨U, V, hU, hV, h₁, h₂, hUV⟩ := t2_separation fun h => hz (congrArg _ h)
    exact ⟨_, _, X.isOpenMap_openCylinder e U hU, X.isOpenMap_openCylinder e V hV,
      mem_image_of_mem _ h₁, mem_image_of_mem _ h₂,
      (disjoint_image_iff (X.openCylinder_injective e)).mpr hUV⟩
  · exact ⟨_, _, (X.isOpenEmbedding_openCylinder e).isOpen_range,
      (X.isOpenEmbedding_openCylinder f).isOpen_range, mem_range_self _, mem_range_self _,
      X.disjoint_range_openCylinder hef⟩

/-- The total space of a graph of compact spaces over a finite graph is compact. -/
instance instCompactSpace [Finite Γ.V] [Finite Γ.E] [∀ a, CompactSpace (X.vertexSpace a)]
    [∀ y, CompactSpace (X.edgeSpace y)] : CompactSpace X.TotalSpace :=
  (isQuotientMap_quotientMap X).surjective.compactSpace (isQuotientMap_quotientMap X).continuous

end TotalSpace

end TauCeti.GraphOfSpaces
