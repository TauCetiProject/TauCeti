/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Centroid
public import TauCeti.Geometry.Convex.PolyhedralComplex.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.OpenSimplex
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.Analysis.Normed.Affine.Triangle

import TauCeti.Analysis.Convex.Polyhedron.Facet
import TauCeti.LinearAlgebra.AffineSpace.Transverse

/-!
# Codimension skeleta and local isolation

Cells of ambient codimension at least `k` form a subcomplex. Near a relative interior point of
an exact-codimension cell, the support of this skeleton agrees with that cell. One ball avoids
its relative boundary and every other cell in the skeleton, and meets only cells containing it.
This isolates one wall or joint for studying local crossings or small loops around a joint.
The same ball isolates the center in every complementary affine slice, whose dimension is
the cell codimension. For a joint, the slice contains a small centered triangle with vertices
off the walls. No boundedness or salience is required.

A point of the codimension-`k` skeleton off the codimension-`(k + 1)` skeleton lies in the
relative interior of a cell of exact codimension `k`. The isolation data of a triangle transverse
to a joint, meeting the codimension-two skeleton at one relative interior point of both and
meeting only cells containing the joint, are packaged as `IsJointMeridian`.

Adapted from `Mei/Geometry/Convex/PolyhedralComplex/Strata.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`7f1e4c7714fb020473694755ad8748c8f15d0e7f` (Apache 2.0).
The joint triangle is adapted from `Mei/Geometry/Convex/PolyhedralComplex/Meridian.lean` in the
same repository, commit `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original author: Codex.
-/

public section

namespace TauCeti.FinitePolyhedralComplex

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : TauCeti.Toric.IsIntegralLattice i}

/-- The subcomplex consisting of all cells of ambient codimension at least `k`.
The dimension inequality also gives the empty complex when `k` exceeds the ambient dimension. -/
noncomputable def codimensionGE (C : FinitePolyhedralComplex h) (k : ℕ) :
    FinitePolyhedralComplex h := by
  classical
  have := h.finiteDimensional
  refine
    { cells := C.cells.filter fun P =>
        Module.finrank ℝ (affineSpan ℝ P).direction + k ≤ Module.finrank ℝ V
      nonempty := ?_
      rational := ?_
      face_closed := ?_
      inter_face := ?_ }
  · intro P hP
    exact C.nonempty P (Finset.mem_filter.mp hP).1
  · intro P hP
    exact C.rational P (Finset.mem_filter.mp hP).1
  · intro P hP F hF
    obtain ⟨hPC, hdim⟩ := Finset.mem_filter.mp hP
    refine Finset.mem_filter.mpr ⟨C.face_closed P hPC F hF, ?_⟩
    have hle := Submodule.finrank_mono (AffineSubspace.direction_le
      (affineSpan_mono ℝ hF.isExposed.subset))
    exact (Nat.add_le_add_right hle k).trans hdim
  · intro P hP Q hQ hne
    exact C.inter_face P (Finset.mem_filter.mp hP).1 Q (Finset.mem_filter.mp hQ).1 hne

/-- Membership in the codimension subcomplex is the corresponding dimension inequality. -/
@[simp]
theorem mem_cells_codimensionGE {C : FinitePolyhedralComplex h} {k : ℕ} {P : Set V} :
    P ∈ (C.codimensionGE k).cells ↔ P ∈ C.cells ∧
      Module.finrank ℝ (affineSpan ℝ P).direction + k ≤ Module.finrank ℝ V := by
  classical
  simp [codimensionGE]

/-- The intrinsic frontier of a cell in the codimension-`k` skeleton is in the next skeleton. -/
theorem intrinsicFrontier_subset_support_codimensionGE_succ (C : FinitePolyhedralComplex h)
    {k : ℕ} {P : Set V}
    (hP : P ∈ (C.codimensionGE k).cells) :
    intrinsicFrontier ℝ P ⊆ (C.codimensionGE (k + 1)).support := by
  have := h.finiteDimensional
  obtain ⟨hPC, hdim⟩ := mem_cells_codimensionGE.mp hP
  intro p hp
  obtain ⟨F, hF, hpF, hFdim⟩ := (C.isConvexPolyhedron hPC).exists_facet_of_mem_intrinsicFrontier hp
  have hFC := C.face_closed P hPC F ⟨⟨p, hpF⟩, hF⟩
  rw [direction_affineSpan] at hdim
  exact subset_support (mem_cells_codimensionGE.mpr ⟨hFC, by rw [direction_affineSpan]; omega⟩) hpF

/-- The codimension bound zero retains the entire complex. -/
@[simp]
theorem codimensionGE_zero (C : FinitePolyhedralComplex h) :
    C.codimensionGE 0 = C := by
  have := h.finiteDimensional
  apply FinitePolyhedralComplex.ext
  ext P
  simp [Submodule.finrank_le]

/-- Imposing two lower bounds on codimension imposes their maximum. -/
@[simp]
theorem codimensionGE_codimensionGE (C : FinitePolyhedralComplex h) (k l : ℕ) :
    (C.codimensionGE k).codimensionGE l = C.codimensionGE (max k l) := by
  apply FinitePolyhedralComplex.ext
  ext P
  simp only [mem_cells_codimensionGE, ← Nat.add_max_add_left, max_le_iff, and_assoc]

/-- The skeleton retains every exact-codimension stratum at or above its threshold. -/
@[simp]
theorem cellsOfCodimension_codimensionGE_of_le (C : FinitePolyhedralComplex h) {k l : ℕ}
    (hkl : k ≤ l) : (C.codimensionGE k).cellsOfCodimension l = C.cellsOfCodimension l := by
  ext P
  simp only [mem_cellsOfCodimension, mem_cells_codimensionGE]
  exact ⟨fun hP => ⟨hP.1.1, hP.2⟩, fun ⟨hP, hd⟩ => ⟨⟨hP, by omega⟩, hd⟩⟩

/-- At the threshold the exact-codimension cells of the skeleton are those of the complex. -/
theorem cellsOfCodimension_codimensionGE_self (C : FinitePolyhedralComplex h) (k : ℕ) :
    (C.codimensionGE k).cellsOfCodimension k = C.cellsOfCodimension k :=
  C.cellsOfCodimension_codimensionGE_of_le le_rfl

/-- A skeleton has no cells of exact codimension below its threshold. -/
@[simp]
theorem cellsOfCodimension_codimensionGE_of_lt (C : FinitePolyhedralComplex h) {k l : ℕ}
    (hlk : l < k) : (C.codimensionGE k).cellsOfCodimension l = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro P hP
  obtain ⟨hPk, hPl⟩ := mem_cellsOfCodimension.mp hP
  have hd := (mem_cells_codimensionGE.mp hPk).2
  omega

/-- Every exact-codimension cell belongs to the corresponding codimension subcomplex. -/
theorem cellsOfCodimension_subset_cells_codimensionGE
    (C : FinitePolyhedralComplex h) (k : ℕ) :
    C.cellsOfCodimension k ⊆ (C.codimensionGE k).cells := by
  intro P hP
  obtain ⟨hPC, hdim⟩ := mem_cellsOfCodimension.mp hP
  exact mem_cells_codimensionGE.mpr ⟨hPC, hdim.le⟩

/-- A point of the codimension-`k` skeleton outside the codimension-`(k + 1)` skeleton lies in
the relative interior of a cell of codimension exactly `k`. -/
theorem exists_mem_cellsOfCodimension_mem_intrinsicInterior (C : FinitePolyhedralComplex h)
    {k : ℕ} {q : V} (hq : q ∈ (C.codimensionGE k).support)
    (hq' : q ∉ (C.codimensionGE (k + 1)).support) :
    ∃ P ∈ C.cellsOfCodimension k, q ∈ intrinsicInterior ℝ P := by
  obtain ⟨P, hP, hqP⟩ := mem_support.mp hq
  obtain ⟨hPC, hdim⟩ := mem_cells_codimensionGE.mp hP
  have hlt : Module.finrank ℝ V < Module.finrank ℝ (affineSpan ℝ P).direction + (k + 1) :=
    lt_of_not_ge fun hd => hq' (mem_support.mpr ⟨P, mem_cells_codimensionGE.mpr ⟨hPC, hd⟩, hqP⟩)
  refine ⟨P, mem_cellsOfCodimension.mpr ⟨hPC, by omega⟩, ?_⟩
  rw [← intrinsicClosure_sdiff_intrinsicFrontier]
  exact ⟨subset_intrinsicClosure hqP,
    fun hf => hq' (C.intrinsicFrontier_subset_support_codimensionGE_succ hP hf)⟩

/-- If a set avoids the codimension-three skeleton and its direction is disjoint from a joint's
direction, a nonempty intersection consists of a single point in the joint's relative interior.

Adapted from `Mei/Geometry/Convex/PolyhedralComplex/Filling/Basic.lean`, commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0; Mei contributors, author Codex). -/
theorem exists_mem_intrinsicInterior_inter_eq_singleton_of_disjoint
    (C : FinitePolyhedralComplex h) {T J : Set V} (hJ : J ∈ C.joints)
    (havoid : Disjoint T (C.codimensionGE 3).support)
    (hdisj : Disjoint (affineSpan ℝ J).direction (vectorSpan ℝ T))
    (hmeet : (T ∩ J).Nonempty) : ∃ p ∈ intrinsicInterior ℝ J, T ∩ J = {p} := by
  obtain ⟨p, hpT, hpJ⟩ := hmeet
  have hsub : T ∩ J ⊆ (affineSpan ℝ J : Set V) ∩ (affineSpan ℝ T : Set V) :=
    fun _ hq => ⟨subset_affineSpan ℝ _ hq.2, subset_affineSpan ℝ _ hq.1⟩
  have hsingle := (affineSpan ℝ J).subsingleton_inter_of_disjoint_direction
    (affineSpan ℝ T) (by simpa only [direction_affineSpan] using hdisj)
  refine ⟨p, ?_, (hsingle.anti hsub).eq_singleton_of_mem ⟨hpT, hpJ⟩⟩
  rw [← intrinsicClosure_sdiff_intrinsicFrontier]
  exact ⟨subset_intrinsicClosure hpJ, fun hpF => havoid.notMem_of_mem_left hpT
    (C.intrinsicFrontier_subset_support_codimensionGE_succ
      (C.cellsOfCodimension_subset_cells_codimensionGE 2 hJ) hpF)⟩

/-- Increasing the codimension bound decreases the set of cells. -/
theorem cells_codimensionGE_antitone (C : FinitePolyhedralComplex h) :
    Antitone (fun k => (C.codimensionGE k).cells) := by
  intro k l hkl P hP
  obtain ⟨hPC, hdim⟩ := mem_cells_codimensionGE.mp hP
  exact mem_cells_codimensionGE.mpr
    ⟨hPC, (Nat.add_le_add_left hkl _).trans hdim⟩

/-- Every codimension skeleton is a subcomplex of the original complex. -/
theorem codimensionGE_isSubcomplex (C : FinitePolyhedralComplex h) (k : ℕ) :
    (C.codimensionGE k).IsSubcomplex C :=
  isSubcomplex_iff.mpr fun _ hP => (mem_cells_codimensionGE.mp hP).1

/-- A complex lies in the skeleton precisely if it is a subcomplex and every cell has
at least the prescribed ambient codimension. -/
theorem isSubcomplex_codimensionGE_iff {C D : FinitePolyhedralComplex h} {k : ℕ} :
    D.IsSubcomplex (C.codimensionGE k) ↔ D.IsSubcomplex C ∧ ∀ P ∈ D.cells,
      Module.finrank ℝ (affineSpan ℝ P).direction + k ≤ Module.finrank ℝ V := by
  refine ⟨fun hD => ⟨hD.trans (C.codimensionGE_isSubcomplex k), fun P hP =>
    (mem_cells_codimensionGE.mp (isSubcomplex_iff.mp hD hP)).2⟩, ?_⟩
  rintro ⟨hD, hdim⟩
  exact isSubcomplex_iff.mpr fun P hP => mem_cells_codimensionGE.mpr
    ⟨isSubcomplex_iff.mp hD hP, hdim P hP⟩

/-- Raising the threshold gives a subcomplex of the original skeleton. -/
theorem codimensionGE_isSubcomplex_codimensionGE (C : FinitePolyhedralComplex h) {k l : ℕ}
    (hkl : k ≤ l) : (C.codimensionGE l).IsSubcomplex (C.codimensionGE k) :=
  isSubcomplex_iff.mpr (C.cells_codimensionGE_antitone hkl)

/-- Taking the skeleton preserves subcomplex inclusion. -/
theorem IsSubcomplex.codimensionGE {C D : FinitePolyhedralComplex h} (hCD : C.IsSubcomplex D)
    (k : ℕ) : (C.codimensionGE k).IsSubcomplex (D.codimensionGE k) :=
  isSubcomplex_codimensionGE_iff.mpr ⟨(C.codimensionGE_isSubcomplex k).trans hCD,
    fun _ hP => (mem_cells_codimensionGE.mp hP).2⟩

/-- The support of the skeleton lies in the support of the complex. -/
theorem support_codimensionGE_subset (C : FinitePolyhedralComplex h) (k : ℕ) :
    (C.codimensionGE k).support ⊆ C.support :=
  (C.codimensionGE_isSubcomplex k).isWeakRefinement.support_subset

/-- The supports of the skeleta decrease as the codimension bound increases. -/
theorem support_codimensionGE_antitone (C : FinitePolyhedralComplex h) :
    Antitone (fun k => (C.codimensionGE k).support) :=
  fun _ _ hkl => (C.codimensionGE_isSubcomplex_codimensionGE hkl).isWeakRefinement.support_subset

section JointMeridian

open Set

variable {C : FinitePolyhedralComplex h}

/-- The filled triangle on `a`, `b`, `c` meets the codimension-two skeleton at a point in the
relative interiors of both the triangle and `J`, spans a transverse plane and meets only cells
containing `J`. Either orientation of the triangle is allowed. -/
structure IsJointMeridian (C : FinitePolyhedralComplex h) (J : C.joints) (a b c : V) : Prop where
  /-- The plane of the triangle complements the direction of the joint. -/
  transverse : IsCompl (affineSpan ℝ (J : Set V)).direction (vectorSpan ℝ {a, b, c})
  /-- The intersection is a single point in the relative interiors of the joint and triangle. -/
  inter_skeleton : ∃ p ∈ intrinsicInterior ℝ (J : Set V),
    p ∈ intrinsicInterior ℝ (convexHull ℝ {a, b, c}) ∧
    convexHull ℝ {a, b, c} ∩ (C.codimensionGE 2).support = {p}
  /-- Every cell meeting the triangle contains the joint. -/
  incident : ∀ Q ∈ C.cells, (convexHull ℝ {a, b, c} ∩ Q).Nonempty → (J : Set V) ⊆ Q

/-- An isolating meridian misses the relative frontier of its joint. -/
theorem IsJointMeridian.disjoint_intrinsicFrontier {J : C.joints} {a b c : V}
    (hs : C.IsJointMeridian J a b c) :
    Disjoint (convexHull ℝ {a, b, c}) (intrinsicFrontier ℝ (J : Set V)) := by
  obtain ⟨p, hp, -, he⟩ := hs.inter_skeleton
  have hfront := C.intrinsicFrontier_subset_support_codimensionGE_succ
    (C.cellsOfCodimension_subset_cells_codimensionGE 2 J.property)
  refine disjoint_left.mpr fun x hx hxf => ?_
  have hxs := C.support_codimensionGE_antitone (by decide : 2 ≤ 3) (hfront hxf)
  have hxp := mem_singleton_iff.mp (he ▸ mem_inter hx hxs)
  subst x
  rw [← intrinsicClosure_sdiff_intrinsicInterior] at hxf
  exact hxf.2 hp

/-- An isolating meridian misses every other joint. -/
theorem IsJointMeridian.disjoint_joint_of_ne {J Q : C.joints} {a b c : V}
    (hs : C.IsJointMeridian J a b c) (hne : Q ≠ J) :
    Disjoint (convexHull ℝ {a, b, c}) (Q : Set V) := by
  refine disjoint_left.mpr fun x hx hxQ => hne (Subtype.ext ?_)
  obtain ⟨hJC, hdJ⟩ := mem_cellsOfCodimension.mp J.property
  obtain ⟨hQC, hdQ⟩ := mem_cellsOfCodimension.mp Q.property
  exact (C.eq_of_subset_of_finrank_direction_le hJC hQC
    (hs.incident Q hQC ⟨x, hx, hxQ⟩) (by omega)).symm

/-- Reversing the vertex order preserves the underlying isolating meridian. -/
theorem IsJointMeridian.swap {J : C.joints} {a b c : V} (hs : C.IsJointMeridian J a b c) :
    C.IsJointMeridian J a c b := by
  have he : ({a, c, b} : Set V) = {a, b, c} := by rw [pair_comm c b]
  exact ⟨by simpa only [he] using hs.transverse,
    by simpa only [he] using hs.inter_skeleton, by simpa only [he] using hs.incident⟩

/-- The vertex triple of an isolating meridian is affinely independent. -/
theorem IsJointMeridian.affineIndependent {J : C.joints} {a b c : V}
    (hs : C.IsJointMeridian J a b c) : AffineIndependent ℝ (![a, b, c] : Fin 3 → V) := by
  let := h.finiteDimensional
  have hdim := (mem_cellsOfCodimension.mp J.property).2
  have hrank := Submodule.finrank_add_eq_of_isCompl hs.transverse
  have hpoints : range (![a, b, c] : Fin 3 → V) = {a, b, c} := by
    rw [Fin.range_fin_three]
    simp
  refine (affineIndependent_iff_finrank_vectorSpan_eq ℝ _ (Fintype.card_fin 3)).mpr ?_
  rw [hpoints]
  omega

end JointMeridian

/-- A relative interior point of a cell avoids every skeleton of strictly larger
codimension. -/
theorem notMem_support_codimensionGE_of_mem_intrinsicInterior (C : FinitePolyhedralComplex h)
    {k l : ℕ} (hkl : k < l) {P : Set V} (hP : P ∈ C.cellsOfCodimension k) {x : V}
    (hx : x ∈ intrinsicInterior ℝ P) : x ∉ (C.codimensionGE l).support := by
  let := h.finiteDimensional
  intro hs
  obtain ⟨Q, hQ, hxQ⟩ := mem_support.mp hs
  obtain ⟨hPC, hdimP⟩ := mem_cellsOfCodimension.mp hP
  obtain ⟨hQC, hdimQ⟩ := mem_cells_codimensionGE.mp hQ
  have hsub := C.subset_of_mem_intrinsicInterior hPC hQC hx hxQ
  have hdim := Submodule.finrank_mono (AffineSubspace.direction_le (affineSpan_mono ℝ hsub))
  omega

/-- No cells can have codimension greater than the ambient dimension. -/
@[simp]
theorem cells_codimensionGE_eq_empty (C : FinitePolyhedralComplex h) {k : ℕ}
    (hk : Module.finrank ℝ V < k) : (C.codimensionGE k).cells = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro P hP
  have hdim := (mem_cells_codimensionGE.mp hP).2
  omega

/-- Above the ambient dimension the support of the skeleton is empty. -/
@[simp]
theorem support_codimensionGE_eq_empty (C : FinitePolyhedralComplex h) {k : ℕ}
    (hk : Module.finrank ℝ V < k) : (C.codimensionGE k).support = ∅ := by
  ext x
  simp [mem_support, C.cells_codimensionGE_eq_empty hk]

open Filter Topology in
/-- Near a relative interior point of an exact-codimension cell, each cell of the skeleton
that meets the neighborhood is that cell. -/
theorem eventually_eq_of_mem_cells_codimensionGE (C : FinitePolyhedralComplex h)
    {P : Set V} {k : ℕ} (hP : P ∈ C.cellsOfCodimension k) {x : V}
    (hx : x ∈ intrinsicInterior ℝ P) :
    ∀ᶠ y in 𝓝 x, ∀ Q ∈ (C.codimensionGE k).cells, y ∈ Q → Q = P := by
  obtain ⟨hPC, hdimP⟩ := mem_cellsOfCodimension.mp hP
  filter_upwards [C.eventually_subset_of_mem_intrinsicInterior hPC hx] with y hy Q hQ hyQ
  obtain ⟨hQC, hdimQ⟩ := mem_cells_codimensionGE.mp hQ
  exact (C.eq_of_subset_of_finrank_direction_le hPC hQC (hy Q hQC hyQ) (by omega)).symm

open Filter Topology in
/-- Near a relative interior point of a codimension-`k` cell, the support of the skeleton
of codimension at least `k` agrees with that cell. -/
theorem eventually_mem_support_codimensionGE_iff (C : FinitePolyhedralComplex h)
    {P : Set V} {k : ℕ} (hP : P ∈ C.cellsOfCodimension k) {x : V}
    (hx : x ∈ intrinsicInterior ℝ P) :
    ∀ᶠ y in 𝓝 x, y ∈ (C.codimensionGE k).support ↔ y ∈ P := by
  filter_upwards [C.eventually_eq_of_mem_cells_codimensionGE hP hx] with y hy
  refine ⟨fun hys => ?_, fun hyP =>
    mem_support.mpr ⟨P, C.cellsOfCodimension_subset_cells_codimensionGE k hP, hyP⟩⟩
  obtain ⟨Q, hQ, hyQ⟩ := mem_support.mp hys
  exact hy Q hQ hyQ ▸ hyQ

open Set Filter Topology in
/-- At a relative interior point of an exact-codimension cell, one ball
simultaneously isolates the cell in its skeleton, avoids its relative boundary,
misses every other cell of the skeleton, and meets only cells containing it. -/
theorem exists_ball_inter_support_codimensionGE_eq (C : FinitePolyhedralComplex h)
    {P : Set V} {k : ℕ} (hP : P ∈ C.cellsOfCodimension k) {x : V} (hx : x ∈ intrinsicInterior ℝ P) :
    ∃ r > 0,
      Metric.ball x r ∩ (C.codimensionGE k).support = Metric.ball x r ∩ P ∧
      Disjoint (Metric.ball x r) (intrinsicFrontier ℝ P) ∧
      (∀ Q ∈ (C.codimensionGE k).cells, Q ≠ P → Disjoint (Metric.ball x r) Q) ∧
      ∀ Q ∈ C.cells, (Metric.ball x r ∩ Q).Nonempty → P ⊆ Q := by
  let := h.finiteDimensional
  have hPC := (mem_cellsOfCodimension.mp hP).1
  have hxf : x ∉ intrinsicFrontier ℝ P := by
    rw [← intrinsicClosure_sdiff_intrinsicInterior]
    exact fun hmem => hmem.2 hx
  have hspan : IsClosed (affineSpan ℝ P : Set V) :=
    (affineSpan ℝ P).isClosed_direction_iff.mp
      (completeSpace_coe_iff_isComplete.mp
        (inferInstance : CompleteSpace (affineSpan ℝ P).direction)).isClosed
  have hfront : ∀ᶠ y in 𝓝 x, y ∉ intrinsicFrontier ℝ P :=
    (isClosed_intrinsicFrontier hspan).isOpen_compl.mem_nhds hxf
  have hnear := (C.eventually_mem_support_codimensionGE_iff hP hx).and
    (hfront.and ((C.eventually_eq_of_mem_cells_codimensionGE hP hx).and
      (C.eventually_subset_of_mem_intrinsicInterior hPC hx)))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨r, hr, ?_, ?_, ?_, ?_⟩
  · ext y
    exact and_congr_right fun hy => (hball hy).1
  · exact Set.disjoint_left.mpr fun y hy hyf => (hball hy).2.1 hyf
  · intro Q hQ hne
    apply Set.disjoint_left.mpr
    intro y hy hyQ
    exact hne ((hball hy).2.2.1 Q hQ hyQ)
  · rintro Q hQ ⟨y, hy, hyQ⟩
    exact (hball hy).2.2.2 Q hQ hyQ

/-- If the skeleton in a ball lies in the span of an exact-codimension cell,
a complementary affine slice meets the skeleton in the ball only at its center.
The slice has dimension equal to the codimension of the cell.

Adapted from `Mei/Geometry/Convex/PolyhedralComplex/Joint.lean`, commit
`bf3986029ff4d3eb4025d4067489511b0724374e` (Apache 2.0; Mei contributors, author Codex). -/
theorem finrank_eq_and_ball_inter_slice_inter_support_eq_singleton
    (C : FinitePolyhedralComplex h) {P : Set V} {k : ℕ}
    (hP : P ∈ C.cellsOfCodimension k) {x : V} (hx : x ∈ P) {r : ℝ} (hr : 0 < r)
    (hskeleton : Metric.ball x r ∩ (C.codimensionGE k).support ⊆ (affineSpan ℝ P : Set V))
    (W : Submodule ℝ V) (hW : IsCompl (affineSpan ℝ P).direction W) :
    Module.finrank ℝ W = k ∧
      (Metric.ball x r ∩ (AffineSubspace.mk' x W : Set V)) ∩
        (C.codimensionGE k).support = {x} := by
  let := h.finiteDimensional
  have hdimP := (mem_cellsOfCodimension.mp hP).2
  have hdimW := Submodule.finrank_add_eq_of_isCompl hW
  have hxA := subset_affineSpan ℝ P hx
  have hxW : x ∈ (AffineSubspace.mk' x W : Set V) := AffineSubspace.self_mem_mk' x W
  obtain ⟨p, hp⟩ := AffineSubspace.inter_eq_singleton_of_nonempty_of_isCompl
    (s₁ := affineSpan ℝ P) (s₂ := AffineSubspace.mk' x W) ⟨x, hxA⟩ ⟨x, hxW⟩
    (by simpa only [AffineSubspace.direction_mk'] using hW)
  have hxp : x = p := Set.mem_singleton_iff.mp (hp ▸ ⟨hxA, hxW⟩)
  subst p
  refine ⟨by omega, ?_⟩
  ext y
  constructor
  · rintro ⟨⟨hyball, hyW⟩, hys⟩
    exact hp ▸ ⟨hskeleton ⟨hyball, hys⟩, hyW⟩
  · intro hy
    have hyx := Set.mem_singleton_iff.mp hy
    subst y
    have hxball : x ∈ Metric.ball x r := Metric.mem_ball_self hr
    have hPs : P ∈ (C.codimensionGE k).cells :=
      mem_cells_codimensionGE.mpr ⟨(mem_cellsOfCodimension.mp hP).1, hdimP.le⟩
    exact ⟨⟨hxball, hxW⟩, subset_support hPs hx⟩

/-- A complementary plane to a joint direction is transverse to every incident wall. -/
theorem not_le_wall_direction_of_isCompl (C : FinitePolyhedralComplex h) {J W : Set V}
    (hJW : J ⊆ W) (hW : W ∈ C.walls) {T : Submodule ℝ V}
    (hT : IsCompl (affineSpan ℝ J).direction T) :
    ¬ T ≤ (affineSpan ℝ W).direction := by
  let := h.finiteDimensional
  intro hTW
  have htop : (⊤ : Submodule ℝ V) ≤ (affineSpan ℝ W).direction :=
    hT.sup_eq_top ▸ sup_le (AffineSubspace.direction_le (affineSpan_mono ℝ hJW)) hTW
  have hd := (mem_cellsOfCodimension.mp hW).2
  rw [top_le_iff.mp htop, finrank_top] at hd
  omega

open Set in
/-- In a complementary plane through an interior point of a joint, one can inscribe an
arbitrarily small triangle centered at that point, with no vertex on a wall. Its filled
support meets the skeleton only at the center, misses the joint's relative boundary and
every other joint, and meets only cells containing the joint. -/
theorem exists_isolating_joint_triangle (C : FinitePolyhedralComplex h) {J : Set V}
    (hJ : J ∈ C.joints) {p : V} (hp : p ∈ intrinsicInterior ℝ J) {T : Submodule ℝ V}
    (hT : IsCompl (affineSpan ℝ J).direction T) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Affine.Triangle ℝ V, s.centroid = p ∧ vectorSpan ℝ (range s.points) = T ∧
      convexHull ℝ (range s.points) ⊆ Metric.ball p ε ∧
      convexHull ℝ (range s.points) ∩ (C.codimensionGE 2).support = {p} ∧
      Disjoint (convexHull ℝ (range s.points)) (intrinsicFrontier ℝ J) ∧
      (∀ Q ∈ C.joints, Q ≠ J → Disjoint (convexHull ℝ (range s.points)) Q) ∧
      (∀ Q ∈ C.cells, (convexHull ℝ (range s.points) ∩ Q).Nonempty → J ⊆ Q) ∧
      ∀ j (W : C.walls), s.points j ∉ (W : Set V) := by
  classical
  let := h.finiteDimensional
  obtain ⟨r, hr, hsk, hfront, hother, hcells⟩ := C.exists_ball_inter_support_codimensionGE_eq hJ hp
  obtain ⟨hdim, hisol⟩ := C.finrank_eq_and_ball_inter_slice_inter_support_eq_singleton hJ
    (intrinsicInterior_subset hp) hr (fun _ hx => subset_affineSpan ℝ _ (hsk.subset hx).2) T hT
  let R := min r ε
  have hR : 0 < R := lt_min hr hε
  have hball : Metric.ball p R ⊆ Metric.ball p r := Metric.ball_subset_ball (min_le_left _ _)
  let A := {W : C.walls // (Metric.ball p R ∩ (W : Set V)).Nonempty}
  have hJW (W : A) : J ⊆ (W.val : Set V) :=
    hcells _ (mem_cellsOfCodimension.mp W.val.property).1
      (W.property.mono (inter_subset_inter_left _ hball))
  obtain ⟨s, hcenter, hfill, hav⟩ := T.exists_small_triangle_in_slice hdim.ge hR
    (fun W : A => affineSpan ℝ (W.val : Set V))
    (fun W => subset_affineSpan ℝ _ (hJW W (intrinsicInterior_subset hp)))
    (fun W => C.not_le_wall_direction_of_isCompl (hJW W) W.val.property hT)
  have hspan : vectorSpan ℝ (range s.points) ≤ T := by
    rw [← AffineSubspace.direction_mk' p T, AffineSubspace.direction_eq_vectorSpan]
    exact vectorSpan_mono ℝ (fun _ hx => (hfill (subset_convexHull ℝ _ hx)).2)
  have hplane := s.independent.vectorSpan_eq_of_le_of_card_eq_finrank_add_one hspan
    (by rw [hdim, Fintype.card_fin])
  have hfillball : convexHull ℝ (range s.points) ⊆ Metric.ball p r := fun _ hx => hball (hfill hx).1
  refine ⟨s, hcenter, hplane, fun _ hx => Metric.ball_subset_ball (min_le_right _ _) (hfill hx).1,
    ?_, hfront.mono_left hfillball, ?_, ?_, ?_⟩
  · apply Set.Subset.antisymm
    · exact fun _ hx => hisol.subset ⟨⟨hfillball hx.1, (hfill hx.1).2⟩, hx.2⟩
    · have hphull : p ∈ convexHull ℝ (range s.points) := by
        rw [← hcenter]
        exact intrinsicInterior_subset s.independent.centroid_mem_intrinsicInterior_convexHull
      exact singleton_subset_iff.mpr ⟨hphull, subset_support
        (C.cellsOfCodimension_subset_cells_codimensionGE 2 hJ) (intrinsicInterior_subset hp)⟩
  · intro Q hQ hne
    exact (hother Q (C.cellsOfCodimension_subset_cells_codimensionGE 2 hQ) hne).mono_left hfillball
  · rintro Q hQ ⟨z, hz, hzQ⟩
    exact hcells Q hQ ⟨z, hfillball hz, hzQ⟩
  · intro j W hj
    have hjfill := hfill (subset_convexHull ℝ _ (mem_range_self j))
    exact hav j ⟨W, ⟨s.points j, hjfill.1, hj⟩⟩ (subset_affineSpan ℝ _ hj)

end TauCeti.FinitePolyhedralComplex
