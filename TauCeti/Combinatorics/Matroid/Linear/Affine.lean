/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Matroid.Linear.Basic
public import TauCeti.LinearAlgebra.AffineSpace.Homogenization

/-!
# The affine matroid of a family of points

The affine matroid of a family `p : ι → P` of points of an affine space over a division ring `K`
is the linear matroid of the family of vectors `Homogenization.ofPoint (p i)` in the homogenization
of `P`. If `P` is a vector space, the homogenization is canonically isomorphic to `P × K`, and
this is the linear matroid of the vectors `(p i, 1)`.

Closure in this matroid is affine span, and its flats are the preimages of the affine subspaces of
`P`, among them the empty one. The independent sets index the affinely independent subfamilies, and
the rank of a nonempty set is one more than the dimension of its affine span.

For a set `S` of points of `P`, the intersections `S ∩ U` of `S` with the affine subspaces `U` of
`P`, ordered by inclusion, form a lattice, the affine analogue of the lattice `L(S)` of a set of
vectors. It is the lattice of flats `(TauCeti.affineMatroidOn K S).Flat` of a matroid on `P` with
ground set `S`, whose independent sets are the affinely independent subsets of `S`. This matroid is
simple. If `S` is finite, then the lattice is geometric: it is finite, upper semimodular
(`Matroid.Flat.instIsUpperModularLattice`) and atomistic (`Matroid.Flat.instIsAtomistic`).

## Main definitions

* `TauCeti.affineMatroidOn K S`: the matroid on `P` with ground set `S` whose independent sets are
  the affinely independent subsets of `S`.
* `Matroid.IsLinearMatroid.flatOrderIsoAffineMatroidOn`: the lattice of flats of the affine matroid
  of a family of points is that of `TauCeti.affineMatroidOn K S`, for `S` the set of its values.

## Main results

* `Matroid.IsLinearMatroid.closure_ofPoint_eq`: the closure of `A` in the affine matroid of `p`
  consists of the `i` for which `p i` is in the affine span of the points of `A`.
* `TauCeti.isLinearMatroid_ofPoint_iff`: in a vector space the affine matroid of `p` is the linear
  matroid of the vectors `(p i, 1)`.
* `Matroid.IsLinearMatroid.isFlat_ofPoint_iff`: the flats of the affine matroid of `p` are the
  preimages of affine subspaces, and `Matroid.IsLinearMatroid.isFlat_affine_iff`: the same for the
  vectors `(p i, 1)`.
* `Matroid.IsLinearMatroid.eRk_ofPoint_eq_toENat_rank_add_one`: the rank of a nonempty set in
  the affine matroid is one more than the dimension of its affine span.
* `TauCeti.isFlat_affineMatroidOn_iff`: the flats of `affineMatroidOn K S` are the sets `S ∩ U` for
  the affine subspaces `U`.
* `TauCeti.coe_sup_flat_affineMatroidOn`: the join of two of these sets `F` and `G` is
  `S ∩ affineSpan (F ∪ G)`.
* `TauCeti.grade_flat_affineMatroidOn`: the rank function of the lattice of these sets.

## References

* Richard P. Stanley, *Enumerative Combinatorics, Volume 1*, second edition, Cambridge University
  Press, 2012, §3.3 (the lattice of the intersections of a finite set of points with affine
  subspaces).
* Colin Defant and AxiomProver, *Enumerative Combinatorics* in Lean,
  <https://github.com/AxiomMath/EnumerativeCombinatorics>, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, `EnumerativeCombinatorics/Poset/Lattice/Flats.lean`,
  which treats the lattice of the intersections with linear subspaces. The statements about
  `TauCeti.affineMatroidOn` are the affine analogues.
-/

public section

open Set Homogenization

variable {K V P ι : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [AddTorsor V P]
  {M : Matroid ι} {A F I : Set ι}

/-- The affine matroid of a family of points `v i` of a vector space `V` is the linear matroid of
the vectors `(v i, 1)` of `V × K`. -/
theorem TauCeti.isLinearMatroid_ofPoint_iff {v : ι → V} :
    (M.IsLinearMatroid K fun i ↦ ofPoint (R := K) (v i)) ↔
      M.IsLinearMatroid K fun i ↦ (v i, (1 : K)) := by
  rw [← LinearMap.isLinearMatroid_comp_iff (toProd (R := K) (V := V)).toLinearMap
    toProd.injective.injOn]
  simp [Function.comp_def]

namespace Matroid.IsLinearMatroid

/-- **Closure is affine span**: the closure of `A` in the affine matroid of `p` is the preimage of
the affine span of the points of `A`. -/
theorem closure_ofPoint_eq {p : ι → P}
    (h : M.IsLinearMatroid K fun i ↦ ofPoint (R := K) (p i)) (A : Set ι) :
    M.closure A = p ⁻¹' affineSpan K (p '' A) := by
  ext i
  rw [h.mem_closure_iff, ← image_image, ofPoint_mem_span_image_iff, mem_preimage, SetLike.mem_coe]

/-- The independent sets of the affine matroid of `p` index the affinely independent subfamilies. -/
theorem indep_ofPoint_iff {p : ι → P} (h : M.IsLinearMatroid K fun i ↦ ofPoint (R := K) (p i)) :
    M.Indep I ↔ AffineIndepOn K p I :=
  h.indep_iff.trans (linearIndependent_ofPoint_iff (p := fun i : I ↦ p i))

/-- **Rank is affine dimension plus one**: the rank of a nonempty set `A` in the affine matroid of
`p` is one more than the dimension of the affine span of the points of `A`, as an extended natural
number. -/
theorem eRk_ofPoint_eq_toENat_rank_add_one {p : ι → P}
    (h : M.IsLinearMatroid K fun i ↦ ofPoint (R := K) (p i)) (hA : A.Nonempty) :
    M.eRk A = (Module.rank K (vectorSpan K (p '' A))).toENat + 1 := by
  rw [h.eRk_eq_toENat_rank, ← image_image, rank_span_image_ofPoint (hA.image p), map_add,
    Cardinal.toENat_lift, map_one]

/-- **The flats of an affine matroid** are the preimages of the affine subspaces, including the
empty one. -/
theorem isFlat_ofPoint_iff {p : ι → P} (h : M.IsLinearMatroid K fun i ↦ ofPoint (R := K) (p i)) :
    M.IsFlat F ↔ ∃ U : AffineSubspace K P, F = p ⁻¹' U := by
  rw [isFlat_iff_closure_eq, h.closure_ofPoint_eq, eq_comm]
  exact ((Set.image_preimage (f := p)).compose (AffineSubspace.gi K V P).gc |>.exists_eq_u F).symm

/-- **The flats of an affine matroid** of a family of points `v i` of a vector space, as the linear
matroid of the vectors `(v i, 1)`: they are the preimages of the affine subspaces, including the
empty one. -/
theorem isFlat_affine_iff {v : ι → V} (h : M.IsLinearMatroid K fun i ↦ (v i, (1 : K))) :
    M.IsFlat F ↔ ∃ U : AffineSubspace K V, F = v ⁻¹' U :=
  isFlat_ofPoint_iff (TauCeti.isLinearMatroid_ofPoint_iff.2 h)

end Matroid.IsLinearMatroid

namespace TauCeti

open Matroid

variable (K) (S : Set P)

/-- The affine matroid of a set `S` of points: the matroid on the affine space `P` with ground set
`S` whose independent sets are the affinely independent subsets of `S`. Its lattice of flats is the
lattice of the intersections of `S` with the affine subspaces of `P`. -/
noncomputable def affineMatroidOn : Matroid P :=
  linearMatroid K (ofPoint : P → Homogenization K P) ↾ S

/-- The affine matroid of a set `S` of points is the restriction to `S` of the affine matroid of all
points. -/
theorem affineMatroidOn_eq_restrict :
    affineMatroidOn K S = linearMatroid K (ofPoint : P → Homogenization K P) ↾ S := (rfl)

/-- The ground set of the affine matroid of a set of points is that set. -/
@[simp]
theorem affineMatroidOn_ground : (affineMatroidOn K S).E = S := (rfl)

/-- The independent sets of the affine matroid of `S` are the affinely independent subsets of
`S`. -/
@[simp]
theorem affineMatroidOn_indep_iff {I : Set P} :
    (affineMatroidOn K S).Indep I ↔ AffineIndependent K ((↑) : I → P) ∧ I ⊆ S := by
  rw [affineMatroidOn, restrict_indep_iff, linearMatroid_indep_iff]
  exact and_congr_left' (linearIndependent_ofPoint_iff (p := ((↑) : I → P)))

/-- The affine matroid of a set of points is finitary. -/
instance : (affineMatroidOn K S).Finitary := restrict_finitary S

/-- The affine matroid of a finite set of points is finite. -/
instance [Finite S] : (affineMatroidOn K S).Finite := restrict_finite S.toFinite

variable {K S} {A T : Set P} {x : P}

/-- A point is in the closure of `A` in the affine matroid of `S` exactly when it is in `S` and in
the affine span of `A ∩ S`. -/
@[simp]
theorem mem_closure_affineMatroidOn_iff :
    x ∈ (affineMatroidOn K S).closure A ↔ x ∈ S ∧ x ∈ affineSpan K (A ∩ S) := by
  rw [affineMatroidOn, (isLinearMatroid_linearMatroid K _).mem_closure_restrict_iff,
    ofPoint_mem_span_image_iff]

/-- **Closure is affine span**: the closure of a subset `A` of `S` in the affine matroid of `S` is
the intersection of `S` with the affine span of `A`. -/
theorem closure_affineMatroidOn_eq (hA : A ⊆ S) :
    (affineMatroidOn K S).closure A = S ∩ affineSpan K A := by
  ext x
  rw [mem_closure_affineMatroidOn_iff, inter_eq_left.2 hA, mem_inter_iff, SetLike.mem_coe]

/-- A set is a flat of the affine matroid of `S` exactly when it is the intersection of `S` with its
own affine span. -/
theorem isFlat_affineMatroidOn_iff_eq_inter_affineSpan :
    (affineMatroidOn K S).IsFlat T ↔ T = S ∩ affineSpan K T := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hTS : T ⊆ S := by simpa using h.subset_ground
    rw [← closure_affineMatroidOn_eq hTS, h.closure]
  · rw [isFlat_iff_closure_eq, closure_affineMatroidOn_eq (h ▸ inter_subset_left), ← h]

/-- **The flats of the affine matroid of `S`** are the intersections of `S` with the affine
subspaces, including the empty one. -/
theorem isFlat_affineMatroidOn_iff :
    (affineMatroidOn K S).IsFlat T ↔ ∃ U : AffineSubspace K P, T = S ∩ U := by
  refine isFlat_affineMatroidOn_iff_eq_inter_affineSpan.trans ⟨fun h ↦ ⟨_, h⟩, ?_⟩
  rintro ⟨U, rfl⟩
  exact Subset.antisymm (subset_inter inter_subset_left (subset_affineSpan K _))
    (inter_subset_inter_right S (affineSpan_le.2 inter_subset_right))

/-- **The join of two of the sets `S ∩ U`**, for the affine subspaces `U`, is the intersection of
`S` with the affine span of their union. -/
theorem coe_sup_flat_affineMatroidOn (F G : (affineMatroidOn K S).Flat) :
    ((F ⊔ G : (affineMatroidOn K S).Flat) : Set P) = S ∩ affineSpan K (F ∪ G : Set P) :=
  closure_affineMatroidOn_eq (union_subset F.coe_subset_ground G.coe_subset_ground)

/-- The affine matroid of a set of points has no loops. -/
instance : (affineMatroidOn K S).Loopless := by
  rw [loopless_iff, ← closure_empty, closure_affineMatroidOn_eq (empty_subset S)]
  simp

/-- The one-point subsets of `S` are flats of the affine matroid of `S`. As the matroid has no
loops, this says that it is simple. -/
theorem isFlat_affineMatroidOn_singleton (hx : x ∈ S) : (affineMatroidOn K S).IsFlat {x} := by
  rw [isFlat_affineMatroidOn_iff_eq_inter_affineSpan, AffineSubspace.affineSpan_singleton,
    AffineSubspace.coe_singleton, inter_eq_right.2 (singleton_subset_iff.2 hx)]

/-! ### Rank -/

/-- **Rank is affine dimension plus one**: the rank of a nonempty subset `A` of `S` in the affine
matroid of `S` is one more than the dimension of its affine span, as an extended natural number. -/
theorem eRk_affineMatroidOn_eq_toENat_rank_add_one (hAS : A ⊆ S) (hA : A.Nonempty) :
    (affineMatroidOn K S).eRk A = (Module.rank K (vectorSpan K A)).toENat + 1 := by
  rw [affineMatroidOn, restrict_eRk_eq _ hAS,
    (isLinearMatroid_linearMatroid K ofPoint).eRk_ofPoint_eq_toENat_rank_add_one (p := id) hA,
    image_id]

/-- **Rank is affine dimension plus one**: if a nonempty subset `A` of `S` has a finite-dimensional
affine span, then the rank of `A` in the affine matroid of `S` is one more than the
`Module.finrank` of the direction of that span. -/
theorem eRk_affineMatroidOn_eq_finrank_add_one (hAS : A ⊆ S) (hA : A.Nonempty)
    [Module.Finite K (vectorSpan K A)] :
    (affineMatroidOn K S).eRk A = Module.finrank K (vectorSpan K A) + 1 := by
  rw [eRk_affineMatroidOn_eq_toENat_rank_add_one hAS hA, ← Module.finrank_eq_rank, map_natCast]

/-- The affine matroid of a set of points with a finite-dimensional affine span has finite rank. -/
instance [Module.Finite K (vectorSpan K S)] : (affineMatroidOn K S).RankFinite := by
  rw [← eRank_ne_top_iff, ← eRk_ground, affineMatroidOn_ground]
  obtain rfl | hS := S.eq_empty_or_nonempty
  · simp
  · rw [eRk_affineMatroidOn_eq_finrank_add_one Subset.rfl hS]
    exact ENat.natCast_ne_top (_ + 1)

/-- **The rank function of the lattice of the sets `S ∩ U`**, for the affine subspaces `U`: the rank
of a nonempty member is one more than the dimension of its affine span. The empty set is the least
member, of rank `0`. -/
theorem grade_flat_affineMatroidOn [(affineMatroidOn K S).RankFinite]
    (F : (affineMatroidOn K S).Flat) (hF : (F : Set P).Nonempty) :
    grade ℕ F = Module.finrank K (vectorSpan K (F : Set P)) + 1 := by
  have hFS : (F : Set P) ⊆ S := by simpa using F.coe_subset_ground
  have hrk := eRk_affineMatroidOn_eq_toENat_rank_add_one (K := K) hFS hF
  have htop : (Module.rank K (vectorSpan K (F : Set P))).toENat ≠ ⊤ := fun h ↦
    eRk_ne_top_iff.2 ((affineMatroidOn K S).isRkFinite_set F) (by rw [hrk, h, top_add])
  rw [Flat.grade_eq_toNat_eRk, hrk, ENat.toNat_add htop ENat.one_ne_top, ENat.toNat_one,
    Cardinal.toNat_toENat, Module.finrank]

end TauCeti

namespace Matroid.IsLinearMatroid

variable {S : Set P} {p : ι → P}

/-- **The lattice of flats of a family of points** is the lattice of the intersections of `S` with
the affine subspaces, for `S` the set of values of the family: a flat of the affine matroid of the
family goes to the set of its points. For the inclusion of `S`, take `hS` to be
`Subtype.range_coe`. -/
noncomputable def flatOrderIsoAffineMatroidOn
    (h : M.IsLinearMatroid K fun i ↦ ofPoint (R := K) (p i)) (hS : range p = S) :
    M.Flat ≃o (TauCeti.affineMatroidOn K S).Flat :=
  (TauCeti.isLinearMatroid_linearMatroid K (ofPoint : P → Homogenization K P)).flatOrderIsoRestrict
    h hS

/-- The set of points corresponding to a flat is the set of its values. -/
@[simp]
theorem coe_flatOrderIsoAffineMatroidOn_apply
    (h : M.IsLinearMatroid K fun i ↦ ofPoint (R := K) (p i)) (hS : range p = S) (F : M.Flat) :
    (h.flatOrderIsoAffineMatroidOn hS F : Set P) = p '' F :=
  coe_flatOrderIsoRestrict_apply _ _ _ F

/-- The points in the set corresponding to a flat are those indexed by the flat. -/
@[simp]
theorem mem_flatOrderIsoAffineMatroidOn_apply
    (h : M.IsLinearMatroid K fun i ↦ ofPoint (R := K) (p i)) (hS : range p = S) {F : M.Flat}
    {x : P} : x ∈ h.flatOrderIsoAffineMatroidOn hS F ↔ ∃ i ∈ F, p i = x :=
  mem_flatOrderIsoRestrict_apply _ _ _

/-- The flat corresponding to a set of points consists of the indices of these points. -/
@[simp]
theorem coe_flatOrderIsoAffineMatroidOn_symm_apply
    (h : M.IsLinearMatroid K fun i ↦ ofPoint (R := K) (p i)) (hS : range p = S)
    (F : (TauCeti.affineMatroidOn K S).Flat) :
    ((h.flatOrderIsoAffineMatroidOn hS).symm F : Set ι) = p ⁻¹' F :=
  coe_flatOrderIsoRestrict_symm_apply _ _ _ F

/-- An index is in the flat corresponding to a set of points exactly when its point is in that
set. -/
@[simp]
theorem mem_flatOrderIsoAffineMatroidOn_symm_apply
    (h : M.IsLinearMatroid K fun i ↦ ofPoint (R := K) (p i)) (hS : range p = S)
    {F : (TauCeti.affineMatroidOn K S).Flat} {i : ι} :
    i ∈ (h.flatOrderIsoAffineMatroidOn hS).symm F ↔ p i ∈ F :=
  mem_flatOrderIsoRestrict_symm_apply _ _ _

end Matroid.IsLinearMatroid
