/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.Order.ModularLattice
public import TauCeti.Combinatorics.HyperplaneArrangement.Basic
public import TauCeti.Order.Grade
import TauCeti.Order.Grade.Height

import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra

/-!
# The geometric lattice of a hyperplane arrangement

For a field `K`, a finite index type `ι` and a finite coordinate type `d`, a nonempty flat `X` of
a hyperplane arrangement is a coset of the common kernel of the normals of the hyperplanes
containing `X`. Consequently the codimension of `X` is the dimension of the span `N(X)` of those
normals, covers in the intersection poset raise the codimension by one, and `Order.height X` is
the codimension of `X`. Every flat is the least upper bound of the hyperplanes that contain it, and
those hyperplanes are the covers of the whole space below the flat.

If the arrangement is central, every intersection of hyperplanes is nonempty, so the intersection
poset is a lattice: the join of two flats is their intersection, and the meet is the intersection of
the hyperplanes containing both. The lattice is graded by codimension, atomistic and upper
semimodular, hence geometric.

## Main definitions

* `TauCeti.Arrangement.normalDual`: the linear form `x ↦ a i ⬝ᵥ x` of a normal.
* `TauCeti.Arrangement.indicesContaining`: for finite `ι`, the indices of the hyperplanes
  containing a set.
* `TauCeti.Arrangement.normalSpan`: for finite `ι`, the span of the normals of those hyperplanes.
* `TauCeti.Arrangement.IntersectionPoset.codim`: the codimension of a flat.
* `TauCeti.Arrangement.hyperplaneFlat`: a hyperplane as an element of the intersection poset.
* `TauCeti.Arrangement.IsCentral`: all the hyperplanes have a common point.
* `TauCeti.Arrangement.latticeOfIsCentral`: for finite `ι` and a central arrangement, the lattice
  structure on its intersection poset.

## Main results

In the following results the index type `ι` is finite.

* `TauCeti.Arrangement.height_add_finrank`: height in the intersection poset is codimension.
* `TauCeti.Arrangement.isLUB_covBy_space`: a flat is the least upper bound of the hyperplanes
  containing it.
* `TauCeti.Arrangement.charPoly_eq_of_orderIso`: arrangements in spaces of the same dimension whose
  intersection posets are isomorphic have the same characteristic polynomial.
* `TauCeti.Arrangement.exists_lattice`: the intersection poset of a central arrangement is an
  atomistic upper semimodular lattice, graded by codimension, with the stated join and meet.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, second edition, Proposition 3.11.2.
* F. Ardila, *Algebraic and geometric methods in enumerative combinatorics*, in *Handbook of
  Enumerative Combinatorics*, CRC Press, 2015, §6.2.
* R. P. Stanley, *An introduction to hyperplane arrangements*, in *Geometric combinatorics*,
  IAS/Park City Math. Ser. 13, Amer. Math. Soc., 2007, §1.1.
-/

public section

open Finset Function Module Module.Dual OrderDual Polynomial Set Submodule

namespace TauCeti.Arrangement

variable {K ι d : Type*} [Field K] [Fintype d]

/-! ### Normals as linear forms -/

open Classical in
/-- The linear form `x ↦ a i ⬝ᵥ x` associated with the `i`-th normal. -/
noncomputable def normalDual (A : Arrangement K ι d) (i : ι) : Dual K (d → K) :=
  dotProductEquiv K d (A.normal i)

@[simp]
theorem normalDual_apply (A : Arrangement K ι d) (i : ι) (x : d → K) :
    A.normalDual i x = A.normal i ⬝ᵥ x :=
  (rfl)

open Classical in
/-- The span of a set of normal forms is the image under `dotProductEquiv` of the span of the
corresponding normals. -/
theorem span_normalDual_eq_map (A : Arrangement K ι d) (s : Set ι) :
    span K (A.normalDual '' s) =
      (span K (A.normal '' s)).map (dotProductEquiv K d).toLinearMap := by
  rw [← span_image_linearEquiv, image_image]
  -- By definition, normalDual i is the image of A.normal i under dotProductEquiv.
  rfl

open Classical in
/-- A set of normal forms spans a space of the same dimension as the corresponding normals. -/
theorem finrank_span_normalDual (A : Arrangement K ι d) (s : Set ι) :
    finrank K (span K (A.normalDual '' s)) = finrank K (span K (A.normal '' s)) := by
  rw [span_normalDual_eq_map, LinearEquiv.finrank_map_eq]

open Classical in
/-- A normal lies in the span of a set of normals exactly when its linear form lies in the span
of the corresponding linear forms. -/
theorem normal_mem_span_iff_normalDual_mem (A : Arrangement K ι d) {s : Set ι} {i : ι} :
    A.normal i ∈ span K (A.normal '' s) ↔ A.normalDual i ∈ span K (A.normalDual '' s) := by
  rw [span_normalDual_eq_map]
  constructor
  · intro h
    exact ⟨A.normal i, h, rfl⟩
  · rintro ⟨v, hv, hvi⟩
    rwa [← (dotProductEquiv K d).injective hvi]

/-! ### Hyperplanes containing a set -/

open Classical in
/-- The indices of the hyperplanes of `A` that contain the set `s`. -/
noncomputable def indicesContaining [Finite ι] (A : Arrangement K ι d) (s : Set (d → K)) :
    Finset ι :=
  have := Fintype.ofFinite ι
  {i | s ⊆ A.hyperplane i}

open Classical in
/-- An index belongs to the indices containing a set s exactly when s lies in the hyperplane
of the arrangement with that index. -/
@[simp]
theorem mem_indicesContaining [Finite ι] {A : Arrangement K ι d} {s : Set (d → K)} {i : ι} :
    i ∈ A.indicesContaining s ↔ s ⊆ A.hyperplane i := by
  have := Fintype.ofFinite ι
  simp [indicesContaining]

/-- The span of the normals of the hyperplanes containing `s`. -/
noncomputable def normalSpan [Finite ι] (A : Arrangement K ι d) (s : Set (d → K)) :
    Submodule K (d → K) :=
  span K (A.normal '' (A.indicesContaining s : Set ι))

/-- `A.normalSpan s` is the span of the normals indexed by `A.indicesContaining s`. -/
theorem normalSpan_eq [Finite ι] (A : Arrangement K ι d) (s : Set (d → K)) :
    A.normalSpan s = span K (A.normal '' (A.indicesContaining s : Set ι)) :=
  (rfl)

/-! ### Direction of a flat -/

variable {A : Arrangement K ι d}

/-- A vector lies in the direction of a nonempty flat exactly when it is orthogonal to every
normal of a set of hyperplanes cutting out the flat. -/
theorem mem_vectorSpan_flat {B : Finset ι} (hB : (A.flat B).Nonempty) {v : d → K} :
    v ∈ vectorSpan K (A.flat B) ↔ ∀ i ∈ B, A.normal i ⬝ᵥ v = 0 := by
  obtain ⟨p, hp⟩ := hB
  constructor
  · intro hv i hi
    rw [vectorSpan_eq_span_vsub_set_right K hp] at hv
    refine span_induction (p := fun w _ ↦ A.normal i ⬝ᵥ w = 0) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨q, hq, rfl⟩
      simp [vsub_eq_sub, dotProduct_sub, (mem_flat.1 hp) i hi, (mem_flat.1 hq) i hi]
    · simp
    · intro x y _ _ hx hy
      simp [dotProduct_add, hx, hy]
    · intro c x _ hx
      simp [dotProduct_smul, hx]
  · intro hv
    have hp' : p + v ∈ A.flat B := by
      simp only [mem_flat] at hp ⊢
      intro i hi
      rw [dotProduct_add, hp i hi, hv i hi, add_zero]
    simpa [vsub_eq_sub] using vsub_mem_vectorSpan K hp' hp

open Classical in
/-- Adding a vector of the direction of a flat to a point of that flat gives another point
of the flat. -/
theorem IntersectionPoset.add_mem_of_mem_vectorSpan (X : A.IntersectionPoset) {p v : d → K}
    (hp : p ∈ ofDual X.val) (hv : v ∈ vectorSpan K (ofDual X.val)) :
    p + v ∈ ofDual X.val := by
  obtain ⟨B, hB⟩ := IntersectionPoset.exists_flat_eq X
  rw [← hB] at hp hv ⊢
  simp only [mem_flat] at hp ⊢
  intro i hi
  rw [dotProduct_add, hp i hi, (mem_vectorSpan_flat ⟨p, mem_flat.2 hp⟩).1 hv i hi, add_zero]

open Classical in
/-- The direction of a nonempty flat is the dual coannihilator of the span of the corresponding
normal forms. -/
theorem vectorSpan_flat_eq_dualCoannihilator {B : Finset ι} (hB : (A.flat B).Nonempty) :
    vectorSpan K (A.flat B) = (span K (A.normalDual '' (B : Set ι))).dualCoannihilator := by
  ext v
  rw [mem_vectorSpan_flat hB, mem_dualCoannihilator]
  constructor
  · intro hv φ hφ
    refine span_induction (p := fun ψ _ ↦ ψ v = 0) ?_ ?_ ?_ ?_ hφ
    · rintro _ ⟨i, hi, rfl⟩
      simpa using hv i hi
    · simp
    · intro x y _ _ hx hy
      simp [hx, hy]
    · intro c x _ hx
      simp [hx]
  · intro hv i hi
    simpa using hv _ (subset_span ⟨i, hi, rfl⟩)

/-- The dimension of a nonempty flat and the dimension of the span of the corresponding normals
add up to the dimension of the ambient space. -/
theorem finrank_vectorSpan_flat_add {B : Finset ι} (hB : (A.flat B).Nonempty) :
    finrank K (vectorSpan K (A.flat B)) + finrank K (span K (A.normal '' (B : Set ι))) =
      Fintype.card d := by
  classical
  rw [vectorSpan_flat_eq_dualCoannihilator hB, add_comm,
    ← finrank_span_normalDual A (B : Set ι),
    Subspace.finrank_add_finrank_dualCoannihilator_eq,
    Module.finrank_fintype_fun_eq_card]

/-- If a nonempty set is contained in a hyperplane, the normal of that hyperplane is orthogonal to
every direction of the set. -/
theorem dotProduct_eq_zero_of_subset_hyperplane {s : Set (d → K)} (hs : s.Nonempty) {i : ι}
    (h : s ⊆ A.hyperplane i) {v : d → K} (hv : v ∈ vectorSpan K s) :
    A.normal i ⬝ᵥ v = 0 := by
  obtain ⟨p, hp⟩ := hs
  rw [vectorSpan_eq_span_vsub_set_right K hp] at hv
  refine span_induction (p := fun w _ ↦ A.normal i ⬝ᵥ w = 0) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨q, hq, rfl⟩
    simp [vsub_eq_sub, dotProduct_sub, mem_hyperplane.1 (h hp), mem_hyperplane.1 (h hq)]
  · simp
  · intro x y _ _ hx hy
    simp [dotProduct_add, hx, hy]
  · intro c x _ hx
    simp [dotProduct_smul, hx]

open Classical in
/-- If a nonempty flat is contained in a hyperplane, the normal of that hyperplane lies in the span
of the normals of any set of hyperplanes cutting out the flat. -/
theorem normal_mem_span_of_flat_subset {B : Finset ι} (hB : (A.flat B).Nonempty) {i : ι}
    (h : A.flat B ⊆ A.hyperplane i) : A.normal i ∈ span K (A.normal '' (B : Set ι)) := by
  rw [normal_mem_span_iff_normalDual_mem]
  have hrange : range (fun j : B ↦ A.normalDual j) = A.normalDual '' (B : Set ι) := by
    ext φ
    simp [Set.mem_image]
  rw [← hrange]
  refine mem_span_of_iInf_ker_le_ker (L := fun j : B ↦ A.normalDual j) ?_
  intro v hv
  simp only [mem_iInf, LinearMap.mem_ker, normalDual_apply] at hv ⊢
  exact dotProduct_eq_zero_of_subset_hyperplane hB h
    ((mem_vectorSpan_flat hB).2 fun j hj ↦ hv ⟨j, hj⟩)

/-- If a normal is orthogonal to the direction of a nonempty set and the set meets the corresponding
hyperplane, then the set is contained in the hyperplane. -/
theorem subset_hyperplane_of_dotProduct_eq_zero {s : Set (d → K)} {i : ι} {p : d → K}
    (hp : p ∈ s) (hpi : p ∈ A.hyperplane i)
    (h : ∀ v ∈ vectorSpan K s, A.normal i ⬝ᵥ v = 0) : s ⊆ A.hyperplane i := by
  intro q hq
  have hv : q - p ∈ vectorSpan K s := by
    simpa [vsub_eq_sub] using vsub_mem_vectorSpan K hq hp
  have := h _ hv
  simp only [dotProduct_sub, sub_eq_zero] at this
  exact mem_hyperplane.2 (this.trans (mem_hyperplane.1 hpi))

/-! ### Hyperplanes are nonempty -/

/-- Over a field, every hyperplane of an arrangement is nonempty. -/
theorem hyperplane_nonempty (A : Arrangement K ι d) (i : ι) : (A.hyperplane i).Nonempty := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (A.normal_ne_zero i)
  refine ⟨Pi.single j (A.offset i / A.normal i j), ?_⟩
  simp [dotProduct_single, mul_div_cancel₀ (A.offset i) hj]

/-! ### Flats as intersections of containing hyperplanes -/

variable [Finite ι]

open Classical in
/-- A nonempty flat is the intersection of the hyperplanes that contain it. -/
theorem flat_indicesContaining (X : A.IntersectionPoset) :
    A.flat (A.indicesContaining (ofDual X.val)) = ofDual X.val := by
  have := Fintype.ofFinite ι
  obtain ⟨B, hB⟩ := IntersectionPoset.exists_flat_eq X
  refine subset_antisymm ?_ (subset_flat_iff.2 fun i hi ↦ mem_indicesContaining.1 hi)
  rw [← hB]
  exact flat_antitone A fun i hi ↦
    mem_indicesContaining.2 (hB ▸ subset_flat_iff.1 le_rfl i hi)

open Classical in
/-- The span `N(X)` is the span of the normals of any set of hyperplanes cutting out `X`. -/
theorem normalSpan_eq_span_of_flat_eq {B : Finset ι} {X : A.IntersectionPoset}
    (hB : A.flat B = ofDual X.val) :
    A.normalSpan (ofDual X.val) = span K (A.normal '' (B : Set ι)) := by
  have := Fintype.ofFinite ι
  refine le_antisymm ?_ (span_le.2 ?_)
  · rw [normalSpan, span_le]
    rintro _ ⟨i, hi, rfl⟩
    exact normal_mem_span_of_flat_subset (hB ▸ IntersectionPoset.nonempty X)
      (hB ▸ mem_indicesContaining.1 hi)
  · rintro _ ⟨i, hi, rfl⟩
    exact subset_span ⟨i, mem_indicesContaining.2 (hB ▸ subset_flat_iff.1 le_rfl i hi), rfl⟩

/-- The dimension of a flat and the dimension of the span of the normals of the hyperplanes
containing it add up to the dimension of the ambient space. -/
theorem finrank_vectorSpan_add_finrank_normalSpan (X : A.IntersectionPoset) :
    finrank K (vectorSpan K (ofDual X.val)) + finrank K (A.normalSpan (ofDual X.val)) =
      Fintype.card d := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨B, hB⟩ := IntersectionPoset.exists_flat_eq X
  rw [normalSpan_eq_span_of_flat_eq (X := X) hB, ← hB]
  exact finrank_vectorSpan_flat_add (hB ▸ IntersectionPoset.nonempty X)

/-- A normal lies in `N(X)` exactly when it is orthogonal to the direction of `X`. -/
theorem normal_mem_normalSpan_iff (X : A.IntersectionPoset) {i : ι} :
    A.normal i ∈ A.normalSpan (ofDual X.val) ↔
      ∀ v ∈ vectorSpan K (ofDual X.val), A.normal i ⬝ᵥ v = 0 := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨B, hB⟩ := IntersectionPoset.exists_flat_eq X
  have hne : (A.flat B).Nonempty := hB ▸ IntersectionPoset.nonempty X
  rw [normalSpan_eq_span_of_flat_eq hB, ← hB, normal_mem_span_iff_normalDual_mem A]
  constructor
  · intro h v hv
    have : A.normalDual i ∈ span K (A.normalDual '' (B : Set ι)) := h
    rw [vectorSpan_flat_eq_dualCoannihilator hne] at hv
    exact (mem_dualCoannihilator v).1 hv _ this
  · intro h
    have hmem : A.normalDual i ∈
        (span K (A.normalDual '' (B : Set ι))).dualCoannihilator.dualAnnihilator := by
      rw [mem_dualAnnihilator]
      intro v hv
      exact h v (by rwa [vectorSpan_flat_eq_dualCoannihilator hne])
    rwa [Subspace.dualCoannihilator_dualAnnihilator_eq] at hmem

/-- If `X` is not contained in `H_i` but meets `H_i`, then `a i` does not lie in `N(X)`. -/
theorem normal_notMem_normalSpan_of_not_subset {X : A.IntersectionPoset} {i : ι}
    (hsub : ¬ ofDual X.val ⊆ A.hyperplane i) (hne : (ofDual X.val ∩ A.hyperplane i).Nonempty) :
    A.normal i ∉ A.normalSpan (ofDual X.val) := by
  intro h
  obtain ⟨p, hpX, hpH⟩ := hne
  exact hsub (subset_hyperplane_of_dotProduct_eq_zero hpX hpH
    ((normal_mem_normalSpan_iff X).1 h))

/-! ### Codimension and covers -/

omit [Finite ι] in
/-- If a flat meets a hyperplane, the direction of their intersection is the intersection of the
direction of the flat with the kernel of the normal form of the hyperplane. -/
theorem vectorSpan_inter_hyperplane {X : A.IntersectionPoset} {i : ι}
    (hne : (ofDual X.val ∩ A.hyperplane i).Nonempty) :
    vectorSpan K (ofDual X.val ∩ A.hyperplane i) =
      vectorSpan K (ofDual X.val) ⊓ LinearMap.ker (A.normalDual i) := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨hpX, hpH⟩ := id hp
  ext v
  constructor
  · intro hv
    refine ⟨vectorSpan_mono K inter_subset_left hv, ?_⟩
    exact (LinearMap.mem_ker).2
      (dotProduct_eq_zero_of_subset_hyperplane ⟨p, hp⟩ inter_subset_right hv)
  · rintro ⟨hvX, hvker⟩
    have hp' : p + v ∈ ofDual X.val ∩ A.hyperplane i := by
      refine ⟨IntersectionPoset.add_mem_of_mem_vectorSpan X hpX hvX, ?_⟩
      have hv0 : A.normal i ⬝ᵥ v = 0 := by
        simpa [normalDual_apply] using (LinearMap.mem_ker.1 hvker)
      simp [mem_hyperplane, dotProduct_add, mem_hyperplane.1 hpH, hv0]
    simpa [vsub_eq_sub] using vsub_mem_vectorSpan K hp' hp

/-- Intersecting a flat with a hyperplane that meets it but does not contain it drops the
dimension by one. -/
theorem finrank_vectorSpan_inter_hyperplane {X : A.IntersectionPoset} {i : ι}
    (hsub : ¬ ofDual X.val ⊆ A.hyperplane i) (hne : (ofDual X.val ∩ A.hyperplane i).Nonempty) :
    finrank K (vectorSpan K (ofDual X.val ∩ A.hyperplane i)) + 1 =
      finrank K (vectorSpan K (ofDual X.val)) := by
  have := Fintype.ofFinite ι
  have hnot : A.normal i ∉ A.normalSpan (ofDual X.val) :=
    normal_notMem_normalSpan_of_not_subset hsub hne
  have hne0 : (A.normalDual i).comp (vectorSpan K (ofDual X.val)).subtype ≠ 0 := by
    intro h0
    refine hnot ((normal_mem_normalSpan_iff X).2 fun v hv ↦ ?_)
    have := LinearMap.congr_fun h0 ⟨v, hv⟩
    simpa [normalDual_apply] using this
  rw [vectorSpan_inter_hyperplane hne]
  have hker : vectorSpan K (ofDual X.val) ⊓ LinearMap.ker (A.normalDual i) =
      (LinearMap.ker ((A.normalDual i).comp (vectorSpan K (ofDual X.val)).subtype)).map
        (vectorSpan K (ofDual X.val)).subtype := by
    ext v
    simp [LinearMap.mem_ker, and_comm]
  rw [hker, ← LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective _ (subtype_injective _) _)]
  exact finrank_ker_add_one_of_ne_zero hne0

/-- If `X < Y` in the intersection poset, some hyperplane contains `Y` but not `X`. -/
theorem exists_hyperplane_of_lt {X Y : A.IntersectionPoset} (h : X < Y) :
    ∃ i, ofDual Y.val ⊆ A.hyperplane i ∧ ¬ ofDual X.val ⊆ A.hyperplane i := by
  classical
  have := Fintype.ofFinite ι
  by_contra! hnone
  have hidx : A.indicesContaining (ofDual X.val) = A.indicesContaining (ofDual Y.val) := by
    ext i
    simp only [mem_indicesContaining]
    exact ⟨fun hi ↦ (IntersectionPoset.le_iff.1 h.le).trans hi, fun hi ↦ hnone i hi⟩
  exact h.ne (IntersectionPoset.ext (by
    rw [← flat_indicesContaining X, ← flat_indicesContaining Y, hidx]))

open Classical in
/-- If a hyperplane meets a flat `X`, adding its index to the indices of the hyperplanes
containing `X` gives a nonempty flat. -/
theorem nonempty_flat_insert_indicesContaining {X : A.IntersectionPoset} {i : ι}
    (hne : (ofDual X.val ∩ A.hyperplane i).Nonempty) :
    (A.flat (insert i (A.indicesContaining (ofDual X.val)))).Nonempty := by
  have := Fintype.ofFinite ι
  rw [flat_insert, flat_indicesContaining, Set.inter_comm]
  exact hne

open Classical in
/-- Cutting a flat by a hyperplane that meets it but does not contain it produces a strictly
larger element of the intersection poset. -/
theorem lt_ofFlat_insert {X : A.IntersectionPoset} {i : ι}
    (hsub : ¬ ofDual X.val ⊆ A.hyperplane i)
    (hne : (ofDual X.val ∩ A.hyperplane i).Nonempty) :
    X < IntersectionPoset.ofFlat A (insert i (A.indicesContaining (ofDual X.val)))
      (nonempty_flat_insert_indicesContaining hne) := by
  have := Fintype.ofFinite ι
  refine ⟨IntersectionPoset.le_iff.2 ?_, ?_⟩
  · rw [IntersectionPoset.val_ofFlat, ofDual_toDual, flat_insert, flat_indicesContaining]
    exact Set.inter_subset_right
  · intro hle
    have hle' := IntersectionPoset.le_iff.1 hle
    rw [IntersectionPoset.val_ofFlat, ofDual_toDual, flat_insert, flat_indicesContaining] at hle'
    exact hsub (hle'.trans Set.inter_subset_left)

/-- Covers in the intersection poset raise the codimension by one. -/
theorem finrank_vectorSpan_eq_add_one_of_covBy {X Y : A.IntersectionPoset} (h : X ⋖ Y) :
    finrank K (vectorSpan K (ofDual X.val)) =
      finrank K (vectorSpan K (ofDual Y.val)) + 1 := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨i, hiY, hiX⟩ := exists_hyperplane_of_lt h.lt
  have hne : (ofDual X.val ∩ A.hyperplane i).Nonempty :=
    (IntersectionPoset.nonempty Y).mono (subset_inter (IntersectionPoset.le_iff.1 h.le) hiY)
  let Z := IntersectionPoset.ofFlat A (insert i (A.indicesContaining (ofDual X.val)))
    (nonempty_flat_insert_indicesContaining hne)
  have hXZ : X < Z := lt_ofFlat_insert hiX hne
  have hZY : Z ≤ Y := IntersectionPoset.le_iff.2 <| by
    rw [IntersectionPoset.val_ofFlat, ofDual_toDual, flat_insert, flat_indicesContaining]
    exact Set.subset_inter hiY (IntersectionPoset.le_iff.1 h.le)
  have hYZ : Y = Z := ((h.eq_or_eq hXZ.le hZY).resolve_left hXZ.ne').symm
  have hflat : ofDual Y.val = ofDual X.val ∩ A.hyperplane i := by
    rw [hYZ, IntersectionPoset.val_ofFlat, ofDual_toDual, flat_insert, flat_indicesContaining,
      Set.inter_comm]
  rw [hflat]
  exact (finrank_vectorSpan_inter_hyperplane hiX hne).symm

/-! ### Height is codimension -/

omit [Finite ι] in
/-- The dimension of a flat is at most the dimension of the ambient space. -/
theorem finrank_vectorSpan_le_card (X : A.IntersectionPoset) :
    finrank K (vectorSpan K (ofDual X.val)) ≤ Fintype.card d :=
  (Submodule.finrank_mono (le_top : vectorSpan K (ofDual X.val) ≤ ⊤)).trans_eq
    ((finrank_top _ _).trans (finrank_fintype_fun_eq_card K))

omit [Finite ι] in
/-- The whole space, as an element of the intersection poset, has dimension `Fintype.card d`. -/
theorem finrank_vectorSpan_space :
    finrank K (vectorSpan K (ofDual (IntersectionPoset.space A).val)) = Fintype.card d := by
  rw [IntersectionPoset.val_space, ofDual_toDual,
    AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top K _ _
      (AffineSubspace.span_univ K _ _),
    finrank_top, finrank_fintype_fun_eq_card]

namespace IntersectionPoset

/-- The codimension of a flat `X`: the dimension of the ambient space minus the dimension of
the direction of `X`. -/
noncomputable def codim (X : A.IntersectionPoset) : ℕ :=
  Fintype.card d - finrank K (vectorSpan K (ofDual X.val))

omit [Finite ι] in
/-- The codimension of a flat is the dimension of the ambient space minus the dimension of its
direction. -/
theorem codim_eq (X : A.IntersectionPoset) :
    codim X = Fintype.card d - finrank K (vectorSpan K (ofDual X.val)) :=
  (rfl)

omit [Finite ι] in
/-- The codimension and the dimension of a flat add up to the dimension of the ambient space. -/
theorem codim_add_finrank (X : A.IntersectionPoset) :
    codim X + finrank K (vectorSpan K (ofDual X.val)) = Fintype.card d :=
  Nat.sub_add_cancel (finrank_vectorSpan_le_card X)

omit [Finite ι] in
/-- The whole space has codimension zero. -/
@[simp]
theorem codim_space : codim (space A) = 0 := by
  simp [codim, finrank_vectorSpan_space]

end IntersectionPoset

/-- A flat other than the whole space is contained in some hyperplane. -/
theorem exists_hyperplane_of_ne_space {X : A.IntersectionPoset}
    (hX : X ≠ IntersectionPoset.space A) : ∃ i, ofDual X.val ⊆ A.hyperplane i := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨B, hB⟩ := IntersectionPoset.exists_flat_eq X
  have hBne : B.Nonempty := by
    rw [Finset.ne_empty_iff_nonempty.symm]
    intro hBe
    apply hX
    exact IntersectionPoset.ext (by simp [← hB, hBe])
  obtain ⟨i, hi⟩ := hBne
  exact ⟨i, hB ▸ subset_flat_iff.1 le_rfl i hi⟩

omit [Finite ι] in
/-- The whole space is the unique minimal element of the intersection poset. -/
theorem isMin_iff_eq_space {X : A.IntersectionPoset} :
    IsMin X ↔ X = IntersectionPoset.space A := by
  refine ⟨fun h ↦ le_antisymm (h (IntersectionPoset.space_le X)) (IntersectionPoset.space_le X),
    fun h ↦ h ▸ fun Y _ ↦ IntersectionPoset.space_le Y⟩

/-- A flat has codimension zero exactly when it is the whole space. -/
theorem IntersectionPoset.codim_eq_zero_iff {X : A.IntersectionPoset} :
    codim X = 0 ↔ X = space A := by
  constructor
  · intro h
    have hdim : finrank K (vectorSpan K (ofDual X.val)) = Fintype.card d := by
      have := codim_add_finrank X
      omega
    by_contra hX
    obtain ⟨i, hi⟩ := exists_hyperplane_of_ne_space hX
    have hdir : vectorSpan K (ofDual X.val) ≤ LinearMap.ker (A.normalDual i) := fun v hv ↦
      (LinearMap.mem_ker).2 (dotProduct_eq_zero_of_subset_hyperplane
        (nonempty X) hi hv)
    have hker : finrank K (LinearMap.ker (A.normalDual i)) + 1 = Fintype.card d := by
      classical
      have hne0 : A.normalDual i ≠ 0 := by
        intro h0
        refine A.normal_ne_zero i (dotProduct_eq_zero _ fun x ↦ ?_)
        simpa [normalDual_apply] using LinearMap.congr_fun h0 x
      simpa [finrank_fintype_fun_eq_card] using finrank_ker_add_one_of_ne_zero hne0
    have hlt : finrank K (vectorSpan K (ofDual X.val)) < Fintype.card d :=
      (Submodule.finrank_mono hdir).trans_lt (by omega)
    omega
  · rintro rfl
    exact codim_space

/-- Codimension rises by one along covers. -/
theorem IntersectionPoset.codim_eq_add_one_of_covBy {X Y : A.IntersectionPoset} (h : X ⋖ Y) :
    codim Y = codim X + 1 := by
  have hX := codim_add_finrank X
  have hY := codim_add_finrank Y
  have hdim := finrank_vectorSpan_eq_add_one_of_covBy h
  omega

/-- The intersection poset is graded by codimension. -/
noncomputable instance IntersectionPoset.instGradeMinOrder : GradeMinOrder ℕ A.IntersectionPoset :=
  GradeMinOrder.ofCovBy IntersectionPoset.codim
    (fun _ h ↦ (IntersectionPoset.codim_eq_zero_iff (A := A)).2 ((isMin_iff_eq_space (A := A)).1 h))
    fun _ _ h ↦ IntersectionPoset.codim_eq_add_one_of_covBy h

/-- Height in the intersection poset is codimension. -/
theorem height_add_finrank (X : A.IntersectionPoset) :
    Order.height X + finrank K (vectorSpan K (ofDual X.val)) = Fintype.card d := by
  have hgrade : (grade ℕ X : ℕ∞) = Order.height X := grade_eq_height X
  have hcodim : grade ℕ X = IntersectionPoset.codim X := GradeMinOrder.grade_ofCovBy _ _ _ X
  rw [← hgrade, hcodim]
  exact_mod_cast IntersectionPoset.codim_add_finrank X

/-- Codimension is the dimension of the span of the normals of the containing hyperplanes. -/
theorem IntersectionPoset.codim_eq_finrank_normalSpan (X : A.IntersectionPoset) :
    codim X = finrank K (A.normalSpan (ofDual X.val)) := by
  have h := finrank_vectorSpan_add_finrank_normalSpan X
  have h' := IntersectionPoset.codim_add_finrank X
  omega

/-- The grade of a flat is its codimension. -/
theorem grade_eq_codim (X : A.IntersectionPoset) :
    grade ℕ X = IntersectionPoset.codim X :=
  GradeMinOrder.grade_ofCovBy _ _ _ X

/-- Height of a flat is its codimension. -/
theorem height_eq_codim (X : A.IntersectionPoset) :
    Order.height X = IntersectionPoset.codim X := by
  rw [← grade_eq_height X, grade_eq_codim]

/-! ### Hyperplanes as covers of the whole space -/

/-- A cover raises the codimension by one, so in the graded intersection poset a flat covers
another exactly when it is above it and has codimension one more. -/
theorem covBy_iff_codim_eq_add_one {X Y : A.IntersectionPoset} :
    X ⋖ Y ↔ X ≤ Y ∧ IntersectionPoset.codim Y = IntersectionPoset.codim X + 1 := by
  rw [← grade_eq_codim, ← grade_eq_codim]
  exact ⟨fun h ↦ ⟨h.le, h.grade_eq_add_one⟩, fun ⟨hle, h⟩ ↦ hle.covBy_iff_grade_eq_add_one.2 h⟩

open Classical in
/-- The flat of a single hyperplane. -/
noncomputable def hyperplaneFlat (A : Arrangement K ι d) (i : ι) : A.IntersectionPoset :=
  IntersectionPoset.ofFlat A {i} (by simpa using hyperplane_nonempty A i)

omit [Finite ι] in
open Classical in
/-- The flat `hyperplaneFlat A i` is cut out by the hyperplane of `A` indexed by `i : ι`. -/
public theorem hyperplaneFlat_apply (A : Arrangement K ι d) (i : ι) :
    hyperplaneFlat A i =
      IntersectionPoset.ofFlat A {i} (by simpa using hyperplane_nonempty A i) :=
  by unfold hyperplaneFlat; rfl

open Classical in
omit [Finite ι] in
/-- The underlying set of a hyperplane, viewed as an element of the intersection poset, is the
hyperplane of A with index i. -/
@[simp]
theorem val_hyperplaneFlat (i : ι) :
    (hyperplaneFlat A i).val = toDual (A.hyperplane i) := by
  simp [hyperplaneFlat]

open Classical in
/-- A hyperplane has codimension one. -/
theorem codim_hyperplaneFlat (i : ι) : IntersectionPoset.codim (hyperplaneFlat A i) = 1 := by
  have := Fintype.ofFinite ι
  have hdim := finrank_vectorSpan_flat_add (A := A) (B := {i})
    (by simpa using hyperplane_nonempty A i)
  have hspan : finrank K (span K (A.normal '' (({i} : Finset ι) : Set ι))) = 1 := by
    rw [coe_singleton, image_singleton, finrank_span_singleton (A.normal_ne_zero i)]
  have hcod := IntersectionPoset.codim_add_finrank (hyperplaneFlat A i)
  have hflat : ofDual (hyperplaneFlat A i).val = A.hyperplane i := by simp
  rw [hflat] at hcod
  rw [flat_singleton] at hdim
  omega

open Classical in
/-- Every hyperplane covers the whole space. -/
theorem space_covBy_hyperplaneFlat (i : ι) :
    IntersectionPoset.space A ⋖ hyperplaneFlat A i :=
  (covBy_iff_codim_eq_add_one (A := A)).2
    ⟨IntersectionPoset.space_le _, by simp [codim_hyperplaneFlat]⟩

/-- A flat covers the whole space exactly when it has codimension one. -/
theorem space_covBy_iff {H : A.IntersectionPoset} :
    IntersectionPoset.space A ⋖ H ↔ IntersectionPoset.codim H = 1 := by
  rw [covBy_iff_codim_eq_add_one]
  simp

open Classical in
/-- A cover of the whole space is a hyperplane of the arrangement. -/
theorem exists_eq_hyperplaneFlat_of_space_covBy {H : A.IntersectionPoset}
    (hH : IntersectionPoset.space A ⋖ H) : ∃ i, H = hyperplaneFlat A i := by
  have := Fintype.ofFinite ι
  have hne : H ≠ IntersectionPoset.space A := hH.ne'
  obtain ⟨i, hi⟩ := exists_hyperplane_of_ne_space hne
  refine ⟨i, ?_⟩
  have hle : hyperplaneFlat A i ≤ H := IntersectionPoset.le_iff.2 (by simpa using hi)
  exact (hH.eq_or_eq (IntersectionPoset.space_le (hyperplaneFlat A i)) hle).resolve_left
    (space_covBy_hyperplaneFlat (A := A) i).ne.symm |>.symm

/-- A flat is the least upper bound of the hyperplanes that contain it, which are the covers of
the whole space below the flat. -/
theorem isLUB_covBy_space (X : A.IntersectionPoset) :
    IsLUB {H | IntersectionPoset.space A ⋖ H ∧ H ≤ X} X := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨fun H hH ↦ hH.2, fun Y hY ↦ IntersectionPoset.le_iff.2 ?_⟩
  rw [← flat_indicesContaining X, subset_flat_iff]
  intro i hi
  have hHX : hyperplaneFlat A i ≤ X :=
    IntersectionPoset.le_iff.2 (by simpa using mem_indicesContaining.1 hi)
  have hHY : hyperplaneFlat A i ≤ Y :=
    hY ⟨space_covBy_hyperplaneFlat (A := A) i, hHX⟩
  simpa using IntersectionPoset.le_iff.1 hHY

/-! ### Characteristic polynomials of isomorphic intersection posets -/

/-- An order isomorphism between the intersection posets of arrangements in spaces of the same
dimension preserves the dimension of every flat. -/
theorem finrank_vectorSpan_eq_of_orderIso {K' ι' d' : Type*} [Field K'] [Finite ι'] [Fintype d']
    (A' : Arrangement K' ι' d') (hd : Fintype.card d = Fintype.card d')
    (e : A.IntersectionPoset ≃o A'.IntersectionPoset) (X : A.IntersectionPoset) :
    finrank K (vectorSpan K (ofDual X.val)) =
      finrank K' (vectorSpan K' (ofDual (e X).val)) := by
  have hX := IntersectionPoset.codim_add_finrank (A := A) X
  have hX' := IntersectionPoset.codim_add_finrank (A := A') (e X)
  have hcod : IntersectionPoset.codim X = IntersectionPoset.codim (e X) := by
    apply Nat.cast_injective (R := ℕ∞)
    rw [← height_eq_codim, ← height_eq_codim, Order.height_orderIso]
  omega

/-- The characteristic polynomial depends only on the intersection poset and the dimension of the
ambient space, even for arrangements over different fields. -/
theorem charPoly_eq_of_orderIso {K' ι' d' : Type*} [Field K'] [Finite ι'] [Fintype d']
    (A' : Arrangement K' ι' d') (hd : Fintype.card d = Fintype.card d')
    (e : A.IntersectionPoset ≃o A'.IntersectionPoset) : A.charPoly = A'.charPoly := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite ι'
  have hbot : e (IntersectionPoset.space A) = IntersectionPoset.space A' :=
    e.map_bot' IntersectionPoset.space_le IntersectionPoset.space_le
  simp only [charPoly_def]
  refine Finset.sum_equiv e.toEquiv (fun _ ↦ by simp) fun X _ ↦ ?_
  simp only [← hbot, RelIso.coe_fn_toEquiv, ← OrderIso.mu_map e,
    finrank_vectorSpan_eq_of_orderIso A' hd e X]

/-! ### Central arrangements -/

omit [Finite ι] in
/-- An arrangement is *central* when all of its hyperplanes have a common point. -/
def IsCentral (A : Arrangement K ι d) : Prop :=
  ∃ p, ∀ i, p ∈ A.hyperplane i

omit [Finite ι] in
/-- An arrangement is central exactly when there is a point on all of its hyperplanes. -/
theorem isCentral_iff_exists (A : Arrangement K ι d) : A.IsCentral ↔ ∃ p, ∀ i, p ∈ A.hyperplane i :=
  Iff.rfl

omit [Finite ι] in
/-- A finite arrangement is central exactly when the flat of all its indices is nonempty. -/
theorem isCentral_iff [Fintype ι] (A : Arrangement K ι d) : A.IsCentral ↔ (A.flat univ).Nonempty :=
  ⟨fun ⟨p, hp⟩ ↦ ⟨p, mem_flat.2 fun i _ ↦ mem_hyperplane.1 (hp i)⟩,
    fun ⟨p, hp⟩ ↦ ⟨p, fun i ↦ mem_hyperplane.2 (mem_flat.1 hp i (mem_univ i))⟩⟩

omit [Finite ι] in
/-- A common point of the hyperplanes lies in every flat. -/
theorem mem_flat_of_forall_mem_hyperplane (A : Arrangement K ι d) {B : Finset ι} {p : d → K}
    (hp : ∀ i, p ∈ A.hyperplane i) : p ∈ A.flat B :=
  mem_flat.2 fun _ _ ↦ mem_hyperplane.1 (hp _)

omit [Finite ι] in
/-- Every intersection of hyperplanes of a central arrangement is nonempty. -/
theorem IsCentral.nonempty_flat (hA : A.IsCentral) (B : Finset ι) : (A.flat B).Nonempty :=
  let ⟨_, hp⟩ := hA
  ⟨_, mem_flat_of_forall_mem_hyperplane A hp⟩


omit [Finite ι] in
/-- A common point of all the hyperplanes lies in every flat. -/
theorem IntersectionPoset.mem_of_forall_mem_hyperplane {p : d → K} (hp : ∀ i, p ∈ A.hyperplane i)
    (X : A.IntersectionPoset) : p ∈ ofDual X.val := by
  obtain ⟨B, hB⟩ := IntersectionPoset.exists_flat_eq X
  rw [← hB]
  exact mem_flat_of_forall_mem_hyperplane A hp

open Classical in
omit [Finite ι] in
/-- The intersection of two flats of a central arrangement is nonempty. -/
theorem nonempty_inter_of_isCentral (hA : A.IsCentral) (X Y : A.IntersectionPoset) :
    (ofDual X.val ∩ ofDual Y.val).Nonempty := by
  obtain ⟨p, hp⟩ := (isCentral_iff_exists A).1 hA
  exact ⟨p, IntersectionPoset.mem_of_forall_mem_hyperplane hp X,
    IntersectionPoset.mem_of_forall_mem_hyperplane hp Y⟩

open Classical in
/-- The intersection of two flats is cut out by the hyperplanes containing either of them. -/
theorem flat_indicesContaining_union (X Y : A.IntersectionPoset) :
    A.flat (A.indicesContaining (ofDual X.val) ∪ A.indicesContaining (ofDual Y.val)) =
      ofDual X.val ∩ ofDual Y.val := by
  rw [flat_union, flat_indicesContaining, flat_indicesContaining]

open Classical in
/-- The join of two flats of a central arrangement, as their intersection. -/
noncomputable def IntersectionPoset.supCentral (hA : A.IsCentral) (X Y : A.IntersectionPoset) :
    A.IntersectionPoset :=
  ofFlat A (A.indicesContaining (ofDual X.val) ∪ A.indicesContaining (ofDual Y.val)) <| by
    rw [flat_indicesContaining_union]
    exact nonempty_inter_of_isCentral hA X Y

open Classical in
/-- When `A` is central (`hA`), the join of flats `X` and `Y` is the flat cut out by the
hyperplanes containing either of them. -/
public theorem IntersectionPoset.supCentral_apply (hA : A.IsCentral)
    (X Y : A.IntersectionPoset) :
    supCentral hA X Y =
      ofFlat A (A.indicesContaining (ofDual X.val) ∪ A.indicesContaining (ofDual Y.val)) (by
        rw [flat_indicesContaining_union]
        exact nonempty_inter_of_isCentral hA X Y) :=
  by unfold supCentral; rfl

open Classical in
/-- In a central arrangement, the join of two flats is their intersection as sets. -/
@[simp]
theorem IntersectionPoset.val_supCentral (hA : A.IsCentral) (X Y : A.IntersectionPoset) :
    ofDual (supCentral hA X Y).val = ofDual X.val ∩ ofDual Y.val := by
  simp [supCentral, flat_indicesContaining_union]

open Classical in
/-- The meet of two flats of a central arrangement: the intersection of the hyperplanes containing
both. -/
noncomputable def IntersectionPoset.infCentral (hA : A.IsCentral) (X Y : A.IntersectionPoset) :
    A.IntersectionPoset :=
  ofFlat A (A.indicesContaining (ofDual X.val ∪ ofDual Y.val))
    (IsCentral.nonempty_flat hA _)

open Classical in
/-- When `A` is central (`hA`), the meet of flats `X` and `Y` is the flat cut out by the
hyperplanes containing both of them. -/
public theorem IntersectionPoset.infCentral_apply (hA : A.IsCentral)
    (X Y : A.IntersectionPoset) :
    infCentral hA X Y =
      ofFlat A (A.indicesContaining (ofDual X.val ∪ ofDual Y.val))
        (IsCentral.nonempty_flat hA _) :=
  by unfold infCentral; rfl

open Classical in
/-- In a central arrangement, the first of two flats is below their join. -/
theorem IntersectionPoset.le_supCentral_left (hA : A.IsCentral) (X Y : A.IntersectionPoset) :
    X ≤ supCentral hA X Y :=
  le_iff.2 <| by simp

open Classical in
/-- In a central arrangement, the second of two flats is below their join. -/
theorem IntersectionPoset.le_supCentral_right (hA : A.IsCentral) (X Y : A.IntersectionPoset) :
    Y ≤ supCentral hA X Y :=
  le_iff.2 <| by simp

open Classical in
/-- In a central arrangement, an upper bound of two flats is an upper bound of their join. -/
theorem IntersectionPoset.supCentral_le (hA : A.IsCentral) {X Y Z : A.IntersectionPoset}
    (hX : X ≤ Z) (hY : Y ≤ Z) : supCentral hA X Y ≤ Z :=
  le_iff.2 <| by
    simpa using subset_inter (le_iff.1 hX) (le_iff.1 hY)

open Classical in
/-- In a central arrangement, the meet of two flats contains the first flat. -/
theorem IntersectionPoset.subset_infCentral (hA : A.IsCentral) (X Y : A.IntersectionPoset) :
    ofDual X.val ⊆ ofDual (infCentral hA X Y).val := by
  simp only [infCentral, val_ofFlat, ofDual_toDual]
  exact subset_flat_iff.2 fun i hi ↦
    subset_union_left.trans (mem_indicesContaining.1 hi)

open Classical in
/-- In a central arrangement, the meet of two flats is below the first flat. -/
theorem IntersectionPoset.infCentral_le_left (hA : A.IsCentral) (X Y : A.IntersectionPoset) :
    infCentral hA X Y ≤ X :=
  le_iff.2 (subset_infCentral hA X Y)

open Classical in
/-- In a central arrangement, the meet of two flats is below the second flat. -/
theorem IntersectionPoset.infCentral_le_right (hA : A.IsCentral) (X Y : A.IntersectionPoset) :
    infCentral hA X Y ≤ Y :=
  le_iff.2 <| by
    simp only [infCentral, val_ofFlat, ofDual_toDual]
    exact subset_flat_iff.2 fun i hi ↦
      subset_union_right.trans (mem_indicesContaining.1 hi)

open Classical in
/-- In a central arrangement, a lower bound of two flats is a lower bound of their meet. -/
theorem IntersectionPoset.le_infCentral (hA : A.IsCentral) {X Y Z : A.IntersectionPoset}
    (hX : Z ≤ X) (hY : Z ≤ Y) : Z ≤ infCentral hA X Y :=
  le_iff.2 <| by
    intro p hp
    rw [← flat_indicesContaining Z, mem_flat]
    intro i hi
    have hpinf : p ∈ ofDual (infCentral hA X Y).val := hp
    rw [infCentral, val_ofFlat, ofDual_toDual, mem_flat] at hpinf
    refine hpinf i (mem_indicesContaining.2 ?_)
    exact (union_subset (le_iff.1 hX) (le_iff.1 hY)).trans (mem_indicesContaining.1 hi)

open Classical in
/-- In a central arrangement, the meet of two flats is the intersection of all hyperplanes
containing both flats. -/
@[simp]
theorem IntersectionPoset.val_infCentral (hA : A.IsCentral) (X Y : A.IntersectionPoset) :
    ofDual (infCentral hA X Y).val =
      A.flat (A.indicesContaining (ofDual X.val ∪ ofDual Y.val)) := by
  rw [infCentral, val_ofFlat, ofDual_toDual]

/-- The intersection poset of a central arrangement is a lattice: the join is the intersection of
flats, and the meet is the intersection of the hyperplanes containing both. -/
@[expose, instance_reducible]
noncomputable def latticeOfIsCentral (hA : A.IsCentral) : Lattice A.IntersectionPoset where
  toPartialOrder := inferInstance
  sup := IntersectionPoset.supCentral hA
  le_sup_left := IntersectionPoset.le_supCentral_left hA
  le_sup_right := IntersectionPoset.le_supCentral_right hA
  sup_le := fun _ _ _ ↦ IntersectionPoset.supCentral_le hA
  inf := IntersectionPoset.infCentral hA
  inf_le_left := IntersectionPoset.infCentral_le_left hA
  inf_le_right := IntersectionPoset.infCentral_le_right hA
  le_inf := fun _ _ _ ↦ IntersectionPoset.le_infCentral hA

omit [Finite ι] in
/-- The atoms of the intersection poset are the covers of the whole space. -/
theorem isAtom_iff_space_covBy {H : A.IntersectionPoset} :
    IsAtom H ↔ IntersectionPoset.space A ⋖ H := by
  rw [← bot_covBy_iff, IntersectionPoset.bot_eq_space]

/-- The intersection poset of any finite arrangement is atomistic. -/
theorem isAtomistic :
    IsAtomistic A.IntersectionPoset := by
  refine ⟨fun X ↦ ⟨{H | IntersectionPoset.space A ⋖ H ∧ H ≤ X}, isLUB_covBy_space X, ?_⟩⟩
  intro H hH
  exact isAtom_iff_space_covBy.2 hH.1

omit [Finite ι] in
/-- If two flats meet, the direction of their intersection is the intersection of their
directions. -/
theorem vectorSpan_inter_eq_inf_of_nonempty {X Y : A.IntersectionPoset}
    (hne : (ofDual X.val ∩ ofDual Y.val).Nonempty) :
    vectorSpan K (ofDual X.val ∩ ofDual Y.val) =
      vectorSpan K (ofDual X.val) ⊓ vectorSpan K (ofDual Y.val) := by
  obtain ⟨p, hpX, hpY⟩ := hne
  ext v
  constructor
  · intro hv
    exact ⟨vectorSpan_mono K inter_subset_left hv, vectorSpan_mono K inter_subset_right hv⟩
  · rintro ⟨hvX, hvY⟩
    have hpX' : p + v ∈ ofDual X.val :=
      IntersectionPoset.add_mem_of_mem_vectorSpan X hpX hvX
    have hpY' : p + v ∈ ofDual Y.val :=
      IntersectionPoset.add_mem_of_mem_vectorSpan Y hpY hvY
    simpa [vsub_eq_sub] using
      vsub_mem_vectorSpan K (mem_inter hpX' hpY') (mem_inter hpX hpY)

open Classical in
/-- The direction of a flat is the dual coannihilator of the normal forms of all hyperplanes
containing the flat. -/
theorem vectorSpan_eq_dualCoannihilator_indicesContaining (X : A.IntersectionPoset) :
    vectorSpan K (ofDual X.val) =
      (span K (A.normalDual ''
        (A.indicesContaining (ofDual X.val) : Set ι))).dualCoannihilator := by
  have hflat := flat_indicesContaining X
  have h := vectorSpan_flat_eq_dualCoannihilator (hflat ▸ IntersectionPoset.nonempty X)
  rwa [hflat] at h

open Classical in
private lemma span_normalDual_indicesContaining (X : A.IntersectionPoset) :
    span K (A.normalDual '' (A.indicesContaining (ofDual X.val) : Set ι)) =
      (A.normalSpan (ofDual X.val)).map (dotProductEquiv K d).toLinearMap := by
  rw [normalSpan, span_normalDual_eq_map]

open Classical in
private lemma normal_mem_sup_normalSpan {X Y : A.IntersectionPoset} {i : ι}
    (horth : ∀ v ∈ vectorSpan K (ofDual X.val) ⊓ vectorSpan K (ofDual Y.val),
      A.normal i ⬝ᵥ v = 0) :
    A.normal i ∈ span K (A.normal '' (A.indicesContaining (ofDual X.val) : Set ι) ∪
      A.normal '' (A.indicesContaining (ofDual Y.val) : Set ι)) := by
  -- Orthogonality to the intersection of directions means the dual form lies in the sum of
  -- the annihilators, which are the duals of the two normal spans.
  have hdual : A.normalDual i ∈
      (span K (A.normalDual ''
        (A.indicesContaining (ofDual X.val) : Set ι))).dualCoannihilator.dualAnnihilator ⊔
      (span K (A.normalDual ''
        (A.indicesContaining (ofDual Y.val) : Set ι))).dualCoannihilator.dualAnnihilator := by
    have hmem : A.normalDual i ∈
        (vectorSpan K (ofDual X.val) ⊓ vectorSpan K (ofDual Y.val)).dualAnnihilator := by
      rw [mem_dualAnnihilator]
      intro v hv
      simpa [normalDual_apply] using horth v hv
    rwa [vectorSpan_eq_dualCoannihilator_indicesContaining X,
      vectorSpan_eq_dualCoannihilator_indicesContaining Y, Subspace.dualAnnihilator_inf_eq] at hmem
  -- Translate the dual statement back to normals.
  rw [Subspace.dualCoannihilator_dualAnnihilator_eq,
    Subspace.dualCoannihilator_dualAnnihilator_eq, span_normalDual_indicesContaining X,
    span_normalDual_indicesContaining Y, ← Submodule.map_sup] at hdual
  obtain ⟨w, hw, hwi⟩ := hdual
  have : w = A.normal i := (dotProductEquiv K d).injective hwi
  have hw' : w ∈ span K (A.normal '' (A.indicesContaining (ofDual X.val) : Set ι) ∪
      A.normal '' (A.indicesContaining (ofDual Y.val) : Set ι)) := by
    simpa [normalSpan, span_union] using hw
  exact this ▸ hw'

open Classical in
/-- For a central arrangement, the normals of the hyperplanes containing `X ∩ Y` span
`N(X) + N(Y)`. -/
theorem normalSpan_inter_eq_sup (hA : A.IsCentral) (X Y : A.IntersectionPoset) :
    A.normalSpan (ofDual X.val ∩ ofDual Y.val) =
      A.normalSpan (ofDual X.val) ⊔ A.normalSpan (ofDual Y.val) := by
  have hne := nonempty_inter_of_isCentral hA X Y
  have hdir := vectorSpan_inter_eq_inf_of_nonempty hne
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · -- A normal orthogonal to the direction of the intersection lies in the sum.
    rw [normalSpan, normalSpan, normalSpan, ← span_union, span_le]
    rintro _ ⟨i, hi, rfl⟩
    have hi' : ofDual X.val ∩ ofDual Y.val ⊆ A.hyperplane i := mem_indicesContaining.1 hi
    exact normal_mem_sup_normalSpan fun v hv ↦
      dotProduct_eq_zero_of_subset_hyperplane hne hi' (hdir ▸ hv)
  · rw [normalSpan, span_le]
    rintro _ ⟨i, hi, rfl⟩
    exact subset_span ⟨i, mem_indicesContaining.2
      (inter_subset_left.trans (mem_indicesContaining.1 hi)), rfl⟩
  · rw [normalSpan, span_le]
    rintro _ ⟨i, hi, rfl⟩
    exact subset_span ⟨i, mem_indicesContaining.2
      (inter_subset_right.trans (mem_indicesContaining.1 hi)), rfl⟩

/-- The normals of the hyperplanes containing the meet of two flats lie in `N(X) ∩ N(Y)`. -/
theorem normalSpan_infCentral_le (hA : A.IsCentral) (X Y : A.IntersectionPoset) :
    A.normalSpan (ofDual (IntersectionPoset.infCentral hA X Y).val) ≤
      A.normalSpan (ofDual X.val) ⊓ A.normalSpan (ofDual Y.val) := by
  classical
  rw [normalSpan, span_le]
  rintro _ ⟨i, hi, rfl⟩
  have hXY : ofDual X.val ∪ ofDual Y.val ⊆
      ofDual (IntersectionPoset.infCentral hA X Y).val :=
    union_subset (IntersectionPoset.subset_infCentral hA X Y) (by
      simpa using IntersectionPoset.le_iff.1 (IntersectionPoset.infCentral_le_right hA X Y))
  have hiX : ofDual X.val ⊆ A.hyperplane i :=
    subset_union_left.trans (hXY.trans (mem_indicesContaining.1 hi))
  have hiY : ofDual Y.val ⊆ A.hyperplane i :=
    subset_union_right.trans (hXY.trans (mem_indicesContaining.1 hi))
  exact ⟨subset_span ⟨i, mem_indicesContaining.2 hiX, rfl⟩,
    subset_span ⟨i, mem_indicesContaining.2 hiY, rfl⟩⟩

/-- Codimension is submodular on the lattice of a central arrangement. -/
theorem codim_supCentral_add_codim_infCentral_le (hA : A.IsCentral) (X Y : A.IntersectionPoset) :
    IntersectionPoset.codim (IntersectionPoset.supCentral hA X Y) +
      IntersectionPoset.codim (IntersectionPoset.infCentral hA X Y) ≤
      IntersectionPoset.codim X + IntersectionPoset.codim Y := by
  have hsup : IntersectionPoset.codim (IntersectionPoset.supCentral hA X Y) =
      finrank K ↥(A.normalSpan (ofDual X.val) ⊔ A.normalSpan (ofDual Y.val)) := by
    rw [IntersectionPoset.codim_eq_finrank_normalSpan, IntersectionPoset.val_supCentral,
      normalSpan_inter_eq_sup hA]
  have hinf : IntersectionPoset.codim (IntersectionPoset.infCentral hA X Y) ≤
      finrank K ↥(A.normalSpan (ofDual X.val) ⊓ A.normalSpan (ofDual Y.val)) := by
    rw [IntersectionPoset.codim_eq_finrank_normalSpan]
    exact Submodule.finrank_mono (normalSpan_infCentral_le hA X Y)
  have hX := IntersectionPoset.codim_eq_finrank_normalSpan X
  have hY := IntersectionPoset.codim_eq_finrank_normalSpan Y
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq
    (A.normalSpan (ofDual X.val)) (A.normalSpan (ofDual Y.val))
  omega

/-- The lattice of a central arrangement is upper semimodular. -/
theorem isUpperModularLattice_of_isCentral (hA : A.IsCentral) :
    @IsUpperModularLattice A.IntersectionPoset (latticeOfIsCentral hA) :=
  @IsUpperModularLattice.mk A.IntersectionPoset (latticeOfIsCentral hA) fun {X Y} hXY ↦ by
    have hXY' : IntersectionPoset.infCentral hA X Y ⋖ X := hXY
    have hnle : ¬ X ≤ Y := by
      intro hle
      exact hXY'.ne (le_antisymm (IntersectionPoset.infCentral_le_left hA X Y)
        (IntersectionPoset.le_infCentral hA le_rfl hle))
    have hlt : Y < IntersectionPoset.supCentral hA X Y :=
      lt_of_le_of_ne (IntersectionPoset.le_supCentral_right hA X Y) fun h ↦
        hnle (h ▸ IntersectionPoset.le_supCentral_left hA X Y)
    have hcodXY := (covBy_iff_codim_eq_add_one (A := A)).1 hXY'
    have hsub := codim_supCentral_add_codim_infCentral_le hA X Y
    have hgrade : grade ℕ Y < grade ℕ (IntersectionPoset.supCentral hA X Y) :=
      grade_strictMono hlt
    have hsup_ge : IntersectionPoset.codim Y + 1 ≤
        IntersectionPoset.codim (IntersectionPoset.supCentral hA X Y) := by
      rw [← grade_eq_codim, ← grade_eq_codim]
      omega
    have hsup_le : IntersectionPoset.codim (IntersectionPoset.supCentral hA X Y) ≤
        IntersectionPoset.codim Y + 1 := by
      omega
    exact (covBy_iff_codim_eq_add_one (A := A)).2 ⟨hlt.le, le_antisymm hsup_le hsup_ge⟩

/-- The lattice of a central arrangement uses the existing partial order of the intersection
poset. -/
theorem toPartialOrder_latticeOfIsCentral (hA : A.IsCentral) :
    (latticeOfIsCentral hA).toPartialOrder =
      (inferInstance : PartialOrder A.IntersectionPoset) :=
  -- The lattice was constructed with the existing partial order.
  rfl

open Classical in
/-- The intersection poset of a central arrangement is a geometric lattice: it is an atomistic
upper semimodular lattice extending the existing order, graded by codimension. Its join is the
intersection of flats, and its meet is the intersection of the hyperplanes containing both. -/
theorem exists_lattice (hA : A.IsCentral) :
    ∃ L : Lattice A.IntersectionPoset,
      L.toPartialOrder = (inferInstance : PartialOrder A.IntersectionPoset) ∧
      (∀ X Y : A.IntersectionPoset, ofDual (L.sup X Y).val =
        ofDual X.val ∩ ofDual Y.val) ∧
      (∀ X Y : A.IntersectionPoset, ofDual (L.inf X Y).val =
        A.flat (A.indicesContaining (ofDual X.val ∪ ofDual Y.val))) ∧
      IsAtomistic A.IntersectionPoset ∧
      @IsUpperModularLattice A.IntersectionPoset L ∧
      (∀ X : A.IntersectionPoset, Order.height X = IntersectionPoset.codim X) :=
  ⟨latticeOfIsCentral hA, toPartialOrder_latticeOfIsCentral hA,
    fun X Y ↦ IntersectionPoset.val_supCentral hA X Y,
    fun X Y ↦ IntersectionPoset.val_infCentral hA X Y,
    isAtomistic, isUpperModularLattice_of_isCentral hA, height_eq_codim⟩

end TauCeti.Arrangement
