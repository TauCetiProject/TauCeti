/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Atoms
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.Order.ModularLattice
public import TauCeti.Combinatorics.HyperplaneArrangement.Basic
public import TauCeti.Order.Grade
import TauCeti.LinearAlgebra.Dimension.RankNullity
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.Order.Grade.Height
import TauCeti.Order.ModularLattice.Grade

import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra

/-!
# The geometric lattice of a hyperplane arrangement

For a field `K`, an index type `ι` and a finite coordinate type `d`, a nonempty flat `X` of
a hyperplane arrangement is a coset of the common kernel of the normals of the hyperplanes
containing `X`. Consequently the codimension of `X` is the dimension of the span `N(X)` of those
normals, covers in the intersection poset raise the codimension by one, and `Order.height X` is
the codimension of `X`. Every flat is the least upper bound of the hyperplanes that contain it, and
those hyperplanes are the covers of the whole space below the flat.

If the index type is finite and the arrangement is central, every intersection of
hyperplanes is nonempty, so the intersection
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
* `TauCeti.Arrangement.latticeOfIsCentral`: for finite `ι` and a central arrangement, the lattice
  structure on its intersection poset.

## Main results

* `TauCeti.Arrangement.height_add_finrank`: height in the intersection poset is codimension.
* `TauCeti.Arrangement.isLUB_space_covBy`: a flat is the least upper bound of the hyperplanes
  containing it.
* `TauCeti.Arrangement.IntersectionPoset.isMax_iff_codim_eq`: the maximal elements of the
  intersection poset are the flats whose codimension is the dimension of the span of all normals.
* `TauCeti.Arrangement.IntersectionPoset.exists_codim_eq`: there are flats of every codimension up
  to that dimension.
* `TauCeti.Arrangement.charPoly_eq_of_orderIso`: arrangements in spaces of the same dimension whose
  intersection posets are isomorphic have the same characteristic polynomial.
* `TauCeti.Arrangement.exists_geometricLattice_of_isCentral`:
  the intersection poset of a central arrangement is an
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

/-- The linear form of a normal is its image under the equivalence given by the dot product. -/
theorem normalDual_def [DecidableEq d] (A : Arrangement K ι d) (i : ι) :
    A.normalDual i = dotProductEquiv K d (A.normal i) := by
  ext x
  rfl

/-- The span of a set of normal forms is the image under `dotProductEquiv` of the span of the
corresponding normals. -/
theorem span_normalDual_eq_map [DecidableEq d] (A : Arrangement K ι d) (s : Set ι) :
    span K (A.normalDual '' s) =
      (span K (A.normal '' s)).map (dotProductEquiv K d).toLinearMap := by
  rw [← span_image_linearEquiv, image_image]
  have hdual : A.normalDual = fun i ↦ (dotProductEquiv K d) (A.normal i) :=
    funext (normalDual_def A)
  rw [hdual]

open Classical in
/-- A set of normal forms spans a space of the same dimension as the corresponding normals. -/
theorem finrank_span_normalDual (A : Arrangement K ι d) (s : Set ι) :
    finrank K (span K (A.normalDual '' s)) = finrank K (span K (A.normal '' s)) := by
  rw [span_normalDual_eq_map, LinearEquiv.finrank_map_eq]

/-- A normal lies in the span of a set of normals exactly when its linear form lies in the span
of the corresponding linear forms. -/
theorem normal_mem_span_iff_normalDual_mem (A : Arrangement K ι d) {s : Set ι} {i : ι} :
    A.normal i ∈ span K (A.normal '' s) ↔ A.normalDual i ∈ span K (A.normalDual '' s) := by
  classical
  rw [span_normalDual_eq_map, normalDual_def, Submodule.mem_map_equiv,
    LinearEquiv.symm_apply_apply]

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
theorem normalSpan_def [Finite ι] (A : Arrangement K ι d) (s : Set (d → K)) :
    A.normalSpan s = span K (A.normal '' (A.indicesContaining s : Set ι)) :=
  (rfl)

/-- A larger set is contained in fewer hyperplanes of the arrangement. -/
theorem indicesContaining_antitone [Finite ι] (A : Arrangement K ι d) :
    Antitone A.indicesContaining := by
  intro s t h i hi
  exact mem_indicesContaining.2 (h.trans (mem_indicesContaining.1 hi))

/-- The span of the normals of the hyperplanes containing a set decreases as the set grows. -/
theorem normalSpan_antitone [Finite ι] (A : Arrangement K ι d) :
    Antitone A.normalSpan := by
  intro s t h
  rw [normalSpan_def, normalSpan_def]
  exact span_mono (image_mono (Finset.coe_subset.2 (A.indicesContaining_antitone h)))

/-! ### Direction of a flat -/

variable {A : Arrangement K ι d}

/-- If a set is contained in a hyperplane, the normal of that hyperplane is orthogonal to
every direction of the set. -/
theorem dotProduct_eq_zero_of_subset_hyperplane {s : Set (d → K)} {i : ι}
    (h : s ⊆ A.hyperplane i) {v : d → K} (hv : v ∈ vectorSpan K s) :
    A.normal i ⬝ᵥ v = 0 := by
  rw [vectorSpan_def] at hv
  refine Matrix.dotProduct_eq_zero_of_mem_span ?_ hv
  rintro _ ⟨q, hq, p, hp, rfl⟩
  simp [vsub_eq_sub, dotProduct_sub, mem_hyperplane.1 (h hp), mem_hyperplane.1 (h hq)]

/-- A vector lies in the direction of a nonempty flat exactly when it is orthogonal to every
normal of a set of hyperplanes cutting out the flat. -/
theorem mem_vectorSpan_flat {B : Finset ι} (hB : (A.flat B).Nonempty) {v : d → K} :
    v ∈ vectorSpan K (A.flat B) ↔ ∀ i ∈ B, A.normal i ⬝ᵥ v = 0 := by
  obtain ⟨p, hp⟩ := hB
  constructor
  · exact fun hv i hi ↦
      dotProduct_eq_zero_of_subset_hyperplane (subset_flat_iff.1 le_rfl i hi) hv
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
  rw [SetLike.ext'_iff, Submodule.coe_dualCoannihilator_span]
  ext v
  simp [mem_vectorSpan_flat hB]

/-- The dimension of a nonempty flat and the dimension of the span of the corresponding normals
add up to the dimension of the ambient space. -/
theorem finrank_vectorSpan_flat_add_finrank_span_normal {B : Finset ι} (hB : (A.flat B).Nonempty) :
    finrank K (vectorSpan K (A.flat B)) + finrank K (span K (A.normal '' (B : Set ι))) =
      Fintype.card d := by
  classical
  rw [vectorSpan_flat_eq_dualCoannihilator hB, add_comm,
    ← finrank_span_normalDual A (B : Set ι),
    Subspace.finrank_add_finrank_dualCoannihilator_eq,
    Module.finrank_fintype_fun_eq_card]

/-- A normal lies in the span of the normals cutting out a nonempty flat exactly when it is
orthogonal to the direction of that flat. -/
theorem normal_mem_span_iff_forall_dotProduct_eq_zero {B : Finset ι}
    (hB : (A.flat B).Nonempty) {i : ι} :
    A.normal i ∈ span K (A.normal '' (B : Set ι)) ↔
      ∀ v ∈ vectorSpan K (A.flat B), A.normal i ⬝ᵥ v = 0 := by
  rw [normal_mem_span_iff_normalDual_mem A]
  constructor
  · intro h v hv
    rw [vectorSpan_flat_eq_dualCoannihilator hB] at hv
    exact (mem_dualCoannihilator v).1 hv _ h
  · intro h
    have hmem : A.normalDual i ∈
        (span K (A.normalDual '' (B : Set ι))).dualCoannihilator.dualAnnihilator := by
      rw [mem_dualAnnihilator]
      intro v hv
      exact h v (by rwa [vectorSpan_flat_eq_dualCoannihilator hB])
    rwa [Subspace.dualCoannihilator_dualAnnihilator_eq] at hmem

/-- If a nonempty flat is contained in a hyperplane, the normal of that hyperplane lies in the span
of the normals of any set of hyperplanes cutting out the flat. -/
theorem normal_mem_span_of_flat_subset {B : Finset ι} (hB : (A.flat B).Nonempty) {i : ι}
    (h : A.flat B ⊆ A.hyperplane i) : A.normal i ∈ span K (A.normal '' (B : Set ι)) :=
  (normal_mem_span_iff_forall_dotProduct_eq_zero hB).2 fun _ hv ↦
    dotProduct_eq_zero_of_subset_hyperplane h hv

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

/-- If two flats meet, the direction of their intersection is the intersection of their
directions. -/
theorem vectorSpan_inter_eq_inf_of_nonempty {X Y : A.IntersectionPoset}
    (hne : (ofDual X.val ∩ ofDual Y.val).Nonempty) :
    vectorSpan K (ofDual X.val ∩ ofDual Y.val) =
      vectorSpan K (ofDual X.val) ⊓ vectorSpan K (ofDual Y.val) := by
  classical
  obtain ⟨B, hB⟩ := IntersectionPoset.exists_flat_eq X
  obtain ⟨C, hC⟩ := IntersectionPoset.exists_flat_eq Y
  rw [← hB, ← hC] at hne ⊢
  have hBC : (A.flat (B ∪ C)).Nonempty := by rwa [flat_union]
  have hBn : (A.flat B).Nonempty := hne.mono inter_subset_left
  have hCn : (A.flat C).Nonempty := hne.mono inter_subset_right
  ext v
  rw [← flat_union, Submodule.mem_inf, mem_vectorSpan_flat hBC, mem_vectorSpan_flat hBn,
    mem_vectorSpan_flat hCn]
  simp only [Finset.mem_union]
  constructor
  · intro h
    exact ⟨fun i hi ↦ h i (Or.inl hi), fun i hi ↦ h i (Or.inr hi)⟩
  · rintro ⟨h₁, h₂⟩ i (hi | hi)
    · exact h₁ i hi
    · exact h₂ i hi

/-! ### Flats as intersections of containing hyperplanes -/

section FiniteIndices

variable [Finite ι]

open Classical in
/-- A nonempty flat is the intersection of the hyperplanes that contain it. -/
@[simp]
theorem flat_indicesContaining (X : A.IntersectionPoset) :
    A.flat (A.indicesContaining (ofDual X.val)) = ofDual X.val := by
  obtain ⟨B, hB⟩ := IntersectionPoset.exists_flat_eq X
  refine subset_antisymm ?_ (subset_flat_iff.2 fun i hi ↦ mem_indicesContaining.1 hi)
  rw [← hB]
  exact flat_antitone A fun i hi ↦
    mem_indicesContaining.2 (hB ▸ subset_flat_iff.1 le_rfl i hi)

/-- One flat is below another exactly when every hyperplane containing the first also contains
the second. -/
theorem indicesContaining_subset_indicesContaining_iff {X Y : A.IntersectionPoset} :
    A.indicesContaining (ofDual X.val) ⊆ A.indicesContaining (ofDual Y.val) ↔ X ≤ Y := by
  constructor
  · intro h
    apply IntersectionPoset.le_iff.2
    rw [← flat_indicesContaining X, ← flat_indicesContaining Y]
    exact flat_antitone A h
  · intro h
    exact A.indicesContaining_antitone (IntersectionPoset.le_iff.1 h)

open Classical in
/-- The span `N(X)` is the span of the normals of any set of hyperplanes cutting out `X`. -/
theorem normalSpan_eq_span_of_flat_eq {B : Finset ι} {X : A.IntersectionPoset}
    (hB : A.flat B = ofDual X.val) :
    A.normalSpan (ofDual X.val) = span K (A.normal '' (B : Set ι)) := by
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
  obtain ⟨B, hB⟩ := IntersectionPoset.exists_flat_eq X
  rw [normalSpan_eq_span_of_flat_eq (X := X) hB, ← hB]
  exact finrank_vectorSpan_flat_add_finrank_span_normal (hB ▸ IntersectionPoset.nonempty X)

/-- A normal lies in `N(X)` exactly when it is orthogonal to the direction of `X`. -/
theorem normal_mem_normalSpan_iff (X : A.IntersectionPoset) {i : ι} :
    A.normal i ∈ A.normalSpan (ofDual X.val) ↔
      ∀ v ∈ vectorSpan K (ofDual X.val), A.normal i ⬝ᵥ v = 0 := by
  obtain ⟨B, hB⟩ := IntersectionPoset.exists_flat_eq X
  rw [normalSpan_eq_span_of_flat_eq hB, ← hB]
  exact normal_mem_span_iff_forall_dotProduct_eq_zero (hB ▸ IntersectionPoset.nonempty X)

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
  classical
  have hi : (A.flat {i}).Nonempty := by simpa using hyperplane_nonempty A i
  let Y := IntersectionPoset.ofFlat A {i} hi
  have hY : ofDual Y.val = A.hyperplane i := by
    simp [Y]
  have hdir : vectorSpan K (A.hyperplane i) = LinearMap.ker (A.normalDual i) := by
    ext v
    rw [← flat_singleton A i, mem_vectorSpan_flat hi]
    simp
  have h := vectorSpan_inter_eq_inf_of_nonempty (X := X) (Y := Y) (by rwa [hY])
  rwa [hY, hdir] at h

omit [Finite ι] in
/-- Intersecting a flat with a hyperplane that meets it but does not contain it drops the
dimension by one. -/
theorem finrank_vectorSpan_inter_hyperplane_add_one {X : A.IntersectionPoset} {i : ι}
    (hsub : ¬ ofDual X.val ⊆ A.hyperplane i) (hne : (ofDual X.val ∩ A.hyperplane i).Nonempty) :
    finrank K (vectorSpan K (ofDual X.val ∩ A.hyperplane i)) + 1 =
      finrank K (vectorSpan K (ofDual X.val)) := by
  obtain ⟨p, hpX, hpH⟩ := id hne
  obtain ⟨v, hv, hφ⟩ : ∃ v ∈ vectorSpan K (ofDual X.val), A.normalDual i v ≠ 0 := by
    by_contra! h
    exact hsub (subset_hyperplane_of_dotProduct_eq_zero hpX hpH fun v hv ↦ by
      simpa using h v hv)
  rw [vectorSpan_inter_hyperplane hne]
  exact LinearMap.finrank_inf_ker_add_one_of_apply_ne_zero (A.normalDual i) hv hφ

omit [Finite ι] in
/-- If `X < Y` in the intersection poset, some hyperplane contains `Y` but not `X`. -/
theorem exists_hyperplane_of_lt {X Y : A.IntersectionPoset} (h : X < Y) :
    ∃ i, ofDual Y.val ⊆ A.hyperplane i ∧ ¬ ofDual X.val ⊆ A.hyperplane i := by
  by_contra! hnone
  obtain ⟨B, hB⟩ := IntersectionPoset.exists_flat_eq Y
  apply h.ne
  refine le_antisymm h.le (IntersectionPoset.le_iff.2 ?_)
  rw [← hB, subset_flat_iff]
  intro i hi
  exact hnone i (hB ▸ subset_flat_iff.1 le_rfl i hi)

omit [Finite ι] in
/-- If a hyperplane meets the flat `X` defined by `B`, adding its index to `B` gives a nonempty
flat. -/
theorem nonempty_flat_insert [DecidableEq ι] {X : A.IntersectionPoset} {B : Finset ι} {i : ι}
    (hB : A.flat B = ofDual X.val) (hne : (ofDual X.val ∩ A.hyperplane i).Nonempty) :
    (A.flat (insert i B)).Nonempty := by
  rw [flat_insert, hB, Set.inter_comm]
  exact hne

omit [Finite ι] in
/-- Cutting a flat by a hyperplane that meets it but does not contain it produces a strictly
larger element of the intersection poset. -/
theorem lt_ofFlat_insert [DecidableEq ι] {X : A.IntersectionPoset} {B : Finset ι} {i : ι}
    (hB : A.flat B = ofDual X.val) (hsub : ¬ ofDual X.val ⊆ A.hyperplane i)
    (hne : (ofDual X.val ∩ A.hyperplane i).Nonempty) :
    X < IntersectionPoset.ofFlat A (insert i B) (nonempty_flat_insert hB hne) := by
  refine ⟨IntersectionPoset.le_iff.2 ?_, ?_⟩
  · rw [IntersectionPoset.val_ofFlat, ofDual_toDual, flat_insert, hB]
    exact Set.inter_subset_right
  · intro hle
    have hle' := IntersectionPoset.le_iff.1 hle
    rw [IntersectionPoset.val_ofFlat, ofDual_toDual, flat_insert, hB] at hle'
    exact hsub (hle'.trans Set.inter_subset_left)

omit [Finite ι] in
/-- Covers in the intersection poset raise the codimension by one. -/
theorem finrank_vectorSpan_eq_add_one_of_covBy {X Y : A.IntersectionPoset} (h : X ⋖ Y) :
    finrank K (vectorSpan K (ofDual X.val)) =
      finrank K (vectorSpan K (ofDual Y.val)) + 1 := by
  classical
  obtain ⟨i, hiY, hiX⟩ := exists_hyperplane_of_lt h.lt
  have hne : (ofDual X.val ∩ A.hyperplane i).Nonempty :=
    (IntersectionPoset.nonempty Y).mono (subset_inter (IntersectionPoset.le_iff.1 h.le) hiY)
  obtain ⟨B, hB⟩ := IntersectionPoset.exists_flat_eq X
  have hZ : A.flat (insert i B) = ofDual X.val ∩ A.hyperplane i := by
    rw [flat_insert, hB, Set.inter_comm]
  let Z := IntersectionPoset.ofFlat A (insert i B) (nonempty_flat_insert hB hne)
  have hZv : ofDual Z.val = ofDual X.val ∩ A.hyperplane i := by
    simpa [Z] using hZ
  have hXZ : X < Z := lt_ofFlat_insert hB hiX hne
  have hZY : Z ≤ Y := IntersectionPoset.le_iff.2 <| by
    rw [hZv]
    exact Set.subset_inter (IntersectionPoset.le_iff.1 h.le) hiY
  have hYZ : Y = Z := ((h.eq_or_eq hXZ.le hZY).resolve_left hXZ.ne').symm
  rw [hYZ, hZv]
  exact (finrank_vectorSpan_inter_hyperplane_add_one hiX hne).symm

/-! ### Height is codimension -/

namespace IntersectionPoset

/-- The codimension of a flat `X`: the dimension of the ambient space minus the dimension of
the direction of `X`. -/
noncomputable def codim (X : A.IntersectionPoset) : ℕ :=
  Fintype.card d - finrank K (vectorSpan K (ofDual X.val))

omit [Finite ι] in
/-- The codimension of a flat is the dimension of the ambient space minus the dimension of its
direction. -/
theorem codim_def (X : A.IntersectionPoset) :
    codim X = Fintype.card d - finrank K (vectorSpan K (ofDual X.val)) :=
  (rfl)

omit [Finite ι] in
/-- The codimension and the dimension of a flat add up to the dimension of the ambient space. -/
theorem codim_add_finrank (X : A.IntersectionPoset) :
    codim X + finrank K (vectorSpan K (ofDual X.val)) = Fintype.card d :=
  Nat.sub_add_cancel
    ((Submodule.finrank_le _).trans_eq (Module.finrank_fintype_fun_eq_card K))

omit [Finite ι] in
/-- The whole space has codimension zero. -/
@[simp]
theorem codim_space : codim (space A) = 0 := by
  simp [codim, finrank_vectorSpan_space]

end IntersectionPoset

omit [Finite ι] in
/-- A flat other than the whole space is contained in some hyperplane. -/
theorem exists_hyperplane_of_ne_space {X : A.IntersectionPoset}
    (hX : X ≠ IntersectionPoset.space A) : ∃ i, ofDual X.val ⊆ A.hyperplane i := by
  obtain ⟨i, hi, _⟩ := exists_hyperplane_of_lt ((IntersectionPoset.space_le X).lt_of_ne hX.symm)
  exact ⟨i, hi⟩

omit [Finite ι] in
/-- Strict inclusion of flats strictly decreases their dimensions. -/
theorem finrank_vectorSpan_lt_of_lt {X Y : A.IntersectionPoset} (h : X < Y) :
    finrank K (vectorSpan K (ofDual Y.val)) < finrank K (vectorSpan K (ofDual X.val)) := by
  obtain ⟨i, hiY, hiX⟩ := exists_hyperplane_of_lt h
  have hYX := IntersectionPoset.le_iff.1 h.le
  have hne : (ofDual X.val ∩ A.hyperplane i).Nonempty :=
    (IntersectionPoset.nonempty Y).mono (subset_inter hYX hiY)
  have hdim := finrank_vectorSpan_inter_hyperplane_add_one hiX hne
  have hle := Submodule.finrank_mono
    (vectorSpan_mono K (Set.subset_inter hYX hiY))
  omega

omit [Finite ι] in
/-- A flat has codimension zero exactly when it is the whole space. -/
@[simp]
theorem IntersectionPoset.codim_eq_zero_iff {X : A.IntersectionPoset} :
    codim X = 0 ↔ X = space A := by
  constructor
  · intro h
    by_contra hX
    have := finrank_vectorSpan_lt_of_lt ((IntersectionPoset.space_le X).lt_of_ne (Ne.symm hX))
    rw [finrank_vectorSpan_space] at this
    have := codim_add_finrank X
    omega
  · rintro rfl
    exact codim_space

omit [Finite ι] in
/-- Codimension rises by one along covers. -/
theorem IntersectionPoset.codim_eq_add_one_of_covBy {X Y : A.IntersectionPoset} (h : X ⋖ Y) :
    codim Y = codim X + 1 := by
  have hX := codim_add_finrank X
  have hY := codim_add_finrank Y
  have hdim := finrank_vectorSpan_eq_add_one_of_covBy h
  omega

end FiniteIndices

/-- The intersection poset of any arrangement satisfies the ascending chain condition, since the
dimension of a flat strictly decreases along strict inequalities. -/
instance IntersectionPoset.instWellFoundedGT : WellFoundedGT A.IntersectionPoset :=
  StrictAnti.wellFoundedGT
    (f := fun X : A.IntersectionPoset ↦ finrank K (vectorSpan K (ofDual X.val)))
    fun _ _ h ↦ finrank_vectorSpan_lt_of_lt h

/-- The intersection poset is graded by codimension. -/
noncomputable instance IntersectionPoset.instGradeMinOrder : GradeMinOrder ℕ A.IntersectionPoset :=
  GradeMinOrder.ofCovBy IntersectionPoset.codim
    (fun _ h ↦ (IntersectionPoset.codim_eq_zero_iff (A := A)).2
      ((isMin_iff_eq_bot.1 h).trans IntersectionPoset.bot_eq_space))
    fun _ _ h ↦ IntersectionPoset.codim_eq_add_one_of_covBy h

section FiniteIndices

variable [Finite ι]

/-- Codimension is the dimension of the span of the normals of the containing hyperplanes. -/
theorem IntersectionPoset.codim_eq_finrank_normalSpan (X : A.IntersectionPoset) :
    codim X = finrank K (A.normalSpan (ofDual X.val)) := by
  have h := finrank_vectorSpan_add_finrank_normalSpan X
  have h' := IntersectionPoset.codim_add_finrank X
  omega

omit [Finite ι] in
/-- The codimension of a flat is at most the dimension of the span of all normals. -/
theorem IntersectionPoset.codim_le_finrank_span_normal (X : A.IntersectionPoset) :
    codim X ≤ finrank K (span K (Set.range A.normal)) := by
  obtain ⟨B, hB⟩ := exists_flat_eq X
  have h := finrank_vectorSpan_flat_add_finrank_span_normal (hB ▸ nonempty X)
  have hX := codim_add_finrank X
  have hle := Submodule.finrank_mono (span_mono (R := K) (image_subset_range A.normal B))
  rw [hB] at h
  omega

omit [Finite ι] in
/-- If a flat does not meet the hyperplane `H_i`, then `a i` is orthogonal to the direction of the
flat. -/
theorem IntersectionPoset.dotProduct_eq_zero_of_inter_hyperplane_eq_empty
    {X : A.IntersectionPoset} {i : ι} (h : ofDual X.val ∩ A.hyperplane i = ∅) {v : d → K}
    (hv : v ∈ vectorSpan K (ofDual X.val)) : A.normal i ⬝ᵥ v = 0 := by
  by_contra hne
  obtain ⟨p, hp⟩ := nonempty X
  -- Starting from `p`, a multiple of `v` leads to `H_i`.
  refine h.subset ⟨add_mem_of_mem_vectorSpan X hp (Submodule.smul_mem _
    ((A.offset i - A.normal i ⬝ᵥ p) / (A.normal i ⬝ᵥ v)) hv), ?_⟩
  rw [mem_hyperplane, dotProduct_add, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hne,
    add_sub_cancel]

omit [Finite ι] in
/-- The maximal elements of the intersection poset are the flats whose codimension is the dimension
of the span of all normals. -/
theorem IntersectionPoset.isMax_iff_codim_eq {X : A.IntersectionPoset} :
    IsMax X ↔ codim X = finrank K (span K (Set.range A.normal)) := by
  classical
  refine ⟨fun hmax ↦ (codim_le_finrank_span_normal X).antisymm ?_, fun h Y hXY ↦ ?_⟩
  · obtain ⟨B, hB⟩ := exists_flat_eq X
    have hBne : (A.flat B).Nonempty := hB ▸ nonempty X
    have hspan : span K (Set.range A.normal) ≤ span K (A.normal '' (B : Set ι)) := by
      refine span_le.2 (Set.range_subset_iff.2 fun i ↦ ?_)
      by_cases hi : ofDual X.val ⊆ A.hyperplane i
      · exact normal_mem_span_of_flat_subset hBne (hB ▸ hi)
      -- By maximality, a hyperplane that does not contain `X` does not meet `X`.
      refine (normal_mem_span_iff_forall_dotProduct_eq_zero hBne).2 fun v hv ↦
        dotProduct_eq_zero_of_inter_hyperplane_eq_empty (X := X) ?_ (hB ▸ hv)
      by_contra hne
      exact hmax.not_lt (lt_ofFlat_insert hB hi (Set.ne_empty_iff_nonempty.1 hne))
    have h := finrank_vectorSpan_flat_add_finrank_span_normal hBne
    have hX := codim_add_finrank X
    have hle := Submodule.finrank_mono hspan
    rw [hB] at h
    omega
  · refine (hXY.eq_of_not_lt fun hlt ↦ ?_).ge
    have h₁ := finrank_vectorSpan_lt_of_lt hlt
    have h₂ := codim_add_finrank X
    have h₃ := codim_add_finrank Y
    have h₄ := codim_le_finrank_span_normal Y
    omega

omit [Finite ι] in
/-- The grade of a flat is its codimension. -/
theorem grade_eq_codim (X : A.IntersectionPoset) :
    grade ℕ X = IntersectionPoset.codim X :=
  GradeMinOrder.grade_ofCovBy _ _ _ X

omit [Finite ι] in
/-- There are flats of every codimension up to the dimension of the span of all normals. -/
theorem IntersectionPoset.exists_codim_eq {k : ℕ}
    (hk : k ≤ finrank K (span K (Set.range A.normal))) :
    ∃ X : A.IntersectionPoset, codim X = k := by
  obtain ⟨Y, -, hY⟩ := exists_maximal_ge_of_wellFoundedGT (fun _ ↦ True) (space A) trivial
  have hmax : IsMax Y := fun Z hYZ ↦ hY.le_of_ge trivial hYZ
  rw [← isMax_iff_codim_eq.1 hmax, ← grade_eq_codim] at hk
  obtain ⟨X, -, hX⟩ := exists_le_grade_eq hk
  exact ⟨X, by rw [← grade_eq_codim, hX]⟩

omit [Finite ι] in
/-- Height of a flat is its codimension. -/
theorem height_eq_codim (X : A.IntersectionPoset) :
    Order.height X = IntersectionPoset.codim X := by
  rw [← grade_eq_height X, grade_eq_codim]

omit [Finite ι] in
/-- Height in the intersection poset is codimension. -/
theorem height_add_finrank (X : A.IntersectionPoset) :
    Order.height X + finrank K (vectorSpan K (ofDual X.val)) = Fintype.card d := by
  rw [height_eq_codim]
  exact_mod_cast IntersectionPoset.codim_add_finrank X

/-! ### Hyperplanes as covers of the whole space -/

omit [Finite ι] in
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
public theorem hyperplaneFlat_def (A : Arrangement K ι d) (i : ι) :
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

omit [Finite ι] in
/-- A hyperplane is below a flat exactly when that flat is contained in the hyperplane. -/
@[simp]
theorem hyperplaneFlat_le_iff {i : ι} {X : A.IntersectionPoset} :
    hyperplaneFlat A i ≤ X ↔ ofDual X.val ⊆ A.hyperplane i := by
  simp [IntersectionPoset.le_iff]

omit [Finite ι] in
open Classical in
/-- A hyperplane has codimension one. -/
@[simp]
theorem codim_hyperplaneFlat (i : ι) : IntersectionPoset.codim (hyperplaneFlat A i) = 1 := by
  have hdim := finrank_vectorSpan_flat_add_finrank_span_normal (A := A) (B := {i})
    (by simpa using hyperplane_nonempty A i)
  have hspan : finrank K (span K (A.normal '' (({i} : Finset ι) : Set ι))) = 1 := by
    rw [coe_singleton, image_singleton, finrank_span_singleton (A.normal_ne_zero i)]
  have hcod := IntersectionPoset.codim_add_finrank (hyperplaneFlat A i)
  have hflat : ofDual (hyperplaneFlat A i).val = A.hyperplane i := by simp
  rw [hflat] at hcod
  rw [flat_singleton] at hdim
  omega

omit [Finite ι] in
open Classical in
/-- Every hyperplane covers the whole space. -/
theorem space_covBy_hyperplaneFlat (i : ι) :
    IntersectionPoset.space A ⋖ hyperplaneFlat A i :=
  (covBy_iff_codim_eq_add_one (A := A)).2
    ⟨IntersectionPoset.space_le _, by simp [codim_hyperplaneFlat]⟩

omit [Finite ι] in
/-- A flat covers the whole space exactly when it has codimension one. -/
theorem space_covBy_iff {H : A.IntersectionPoset} :
    IntersectionPoset.space A ⋖ H ↔ IntersectionPoset.codim H = 1 := by
  rw [covBy_iff_codim_eq_add_one]
  simp

omit [Finite ι] in
open Classical in
/-- A cover of the whole space is a hyperplane of the arrangement. -/
theorem exists_eq_hyperplaneFlat_of_space_covBy {H : A.IntersectionPoset}
    (hH : IntersectionPoset.space A ⋖ H) : ∃ i, H = hyperplaneFlat A i := by
  have hne : H ≠ IntersectionPoset.space A := hH.ne'
  obtain ⟨i, hi⟩ := exists_hyperplane_of_ne_space hne
  refine ⟨i, ?_⟩
  have hle : hyperplaneFlat A i ≤ H := hyperplaneFlat_le_iff.2 hi
  exact (hH.eq_or_eq (IntersectionPoset.space_le (hyperplaneFlat A i)) hle).resolve_left
    (space_covBy_hyperplaneFlat (A := A) i).ne.symm |>.symm

omit [Finite ι] in
/-- A flat is the least upper bound of the hyperplanes that contain it, which are the covers of
the whole space below the flat. -/
theorem isLUB_space_covBy (X : A.IntersectionPoset) :
    IsLUB {H | IntersectionPoset.space A ⋖ H ∧ H ≤ X} X := by
  refine ⟨fun H hH ↦ hH.2, fun Y hY ↦ IntersectionPoset.le_iff.2 ?_⟩
  obtain ⟨B, hB⟩ := IntersectionPoset.exists_flat_eq X
  rw [← hB, subset_flat_iff]
  intro i hi
  have hHX : hyperplaneFlat A i ≤ X :=
    hyperplaneFlat_le_iff.2 (hB ▸ subset_flat_iff.1 le_rfl i hi)
  exact hyperplaneFlat_le_iff.1 (hY ⟨space_covBy_hyperplaneFlat (A := A) i, hHX⟩)

/-! ### Characteristic polynomials of isomorphic intersection posets -/

omit [Finite ι] in
/-- An order isomorphism between the intersection posets of arrangements in spaces of the same
dimension preserves the dimension of every flat. -/
theorem finrank_vectorSpan_eq_of_orderIso {K' ι' d' : Type*} [Field K'] [Fintype d']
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
  have := Fintype.ofFinite ι'
  have hbot : e (IntersectionPoset.space A) = IntersectionPoset.space A' :=
    e.map_bot' IntersectionPoset.space_le IntersectionPoset.space_le
  simp only [charPoly_def]
  refine Finset.sum_equiv e.toEquiv (fun _ ↦ by simp) fun X _ ↦ ?_
  simp only [← hbot, RelIso.coe_fn_toEquiv, ← OrderIso.mu_map e,
    finrank_vectorSpan_eq_of_orderIso A' hd e X]

/-! ### Central arrangements -/

/-- The intersection of two flats is cut out by the hyperplanes containing either of them. -/
theorem flat_indicesContaining_union_indicesContaining [DecidableEq ι] (X Y : A.IntersectionPoset) :
    A.flat (A.indicesContaining (ofDual X.val) ∪ A.indicesContaining (ofDual Y.val)) =
      ofDual X.val ∩ ofDual Y.val := by
  rw [flat_union, flat_indicesContaining, flat_indicesContaining]

/-- The join of two flats of a central arrangement, as their intersection. -/
noncomputable def IntersectionPoset.supCentral (hA : A.IsCentral) (X Y : A.IntersectionPoset) :
    A.IntersectionPoset :=
  letI := Classical.decEq ι
  ofFlat A (A.indicesContaining (ofDual X.val) ∪ A.indicesContaining (ofDual Y.val)) <| by
    rw [flat_indicesContaining_union_indicesContaining]
    exact nonempty_inter_of_isCentral hA X Y

/-- When `A` is central (`hA`), the join of flats `X` and `Y` is the flat cut out by the
hyperplanes containing either of them. -/
public theorem IntersectionPoset.supCentral_def [DecidableEq ι] (hA : A.IsCentral)
    (X Y : A.IntersectionPoset) :
    supCentral hA X Y =
      ofFlat A (A.indicesContaining (ofDual X.val) ∪ A.indicesContaining (ofDual Y.val)) (by
        rw [flat_indicesContaining_union_indicesContaining]
        exact nonempty_inter_of_isCentral hA X Y) :=
  by unfold supCentral; congr!

/-- In a central arrangement, the join of two flats is their intersection as sets. -/
@[simp]
theorem IntersectionPoset.val_supCentral (hA : A.IsCentral) (X Y : A.IntersectionPoset) :
    ofDual (supCentral hA X Y).val = ofDual X.val ∩ ofDual Y.val := by
  classical
  simp [supCentral, flat_indicesContaining_union_indicesContaining]

open Classical in
/-- The meet of two flats: the intersection of the hyperplanes containing both. -/
protected noncomputable def IntersectionPoset.inf (X Y : A.IntersectionPoset) :
    A.IntersectionPoset :=
  ofFlat A (A.indicesContaining (ofDual X.val ∪ ofDual Y.val))
    ((nonempty X).mono (subset_flat_iff.2 fun _ hi ↦
      subset_union_left.trans (mem_indicesContaining.1 hi)))

open Classical in
/-- The meet of flats `X` and `Y` is the flat cut out by the hyperplanes containing both of them. -/
public theorem IntersectionPoset.inf_def (X Y : A.IntersectionPoset) :
    IntersectionPoset.inf X Y =
      ofFlat A (A.indicesContaining (ofDual X.val ∪ ofDual Y.val))
        ((nonempty X).mono (subset_flat_iff.2 fun _ hi ↦
          subset_union_left.trans (mem_indicesContaining.1 hi))) :=
  by unfold IntersectionPoset.inf; rfl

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
/-- The meet of two flats is below the first flat. -/
protected theorem IntersectionPoset.inf_le_left (X Y : A.IntersectionPoset) :
    IntersectionPoset.inf X Y ≤ X :=
  le_iff.2 <| by
    simp only [IntersectionPoset.inf, val_ofFlat, ofDual_toDual]
    exact subset_flat_iff.2 fun i hi ↦
      subset_union_left.trans (mem_indicesContaining.1 hi)

open Classical in
/-- The meet of two flats is below the second flat. -/
protected theorem IntersectionPoset.inf_le_right (X Y : A.IntersectionPoset) :
    IntersectionPoset.inf X Y ≤ Y :=
  le_iff.2 <| by
    simp only [IntersectionPoset.inf, val_ofFlat, ofDual_toDual]
    exact subset_flat_iff.2 fun i hi ↦
      subset_union_right.trans (mem_indicesContaining.1 hi)

open Classical in
/-- A lower bound of two flats is a lower bound of their meet. -/
protected theorem IntersectionPoset.le_inf {X Y Z : A.IntersectionPoset}
    (hX : Z ≤ X) (hY : Z ≤ Y) : Z ≤ IntersectionPoset.inf X Y :=
  le_iff.2 <| by
    intro p hp
    rw [← flat_indicesContaining Z, mem_flat]
    intro i hi
    have hpinf : p ∈ ofDual (IntersectionPoset.inf X Y).val := hp
    rw [IntersectionPoset.inf, val_ofFlat, ofDual_toDual, mem_flat] at hpinf
    refine hpinf i (mem_indicesContaining.2 ?_)
    exact (union_subset (le_iff.1 hX) (le_iff.1 hY)).trans (mem_indicesContaining.1 hi)

/-- The intersection poset of a finite arrangement has meets, given by the hyperplanes
containing both flats. -/
noncomputable instance : SemilatticeInf A.IntersectionPoset where
  toPartialOrder := inferInstance
  inf := IntersectionPoset.inf
  inf_le_left := IntersectionPoset.inf_le_left
  inf_le_right := IntersectionPoset.inf_le_right
  le_inf := fun _ _ _ ↦ IntersectionPoset.le_inf

open Classical in
/-- The meet of two flats is the intersection of all hyperplanes
containing both flats. -/
@[simp]
theorem IntersectionPoset.val_inf (X Y : A.IntersectionPoset) :
    ofDual (X ⊓ Y).val =
      A.flat (A.indicesContaining (ofDual X.val ∪ ofDual Y.val)) := by
  -- The semilattice meet is defined by IntersectionPoset.inf.
  change ofDual (IntersectionPoset.inf X Y).val = _
  rw [IntersectionPoset.inf, val_ofFlat, ofDual_toDual]

/-- The intersection poset of a central arrangement is a lattice: the join is the intersection of
flats, and the meet is the intersection of the hyperplanes containing both. -/
@[expose, instance_reducible]
noncomputable def latticeOfIsCentral (hA : A.IsCentral) : Lattice A.IntersectionPoset where
  toSemilatticeInf := inferInstance
  sup := IntersectionPoset.supCentral hA
  le_sup_left := IntersectionPoset.le_supCentral_left hA
  le_sup_right := IntersectionPoset.le_supCentral_right hA
  sup_le := fun _ _ _ ↦ IntersectionPoset.supCentral_le hA

/-- The join operation of the lattice of a central arrangement is the join of flats. -/
theorem latticeOfIsCentral_sup (hA : A.IsCentral) (X Y : A.IntersectionPoset) :
    letI := latticeOfIsCentral hA
    X ⊔ Y = IntersectionPoset.supCentral hA X Y :=
  -- The lattice was constructed with sup := supCentral hA.
  rfl

/-- In the lattice of a central arrangement, the join of two flats is their intersection as sets. -/
@[simp]
theorem val_latticeOfIsCentral_sup (hA : A.IsCentral) (X Y : A.IntersectionPoset) :
    letI := latticeOfIsCentral hA
    ofDual (X ⊔ Y).val = ofDual X.val ∩ ofDual Y.val := by
  let := latticeOfIsCentral hA
  rw [latticeOfIsCentral_sup, IntersectionPoset.val_supCentral]

end FiniteIndices

/-- The intersection poset of any arrangement is atomistic. -/
instance IntersectionPoset.isAtomistic :
    IsAtomistic A.IntersectionPoset := by
  refine ⟨fun X ↦ ⟨{H | IntersectionPoset.space A ⋖ H ∧ H ≤ X}, isLUB_space_covBy X, ?_⟩⟩
  intro H hH
  exact bot_covBy_iff.1 (IntersectionPoset.bot_eq_space (A := A) ▸ hH.1)

section FiniteIndices

variable [Finite ι]

/-- If two flats meet, the normals of the hyperplanes containing their intersection span
`N(X) + N(Y)`. -/
theorem normalSpan_inter_eq_sup {X Y : A.IntersectionPoset}
    (hne : (ofDual X.val ∩ ofDual Y.val).Nonempty) :
    A.normalSpan (ofDual X.val ∩ ofDual Y.val) =
      A.normalSpan (ofDual X.val) ⊔ A.normalSpan (ofDual Y.val) := by
  classical
  let Z := IntersectionPoset.ofFlat A
    (A.indicesContaining (ofDual X.val) ∪ A.indicesContaining (ofDual Y.val))
    (by rwa [flat_indicesContaining_union_indicesContaining])
  have hZ : ofDual Z.val = ofDual X.val ∩ ofDual Y.val := by
    simp [Z, flat_indicesContaining_union_indicesContaining]
  have h := normalSpan_eq_span_of_flat_eq (X := Z)
    (B := A.indicesContaining (ofDual X.val) ∪ A.indicesContaining (ofDual Y.val))
    (by simp [Z])
  rwa [hZ, Finset.coe_union, Set.image_union, Submodule.span_union,
    ← normalSpan_def, ← normalSpan_def] at h

/-- The normals of the hyperplanes containing the meet of two flats lie in `N(X) ∩ N(Y)`. -/
theorem normalSpan_inf_le (X Y : A.IntersectionPoset) :
    A.normalSpan (ofDual (X ⊓ Y).val) ≤
      A.normalSpan (ofDual X.val) ⊓ A.normalSpan (ofDual Y.val) :=
  le_inf
    (A.normalSpan_antitone (IntersectionPoset.le_iff.1 inf_le_left))
    (A.normalSpan_antitone (IntersectionPoset.le_iff.1 inf_le_right))

/-- Codimension is submodular on the lattice of a central arrangement. -/
theorem codim_supCentral_add_codim_inf_le (hA : A.IsCentral) (X Y : A.IntersectionPoset) :
    IntersectionPoset.codim (IntersectionPoset.supCentral hA X Y) +
      IntersectionPoset.codim (X ⊓ Y) ≤
      IntersectionPoset.codim X + IntersectionPoset.codim Y := by
  have hsup : IntersectionPoset.codim (IntersectionPoset.supCentral hA X Y) =
      finrank K ↥(A.normalSpan (ofDual X.val) ⊔ A.normalSpan (ofDual Y.val)) := by
    rw [IntersectionPoset.codim_eq_finrank_normalSpan, IntersectionPoset.val_supCentral,
      normalSpan_inter_eq_sup (nonempty_inter_of_isCentral hA X Y)]
  have hinf : IntersectionPoset.codim (X ⊓ Y) ≤
      finrank K ↥(A.normalSpan (ofDual X.val) ⊓ A.normalSpan (ofDual Y.val)) := by
    rw [IntersectionPoset.codim_eq_finrank_normalSpan]
    exact Submodule.finrank_mono (normalSpan_inf_le X Y)
  have hX := IntersectionPoset.codim_eq_finrank_normalSpan X
  have hY := IntersectionPoset.codim_eq_finrank_normalSpan Y
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq
    (A.normalSpan (ofDual X.val)) (A.normalSpan (ofDual Y.val))
  omega

/-- The lattice of a central arrangement is upper semimodular. -/
theorem isUpperModularLattice_of_isCentral (hA : A.IsCentral) :
    @IsUpperModularLattice A.IntersectionPoset (latticeOfIsCentral hA) := by
  let := latticeOfIsCentral hA
  exact isUpperModularLattice_iff_isSubmodular_grade.2 ((isSubmodular_def _).2 fun X Y ↦ by
    rw [latticeOfIsCentral_sup hA, grade_eq_codim, grade_eq_codim,
      grade_eq_codim, grade_eq_codim]
    exact codim_supCentral_add_codim_inf_le hA X Y)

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
theorem exists_geometricLattice_of_isCentral (hA : A.IsCentral) :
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
    val_latticeOfIsCentral_sup hA,
    IntersectionPoset.val_inf,
    IntersectionPoset.isAtomistic, isUpperModularLattice_of_isCentral hA, height_eq_codim⟩

end FiniteIndices

end TauCeti.Arrangement
