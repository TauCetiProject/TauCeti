/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.HyperplaneArrangement.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.Combinatorics.HyperplaneArrangement.Geometric
import TauCeti.Combinatorics.Matroid.Linear.Basic

/-!
# The intersection poset from linear independence of the equations

The equation `a i ⬝ᵥ x = c i` of a hyperplane is recorded by its normal `a i` and by its *augmented
normal* `(a i, c i)`, the row of the augmented matrix of the system. This file shows that the
intersection poset of an arrangement over a field is determined by which families of normals and
which families of augmented normals are linearly independent.

Indeed, the hyperplanes indexed by a finite set `B` have a common point exactly when every subset of
`B` with linearly independent augmented normals has linearly independent normals, and a nonempty
flat of `B` lies in the hyperplane `i` exactly when the augmented normal of `i` is in the span of
those of `B`. So two arrangements with the same index type, possibly over different fields and in
spaces of different dimensions, have isomorphic intersection posets as soon as they have the same
independent sets of normals and of augmented normals.

## Main definitions

* `TauCeti.Arrangement.augmentedNormal`: the vector `(a i, c i)`.
* `TauCeti.Arrangement.IntersectionPoset.orderIsoOfLinearIndepOn`: the order isomorphism for two
  arrangements with the same independent sets of normals and of augmented normals.

## Main results

* `TauCeti.Arrangement.nonempty_flat_iff_forall_linearIndepOn`: when a flat is nonempty.
* `TauCeti.Arrangement.flat_subset_hyperplane_iff`: when a nonempty flat lies in a hyperplane.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, second edition, Cambridge University Press,
  2012, proof of Proposition 3.11.9, where the two conditions are stated with the ranks of the
  coefficient matrix and of the augmented matrix.
* Colin Defant and AxiomProver, *Enumerative Combinatorics* in Lean,
  <https://github.com/AxiomMath/EnumerativeCombinatorics>, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`,
  `EnumerativeCombinatorics/HyperplaneArrangement/FiniteField.lean`: the plan of comparing the
  intersection posets through the coefficient and augmented matrices
  (`IntArrangement.nonempty_flatOver_iff_rank_eq`, `IntArrangement.goodReduction_nonempty_le_iff`).
-/

public section

namespace TauCeti.Arrangement

/-! ### Augmented normals -/

/-- The augmented normal `(a i, c i)` of the hyperplane `a i ⬝ᵥ x = c i`: the coordinates of the
normal followed by the offset. -/
def augmentedNormal {K ι d : Type*} [Zero K] (A : Arrangement K ι d) (i : ι) : d ⊕ Unit → K :=
  Sum.elim (A.normal i) fun _ ↦ A.offset i

@[simp]
theorem augmentedNormal_inl {K ι d : Type*} [Zero K] (A : Arrangement K ι d) (i : ι) (k : d) :
    A.augmentedNormal i (Sum.inl k) = A.normal i k :=
  (rfl)

@[simp]
theorem augmentedNormal_inr {K ι d : Type*} [Zero K] (A : Arrangement K ι d) (i : ι) (u : Unit) :
    A.augmentedNormal i (Sum.inr u) = A.offset i :=
  (rfl)

/-- The augmented normals of a deletion are those of the remaining hyperplanes. -/
@[simp]
theorem augmentedNormal_delete {K ι d : Type*} [Zero K] (A : Arrangement K ι d) (i₀ : ι)
    (i : {i // i ≠ i₀}) : (A.delete i₀).augmentedNormal i = A.augmentedNormal i := by
  ext (k | u) <;> simp

/-- The augmented normals of a base change are the images of the augmented normals. -/
@[simp]
theorem augmentedNormal_map {R S ι d : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (A : Arrangement R ι d) (h : ∀ i, (fun k ↦ f (A.normal i k)) ≠ 0) (i : ι) :
    (A.map f h).augmentedNormal i = f ∘ A.augmentedNormal i := by
  ext (k | u) <;> simp

/-- A point on the hyperplanes indexed by `s` is on every hyperplane whose augmented normal is in
the span of theirs. -/
theorem mem_hyperplane_of_augmentedNormal_mem_span {K ι d : Type*} [Semiring K] [Fintype d]
    {A : Arrangement K ι d} {s : Set ι} {i : ι} {x : d → K} (hx : ∀ j ∈ s, x ∈ A.hyperplane j)
    (h : A.augmentedNormal i ∈ Submodule.span K (A.augmentedNormal '' s)) :
    x ∈ A.hyperplane i := by
  have hspan := LinearMap.eqOn_span
    (f := Fintype.linearCombination K x ∘ₗ LinearMap.funLeft K K .inl)
    (g := LinearMap.proj (Sum.inr ())) (s := A.augmentedNormal '' s) ?_ h
  · simpa [Fintype.linearCombination_apply, dotProduct] using hspan
  · rintro _ ⟨j, hj, rfl⟩
    simpa [Fintype.linearCombination_apply, dotProduct] using hx j hj

section Field

variable {K ι d : Type*} [Field K] [Fintype d] {A : Arrangement K ι d}

/-- Through a point `p` of the `i`-th hyperplane, the augmented normal is the image of the normal
under the linear map `v ↦ (v, p ⬝ᵥ v)`. -/
private theorem augmentedNormal_eq_mulVecLin [DecidableEq d] {i : ι} {p : d → K}
    (hp : p ∈ A.hyperplane i) :
    A.augmentedNormal i =
      (Matrix.fromRows 1 (Matrix.of fun _ : Unit ↦ p)).mulVecLin (A.normal i) := by
  rw [Matrix.mulVecLin_apply, Matrix.fromRows_mulVec, Matrix.one_mulVec]
  ext (k | u)
  · simp
  · simpa [Matrix.mulVec, dotProduct_comm p] using (mem_hyperplane.1 hp).symm

/-- A nonempty flat of `B` lies in the `i`-th hyperplane exactly when the augmented normal of `i` is
in the span of the augmented normals of `B`. -/
theorem flat_subset_hyperplane_iff {B : Finset ι} (hB : (A.flat B).Nonempty) {i : ι} :
    A.flat B ⊆ A.hyperplane i ↔
      A.augmentedNormal i ∈ Submodule.span K (A.augmentedNormal '' (B : Set ι)) := by
  classical
  refine ⟨fun h ↦ ?_, fun h x hx ↦ mem_hyperplane_of_augmentedNormal_mem_span
    (fun j hj ↦ subset_flat_iff.1 subset_rfl j hj hx) h⟩
  obtain ⟨p, hp⟩ := hB
  have himage := Set.image_congr fun j (hj : j ∈ (B : Set ι)) ↦
    augmentedNormal_eq_mulVecLin (subset_flat_iff.1 subset_rfl j hj hp)
  rw [augmentedNormal_eq_mulVecLin (h hp), himage, ← Set.image_image, Submodule.span_image]
  exact Submodule.mem_map_of_mem (normal_mem_span_of_flat_subset ⟨p, hp⟩ h)

/-- **Consistency of the equations.** The hyperplanes indexed by `B` have a common point exactly
when every subset of `B` whose augmented normals are linearly independent has linearly independent
normals. -/
theorem nonempty_flat_iff_forall_linearIndepOn {B : Finset ι} :
    (A.flat B).Nonempty ↔ ∀ s ⊆ (B : Set ι),
      LinearIndepOn K A.augmentedNormal s → LinearIndepOn K A.normal s := by
  classical
  refine ⟨fun ⟨p, hp⟩ s hs h ↦ ?_, fun h ↦ ?_⟩
  · rw [linearIndepOn_congr fun j hj ↦
      augmentedNormal_eq_mulVecLin (subset_flat_iff.1 subset_rfl j (hs hj) hp)] at h
    exact h.of_comp _
  -- A maximal independent set `s` of equations of `B` can be solved, and it implies the others.
  · obtain ⟨s, hsB, -, hspan, hs⟩ := exists_linearIndepOn_extension
      (linearIndepOn_empty K A.augmentedNormal) (B : Set ι).empty_subset
    obtain ⟨x, hx⟩ := LinearIndependent.mulVec_surjective
      (M := Matrix.of fun i : s ↦ A.normal i) (h s hsB hs) fun i ↦ A.offset i
    exact ⟨x, mem_flat.2 fun j hj ↦ mem_hyperplane.1 <| mem_hyperplane_of_augmentedNormal_mem_span
      (fun i hi ↦ mem_hyperplane.2 (congrFun hx ⟨i, hi⟩)) (hspan ⟨j, hj, rfl⟩)⟩

end Field

/-! ### Arrangements with the same independent sets of equations -/

section TwoFields

variable {K K' ι d d' : Type*} [Field K] [Field K'] [Fintype d] [Fintype d']
  {A : Arrangement K ι d} {A' : Arrangement K' ι d'}

/-- If the same sets of indices give linearly independent normals in two arrangements, and the same
sets give linearly independent augmented normals, then the hyperplanes indexed by `B` have a common
point in one arrangement exactly when they do in the other. -/
theorem nonempty_flat_iff_of_linearIndepOn
    (h : ∀ s, LinearIndepOn K A.normal s ↔ LinearIndepOn K' A'.normal s)
    (h' : ∀ s, LinearIndepOn K A.augmentedNormal s ↔ LinearIndepOn K' A'.augmentedNormal s)
    (B : Finset ι) : (A.flat B).Nonempty ↔ (A'.flat B).Nonempty := by
  simp_rw [nonempty_flat_iff_forall_linearIndepOn, h, h']

/-- If the same sets of indices give linearly independent normals in two arrangements, and the same
sets give linearly independent augmented normals, then the flats of `B` in the two arrangements lie
in the hyperplanes with the same indices. -/
theorem flat_subset_hyperplane_iff_of_linearIndepOn
    (h : ∀ s, LinearIndepOn K A.normal s ↔ LinearIndepOn K' A'.normal s)
    (h' : ∀ s, LinearIndepOn K A.augmentedNormal s ↔ LinearIndepOn K' A'.augmentedNormal s)
    (B : Finset ι) (i : ι) :
    A.flat B ⊆ A.hyperplane i ↔ A'.flat B ⊆ A'.hyperplane i := by
  have hne := nonempty_flat_iff_of_linearIndepOn h h' B
  by_cases hB : (A.flat B).Nonempty
  -- The two families of augmented normals have the same linear matroid, hence the same closures.
  · have hM : (linearMatroid K A.augmentedNormal).IsLinearMatroid K' A'.augmentedNormal :=
      ⟨linearMatroid_ground .., (linearMatroid_indep_iff ..).trans (h' _)⟩
    rw [flat_subset_hyperplane_iff hB, flat_subset_hyperplane_iff (hne.1 hB), ← hM.mem_closure_iff,
      (isLinearMatroid_linearMatroid K A.augmentedNormal).mem_closure_iff]
  · simp [Set.not_nonempty_iff_eq_empty.1 hB, Set.not_nonempty_iff_eq_empty.1 (hne.not.1 hB)]

/-- **The intersection poset depends only on linear independence.** Two arrangements with the same
index type, possibly over different fields and in spaces of different dimensions, have isomorphic
intersection posets if the same sets of indices give linearly independent normals, and the same
sets give linearly independent augmented normals. The isomorphism sends the flat of `B` to the flat
of `B` (`TauCeti.Arrangement.IntersectionPoset.orderIsoOfLinearIndepOn_ofFlat`). -/
noncomputable def IntersectionPoset.orderIsoOfLinearIndepOn
    (h : ∀ s, LinearIndepOn K A.normal s ↔ LinearIndepOn K' A'.normal s)
    (h' : ∀ s, LinearIndepOn K A.augmentedNormal s ↔ LinearIndepOn K' A'.augmentedNormal s) :
    A.IntersectionPoset ≃o A'.IntersectionPoset :=
  orderIsoOfFlat (nonempty_flat_iff_of_linearIndepOn h h')
    fun B i _ ↦ flat_subset_hyperplane_iff_of_linearIndepOn h h' B i

/-- The isomorphism `TauCeti.Arrangement.IntersectionPoset.orderIsoOfLinearIndepOn` sends the flat
of `B` to the flat of `B`. -/
@[simp]
theorem IntersectionPoset.orderIsoOfLinearIndepOn_ofFlat
    (h : ∀ s, LinearIndepOn K A.normal s ↔ LinearIndepOn K' A'.normal s)
    (h' : ∀ s, LinearIndepOn K A.augmentedNormal s ↔ LinearIndepOn K' A'.augmentedNormal s)
    {B : Finset ι} (hB : (A.flat B).Nonempty) :
    orderIsoOfLinearIndepOn h h' (ofFlat A B hB) =
      ofFlat A' B ((nonempty_flat_iff_of_linearIndepOn h h' B).1 hB) :=
  orderIsoOfFlat_ofFlat ..

/-- The inverse of `TauCeti.Arrangement.IntersectionPoset.orderIsoOfLinearIndepOn` sends the flat
of `B` to the flat of `B`. -/
@[simp]
theorem IntersectionPoset.orderIsoOfLinearIndepOn_symm_ofFlat
    (h : ∀ s, LinearIndepOn K A.normal s ↔ LinearIndepOn K' A'.normal s)
    (h' : ∀ s, LinearIndepOn K A.augmentedNormal s ↔ LinearIndepOn K' A'.augmentedNormal s)
    {B : Finset ι} (hB : (A'.flat B).Nonempty) :
    (orderIsoOfLinearIndepOn h h').symm (ofFlat A' B hB) =
      ofFlat A B ((nonempty_flat_iff_of_linearIndepOn h h' B).2 hB) :=
  orderIsoOfFlat_symm_ofFlat ..

end TwoFields

end TauCeti.Arrangement
